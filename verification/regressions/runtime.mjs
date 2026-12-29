import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { mkdtempSync, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { isAbsolute, join } from 'node:path'
import { test } from 'node:test'

const mode = process.argv[2]
if (process.argv.length !== 3 || !['node', 'jit', 'aot'].includes(mode)) {
    throw new Error('Usage: node verification/regressions/runtime.mjs node|jit|aot')
}
const executable = mode === 'node' ? process.execPath : process.env.BAMTS
if (!executable || !isAbsolute(executable)) {
    throw new Error('Set BAMTS to the absolute path of the built bamts executable')
}
const args = mode === 'node' ? ['main.ts'] : ['--run', '--' + mode, 'main.ts']

function compare(name, source, expected, zone = 'UTC') {
    test(mode + ' / ' + name + ' (TZ=' + zone + ')', t => {
        const cwd = mkdtempSync(join(tmpdir(), 'bamts-runtime-'))
        t.after(() => rmSync(cwd, { recursive: true, force: true }))
        writeFileSync(join(cwd, 'main.ts'), source)
        const result = spawnSync(executable, args, {
            cwd,
            env: { ...process.env, TZ: zone, BAMTS_CACHE_DIR: join(cwd, 'cache') },
            timeout: 60_000,
            killSignal: 'SIGKILL',
        })
        if (result.error) throw result.error
        if (result.stderr.length) t.diagnostic(result.stderr.toString())
        assert.equal(result.signal, null, 'child terminated by signal ' + result.signal)
        assert.equal(result.status, 0, 'child exited with status ' + result.status)
        assert.deepEqual(result.stdout, Buffer.from(expected))
    })
}

compare(
    '#293 same-type equality precedes coercion',
    String.raw`function equal(a, b) {
    return a == b
}
const a = []
const b = []
process.stdout.write([
    equal("1", "01"),
    !equal("1", "01"),
    equal(a, b),
    equal("01", 1),
    equal(a, a)
].join(" ") + "\n")
`,
    'false true false true true\n',
)

compare(
    '#294 instanceof starts at the first prototype',
    String.raw`function C() {}
process.stdout.write([
    C.prototype instanceof C,
    Object.prototype instanceof Object,
    new C() instanceof C
].join(" ") + "\n")
`,
    'false false true\n',
)

compare(
    '#295 typed arrays observe writes and get the iterator once',
    String.raw`const items = {length: 2, 0: 1, 1: 2}
const mapped = Uint8Array.from(items, (value, index) => {
    if (index === 0) items[1] = 9
    return value
})
const source = {
    length: 2,
    0: { valueOf() { source[1] = 9; return 1 } },
    1: 2
}
process.stdout.write(mapped.join(",") + "\n")
process.stdout.write(new Uint8Array(source).join(",") + "\n")
let reads = 0
const iterable = {
    get [Symbol.iterator]() {
        reads += 1
        return function () { return [7][Symbol.iterator]() }
    }
}
const from = Uint8Array.from(iterable)
process.stdout.write(from[0] + " " + reads + "\n")
reads = 0
const constructed = new Uint8Array(iterable)
process.stdout.write(constructed[0] + " " + reads + "\n")
`,
    '1,9\n1,9\n7 1\n7 1\n',
)

compare(
    '#296 JSON replacers preserve exact UTF-16 keys',
    String.raw`const key = "\ud800"
const record = {[key]: 1, "\ufffd": 2}
process.stdout.write(JSON.stringify(record, [key]) + "\n")
process.stdout.write(JSON.stringify(record, [new String(key), "\ufffd"]) + "\n")
`,
    '{"\\ud800":1}\n{"\\ud800":1,"\ufffd":2}\n',
)

compare(
    '#297 JSON detects arrays behind proxies',
    String.raw`process.stdout.write(JSON.stringify(new Proxy([1,,3], {})) + "\n")
process.stdout.write(JSON.stringify({a: 1, b: 2}, new Proxy(["b"], {})) + "\n")
const keys = []
JSON.parse('{"a":0,"b":1}', function (name, value) {
    if (name === "a") this.b = new Proxy([,3], {})
    keys.push(name)
    return value
})
process.stdout.write(keys.join(",") + "\n")
`,
    '[1,null,3]\n{"b":2}\na,0,1,b,\n',
)

compare(
    '#298 JSON applies the conversion for each wrapper kind',
    String.raw`const number = new Number(1)
number.valueOf = () => 7
const string = new String("before")
string.toString = () => "after"
const symbol = Object(Symbol())
symbol.extra = 1
process.stdout.write(JSON.stringify([number, string, symbol]) + "\n")
`,
    '[7,"after",{"extra":1}]\n',
)

compare(
    '#299 POSIX standard offsets preserve their sign',
    String.raw`const epoch = new Date(0)
process.stdout.write([epoch.getTimezoneOffset(), epoch.getHours(), epoch.getDate()].join(" ") + "\n")
`,
    '-540 9 1\n',
    'KST-9',
)

compare(
    '#300 invalid dates reset to local civil fields',
    String.raw`const local = new Date(NaN)
local.setFullYear(2024)
process.stdout.write(local.toISOString() + "\n")
const legacy = new Date(NaN)
legacy.setYear(2024)
process.stdout.write(legacy.toISOString() + "\n")
const utc = new Date(NaN)
utc.setUTCFullYear(2024)
process.stdout.write(utc.toISOString() + "\n")
`,
    '2024-01-01T05:00:00.000Z\n2024-01-01T05:00:00.000Z\n2024-01-01T00:00:00.000Z\n',
    'EST5',
)

compare(
    '#336 revocable Proxy traps and JSON callbacks keep temporaries rooted under GC churn',
    String.raw`function churn() {
    const bag = []
    for (let i = 0; i < 2048; i++) {
        bag.push({ idx: i, text: "pad-" + i })
    }
    return bag.length
}

function assertTypeError(fn) {
    try {
        fn()
        return "ok"
    } catch (err) {
        return err instanceof TypeError ? "TypeError" : err.name
    }
}

const outcomes = []
{
    let rev = () => {}
    const makeFrozen = () => {
        const target = {}
        Object.defineProperty(target, "fixed", {
            value: 1,
            writable: false,
            enumerable: true,
            configurable: false,
        })
        Object.preventExtensions(target)
        return target
    }
    {
        const r = Proxy.revocable(makeFrozen(), {
            get() {
                const fn = rev
                rev = () => {}
                fn()
                churn()
                return 2
            },
        })
        rev = r.revoke
        outcomes.push(assertTypeError(() => r.proxy.fixed))
    }
    {
        const r = Proxy.revocable(makeFrozen(), {
            ownKeys() {
                const fn = rev
                rev = () => {}
                fn()
                churn()
                return []
            },
        })
        rev = r.revoke
        outcomes.push(assertTypeError(() => Reflect.ownKeys(r.proxy)))
    }
    {
        const r = Proxy.revocable(function () { return 1 }, {
            apply(_t, _thisArg, args) {
                const fn = rev
                rev = () => {}
                fn()
                churn()
                return args[0].v
            },
        })
        rev = r.revoke
        const fnProxy = r.proxy
        outcomes.push(String(fnProxy({ v: 42 })))
    }
}

const holder = {}
Object.defineProperty(holder, "a", {
    enumerable: true,
    get() {
        const ephemeral = {}
        Object.defineProperty(ephemeral, "toJSON", {
            get() {
                churn()
                return () => {
                    churn()
                    return { x: 3, y: 4 }
                }
            },
        })
        return ephemeral
    },
})
const serialized = JSON.stringify(holder, function (k, v) {
    if (k === "") delete this[""]
    churn()
    return v
})

const parsed = JSON.parse('{"a":1,"b":"orig"}', function (k, v) {
    if (k === "a") {
        Object.defineProperty(this, "b", {
            enumerable: true,
            configurable: true,
            get() {
                return { left: 8, right: 9 }
            },
        })
    }
    churn()
    return v
})
process.stdout.write(outcomes.join(",") + "\n")
process.stdout.write(serialized + "\n")
process.stdout.write(parsed.b.left + "," + parsed.b.right + "\n")
`,
    'TypeError,TypeError,42\n{"a":{"x":3,"y":4}}\n8,9\n',
)

compare(
    'packed numeric array builtins preserve element kinds and edge semantics across tiers',
    String.raw`const ints = [10, 2, -2147483648, 0, 2147483647, 2]
process.stdout.write([
    ints.indexOf(-0),
    ints.lastIndexOf(2),
    ints.indexOf(1.5),
    ints.indexOf(NaN),
    ints.includes(-0),
    ints.includes(NaN),
    ints.at(-2),
    ints.toReversed().join("|"),
    ints.toSorted().join("|"),
    ints.toSpliced(1, 2, 99).join("|"),
    ints.with(2, 77).join("|"),
    ints.slice(4, 1).length,
].join(" ") + "\n")

const floats = [1.5, -0, NaN, 0, -Infinity, 1e21]
const sortedZeros = [-0, 0].toSorted()
const inPlaceZeros = [0, -0]
inPlaceZeros.sort()
process.stdout.write([
    floats.indexOf(0),
    floats.lastIndexOf(0),
    floats.indexOf(NaN),
    floats.includes(NaN),
    floats.join(","),
    Object.is(sortedZeros[0], -0),
    Object.is(sortedZeros[1], 0),
    Object.is(inPlaceZeros[0], 0),
    Object.is(inPlaceZeros[1], -0),
].join(" ") + "\n")

const firstElem = Math.min(1, 2) > 0 ? 1 : "seed"
const mutSearch = [firstElem, 2, 3, 4]
const mutFrom = JSON.parse("{}")
mutFrom.valueOf = function () {
    mutSearch[2] = "tail"
    return 0
}
const mutIdx = mutSearch.indexOf("tail", mutFrom)

const shrinkSearch = [10, 20, 30]
const shrinkFrom = JSON.parse("{}")
shrinkFrom.valueOf = function () {
    shrinkSearch.length = 1
    return 0
}
const shrinkIdx = shrinkSearch.indexOf(30, shrinkFrom)

const cyclic = JSON.parse("[]")
cyclic.push({
    toString() {
        cyclic.fill(7)
        return cyclic.join("+")
    },
})
const cyclicOut = cyclic.join(":")

let protoSetterHits = 0
Object.defineProperty(Array.prototype, "1", {
    configurable: true,
    set() {
        protoSetterHits += 1
    },
})
const sparseFill = new Array(3)
sparseFill.fill(5)
const packedFill = [1, 2, 3]
packedFill.fill(9)
Reflect.deleteProperty(Array.prototype, "1")

function sumBuiltinArrays(seed) {
    const filled = new Array(16).fill(seed)
    const mapped = filled.map((v, i) => v + i)
    const sliced = mapped.slice(2, 14)
    const reversed = sliced.toReversed()
    const sorted = reversed.toSorted((a, b) => a - b)
    const tweaked = sorted.with(0, 100)
    const fromOf = Array.of(tweaked[0], tweaked[1], tweaked[2], tweaked[11])
    let acc = 0
    for (let i = 0; i < fromOf.length; i++) {
        acc += fromOf[i]
    }
    return acc
}
let total = 0
for (let step = 0; step < 120; step++) {
    total += sumBuiltinArrays(1)
}
process.stdout.write([mutIdx, shrinkIdx, cyclicOut, protoSetterHits, packedFill[1], total].join(" ") + "\n")
`,
    '3 5 -1 -1 true false 2147483647 2|2147483647|0|-2147483648|2|10 -2147483648|0|10|2|2|2147483647 10|99|0|2147483647|2 10|2|77|0|2147483647|2 0\n1 3 -1 true 1.5,0,NaN,0,-Infinity,1e+21 true true true true\n2 -1  1 9 14760\n',
)

// Speculative numeric indexed writes: hot `--jit` stores update packed Int32 /
// Number arrays in place, preserve -0, allow Object.preventExtensions on
// existing own elements, ignore Array.prototype setters on own packed indices
// while triggering them on out-of-bounds holes, and deoptimize cleanly on
// frozen arrays, out-of-bounds appends, and non-numeric values.
compare(
    'speculative numeric array element writes match across tiers and deoptimize cleanly',
    String.raw`"use strict"

function writeSlot(target, index, value) {
    target[index] = value
    return target[index]
}

const dense = [1, 2, 3, 4]
for (let step = 0; step < 120; step++) {
    writeSlot(dense, step & 3, step + 10)
}
writeSlot(dense, 1, -0)
writeSlot(dense, 2, 3.25)
Object.preventExtensions(dense)
writeSlot(dense, 0, 77)

const growable = [10, 20]
for (let step = 0; step < 80; step++) {
    writeSlot(growable, step & 1, step)
}
writeSlot(growable, 2, 99)

let protoWriteHits = 0
Object.defineProperty(Array.prototype, "3", {
    configurable: true,
    set() {
        protoWriteHits += 1
    },
})
const ownFour = [1, 2, 3, 4]
for (let step = 0; step < 80; step++) {
    writeSlot(ownFour, 3, step)
}
writeSlot(growable, 3, 123)
Reflect.deleteProperty(Array.prototype, "3")

const frozen = Object.freeze([5, 6])
let frozenThrew = false
try {
    writeSlot(frozen, 0, 8)
} catch (err) {
    frozenThrew = err instanceof TypeError
}

writeSlot(growable, 0, "wide")
process.stdout.write([
    dense[0],
    Object.is(dense[1], -0),
    dense[2],
    dense[3],
    growable.length,
    growable[0],
    growable[2],
    protoWriteHits,
    ownFour[3],
    frozenThrew,
    frozen[0],
].join(" ") + "\n")
`,
    '77 true 3.25 129 3 wide 99 1 79 true 5\n',
)

// Speculative inline `Unary` lowering: hot `--jit` unary sites (`void`, `+`,
// `-`, `~`, `!`, and primitive `ToPropertyKey` in compound indexed updates and
// computed literals) preserve IEEE `-0`, `-i32::MIN` widening to `2147483648`,
// `--0` compaction back to `+0`, `!NaN`/`!-0`, and deoptimize cleanly on
// doubles, strings, objects with `valueOf`, and throwing `Symbol` operands.
compare(
    'speculative unary operations preserve -0, i32::MIN overflow, deopts, and compound indexed updates across tiers',
    String.raw`"use strict"

function unaryKernel(x) {
    const neg = -x
    const recip = 1 / neg
    const pos = +x
    const inv = ~x
    const not = !x
    const undef = void x
    return [Object.is(neg, -0), recip, Object.is(pos, -0), inv, not, undef === undefined].join(":")
}

let lastInt = ""
for (let step = 0; step < 120; step++) {
    lastInt = unaryKernel(step & 7)
}
const zeroOut = unaryKernel(0)
const minInt = -2147483648
const minOut = [-minInt, unaryKernel(minInt)].join("|")
const negZeroOut = unaryKernel(-0)
const fracOut = unaryKernel(0.5)
const nanOut = unaryKernel(NaN)
const strOut = unaryKernel("12")
const objOut = unaryKernel({
    valueOf() {
        return -9
    },
})

function plusMayThrow(x) {
    return +x
}
for (let step = 0; step < 100; step++) {
    plusMayThrow(step)
}
let symbolCaught = false
try {
    plusMayThrow(Symbol("u"))
} catch (err) {
    symbolCaught = err instanceof TypeError
}

function compoundBump(arr, idx, delta) {
    arr[idx] += delta
    return ++arr[idx]
}
const counts = [10, 20, 30, 40]
let lastBump = 0
for (let step = 0; step < 120; step++) {
    lastBump = compoundBump(counts, step & 3, 2)
}

function computedRead(k, v) {
    const box = { [k]: -v }
    return box[k]
}
let compSum = 0
for (let step = 1; step <= 80; step++) {
    compSum += computedRead(step & 3, step)
}

process.stdout.write([
    lastInt,
    zeroOut,
    minOut,
    negZeroOut,
    fracOut,
    nanOut,
    strOut,
    objOut,
    symbolCaught,
    counts.join(","),
    lastBump,
    compSum,
].join(" ") + "\n")
`,
    'false:-0.14285714285714285:false:-8:false:true true:-Infinity:false:-1:true:true 2147483648|false:4.656612873077393e-10:false:2147483647:false:true false:Infinity:true:-1:true:true false:-2:false:-1:false:true false:NaN:false:-1:true:true false:-0.08333333333333333:false:-13:false:true false:0.1111111111111111:false:8:false:true true 100,110,120,130 130 -3240\n',
)
