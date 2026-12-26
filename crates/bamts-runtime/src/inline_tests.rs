use super::*;

#[cfg(test)]
mod shape_property_tests {
    use super::*;

    struct XorShift64(u64);

    impl XorShift64 {
        fn next(&mut self) -> u64 {
            let mut x = self.0 | 1;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }

        fn below(&mut self, n: usize) -> usize {
            (self.next() % (n as u64).max(1)) as usize
        }
    }

    struct Oracle(Vec<(PropertyKey, Property)>);

    impl Oracle {
        fn insert(&mut self, key: PropertyKey, property: Property) {
            if let Some(slot) = self.0.iter().position(|(candidate, _)| *candidate == key) {
                self.0[slot].1 = property;
            } else {
                self.0.push((key, property));
            }
        }

        fn remove(&mut self, key: &PropertyKey) {
            if let Some(slot) = self.0.iter().position(|(candidate, _)| candidate == key) {
                self.0.remove(slot);
            }
        }
    }

    fn check(map: &PropertyMap, shapes: &ShapeTable, oracle: &Oracle) {
        let live: Vec<(PropertyKey, Property)> = map
            .iter(shapes)
            .map(|(key, property)| (key.clone(), property.clone()))
            .collect();
        assert_eq!(live, oracle.0);
        let mut unordered = Vec::new();
        map.for_each_unordered(shapes, |key, property| {
            unordered.push((key.clone(), property.clone()));
        });
        unordered.sort_by(|left, right| left.0.cmp(&right.0));
        let mut expected = oracle.0.clone();
        expected.sort_by(|left, right| left.0.cmp(&right.0));
        assert_eq!(unordered, expected);
    }

    fn canned(rng: &mut XorShift64) -> Property {
        match rng.below(6) {
            0 => Property::Data {
                value: Value::int32(u32::try_from(rng.below(100)).expect("canned value fits u32")),
                writable: true,
                enumerable: true,
                configurable: true,
            },
            1 => Property::Data {
                value: Value::int32(u32::try_from(rng.below(100)).expect("canned value fits u32")),
                writable: false,
                enumerable: true,
                configurable: false,
            },
            2 => Property::Data {
                value: Value::TRUE,
                writable: false,
                enumerable: false,
                configurable: false,
            },
            3 => Property::Accessor {
                getter: Some(Value::int32(1)),
                setter: None,
                enumerable: true,
                configurable: true,
            },
            4 => Property::Accessor {
                getter: None,
                setter: Some(Value::int32(2)),
                enumerable: false,
                configurable: true,
            },
            _ => Property::Data {
                value: Value::UNDEFINED,
                writable: true,
                enumerable: false,
                configurable: true,
            },
        }
    }

    #[test]
    fn shaped_map_matches_oracle_through_define_set_delete_and_redefine() {
        let mut rng = XorShift64(0x9E3779B97F4A7C15);
        for _ in 0..10_000 {
            let mut atoms = AtomTable::default();
            let mut shapes = ShapeTable::new();
            let mut keys: Vec<PropertyKey> = Vec::new();
            for text in ["0", "1", "2", "3", "10", "42", "100", "999"] {
                let atom = atoms.intern_str(text);
                assert_eq!(
                    atoms.array_index(atom),
                    Some(text.parse().expect("index parses"))
                );
                keys.push(PropertyKey::Named(atom));
            }
            for index in 0..12 {
                keys.push(PropertyKey::Named(atoms.intern_str(&format!("k{index}"))));
            }
            for symbol in 0..4 {
                keys.push(PropertyKey::Symbol(1000 + symbol));
            }
            for private in 0..4 {
                keys.push(PropertyKey::Private(2000 + private));
            }
            let mut map = PropertyMap::default();
            let mut oracle = Oracle(Vec::new());
            let operations = 1 + rng.below(64);
            for _ in 0..operations {
                let key = keys[rng.below(keys.len())].clone();
                match rng.below(10) {
                    0 => {
                        map.remove(&shapes, &key);
                        oracle.remove(&key);
                    }
                    1 => {
                        map.remove(&shapes, &key);
                        oracle.remove(&key);
                        let property = canned(&mut rng);
                        map.insert(&mut shapes, key.clone(), property.clone());
                        oracle.insert(key, property);
                    }
                    2 => {
                        let first = canned(&mut rng);
                        map.insert(&mut shapes, key.clone(), first.clone());
                        oracle.insert(key.clone(), first.clone());
                        let mut second = canned(&mut rng);
                        while second == first {
                            second = canned(&mut rng);
                        }
                        map.insert(&mut shapes, key.clone(), second.clone());
                        oracle.insert(key, second);
                    }
                    _ => {
                        let property = canned(&mut rng);
                        map.insert(&mut shapes, key.clone(), property.clone());
                        oracle.insert(key, property);
                    }
                }
                check(&map, &shapes, &oracle);
            }
        }
    }

    #[test]
    fn dictionary_transition_matches_oracle_past_shape_capacity() {
        let mut atoms = AtomTable::default();
        let mut shapes = ShapeTable::new();
        let mut map = PropertyMap::default();
        let mut oracle = Oracle(Vec::new());
        for index in 0..70 {
            let key = PropertyKey::Named(atoms.intern_str(&format!("w{index}")));
            let property = Property::Data {
                value: Value::int32(u32::try_from(index).expect("sequence index fits u32")),
                writable: true,
                enumerable: true,
                configurable: true,
            };
            map.insert(&mut shapes, key.clone(), property.clone());
            oracle.insert(key, property);
            check(&map, &shapes, &oracle);
        }
        for index in (0..70).step_by(3) {
            let key = PropertyKey::Named(atoms.intern_str(&format!("w{index}")));
            map.remove(&shapes, &key);
            oracle.remove(&key);
            check(&map, &shapes, &oracle);
        }
    }

    #[test]
    fn dictionary_compacts_tombstones_under_add_delete_churn() {
        let mut atoms = AtomTable::default();
        let mut shapes = ShapeTable::new();
        let mut map = PropertyMap::default();
        let mut oracle = Oracle(Vec::new());
        for index in 0..70 {
            let key = PropertyKey::Named(atoms.intern_str(&format!("w{index}")));
            let property = Property::Data {
                value: Value::int32(u32::try_from(index).expect("sequence index fits u32")),
                writable: true,
                enumerable: true,
                configurable: true,
            };
            map.insert(&mut shapes, key.clone(), property.clone());
            oracle.insert(key, property);
        }
        let churn = PropertyKey::Named(atoms.intern_str("churn"));
        for round in 0..100_000 {
            let property = Property::Data {
                value: Value::int32(u32::try_from(round % 100).expect("churn value fits u32")),
                writable: true,
                enumerable: true,
                configurable: true,
            };
            map.insert(&mut shapes, churn.clone(), property.clone());
            oracle.insert(churn.clone(), property);
            map.remove(&shapes, &churn);
            oracle.remove(&churn);
            if round % 1000 == 0 {
                check(&map, &shapes, &oracle);
            }
        }
        check(&map, &shapes, &oracle);
        let PropertyMap::Dictionary { entries, index } = &map else {
            panic!("past capacity stays dictionary");
        };
        let live = index.len();
        assert_eq!(live, oracle.0.len());
        assert!(
            entries.len() <= 2 * live + 1,
            "entries {} with live {live}",
            entries.len()
        );
    }
    #[test]
    fn equal_insertion_orders_share_one_shape() {
        let mut atoms = AtomTable::default();
        let mut shapes = ShapeTable::new();
        let keys: Vec<PropertyKey> = ["a", "b", "c", "d"]
            .iter()
            .map(|name| PropertyKey::Named(atoms.intern_str(name)))
            .collect();
        let mut first = PropertyMap::default();
        let mut second = PropertyMap::default();
        for key in &keys {
            let property = Property::Data {
                value: Value::int32(1),
                writable: true,
                enumerable: true,
                configurable: true,
            };
            first.insert(&mut shapes, key.clone(), property.clone());
            second.insert(&mut shapes, key.clone(), property);
        }
        let (PropertyMap::Shaped { shape: former, .. }, PropertyMap::Shaped { shape: latter, .. }) =
            (&first, &second)
        else {
            panic!("small maps stay shaped");
        };
        assert_eq!(former, latter);
        let former_keys: Vec<PropertyKey> =
            first.iter(&shapes).map(|(key, _)| key.clone()).collect();
        let latter_keys: Vec<PropertyKey> =
            second.iter(&shapes).map(|(key, _)| key.clone()).collect();
        assert_eq!(former_keys, latter_keys);
        assert_eq!(former_keys, keys);
    }
}

#[cfg(test)]
mod rope_string_tests {
    use super::*;
    use crate::tests::{TestHost, function, verified};

    struct XorShift64(u64);
    impl XorShift64 {
        fn next(&mut self) -> u64 {
            let mut x = self.0 | 1;
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            self.0 = x;
            x
        }

        fn below(&mut self, n: u64) -> u64 {
            self.next() % n.max(1)
        }
    }

    fn rope_limits() -> Limits {
        Limits {
            max_heap_slots: 1 << 22,
            max_heap_bytes: usize::MAX >> 2,
            fuel: u64::MAX,
            ..Limits::default()
        }
    }

    fn with_rope_machine(test: impl FnOnce(&mut Machine<'_, TestHost>)) {
        let program = verified(
            vec![],
            vec![function(0, 0, vec![Instruction::Halt], Vec::new())],
        );
        let mut host = TestHost;
        let mut machine = Machine::new(&program, &mut host, rope_limits());
        test(&mut machine);
    }

    fn empty_string(machine: &mut Machine<'_, TestHost>) -> Value {
        machine
            .allocate(HeapEntry::String(EcmaString::default()))
            .expect("empty string allocation succeeds")
    }

    fn push_piece(machine: &mut Machine<'_, TestHost>, text: &str) -> Value {
        machine
            .allocate(HeapEntry::String(EcmaString::encode(text)))
            .expect("piece allocation succeeds")
    }

    #[test]
    fn concat_sequence_matches_a_flat_code_unit_oracle() {
        with_rope_machine(|machine| {
            let mut rng = XorShift64(0x9E37_79B9_7F4A_7C15);
            let mut oracle: Vec<u16> = Vec::new();
            let mut value = empty_string(machine);
            for _ in 0..10_000 {
                let len = rng.below(7) + 1;
                let mut piece = String::new();
                for _ in 0..len {
                    piece.push(char::from(b'a' + rng.below(26) as u8));
                }
                let piece_value = push_piece(machine, &piece);
                oracle.extend(piece.encode_utf16());
                value = machine
                    .concat_string_values(value, piece_value)
                    .expect("concatenation succeeds");
                let slot = machine.string_slot(value).expect("result is a string");
                assert_eq!(machine.string_len(slot), oracle.len());
                assert_eq!(machine.type_of(value), "string");
                let flat = machine.flat_string(slot);
                assert_eq!(flat.as_units(), oracle.as_slice());
                assert!(!machine.is_rope(slot));
                let offset = rng.below(oracle.len() as u64) as usize;
                assert_eq!(flat.unit_at(offset), oracle.get(offset).copied());
                let oracle_value = machine
                    .allocate(HeapEntry::String(EcmaString::from_units(&oracle)))
                    .expect("oracle allocation succeeds");
                assert!(machine.strict_equal(value, oracle_value));
                let mut altered = oracle.clone();
                let last = altered.len() - 1;
                altered[last] = if altered[last] == u16::from(b'z') {
                    u16::from(b'y')
                } else {
                    u16::from(b'z')
                };
                let altered_value = machine
                    .allocate(HeapEntry::String(EcmaString::from_units(&altered)))
                    .expect("altered allocation succeeds");
                assert!(!machine.strict_equal(value, altered_value));
            }
            assert!(oracle.len() > 32);
        });
    }

    #[test]
    fn deep_left_and_right_leaning_ropes_flatten_without_recursion() {
        with_rope_machine(|machine| {
            for left_leaning in [true, false] {
                let mut value = push_piece(machine, "a");
                let mut expected = String::from("a");
                for position in 1..100_000u32 {
                    let piece_text = if position % 2 == 0 { "b" } else { "c" };
                    let piece = push_piece(machine, piece_text);
                    value = if left_leaning {
                        expected.push_str(piece_text);
                        machine
                            .concat_string_values(value, piece)
                            .expect("left concatenation succeeds")
                    } else {
                        expected.insert_str(0, piece_text);
                        machine
                            .concat_string_values(piece, value)
                            .expect("right concatenation succeeds")
                    };
                }
                let slot = machine.string_slot(value).expect("chain is a string");
                assert!(machine.is_rope(slot));
                assert_eq!(machine.string_len(slot), expected.len());
                let flat = machine.flat_string(slot);
                assert_eq!(flat.as_units(), expected.encode_utf16().collect::<Vec<_>>());
                assert_eq!(flat.unit_at(0), expected.encode_utf16().next());
                assert_eq!(
                    flat.unit_at(expected.len() - 1),
                    expected.encode_utf16().last()
                );
                assert!(!machine.is_rope(slot));
            }
        });
    }

    #[test]
    fn reading_length_does_not_flatten_a_rope() {
        with_rope_machine(|machine| {
            let left = push_piece(machine, "0123456789abcdef");
            let right = push_piece(machine, "0123456789abcdef");
            let value = machine
                .concat_string_values(left, right)
                .expect("concatenation succeeds");
            let slot = machine.string_slot(value).expect("result is a string");
            assert!(machine.is_rope(slot));
            let length_key = PropertyKey::Named(machine.intern_str("length"));
            let found = machine.own_get(slot, &length_key);
            let Some(Found::Value(length)) = found else {
                panic!("a rope exposes its length as a value");
            };
            assert_eq!(length, number_value(32.0));
            assert!(machine.is_rope(slot));
            assert_eq!(machine.string_len(slot), 32);
        });
    }

    #[test]
    fn short_concatenations_stay_flat_and_empty_operands_reuse_the_other_value() {
        with_rope_machine(|machine| {
            let left = push_piece(machine, "abc");
            let right = push_piece(machine, "de");
            let value = machine
                .concat_string_values(left, right)
                .expect("short concatenation succeeds");
            let slot = machine.string_slot(value).expect("result is a string");
            assert!(!machine.is_rope(slot));
            assert!(machine.flat_string(slot).eq_ascii("abcde"));

            let empty = empty_string(machine);
            assert_eq!(
                machine
                    .concat_string_values(left, empty)
                    .expect("empty right succeeds"),
                left
            );
            assert_eq!(
                machine
                    .concat_string_values(empty, right)
                    .expect("empty left succeeds"),
                right
            );
        });
    }

    #[test]
    fn rope_values_hash_and_intern_like_their_flat_text() {
        with_rope_machine(|machine| {
            let left = push_piece(machine, "0123456789abcdef");
            let right = push_piece(machine, "0123456789abcdef");
            let rope = machine
                .concat_string_values(left, right)
                .expect("concatenation succeeds");
            let flat = push_piece(machine, "0123456789abcdef0123456789abcdef");
            assert!(machine.is_rope(machine.string_slot(rope).unwrap()));
            assert_eq!(
                collection_key_hash(machine, rope),
                collection_key_hash(machine, flat)
            );
            assert!(machine.same_value_zero(rope, flat));
            assert!(machine.strict_equal(rope, flat));
            assert_eq!(
                machine.property_key_from_value(rope).unwrap(),
                machine.property_key_from_value(flat).unwrap()
            );
        });
    }

    #[test]
    fn a_long_append_chain_stays_within_the_default_heap_limit() {
        let program = verified(
            vec![],
            vec![function(0, 0, vec![Instruction::Halt], Vec::new())],
        );
        let mut host = TestHost;
        let mut machine = Machine::new(&program, &mut host, Limits::default());
        let dot = push_piece(&mut machine, ".");
        let mut value = empty_string(&mut machine);
        for _ in 0..10_000 {
            value = machine
                .concat_string_values(value, dot)
                .expect("an append fits the default heap limit");
        }
        let slot = machine.string_slot(value).expect("chain is a string");
        assert_eq!(machine.string_len(slot), 10_000);
        let flat = machine.flat_string(slot);
        assert!(flat.as_units().iter().all(|&unit| unit == u16::from(b'.')));
        machine.assert_heap_ledger();
    }

    #[test]
    fn a_rope_longer_than_the_remaining_heap_is_refused() {
        let program = verified(
            vec![],
            vec![function(0, 0, vec![Instruction::Halt], Vec::new())],
        );
        let mut host = TestHost;
        let limits = Limits {
            max_heap_bytes: 16 << 10,
            ..Limits::default()
        };
        let mut machine = Machine::new(&program, &mut host, limits);
        let half = push_piece(&mut machine, &"a".repeat(1_500));
        let other = push_piece(&mut machine, &"b".repeat(1_500));
        let joined = machine
            .concat_string_values(half, other)
            .expect("3000 units fit in the remaining heap");
        assert!(matches!(
            machine.concat_string_values(joined, joined),
            Err(EvalFailure::Runtime(
                RuntimeErrorKind::HeapByteLimitExceeded { .. }
            ))
        ));
        machine.assert_heap_ledger();
    }
}
