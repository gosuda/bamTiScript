#!/usr/bin/env node

import { realpath } from "node:fs/promises";
import { run as runCli } from "bamti-cli";

export async function runExecutable(
  args = process.argv.slice(2),
  dependencies = {},
) {
  const processObject = dependencies.process ?? process;
  const runner = dependencies.runCli ?? runCli;
  try {
    processObject.exitCode = await runner(args, { stdio: "inherit" });
  } catch (error) {
    const detail = error instanceof Error ? (error.stack ?? error.message) : String(error);
    processObject.stderr.write(`${detail}\n`);
    processObject.exitCode = 1;
  }
  return processObject.exitCode;
}

async function matchesEntryPoint(entry) {
  if (!entry) return false;
  if (process.execArgv.some((arg) => /^(?:-[ep]|--(?:eval|print)(?:=|$))/.test(arg))) return false;
  if (entry === import.meta.filename) return true;
  try {
    return (await realpath(entry)) === import.meta.filename;
  } catch (error) {
    if (error.code === "ENOENT" || error.code === "ENOTDIR") return false;
    throw error;
  }
}

if (import.meta.main ?? (await matchesEntryPoint(process.argv[1]))) {
  await runExecutable();
}
