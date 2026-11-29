Logs and module lists from before the split into `Statements/` and `Proofs/` (November 27 to 28, 2026).
They are kept as a record of what was run then. The module names in them (`FGOWF.*`, `FGOWFUp`,
`FGOWFUp.*`) are the old names of the files now under `Proofs/` and `Statements/`; the upstream
modules (`OAI.*`, `ListDistinct`) have not changed.

* `build-fgowfup.log`, `build-address.log`, `build-address-full.log`, `build-complete.log`,
  `build-feeble.log`: builds of this work's modules as they were added.
* `leanchecker.log` with `check_modules.txt` (326 modules, batches of 30; two batches were killed for
  lack of memory), `leanchecker-retry.log` with `check_modules_retry.txt` (the 60 modules of those two
  batches, in batches of 5, all passed), `leanchecker-address.log` with `check_modules_address.txt`.

The current logs are one level up: `build-upstream.log`, `build-layout.log`,
`leanchecker-upstream.log`, `leanchecker-layout.log`.
