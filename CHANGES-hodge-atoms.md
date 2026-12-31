# Changes made for the Hodge atoms project

*AI agents made these changes, under Matthew Robert Ballard's direction. Claude, an AI agent made by Anthropic, wrote
this note.*

This is a modified copy of https://github.com/resolutionorg/hironaka, starting from its commit `29f3df958d023a944de44adcca91a18e5dabec88`.
All credit for the library belongs to its authors. Its licence (see `LICENSE`) is unchanged.

Every change is in the single commit after `29f3df958d023a944de44adcca91a18e5dabec88`: 626 files changed, 5493 insertions(+), 5564 deletions(-).
A later commit only edits this note.
The changes adapt the library to the Lean and Mathlib versions used by the Hodge atoms project, rename
declarations that clashed between libraries, and add or split some lemmas.
See all of them with `git diff 29f3df958d02 HEAD`.
