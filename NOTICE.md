# Attribution and licensing

QingCaiA, *Rainbow cacti with prescribed colour counts*, 2026. OpenAI Codex contributed mathematical research, formal proofs, verification, literature searches and writing. This work has not been peer reviewed.

The Lean code, verification scripts and build configuration are released under the [MIT License](LICENSE). The paper, diagram, explanations and verification report are © 2026 QingCaiA, licensed under [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/) ([legal text](https://creativecommons.org/licenses/by/4.0/legalcode.en)). For the written work, credit QingCaiA, link [the source](https://github.com/QingCaiA/rainbow-cactus-order) and the licence, and indicate changes. The terms do not relicense third-party projects.

## Source provenance

The baseline is QingCaiA's [rainbow-friendship-order](https://github.com/QingCaiA/rainbow-friendship-order/tree/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c), MIT code, © 2026 QingCaiA. Its [notice](https://github.com/QingCaiA/rainbow-friendship-order/blob/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c/NOTICE.md) records the earlier [windmill](https://github.com/QingCaiA/rainbow-windmill-budgets/tree/45f0090aa2c9331c2f289942dd245c82855d8043) and [cycle](https://github.com/QingCaiA/rainbow-cycle-budgets/tree/f1f600d2068642ab07b578e3c26c176befe33749) code. Its MIT text is retained in this repository. `ModuleSize.lean` adapts power estimates from QingCaiA's [rainbow-book-quotas](https://github.com/QingCaiA/rainbow-book-quotas/tree/63770dba3aa99f14d206d3d3ae99503dfb4b5ed1), also MIT, © 2026 QingCaiA, with the same licence text. Sections 2 and 3 of the paper summarize and extend the [earlier proof](https://github.com/QingCaiA/rainbow-friendship-order/blob/706e1e1bccb0d3ab5ae3b02979e114d9d438e67c/PROOF.md), CC BY 4.0.

Of the proof files under `Rainbow/`, these 27 are new modules. They include adaptations of the existing trail, peeling, gluing, forest extension, budgeting, realization and least-threshold arguments.

~~~text
BigSpoke  Bouquet  Bundle  Connect  FreeBridge  Fringe  Garden  Grove
Grow  Host  ListBound  ModuleColor  ModuleSize  Pattern  Positive  Radial
Results  Root  Roots  Rotate  Route  Seven  SplitOne  Stem  ThreeChain
Twins  TwoStem
~~~

These 13 modules have been changed to support lists with exceptions, or to pass the new list parameter through the estimates.

~~~text
Cross  Energy  Finish  Incidence  Loads  MassBound  Medium  Observer
Prune  Rank  Row  Screen  SmallRow
~~~

The remaining modules are dependencies copied from the friendship baseline. Its specialised final report, windmill conclusions and previous validation transcript are omitted. `Rainbow.lean` and `Audit.lean` have been regenerated for this project. The replay driver, verification script, package configuration, pins and Git text settings are inherited. The publication includes no prior Git history and no external package checkouts. The diagram and the finite Python demonstration are new to this project.

## Dependencies

Lean and Lake packages are external dependencies. No vendored toolchain, dependency source, dependency build cache or third-party formal proof from the literature search is included. [The package manifest](lake-manifest.json) pins all nine package revisions. The package checkouts retain their own license files.

| Dependency | License at the version used |
|---|---|
| Lean 4.19.0 | [Apache 2.0](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE) and [bundled notices](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSES) |
| mathlib | [Apache 2.0](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| plausible | [Apache 2.0](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| LeanSearchClient | [Apache 2.0](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| importGraph | [Apache 2.0](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| ProofWidgets | [Apache 2.0](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| aesop | [Apache 2.0](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| Qq | [Apache 2.0](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |
| batteries | [Apache 2.0](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | [MIT](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |
