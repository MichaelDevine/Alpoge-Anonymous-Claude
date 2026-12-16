# Deobfuscated Alpöge–Anonymous–Claude Lean 4.34.1 Arithmetic Corpus

Deobfuscated source edition of the 15-project Lean 4 formalization corpus by **Levent Alpöge, Anonymous, and Claude** (upstream verification archive hosted by Drew Sutherland at https://math.mit.edu/~drew/alpoge-anon-claude/index.html).

**Deobfuscation & Repository Contact:**
Michael Devine | mike@circumjovial.com | https://circumjovial.com

**Regarding Pull Requests:**
There are no mathematical changes in the Lean in this repo as compared to the obfuscated Lean dump from Alpoge and colleagues. My intention with this repository is to simply present the Lean code as true to the original as possible, with de-obfuscation being the only change. I won't be making any changes or integrating pull requests. There will be many projects driven by others to simplify and extend.

> **Full Lean `v4.34.1` Compilation & Axiom Verification (`15 / 15 PASS`):** All 15 deobfuscated Lake projects (`100,481` `.lean` files / `39,476` distinct modules) compile cleanly (`lake build` exit code `0`) under `leanprover/lean4:v4.34.1` + Mathlib `d13f23b7`, and all `56` `Statements/*Proved*.lean` entry theorems pass `#print axioms` using **only** Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound` — `0` `sorryAx`, `0` custom axioms). **Total build runtime:** **`~3h 55m`** active 128-vCPU parallel wall-clock time with Lake's shared content-addressed artifact cache (`2h 06m 36s` on the final 15-project cached verification sweep; **`5h 44m 32s` / `20,672.0s`** cumulative sum of individual project `lake build` runtimes). Full transcripts and per-project timings: **[`verification/VERIFICATION_REPORT.md`](verification/VERIFICATION_REPORT.md)** and **[`verification/verification_summary.json`](verification/verification_summary.json)**.

**Companion Reading Guide:** See **[`TWEET_DEOBFUSCATION.md`](TWEET_DEOBFUSCATION.md)** for a line-by-line translation of Levent Alpöge's release post—including why the upstream Lean was hashed and direct links into the Euclidean placed tensor-cost / Strassen-spectrum engine (`Foundations/TensorSpectrum/` and `Proofs/TensorLiouville/`) that powers all 15 projects.

---

## Overview

In the upstream verification release, the human-readable theorem statements reside in `src/Statements/*.lean`, while the internal proof tree (`100,481` `.lean` files across 15 Lake packages) was distributed with hashed project folders (`project-01`..`project-13`, `project-zeros`, `project-zilber-pink`), one-letter library roots (`P/`, `Q/`, `R/`), hashed module filenames (`MXXXXX.lean`), and `282,317` hashed internal identifiers (`wXXXXXX`, `vXXXXXX`, etc.).

This repository provides a human-navigable, build-compatible Lean `v4.34.1` source tree with all project folders, library directories, module paths, and internal identifiers restored, together with complete reversible JSON lookup maps back to the upstream obfuscated release:

1. **Descriptive Project Directories & Lake Package Names:** All 15 `Arithmetic/project-*` directories and their `lakefile.toml` / `lake-manifest.json` package names are renamed after the theorem suites they prove.
2. **Descriptive Library Roots (`Proofs`, `Foundations`, `Reductions`, `Statements`):**
   - `src/Proofs/` (upstream `src/P/`): main proof developments (`autoImplicit = false`, `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`).
   - `src/Foundations/` (upstream `src/Q/`): shared foundational structures, tensor spectra, and algebraic infrastructure (`autoImplicit = true`, `relaxedAutoImplicit = true`).
   - `src/Reductions/` (upstream `src/R/`): geometric, scheme-theoretic, and arithmetic reductions.
   - `src/Statements/` (preserved verbatim from upstream): top-level mathematical problem statements and proved entry theorems (`*Proved*.lean`).
3. **Domain-Grouped Module Hierarchy (`100,481` `.lean` files, `0` `MXXXXX.lean` filenames):** All internal modules are organized into semantic domain subdirectories (`src/{Proofs,Foundations,Reductions}/<Domain>/<Module>.lean`) with globally content-addressed naming across shared subtrees and `100%` of the `272,183` internal `import`, `public import`, `import all`, and `open private ... from` edges updated consistently.
4. **Injective Symbol Restoration (`282,317` identifiers, `0` residual hash tokens):** Every obfuscated identifier was mapped `1-to-1` to a collision-free, Lean-4.34-valid descriptive identifier inferred from its declaration signature, type, Mathlib head constants, and namespace context.
5. **Reversible Provenance Maps (`metadata/`):**
   - `metadata/project_and_library_map.json` — exact bijection between upstream `project-*` / `P,Q,R` roots and deobfuscated project/library names.
   - `metadata/module_path_map.json` — per-project bijection between upstream `P.MXXXXX` / `Q.MXXXXX` / `R.MXXXXX` module paths and deobfuscated module paths.
   - `metadata/symbol_restoration_map.json` — global `1-to-1` bijection between upstream hashed identifiers and restored Lean identifiers.
6. **Build & Axiom Verification Certificates (`verification/`):**
   - `verification/VERIFICATION_REPORT.md` — full 15-project `lake build` timing table, deobfuscation build-adjustment summary (`99.71%` unmodified), and complete 56-theorem `#print axioms` audit.
   - `verification/verification_summary.json` — machine-readable build and axiom receipt across all 15 projects.
   - `verification/axioms/<project>.axioms.txt` — per-project `#print axioms` transcripts for all `56` `Statements/*Proved*.lean` entry modules.

---

## The 15 Projects

All 15 Lake workspaces live under `Arithmetic/` and target **Lean `v4.34.1`** (`leanprover/lean4:v4.34.1`) with **Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`**:

| Directory (`Arithmetic/<project>`) | Upstream Folder | Lake Package Name | Proved Entry Modules (`src/Statements/`) |
| :--- | :--- | :--- | :--- |
| `bombieri-lang-shafarevich-torsion` | `project-01` | `bombieri_lang_shafarevich_torsion` | `BombieriLangConjecture`, `LangSilvermanConjecture`, `ShafarevichVarieties`, `SzpiroConjectureSharp`, `TorsionConjecture` |
| `bogomolov-miyaoka-yau-effective-faltings` | `project-02` | `bogomolov_miyaoka_yau_effective_faltings` | `AbcInequalityRelative`, `BogomolovMiyaokaYau`, `EffectiveFaltings`, `EffectiveShafarevich`, `SharpMordellConjecture` |
| `erdos-szemeredi-skolem-effective-mordell` | `project-03` | `erdos_szemeredi_skolem_effective_mordell` | `EffectiveMordell`, `EffectiveMordellSharp`, `EffectiveRidout`, `ErdosSzemeredi`, `FueterPolyaExplicit`, `HeightConjecture`, `SkolemPositivity`, `SkolemProblem`, `UniformMordellCountSharp` |
| `uniform-bombieri-lang-hypersurfaces` | `project-04` | `uniform_bombieri_lang_hypersurfaces` | `BombieriLangHeights`, `BombieriLangHypersurface`, `SerreUniformityQuestion`, `UniformBombieriLang` |
| `effective-faltings-cosets-bombieri-lang` | `project-05` | `effective_faltings_cosets_bombieri_lang` | `BombieriLangConjecture`, `BombieriLangHeights`, `EffectiveFaltingsCosets`, `FueterPolyaConjecture`, `SzpiroConjecture` |
| `vojta-conjecture-serre-uniformity` | `project-06` | `vojta_conjecture_serre_uniformity` | `EffectiveMordellSharp`, `SerreUniformityQuestion`, `VojtaConjecture` |
| `polynomial-values-fueter-polya` | `project-07` | `polynomial_values_fueter_polya` | `FueterPolyaConjecture`, `PolynomialValues`, `SerreUniformityQuestion` |
| `uniform-mordell-count-serre-uniformity` | `project-08` | `uniform_mordell_count_serre_uniformity` | `SerreUniformityQuestion`, `UniformMordellCount`, `UniformMordellCountSharp` |
| `bombieri-lang-explicit-heights` | `project-09` | `bombieri_lang_explicit_heights` | `BombieriLangHeights` (`ExplicitlyComputed`) |
| `szpiro-conjecture-rationals` | `project-10` | `szpiro_conjecture_rationals` | `SzpiroConjecture`, `SzpiroConjectureSharp` (`OverRationals`) |
| `abc-rationals-effective-roth-subspace` | `project-11` | `abc_rationals_effective_roth_subspace` | `AbcInequalityRationals`, `ClassGroupsAndFields`, `EffectiveRoth`, `EffectiveSubspace`, `MordellPlaneCurves` |
| `four-term-s-unit-equation` | `project-12` | `four_term_s_unit_equation` | `FourTermEquation` |
| `abc-number-fields-and-relative-abc` | `project-13` | `abc_number_fields_and_relative_abc` | `AbcInequalityFields`, `AbcInequalityRelative` |
| `extended-riemann-artin-dedekind-zeros` | `project-zeros` | `extended_riemann_artin_dedekind_zeros` | `ArtinHolomorphy`, `DedekindConjecture`, `ExtendedRiemannHypothesis` |
| `zilber-pink-conjecture-and-heights` | `project-zilber-pink` | `zilber_pink_conjecture_and_heights` | `ZilberPinkConjecture`, `ZilberPinkHeights` |

---

## Building and Verifying Axioms

Prerequisites: [`elan`](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.34.1` via each project's `lean-toolchain`).

To fetch precompiled Mathlib `.olean` caches and build any individual project:

```bash
cd Arithmetic/abc-number-fields-and-relative-abc
lake exe cache get
lake build
```

When building multiple projects on the same machine, enabling Lake's native content-addressed artifact cache avoids recompiling shared modules across the 15 workspaces:

```bash
export LAKE_ARTIFACT_CACHE=true
export LAKE_RESTORE_ARTIFACTS=true
export LAKE_CACHE_DIR="$PWD/.shared-lake-cache"
```

To verify that a proved theorem depends only on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake env lean --stdin <<'EOF'
import Statements.AbcInequalityFieldsProved
#print axioms CoreArithmeticNs2140.conjecture_proved_entry
EOF
```

---

## Attribution

All mathematical proofs and original Lean 4 formalizations are the work of **Levent Alpöge, Anonymous, and Claude**, archived at https://math.mit.edu/~drew/alpoge-anon-claude/index.html. Module/identifier deobfuscation and reversible metadata maps were prepared by **Michael Devine** (mike@circumjovial.com, https://circumjovial.com).
