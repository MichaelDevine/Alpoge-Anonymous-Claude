# Deobfuscated Alpöge–Anonymous–Claude Lean 4.34.1 Arithmetic Corpus

Deobfuscated source edition of the 15-project Lean 4 formalization corpus by **Levent Alpöge, Anonymous, and Claude** (upstream verification archive hosted by Drew Sutherland at https://math.mit.edu/~drew/alpoge-anon-claude/index.html).

**Deobfuscation & Repository Contact:**
Michael Devine | mike@circumjovial.com | https://circumjovial.com

**Regarding Pull Requests:**
There are no mathematical changes in the Lean in this repo as compared to the obfuscated Lean dump from Alpoge and colleagues. My intention with this repository is to simply present the Lean code as true to the original as possible, with de-obfuscation being the only change. I won't be making any changes or integrating pull requests. There will be many projects driven by others to simplify and extend.

## Verification status

**The corrected names in v2 have passed a source comparison. The Lean build and axiom checks for v2 are pending.** Reversing the recorded name and indentation changes recovered all 100,481 original Lean files byte for byte. All 53 copies of the 41 public statement files were already identical to the originals.

All 15 projects compiled and 56 proof entries passed the axiom check in [the previous edition](https://github.com/MichaelDevine/Alpoge-Anonymous-Claude/blob/881e04b4c67c0803e4ea4724781e1896173fb4ba/verification/VERIFICATION_REPORT.md). See the [verification report](verification/VERIFICATION_REPORT.md) for the v2 source checks, proof entries and build instructions.

## Reading the source

Start in `Arithmetic/<project>/src/Statements/`. Each `*Proved*.lean` file connects a statement to its proof. The [reading guide](TWEET_DEOBFUSCATION.md) links to examples from the tensor geometry development.

Names in this edition are reading aids. A single upstream spelling may stand for different objects in different files. Where a specific interpretation would be misleading across modules, v2 uses a neutral identifier. The [scoped names](metadata/scoped_display_names.tsv) give 583 suggested readings tied to particular declarations.

| To look up | Files |
| --- | --- |
| Projects, libraries and modules | [Project map](metadata/project_and_library_map.json), [module map](metadata/module_path_map.json), [module provenance](metadata/module_provenance.tsv) |
| Identifiers and their source evidence | [Symbol map](metadata/symbol_restoration_map.json), [derived names](metadata/derived_symbol_map.json), [symbol provenance](metadata/symbol_provenance.tsv) |
| Naming constraints and layout changes | [Reserved tokens](metadata/corpus_reserved_tokens.json), [names reassigned to neutral labels](metadata/demoted_curated_globals.json), [indentation records](metadata/build_adjustments_manifest.json) |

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

Prerequisites: [`elan`](https://github.com/leanprover/elan) (selects `leanprover/lean4:v4.34.1` via each project's `lean-toolchain`).

```bash
cd Arithmetic/abc-number-fields-and-relative-abc
lake exe cache get
lake build

lake env lean --stdin <<'EOF'
import Statements.AbcInequalityFieldsProved
#print axioms FieldBoundsProof.aux_sym_8590
EOF
```

When building multiple projects on one machine, enable Lake's shared artifact cache:

```bash
export LAKE_ARTIFACT_CACHE=true
export LAKE_RESTORE_ARTIFACTS=true
export LAKE_CACHE_DIR="$PWD/.shared-lake-cache"
```

---

## Attribution

All mathematical proofs and original Lean 4 formalizations are the work of **Levent Alpöge, Anonymous, and Claude**, archived at https://math.mit.edu/~drew/alpoge-anon-claude/index.html. Module/identifier deobfuscation and reversible metadata maps were prepared by **Michael Devine** (mike@circumjovial.com, https://circumjovial.com).
