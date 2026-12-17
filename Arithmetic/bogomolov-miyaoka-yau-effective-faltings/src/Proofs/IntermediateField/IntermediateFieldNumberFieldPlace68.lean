import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace33

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.Field.AuxNs1082
open AuxNs3968 AuxNs3968.AuxNs204
open AuxNs5246 (AuxNs923)

def AuxNs5502 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (A : Subalgebra k k⸨X⸩) : Prop :=
  A ≤ j.range ∧ ∀ f, ∃ c ∈ A, c ≠ 0 ∧ c * j f ∈ A

def AuxNs215 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K), Transcendental k φ →
  FiniteDimensional k⟮φ⟯ K → ∃ c : ℤ, ∀ m : ℕ, |(finrank k (aux_sym_1962 k φ m) : ℤ) - m * finrank k⟮φ⟯ K| ≤ c

def laurentFinrankSubmoduleDef : Prop := ∀ (k : Type) [Field k] (g d : ℕ) (A : Subalgebra k k⸨X⸩) (I : Ideal A) (W : Submodule k A),
  AuxNs923 g A → I ≠ ⊥ → (∀ f, f ∈ W ↔ f ∈ I ∧ -(d : ℤ) ≤ f.1.order) → finrank k (A ⧸ I) + 3 * g ≤ d →
    finrank k W + g + finrank k (A ⧸ I) = d + 1

def auxDef_65 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (j : K →ₐ[k] k⸨X⸩)
  (A : Subalgebra k k⸨X⸩), AuxNs923 g A → IsIntegrallyClosed A → AuxNs5502 j A →
    auxDef_11259 k K g ∧ (∃ t, (j t).order = 1) ∧ regularOff_2 j = A

def auxDef_14264 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g → IsPointedCurve2 g A →
  ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (j : K →ₐ[F] F⸨X⸩), auxDef_11259 F K g ∧ (∃ t, (j t).order = 1) ∧
    regularOff_2 j = A ∧ ∀ w : FinitePlace F, AuxNs919 g A w.1 → finrankRingHomAlgHomDef K g w.1

def AuxNs4973 : Prop := AuxNs101 → AuxNs215

def auxDef_10460 : Prop := AuxNs66 → laurentFinrankSubmoduleDef

def auxDef_4586 : Prop := AuxNs66 → AuxNs101 → AuxNs1230 → AuxNs215 → laurentFinrankSubmoduleDef → auxDef_65

structure AuxNs5867 : Prop where
  slope : AuxNs4973
  aux_sym_4498 : auxDef_10460
  aux_sym_2536 : auxDef_4586

theorem AuxNs5867.top (s : AuxNs5867) (c : AuxNs66) (l : AuxNs101) (p : AuxNs1230) :
    auxDef_65 := by
  have slope := s.slope l
  have aux_sym_4498 := s.aux_sym_4498 c
  have aux_sym_2536 := s.aux_sym_2536 c l p slope aux_sym_4498
  exact aux_sym_2536

end aux_sym_5167.aux_sym_7962.Field.AuxNs1082
