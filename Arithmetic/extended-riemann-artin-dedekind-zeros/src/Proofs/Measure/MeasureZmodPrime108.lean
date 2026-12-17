module

public import Proofs.Measure.MeasurableMeasureIntegral75

public import Proofs.Measure.MeasurePolyPrimeLe3

public import Proofs.Measure.MeasureTendstoEventuallyEq3

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs1425

open aux_sym_10020 AuxNs355

section AuxStruct247

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {Γ : Type} [Group Γ]

def toF (a : AuxStruct247 Γ M) : aux_sym_3844.AuxStruct247 Γ M := ⟨a.toAuxStruct247, a.aux_sym_6360⟩

def auxDef_7734 (a : aux_sym_3844.AuxStruct247 Γ M) : AuxStruct247 Γ M := ⟨a.toAuxStruct247, a.aux_sym_6360⟩

end AuxStruct247

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)}

variable (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p))

theorem sum_eq_lem_235 (f : M.F → ℝ) :
    ∑ v ∈ C.map (aux_sym_138 (K := aux_sym_7932 p) p), f (z (Function.invFun (aux_sym_138 p) v)) = ∑ v ∈ C, f (z v) := by
  simp [Function.leftInverse_invFun (aux_sym_138 p).injective _]

theorem of_sum_lem_18 {I : Type} {𝒰 : Ultrafilter I} (D : I → M.AuxNs3039) {N : aux_sym_3844.{0} (aux_sym_7932 p)}
    (U : aux_sym_3844.AuxNs398 𝒰 (fun i => (D i).aux_sym_8744) N) {V : M.F}
    (hD : ∀ i j, (D i).c j = ⊤ ∨ (D i).c j = ⊥ ∨ ∃ t, (D i).c j = V.step t)
    (h : aux_sym_6129 V (aux_sym_312 p C z s) ≤ ∑ v ∈ C, aux_sym_6129 V (z v)) :
    (U.aux_sym_10573 fun i => (D i).aux_sym_10573).aux_sym_4638 (aux_sym_312 p C z s) =
      aux_sym_312 p C (fun v => (U.aux_sym_10573 fun i => (D i).aux_sym_10573).aux_sym_4638 (z v)) s :=
  of_sum_lem_30 p _ _ _ D U hD (by rwa [sum_eq_lem_235 C z (aux_sym_6129 V)])

theorem eq_of_eventually_filter_lem_16 {I : Type} {𝒰 : Ultrafilter I} {P : I → aux_sym_3844.{0} (aux_sym_7932 p)} {N : aux_sym_3844.{0} (aux_sym_7932 p)}
    (U : aux_sym_3844.AuxNs398 𝒰 P N) (d : ∀ i, aux_sym_3844.AuxStruct334 M (P i))
    (h : ∀ᶠ i in (𝒰 : Filter I), (d i).aux_sym_4638 (aux_sym_312 p C z s) = aux_sym_312 p C (fun v => (d i).aux_sym_4638 (z v)) s) :
    (U.aux_sym_10573 d).aux_sym_4638 (aux_sym_312 p C z s) = aux_sym_312 p C (fun v => (U.aux_sym_10573 d).aux_sym_4638 (z v)) s := by
  have hm (i) : (P i).aux_sym_127 ≤ M.aux_sym_127 := by
    unfold aux_sym_3844.aux_sym_127; rw [← (d i).aux_sym_6579, (d i).aux_sym_6370]
  rw [U.aux_eq_lem_12887, aux_sym_3844.AuxNs398.aux_decl_25, (U.auxDef_7650 Unit).eq_of_eventually_lem_4 h]; simp only [aux_sym_312, U.aux_eq_lem_12887]
  exact (aux_eq_lem_14147 p _ _ U hm _ fun v _ => aux_sym_3844.AuxNs398.aux_lem_33129 d _).symm

end aux_sym_4249.aux_sym_1256.AuxNs1425
