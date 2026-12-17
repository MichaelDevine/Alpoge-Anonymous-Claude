module
public import Proofs.Measure.MeasureIntegralPolyEq5
import Proofs.Polynomial.PolyMatrixDetEq26
import Proofs.Measure.MeasureIntegralPoly5
import Proofs.Polynomial.PolyMatrixDet43

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def AuxNs55 (A B S : M.Sub Unit) : Prop := S = (S ⊓ A) ⊔ (S ⊓ B)

namespace AuxNs4727
set_option linter.unusedSectionVars false
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) (c : AuxNs66 M)
include hg
theorem aux_eq_lem_5322 : aux_sym_3844.aux_sym_6360 (𝔟.auxDef_6872 g c) = 𝔟.aux_sym_332 := AuxNs1315.aux_eq_lem_5322 hg 𝔟 c
omit hg in
theorem aux_le_lem_9353 {𝔟 h_step_20252 : AuxNs4727 M} (h : 𝔟 ≤ h_step_20252) : 𝔟.auxDef_6872 g c ≤ h_step_20252.auxDef_6872 g c :=
  AuxNs1315.aux_le_lem_9353 h g c
theorem aux_lem_15493 (S : M.Sub Unit) : (const S).auxDef_6872 g c = c.aux_decl_958 Unit S :=
  AuxNs1315.aux_lem_15493 hg c S
theorem aux_lem_4314 : aux_sym_6440.AuxNs6352 c.z c.z' (𝔟.auxDef_6872 g c) := AuxNs1315.aux_lem_4314 𝔟 g c
theorem aux_eq_lem_6542 (j : ℕ) (hj : j ≤ 2 * c.R) :
    (𝔟.auxDef_6872 g c ⊓ c.z.step (c.R - j)) ⊔ c.z.step (c.R - j + 1) = 𝔟.aux_decl_164 g c.z c.R j := by
  have h := AuxNs1315.aux_eq_lem_6542 𝔟 g c ⟨j, by omega⟩
  simp only [AuxNs1315.aux_sym_212, Int.cast_sub, Int.cast_add, Int.cast_natCast,
    Int.cast_one] at h
  exact h
theorem aux_eq_lem_9110 {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (c' : AuxNs66 M)
    (m : ℤ) (hz : c'.z = c.z.aux_sym_366 m) (hz' : c'.z' = c.z'.aux_sym_366 (-m)) :
    𝔟.auxDef_6872 g' c' = 𝔟.auxDef_6872 g c :=
  (AuxNs1315.eq_of_matrix_det_lem_40 hg hg' h 𝔟 c').trans (AuxNs1315.eq_of_det_lem_54 hz hz' hg 𝔟)
theorem aux_lem_27911 (hz : c.z = 0) : 𝔟.auxDef_6872 g c = 𝔟.aux_sym_347 (aux_sym_1536 g) :=
  AuxNs1315.aux_lem_27911 hg 𝔟 hz
theorem aux_eq_lem_10616 (γ : GL (Fin 2) K) : (𝔟.aux_sym_1354 γ).auxDef_6872 (g * γ) c = 𝔟.auxDef_6872 g c := by
  simp only [AuxNs4727.auxDef_6872, AuxNs4727.aux_decl_164, eq_of_matrix_lem_812]
theorem aux_eq_lem_7584 {N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) (c' : AuxNs66 N)
    (hz : c'.z = aux_sym_3844.aux_decl_926 φ hφ c.z) (hz' : c'.z' = aux_sym_3844.aux_decl_926 φ hφ c.z') :
    (𝔟.hom φ).auxDef_6872 g c' = φ.app Unit (𝔟.auxDef_6872 g c) :=
  AuxNs1315.aux_eq_lem_7584 φ hg 𝔟 c hφ c' hz hz'
omit hg in
theorem aux_lem_19983 (Λ : AuxNs1460 K) (s : OnePoint K) :
    (𝔟.pull Λ).auxDef_6872 (aux_sym_439 s) (c.smul Λ.q) = 𝔟.auxDef_6872 (aux_sym_439 (Λ.up 1 s)) c :=
  AuxNs1315.aux_lem_19983 𝔟 c Λ s
theorem aux_le_lem_9143 (y : M.F) :
    𝔟.aux_sym_281 g y - 𝔟.aux_sym_281 g c.z ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.auxDef_6872 g c)) (c.aux_sym_10573.aux_sym_4638 y ⊞₂ c.z') :=
  AuxNs1315.aux_le_lem_9143 hg 𝔟 c y
theorem aux_le_lem_8911 (c' : AuxNs66 M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, AuxNs55 A B (c.z.step a) ∧ AuxNs55 A B (c.z'.step a) ∧ AuxNs55 A B (c'.z.step a) ∧
      AuxNs55 A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    AuxStruct315.aux_decl_247 (𝔟.auxDef_6872 g c) (𝔟.auxDef_6872 g c') ≤ 4 * aux_sym_3844.aux_sym_6360 B := by
  refine AuxNs1315.aux_le_lem_8911 hg 𝔟 c c' hAB (fun a S hS => ?_) he
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hs a
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl
  exacts [h₁, h₂, h₃, h₄]
end AuxNs4727

theorem AuxStruct209.of_matrix_det_lem_40 (b : AuxStruct209 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : AuxNs66 M) :
    AuxNs639 fun a => (b.step a).auxDef_6872 g c :=
  b.aux_lem_19391 (fun 𝔟 => 𝔟.auxDef_6872 g c) (fun _ _ h => AuxNs1315.aux_le_lem_9353 h g c)
    ((AuxNs1315.aux_lem_15493 hg c ⊤).trans (c.aux_eq_lem_10261 Unit))
    ((AuxNs1315.aux_lem_15493 hg c ⊥).trans (c.aux_eq_lem_1035 Unit))
def AuxStruct209.auxDef_6872 (b : AuxStruct209 M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (c : AuxNs66 M) : M.F :=
  (b.of_matrix_det_lem_40 hg c).aux_sym_4638
end aux_sym_10033
end aux_sym_4249
