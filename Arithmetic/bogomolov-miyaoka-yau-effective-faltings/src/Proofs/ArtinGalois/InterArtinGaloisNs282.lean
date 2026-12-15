import Proofs.ArtinGalois.InterArtinGaloisNs2252

noncomputable section

namespace Arithmetic2.Parshin.Inter

open Module CoreArithmeticNs3662 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def ArtinGaloisNs282 (φ : ArtinGaloisDefsNs6 L t → ℝ) (r : ℝ) : Prop := ConvexMeasureNs18 φ ∧ integrable_integral_eq_of_tendsto_lem φ = r

namespace ArtinGaloisNs282

variable (h : ArtinGaloisStruct332 L t) {φ ψ : ArtinGaloisDefsNs6 L t → ℝ} {r r' : ℝ}
include h

theorem mvpoly_poly_eq_lem_20 : ArtinGaloisNs282 (fun _ : ArtinGaloisDefsNs6 L t => 0) 0 := ⟨matrix_linear_eq_zero_lem_1228, h.val_fld_2324.mvpoly_poly_eq_lem_20⟩

theorem add (a : ArtinGaloisNs282 φ r) (a' : ArtinGaloisNs282 ψ r') : ArtinGaloisNs282 (fun b => φ b + ψ b) (r + r') :=
  ⟨h.map₂ (· + ·) _ _ (by simp) a.1 a'.1, (h.val_fld_2324.add _ _ a.1 a'.1).trans (by rw [a.2, a'.2])⟩

theorem sum_mem_lem_8 (c : ℝ) (a : ArtinGaloisNs282 φ r) : ArtinGaloisNs282 (fun b => c * φ b) (c * r) :=
  ⟨h.map₂ (fun x _ => c * x) _ _ (by simp) a.1 a.1, (h.val_fld_2324.smul c _ a.1).trans (by rw [a.2])⟩

theorem core_arithmetic_eq_lem_302 (c : ℝ) (a : ArtinGaloisNs282 φ r) : ArtinGaloisNs282 (fun b => φ b * c) (r * c) := by
  simpa only [mul_comm] using a.sum_mem_lem_8 h c

theorem mvpoly_poly_eq_lem_14 (a : ArtinGaloisNs282 φ r) : ArtinGaloisNs282 (fun b => -φ b) (-r) := by simpa using a.sum_mem_lem_8 h (-1)

theorem core_arithmetic_prop_lem_12 (a : ArtinGaloisNs282 φ r) (a' : ArtinGaloisNs282 ψ r') : ArtinGaloisNs282 (fun b => φ b - ψ b) (r - r') := by
  simpa only [sub_eq_add_neg] using a.add h (a'.mvpoly_poly_eq_lem_14 h)

theorem core_arithmetic_prop_lem_8 {J : Type} (s : Finset J) {φ : J → ArtinGaloisDefsNs6 L t → ℝ} {r : J → ℝ} (a : ∀ j ∈ s, ArtinGaloisNs282 (φ j) (r j)) :
    ArtinGaloisNs282 (fun b => ∑ j ∈ s, φ j b) (∑ j ∈ s, r j) := by
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_poly_eq_lem_20 h
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (a j (Finset.mem_insert_self _ _)).add h (ih fun i hi => a i (Finset.mem_insert_of_mem hi))

theorem le (a : ArtinGaloisNs282 φ r) (a' : ArtinGaloisNs282 ψ r') (hle : ∀ b, φ b ≤ ψ b) : r ≤ r' :=
  a.2 ▸ a'.2 ▸ h.val_fld_2324.mono h.both a.1 a'.1 hle

end ArtinGaloisNs282

variable {F ι : Type} [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F] [Fintype ι] {s : ι → F}

theorem artin_galois_eq_lem_7982 (hF : ConvexMeasureNs1988) (ht : CoreArithmeticValuesNs L t) (hs : s ≠ 0) (x : Place Ω F) :
    ArtinGaloisNs282 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (core_arithmetic_eq_lem_236 s x b.1)) (-affineHeight L s t x) :=
  ⟨((hF L Ω F t ht ι s hs).1 x).2.2.2.2.1, by simp [affineHeight]⟩

theorem artin_galois_eq_lem_1258 (k : ArtinGaloisNs206) (hN : ArtinGaloisNs34) (ht : CoreArithmeticValuesNs L t) (hs : s ≠ 0) {σ : F} (h0 : σ ≠ 0)
    (hσ : σ ∈ matrixDef_200 Ω (matrix_eq_of_mvpoly_poly_lem_14 Ω s)) :
    ArtinGaloisNs282 (fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (IsAbsExistsPred84 s 1 b.1 σ)) (submoduleDef_186 (fun b : ArtinGaloisDefsNs6 L t => IsAbsExistsPred84 s 1 b.1) σ) :=
  ⟨((k.val_fld_1726.degree L Ω t ht F F F).line _ _ σ (hN L Ω F t ht ι s hs 1) (by simpa using hσ) h0).1, rfl⟩

end Arithmetic2.Parshin.Inter
