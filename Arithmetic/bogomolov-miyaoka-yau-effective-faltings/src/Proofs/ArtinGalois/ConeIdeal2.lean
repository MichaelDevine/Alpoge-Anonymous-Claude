import Proofs.CoreArithmetic.ConeCoreArithmeticEqPart5
import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open AbcStatement MvPolynomial NumberField Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966 Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390

variable {n r : ℕ}

abbrev CoreArithmeticNs2252.idealDef_2 (X : CoreArithmeticNs2252 n) (x : Fin (r + 1) → X.K) (h₀ : x 0 = 1) (hx : ∀ b, x b ≠ 0) (top : gen x = ⊤) : Pair where
  K := X.K
  M := r
  x := x
  x_zero := h₀
  x_ne := hx
  adjoin_x := top
  n := n
  deriv_sum_eq_of_coeff_lem := X.D
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

section
variable {X : CoreArithmeticNs2252 n} {x : Fin (r + 1) → X.K} (h₀ : x 0 = 1) (hx : ∀ b, x b ≠ 0) (top : gen x = ⊤) {T : Fin n → Fin (r + 1)}

theorem CoreArithmeticNs2252.artin_galois_prop_lem_1898 (hT : x ∘ T = X.τ) {s : ℕ} (h : X.ConvexMeasureNs1988 s x) :
    IsWittSubspaceLePred70 s (X.idealDef_2 x h₀ hx top) T ∧ CoreArithmeticNs3310.IsWittSubspaceEqPred632 (X.idealDef_2 x h₀ hx top) T := by
  refine ⟨⟨h.1, hT ▸ X.basis.1, fun b => hT ▸ h.2 b, fun _ => ⟨by simp, ?_⟩⟩, fun i j => ?_⟩
  · simpa [MvPolynomial.support_one] using Nat.one_le_two_pow
  · simpa [← hT, @eq_comm _ i j] using X.dual j i

theorem CoreArithmeticNs2252.matrix_det_le_lem_14 (u : Fin n → X.K) : (X.idealDef_2 x h₀ hx top).matrixDetDef_90 u = matrixLinearDef_1496 X.D u :=
  (Matrix.det_transpose _).symm
end

theorem artin_galois_le_lem_2676 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (s : ℕ) : 2 * s + 2 ≤ G^[2] s := by
  have h₁ : s + 2 ≤ G^[1] s := hG.witt_subspace_le_lem_236 s
  have h₂ : s + 2 + (s + 2) ≤ G^[2] s := hG.log_le_lem_14 h₁ h₁
  omega

theorem ArtinGaloisNs2168.wittPrimeDef (present : ArtinGaloisNs2168) (X : CoreArithmeticNs2252 n) {s : ℕ} (hs : CoreArithmeticNs2844 s X.τ) :
    ∃ (r : ℕ) (x : Fin (r + 1) → X.K) (T : Fin n → Fin (r + 1)), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧ gen x = ⊤ ∧ x ∘ T = X.τ ∧
      X.ConvexMeasureNs1988 (2 * s + 2) x := by
  obtain ⟨d, y, T, inj, zero, one, top, hT, hy⟩ := (present n X).2 s hs
  have ne : ∀ i, T i ≠ 0 := fun i h => X.basis.1.ne_zero i (by rw [← hT]; simp [h, zero])
  refine ⟨d, y ∘ Fin.succ, fun i => (T i).pred (ne i), one, fun b h => Fin.succ_ne_zero b (inj (h.trans zero.symm)),
    top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 ?_)), ?_, (Nat.le_succ _).trans hy.1, fun b => hy.2 _⟩
  · rintro _ ⟨a, rfl⟩
    refine Fin.cases ?_ (fun b => IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩) a
    rw [zero]
    exact zero_mem _
  · ext i
    simp [← hT]

section
variable {K E ι : Type} [Field K] [Field E] [NumberField E] (w : Place E)

theorem det_sum_eq_of_poly_finrank_lem : CompleteVarieties.Place.norm w = w.norm := funext fun _ => by cases w <;> rfl

theorem ideal_norm_ideal_finrank_eq_lem_12 : CompleteVarieties.Place.logNorm w = w.logNorm := by cases w <;> rfl

theorem combinatorics_graph_eq_lem_4364 (N : ℕ+) : CompleteVarieties.Place.bound w N = w.bound N := by
  rw [CompleteVarieties.Place.bound, Place.bound, det_sum_eq_of_poly_finrank_lem]

theorem artin_galois_eq_lem_3004 (u : ι → E) : CompleteVarieties.IsAbelianHeightsExistsPred190 w u = w.IsAbelianHeightsExistsPred190 u := by
  rw [CompleteVarieties.IsAbelianHeightsExistsPred190, Place.IsAbelianHeightsExistsPred190, det_sum_eq_of_poly_finrank_lem, ideal_norm_ideal_finrank_eq_lem_12]

omit [NumberField E] in
theorem matrix_linear_eq_lem_226 (z : ArtinGaloisDefsNs6 K E) : (⟨z.A, z.φ⟩ : CoreArithmeticNs62 K E).val = z.val := rfl

theorem artin_galois_eq_lem_8770 : CompleteVarieties.factorial_2 = factorial_2 := rfl
end

theorem artin_galois_eq_lem_8280 (h : CompleteVarieties.WittSubspaceNs188) : WittSubspaceNs188 := fun F _ _ => by
  simpa only [det_sum_eq_of_poly_finrank_lem, ideal_norm_ideal_finrank_eq_lem_12, combinatorics_graph_eq_lem_4364] using h F

end Arithmetic2.MilnorWood.Cone
