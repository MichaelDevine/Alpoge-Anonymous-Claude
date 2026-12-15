import Proofs.CombinatoricsGraph.PolynomialRingsNs968NormCombinatoricsGraphStruct32
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs968

open MvPolynomial Matrix Arithmetic2.AbelianHeights Arithmetic2.AbelianHeights.MatrixLinearNs2836 CoreArithmeticNs2522 CombinatoricsGraphNs334 CoreArithmeticNs1168.K Arithmetic2.V.EffectiveForm
open scoped Nat

variable {g M s D : ℕ}

section WittSubspaceNs138
variable {G : ℕ → ℕ} {b : ℕ}

private theorem add_le' (h : CoreArithmeticNs3170 G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  h.log_le_lem_14 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

private theorem mul_le' (h : CoreArithmeticNs3170 G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  h.tensor_liouville_le_lem_8 (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

private theorem polynomial_rings_le_lem_1372 (h : CoreArithmeticNs3170 G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  h.artin_galois_le_of_nat_deg_lem (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem polynomial_rings_le_lem_1716 (h : CoreArithmeticNs3170 G) (hg : g ≤ b) (hM : M ≤ b) :
    (M ^ g * M ^ g) ^ g ≤ G^[99] b ∧ cardDef_50 g ≤ G^[99] b ∧
      g ! * (M * 12 ^ (4 * (g + 1)! * g)) ^ g ≤ G^[99] b := by
  have hg0 : g ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hg
  have prop_fld_1538 : M ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hM
  have hc : ∀ c ≤ 1000, c ≤ G^[2] b := fun c hc => hc.trans (h.core_arithmetic_le_lem_2840 b)
  have hσ := (card_le_lem_690 g).trans (mul_le' h hg0 hg0)
  have hMg := polynomial_rings_le_lem_1372 h prop_fld_1538 hg0
  have hK := mul_le' h (hc 4 (by norm_num)) (h.core_arithmetic_le_lem_62 (add_le' h hg0 (hc 1 (by norm_num))))
  have h12 := polynomial_rings_le_lem_1372 h (hc 12 (by norm_num)) (mul_le' h hK hg0)
  have ha := polynomial_rings_le_lem_1372 h (mul_le' h hMg hMg) hg0
  have hb : cardDef_50 g ≤ _ := add_le' h (mul_le' h hg0 (add_le' h (add_le' h (hc 1 (by norm_num))
    (mul_le' h (hc 2 (by norm_num)) hg0)) hσ)) (h.core_arithmetic_le_lem_62 hg0)
  have hd := mul_le' h (h.core_arithmetic_le_lem_62 hg0) (polynomial_rings_le_lem_1372 h (mul_le' h prop_fld_1538 h12) hg0)
  exact ⟨h.up ha (by norm_num), h.up hb (by norm_num), h.up hd (by norm_num)⟩

theorem card_le_lem_1078 (h : CoreArithmeticNs3170 G) (hg : g ≤ b) (hM : M ≤ b) (hs : s ≤ b) (hD : D ≤ b) :
    ((M ^ g * M ^ g) * (M ^ g * M ^ g)) ^ s * (s * (M ^ g * M ^ g) ^ g * g) ^ D ≤ G^[99] b ∧
      s * (cardAbsDef g D + Fintype.card (Sym2 (Fin g))) ≤ G^[99] b ∧
      ((g + 1) ^ D * ((g ! * (M * 12 ^ (4 * (g + 1)! * g)) ^ g) ^ D *
        (2 ^ D * ((M * D + 1) ^ D * 12 ^ (4 * (g + 1)! * g)) ^ 2))) ^ s ≤ G^[99] b := by
  have hg0 : g ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hg
  have prop_fld_1538 : M ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hM
  have hs0 : s ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hs
  have hD0 : D ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hD
  have hc : ∀ c ≤ 1000, c ≤ G^[2] b := fun c hc => hc.trans (h.core_arithmetic_le_lem_2840 b)
  have hσ := (card_le_lem_690 g).trans (mul_le' h hg0 hg0)
  have hMg := polynomial_rings_le_lem_1372 h prop_fld_1538 hg0
  have h_le_hyp_6800 := mul_le' h hMg hMg
  have hK := mul_le' h (hc 4 (by norm_num)) (h.core_arithmetic_le_lem_62 (add_le' h hg0 (hc 1 (by norm_num))))
  have h12 := polynomial_rings_le_lem_1372 h (hc 12 (by norm_num)) (mul_le' h hK hg0)
  have h_le_hyp_13870 : cardDef_50 g ≤ G^[7] b := by
    exact add_le' h (mul_le' h hg0 (add_le' h (add_le' h (hc 1 (by norm_num)) (mul_le' h (hc 2 (by norm_num)) hg0))
      hσ)) (h.core_arithmetic_le_lem_62 hg0)
  have hg1 := add_le' h hg0 (hc 1 (by norm_num))
  have h_le_hyp_4490 := mul_le' h (h.core_arithmetic_le_lem_62 hg0) (polynomial_rings_le_lem_1372 h (mul_le' h prop_fld_1538 h12) hg0)
  have ha := mul_le' h (polynomial_rings_le_lem_1372 h (mul_le' h h_le_hyp_6800 h_le_hyp_6800) hs0) (polynomial_rings_le_lem_1372 h (mul_le' h (mul_le' h hs0
    (polynomial_rings_le_lem_1372 h h_le_hyp_6800 hg0)) hg0) hD0)
  have hf : cardAbsDef g D ≤ _ := add_le' h (add_le' h (add_le' h (mul_le' h hD0 (add_le' h h_le_hyp_13870 hσ))
      (add_le' h (add_le' h (mul_le' h (hc 2 (by norm_num)) (add_le' h hD0 (mul_le' h (hc 2 (by norm_num)) hg0))) hσ)
        (h.core_arithmetic_le_lem_770 hD0))) hσ) (polynomial_rings_le_lem_1372 h hg1 hD0)
  have hb := mul_le' h hs0 (add_le' h hf hσ)
  have hd := polynomial_rings_le_lem_1372 h (mul_le' h (polynomial_rings_le_lem_1372 h hg1 hD0) (mul_le' h (polynomial_rings_le_lem_1372 h h_le_hyp_4490 hD0)
      (mul_le' h (h.core_arithmetic_le_lem_770 hD0) (polynomial_rings_le_lem_1372 h (mul_le' h (polynomial_rings_le_lem_1372 h (add_le' h (mul_le' h prop_fld_1538 hD0)
        (hc 1 (by norm_num))) hD0) h12) (hc 2 (by norm_num)))))) hs0
  exact ⟨h.up ha (by norm_num), h.up hb (by norm_num), h.up hd (by norm_num)⟩

end WittSubspaceNs138

theorem card_le_lem_880 : Fintype.card (Fin g → MatrixStruct28 g M) ≤ (M ^ g * M ^ g) ^ g := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left ((Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, Fintype.card_fun])) g

theorem card_le_lem_92 : Fintype.card ((Fin s → CoreArithmeticNs3768 g M × CoreArithmeticNs3768 g M) ×
    (Fin D → Fin s × (Fin g → MatrixStruct28 g M) × Fin g)) ≤
    ((M ^ g * M ^ g) * (M ^ g * M ^ g)) ^ s * (s * (M ^ g * M ^ g) ^ g * g) ^ D := by
  have hE : Nat.card (MatrixStruct28 g M) ≤ M ^ g * M ^ g := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, Fintype.card_fun])
  rw [← Nat.card_eq_fintype_card]
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  rw [show s * (M ^ g * M ^ g) ^ g * g = s * ((M ^ g * M ^ g) ^ g * g) by ring]
  gcongr

theorem det_eq_of_matrix_lem_10 (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → MatrixStruct28 g M) :
    (M : ℂ) ^ g * matrixDef_550 M τ E = (of fun i k => (M : ℂ) * mvpolyPolyMatrixDef τ (E i) k).det := by
  have e : (of fun i k => (M : ℂ) * mvpolyPolyMatrixDef τ (E i) k) = (M : ℂ) • of fun i k => mvpolyPolyMatrixDef τ (E i) k := by
    ext i k
    rfl
  rw [e, det_smul, Fintype.card_fin]
  rfl

theorem polynomial_rings_prop_lem_622 {G G' : ℕ → ℕ} (hG : Lift G G') (hM : 0 < M) :
    NormAbsStruct M (matrixDef_550 (g := g) M) (M ^ g) (G' (g + M)) := by
  obtain ⟨h1, h2, h3⟩ := polynomial_rings_le_lem_1716 hG.1 (b := g + M) (Nat.le_add_right g M) (Nat.le_add_left M g)
  refine ⟨pow_pos hM g, ?_, fun E => ?_, fun Ω _ h_step_hyp_61992 E => ?_⟩
  · exact (Fintype.card_congr' rfl).trans_le (card_le_lem_880.trans (h1.trans (hG.2 _)))
  · have h := CombinatoricsGraphNs868.det (H := {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)}) (A := 1 + 2 * g)
      (F := fun ξ => of fun i k => (M : ℂ) * mvpolyPolyMatrixDef (matrixSumDef M ξ) (E i) k) fun i k => abs_eq_lem_1544 (E i) k
    rw [Fintype.card_fin] at h
    refine (h.mono (h2.trans (hG.2 _))).congr fun ξ _ => ?_
    rw [Nat.cast_pow, det_eq_of_matrix_lem_10]
  · rw [Nat.cast_pow, det_eq_of_matrix_lem_10]
    refine (det_card_le_of_matrix_lem_2 _ fun i k => norm_le_lem_716 (K := 4 * (g + 1)!) (by positivity) h_step_hyp_61992 _ _).trans ?_
    exact_mod_cast h3.trans (hG.2 _)

theorem polynomial_rings_eq_lem_504 (hH : CombinatoricsGraphNs1002) {G G' : ℕ → ℕ} (hG : Lift G G') (hM : 0 < M) :
    NormAbsStruct M (fun τ => matrixDef_238 (g := g) (M := M) (s := s) (D := D) τ) (M ^ (g * D))
      (G' (g + M + s + D)) := by
  obtain ⟨h1, h2, h3⟩ := card_le_lem_1078 hG.1 (g := g) (M := M) (s := s) (D := D) (b := g + M + s + D) (by omega) (by omega) (by omega) (by omega)
  refine ⟨pow_pos hM _, ?_, fun q => ?_, fun Ω h_step_hyp_45440 h_step_hyp_61992 q => ?_⟩
  · exact (Fintype.card_congr' rfl).trans_le (card_le_lem_92.trans (h1.trans (hG.2 _)))
  · have h := CombinatoricsGraphNs868.sum_prod_mem_of_mvpoly_poly_lem (H := {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)}) (s := Finset.univ) fun j _ => abs_eq_lem_426 q j
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine (h.mono (h2.trans (hG.2 _))).congr fun ξ hξ => ?_
    rw [Nat.cast_pow, prod_eq_of_matrix_lem_10 hH hξ]
  · rw [Nat.cast_pow, prod_eq_of_matrix_lem_10 hH h_step_hyp_45440, norm_prod]
    calc ∏ j, ‖matrixCardSumDef q j Ω‖ ≤ ∏ _j : Fin s, ((g : ℝ) + 1) ^ D * ((g ! * ((M : ℝ) * 12 ^ (4 * (g + 1)! * g)) ^ g) ^ D *
          (2 ^ D * (((M : ℝ) * D + 1) ^ D * 12 ^ (4 * (g + 1)! * g)) ^ 2)) := by
          gcongr with j
          exact norm_le_lem_924 hM (by positivity) (by exact_mod_cast h_step_hyp_61992) q j
      _ ≤ _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact_mod_cast h3.trans (hG.2 _)

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs968

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836

open Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs968

theorem polynomial_rings_eq_lem_3740 : PolynomialRingsNs968 := fun hH _ _ hG _ _ hM =>
  ⟨polynomial_rings_prop_lem_622 hG hM, fun _ _ => polynomial_rings_eq_lem_504 hH hG hM⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
