module
public import Proofs.AbelianHeights.AbelianHeightsNs378AbelianHeights306
public import Proofs.PolynomialRings.WittSubspaceNs402CoreArithmeticNs3686
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

public section

namespace Corollaries.AbelianHeightsNs378

open Polynomial Corollaries.ArtinGaloisNs490 Corollaries.Curves Corollaries.WittSubspaceNs402 Corollaries.CoreArithmeticNs1128 Arithmetic2.V.EffectiveForm

theorem core_arithmetic_prop_lem_2924 :
    ArtinGaloisValuationNs2 (X ^ 2 - C X : ℚ[X][X]) ![((1 : ℚ), (1 : ℚ)), (4, 2)] := by
  have IsPolyCoeffNatDegLePred6 : (X ^ 2 - C X : ℚ[X][X]).natDegree = 2 := natDegree_X_pow_sub_C
  have h_step_hyp_37360 : ∀ x : ℚ, x ≠ 0 → IsSeparableNatDegEqPred2 (X ^ 2 - C X : ℚ[X][X]) x := fun x hx => by
    have mvpoly_poly_coeff_eq_lem_106 : (X ^ 2 - C X : ℚ[X][X]).map (evalRingHom x) = X ^ 2 - C x := by simp
    rw [IsSeparableNatDegEqPred2, mvpoly_poly_coeff_eq_lem_106, IsPolyCoeffNatDegLePred6]
    exact ⟨natDegree_X_pow_sub_C, separable_X_pow_sub_C x (by norm_num) hx⟩
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact ⟨by simp [evalEval_pow, evalEval_C], h_step_hyp_37360 _ (by norm_num)⟩
    · exact ⟨by simp [evalEval_pow, evalEval_C]; norm_num, h_step_hyp_37360 _ (by norm_num)⟩
  · fin_cases i <;> fin_cases j <;> simp_all [evalEval_pow, evalEval_C] <;> norm_num

theorem CoreArithmeticNs3686.mono {N N' : ℕ} (h : CoreArithmeticNs3686 N) (hN : N ≤ N') :
    CoreArithmeticNs3686 N' := fun S hS hlt =>
  h S hS (lt_of_le_of_lt (by exact_mod_cast hN) hlt)

theorem CoreArithmeticNs2032.mono {N N' : ℕ} (h : CoreArithmeticNs2032 N) (hN : N ≤ N') :
    CoreArithmeticNs2032 N' := fun S hS h₃ h₄ =>
  (h S hS h₃ h₄).trans (by exact_mod_cast hN)

structure CoreArithmeticNs1354 : Prop where
  MatrixLinearNs2798 : ∀ B m t R C : ℕ, B < m ^ 2 → 10200 ≤ m → 136 * (2 * m ^ 2 + 10) ≤ t + 1 →
    IsDiscrFinrankNcardExistsPred (m ^ 2) 2 t R C → MvpolyPolyFinrankStruct10 B (m ^ 2) (2 * m) R (C + 10)
  prop_fld_588 : ∀ B M n R C : ℕ, MvpolyPolyFinrankStruct10 B M n R C → IsMvpolyPolyFinrankExistsPred54 B n (polynomialRingsDef_864 M R C)
  prop_fld_904 : ∀ n d U : ℕ, FinrankNcardStruct4 (4 * (4 * n + 1) ^ 3) d U →
    IsPolyFinrankIrredEqZeroPred n d (artinGaloisDef_1324 n U)
  cluster : ∀ B n N N' : ℕ, IsMvpolyPolyFinrankExistsPred54 B n N → IsPolyFinrankIrredEqZeroPred n 2 N' →
    IsFinrankNcardLePred B (N + 2 * n * (B + N') + 1)
  IsSumExistsPred118 : ∀ B : ℕ, IsNcardNatDegLePred B → IsNcardExistsPred42 (B + 2)
  CombinatoricsGraphNs350 : ∀ B N : ℕ, IsFinrankNcardLePred B N → IsNcardExistsPred42 B → CoreArithmeticNs3686 (B + N + 1)
  core_arithmetic_eq_lem_6186 : ∀ N : ℕ, CoreArithmeticNs3686 N → CoreArithmeticNs2032 (N + 7)

theorem CoreArithmeticNs1354.core_arithmetic_prop_lem_1322 (h : CoreArithmeticNs1354) {R C : ℕ → ℕ → ℕ} {U : ℕ → ℕ} {B : ℕ}
    (hE : ∀ M t, 0 < M → IsDiscrFinrankNcardExistsPred M 2 t (R M t) (C M t))
    (hU : ∀ c, FinrankNcardStruct4 c 2 (U c)) (hB : IsNcardNatDegLePred B) :
    CoreArithmeticNs3686 (abelianHeightsDef_820 R C U B) := by
  have hm : 10200 ≤ abelianHeightsDef_306 (B + 2) := Nat.le_add_left _ _
  have hlt : B + 2 < abelianHeightsDef_306 (B + 2) ^ 2 :=
    lt_of_lt_of_le (by simp [abelianHeightsDef_306]) (Nat.le_self_pow two_ne_zero _)
  exact h.CombinatoricsGraphNs350 _ _ (h.cluster _ _ _ _ (h.prop_fld_588 _ _ _ _ _ (h.MatrixLinearNs2798 _ _ _ _ _ hlt hm
    (Nat.le_succ _) (hE _ _ (by omega)))) (h.prop_fld_904 _ _ _ (hU _))) (h.IsSumExistsPred118 B hB)

theorem sum_exists_lem_192 (h : IsFinrankNcardExistsPred4) (c d : ℕ) : ∃ U, FinrankNcardStruct4 c d U := by
  choose! U hU using fun g (hg : 2 ≤ g) => h g hg d
  refine ⟨∑ g ∈ Finset.range (c + 1), U g, fun F _ _ hF K _ _ hK h₂ hc => ?_⟩
  refine (hU _ h₂ F hF K hK rfl).trans ?_
  exact_mod_cast Finset.single_le_sum (f := U) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hc))

theorem CoreArithmeticNs1354.core_arithmetic_eq_lem_14858 (h : CoreArithmeticNs1354) (h_step_hyp_45128 : IsPolynomialRingsExistsPred212)
    (h_step_hyp_43502 : ∀ M d t n C : ℕ, MvpolyPolyDiscrStruct6 M ((4 * M + 3) * (t + 1)) d t n C →
      IsDiscrFinrankNcardExistsPred M d t (n + M) (4 * M ^ 2 + C)) : WittSubspaceNs402.IsComputableEqPred := by
  intro hP hH hU
  choose n C prop_fld_2238 using fun M t => h_step_hyp_45128 hP M ((4 * M + 3) * (t + 1)) 2 t
  choose U hU using fun c => sum_exists_lem_192 hU c 2
  obtain ⟨B, hB⟩ := hH 6 (by norm_num) 1
  have key := h.core_arithmetic_prop_lem_1322 (fun M t _ => h_step_hyp_43502 M 2 t _ _ (prop_fld_2238 M t)) hU
    fun f hf hsq => hB ℚ (Module.finrank_self ℚ) f hf hsq
  exact ⟨⟨_, key⟩, ⟨_, h.core_arithmetic_eq_lem_6186 _ key⟩⟩

theorem core_arithmetic_le_lem_3322 {G : ℕ → ℕ} (h : CoreArithmeticNs3170 G) : abelianHeightsDef_324 G + 7 ≤ G^[90] 0 := by
  have num : ∀ {i n : ℕ}, n ≤ 10 ^ 9 → 3 ≤ i → n ≤ G^[i] 0 := fun hn hi =>
    h.up (hn.trans (h.core_arithmetic_le_lem_134 0)) hi
  have hB : G 7 + 2 ≤ G^[5] 0 := h.log_le_lem_14 (h.abelian_heights_le_lem_2 (num (by norm_num) le_rfl))
    (num (by norm_num) (by norm_num))
  have hm : abelianHeightsDef_306 (G 7 + 2) ≤ G^[6] 0 := h.log_le_lem_14 hB (num (by norm_num) (by norm_num))
  unfold abelianHeightsDef_324 abelianHeightsDef_820 abelianHeightsDef_66 polynomialRingsDef_864 artinGaloisDef_1324 polynomialRingsDef_690
    abelianHeightsDef_646 abelianHeightsDef_342
  beta_reduce
  generalize abelianHeightsDef_306 (G 7 + 2) = m at hm
  generalize G 7 + 2 = B at hB
  repeat' first
    | (with_reducible apply h.up hm; omega) | (with_reducible apply h.up hB; omega)
    | (apply num <;> omega)
    | with_reducible first | apply h.log_le_lem_14 | apply h.tensor_liouville_le_lem_8 | apply h.artin_galois_le_of_nat_deg_lem | apply h.abelian_heights_le_lem_2

theorem CoreArithmeticNs1354.core_arithmetic_prop_of_mono_lem_6 (h : CoreArithmeticNs1354) (h_step_hyp_43502 : IsAbelianHeightsLtPred14)
    (h_step_hyp_62724 : ∀ G : ℕ → ℕ, IsFinrankNcardAbsEqZeroPred G → IsNcardNatDegLePred (G 7)) {G : ℕ → ℕ}
    (hG : Monotone G) (hF : IsWittSubspaceLePred134 G) (hD : FinrankNcardStruct2 G)
    (hP : IsFinrankNcardAbsEqZeroPred G) :
    CoreArithmeticNs3686 (abelianHeightsDef_324 G) ∧ CoreArithmeticNs2032 (abelianHeightsDef_324 G + 7) := by
  have key : CoreArithmeticNs3686 (abelianHeightsDef_324 G) :=
    h.core_arithmetic_prop_lem_1322 (fun M t hM => h_step_hyp_43502 G M t hM hF)
      (fun c F _ _ hF K _ _ hK h₂ hc => (hD F K hK h₂).trans
        (by exact_mod_cast hG (by omega))) (h_step_hyp_62724 G hP)
  exact ⟨key, h.core_arithmetic_eq_lem_6186 _ key⟩

theorem CoreArithmeticNs1354.core_arithmetic_prop_lem_44 (h : CoreArithmeticNs1354) (h_step_hyp_43502 : IsAbelianHeightsLtPred14)
    (h_step_hyp_62724 : ∀ G : ℕ → ℕ, IsFinrankNcardAbsEqZeroPred G → IsNcardNatDegLePred (G 7)) {G G' : ℕ → ℕ}
    (hL : Lift G G') (hF : IsWittSubspaceLePred134 G) (hD : FinrankNcardStruct2 G)
    (hP : IsFinrankNcardAbsEqZeroPred G) :
    WittSubspaceNs402.CoreArithmeticNs3686 (G' 0) ∧ WittSubspaceNs402.CoreArithmeticNs2032 (G' 0) := by
  obtain ⟨h₁, h₂⟩ := h.core_arithmetic_prop_of_mono_lem_6 h_step_hyp_43502 h_step_hyp_62724 hL.1.1 hF hD hP
  have hle := (hL.1.up (core_arithmetic_le_lem_3322 hL.1) (by norm_num)).trans (hL.2 0)
  exact ⟨h₁.mono (by omega), h₂.mono hle⟩

theorem CoreArithmeticNs1354.core_arithmetic_prop_lem_2678 (h : CoreArithmeticNs1354) (h_step_hyp_43502 : IsAbelianHeightsLtPred14)
    (h_step_hyp_62724 : ∀ G : ℕ → ℕ, IsFinrankNcardAbsEqZeroPred G → IsNcardNatDegLePred (G 7)) :
    WittSubspaceNs402.IsWittSubspaceEqPred988 := fun _ _ matrix_eq_zero_lem_168 hF hD hP =>
  h.core_arithmetic_prop_lem_44 h_step_hyp_43502 h_step_hyp_62724
    ⟨matrix_eq_zero_lem_168.1, fun b => (matrix_eq_zero_lem_168.1.core_arithmetic_le_lem_3712 (matrix_eq_zero_lem_168.1.artin_galois_le_lem_3310 99 b |>.trans' (by omega))).trans
      (matrix_eq_zero_lem_168.2 b)⟩ hF hD hP

end Corollaries.AbelianHeightsNs378
