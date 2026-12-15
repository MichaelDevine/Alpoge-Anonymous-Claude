module

public import Proofs.TensorLiouville.PlaquetteModelsSumExistsLin

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace TensorLiouvilleNs94

@[reducible] def mvpoly_poly_eq_lem {a : ℕ} (i : ℕ) (φ : (Fin a → F) → SignType × ℤ) : Val :=
  { a := a, IsPolynomialRingsExistsPred124 := Unit, var := fun _ => i, φ := fun _ => φ }

lemma tensor_liouville_le_lem_198 {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ CoreArithmeticNs1946 x w ⊕ Bool × CoreArithmeticNs1946 (x + 1) w → F) → ConvexMeasureNs1494}
    (G : Bool → (Fin 4 × CoreArithmeticNs1946 x w → F) → ConvexMeasureNs1494) (h : ∀ c v y, norm_integral_eq_of_measurable_lem D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    norm_integral_eq_of_measurable_lem D (tensorLiouvilleDef_104 A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have k : ∀ {ι : Type} [Fintype ι] (f : ι → ConvexMeasureNs1494) (a b : ℕ), card ι ≤ 2 ^ a → (∀ j, norm_integral_eq_of_measurable_lem D (f j) ≤ 2 ^ b) →
      norm_integral_eq_of_measurable_lem D (∑ j, f j) ≤ 2 ^ (a + b) := fun f a b h1 h2 => by
    refine (sum_prod_le_lem_34 _ _).trans ((sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans ?_)
    rw [nsmul_eq_mul, pow_add, card_univ]
    gcongr
    exact_mod_cast h1
  rw [add_assoc, add_assoc, tensorLiouvilleDef_104, Option.elim]
  refine k _ x _ (by simpa using Nat.succ_le_of_lt x.lt_two_pow_self) fun c => ?_
  refine k _ w _ (by simp) fun θ => ?_
  refine k _ _ _ (by simp [← pow_mul, mul_comm]) fun u => (abs_prod_le_lem_24 _ _).trans ?_
  refine (prod_le_prod₀ (fun v _ => convex_measure_eq_zero_lem_728 _ _) fun v _ => h c v _).trans_eq ?_
  simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  congr 1; ring

theorem tensor_liouville_prop_of_abs_lem [V : Val] {E combinatoricsGraphDef_198 Y IsCoreArithmeticEqPred2670 MatrixLinearNs1998 : Type} [Fintype E] [Fintype IsCoreArithmeticEqPred2670] [Fintype combinatoricsGraphDef_198] [Fintype MatrixLinearNs1998]
    {S : WittSubspaceNs1120 (MatrixLinearNs1998 → F) E combinatoricsGraphDef_198 Y} {x w N i D a σ Z s s' : ℕ} {p : TensorLiouvilleNs32} {φ : (Fin a → F) → SignType × ℤ}
    (hφ : V.ConvexMeasureNs74 i φ) (hD : ∀ y, |(φ y).2| ≤ D) (hS : ∀ V i, V.ConvexMeasureNs74 i φ → S.SchemesCurvesNs180 V i)
    (Q : tensorLiouvilleDef_140 → combinatoricsGraphDef_198 → ℕ → Prop) (e : IsCoreArithmeticEqPred2670 × Y → CoreArithmeticNs1946 x w) (hw : 0 < w) (hq : card IsCoreArithmeticEqPred2670 * card MatrixLinearNs1998 + N ≤ w)
    (hm : ∀ cd : IsCoreArithmeticEqPred2670 → MatrixLinearNs1998 → F, wt (S.tensorLiouvilleDef_48 cd (some false)) + wt (S.tensorLiouvilleDef_48 cd (some true)) ≤ x * w)
    (hN : ∀ cd : IsCoreArithmeticEqPred2670 → MatrixLinearNs1998 → F, S.PolynomialRingsNs410 (Q none) cd → wt (S.tensorLiouvilleDef_48 cd none) ≤ N)
    (h1 : card IsCoreArithmeticEqPred2670 + 1 ≤ Z) (h2 : w ≤ Z) (h3 : card (IsCoreArithmeticEqPred2670 × E) + (x + 1) * w ≤ Z) (h4 : card (IsCoreArithmeticEqPred2670 × E) + N ≤ Z)
    (hσ : Z ≤ 2 ^ σ) (hs : 10 ^ 6 * (card combinatoricsGraphDef_198 + 1) * Z * (σ + 2) ^ 3 ≤ s) (hs' : s ≤ s')
    (hp : x + w + 4 * ((x + 1) * w) + 8 * s ≤ p.m)
    (det_eq_lem_342 : ∀ X : Fin 4 × CoreArithmeticNs1946 x w → F, (∀ t, norm_integral_eq_of_measurable_lem D (S.abs_sum_exists_of_deg_lem i (Q t) fun b v r => X (v, e (b, r))) ≤ 2 ^ p.m) →
      CoreArithmeticNs1322 D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j))
        fun t => S.abs_sum_exists_of_deg_lem i (Q t) fun b v r => X (v, e (b, r))) : CoreArithmeticNs2110 D i p x w s' := by
  obtain ⟨q⟩ : Nonempty (IsCoreArithmeticEqPred2670 × MatrixLinearNs1998 ⊕ Fin N ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simpa using hq)
  have ok : (mvpoly_poly_eq_lem i φ).ConvexMeasureSitesNs2 D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self _, hD⟩
  have le : (mvpoly_poly_eq_lem i φ).Le V := fun _ => hφ
  have matrix_linear_exists_lem_470 : S.SchemesCurvesNs180 (mvpoly_poly_eq_lem i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have polynomial_rings_eq_lem_1446 : ∀ c v, @TensorLiouvilleNs122 (mvpoly_poly_eq_lem i φ) _ s (S.ring i (Q none) q e c v) := fun c v =>
    @tensor_liouville_eq_lem_548 (mvpoly_poly_eq_lem i φ) _ _ _ _ (WittSubspaceNs1120.core_arithmetic_prop_lem_3916 (V := mvpoly_poly_eq_lem i φ) matrix_linear_exists_lem_470 hw h1 h2 h3 h4 hσ c v) hs
  have mvpoly_poly_eq_lem_222 : ∀ b, @TensorLiouvilleNs122 (mvpoly_poly_eq_lem i φ) _ s fun X : Fin 4 × CoreArithmeticNs1946 x w → F =>
      S.abs_sum_exists_of_deg_lem i (Q (some b)) fun b v r => X (v, e (b, r)) := fun b => by
    let _ := mvpoly_poly_eq_lem i φ
    refine tensor_liouville_eq_lem_548 (core_arithmetic_eq_lem_15958 (WittSubspaceNs1120.tensor_liouville_eq_lem_234 (ι := Unit ⊕ Fin 4 × CoreArithmeticNs1946 x w) matrix_linear_exists_lem_470 (Q (some b))
      (y := fun X b v r => X (.inr (v, e (b, r)))) fun _ _ _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) 0) (le_trans ?_ hs)
    have a1 : (card combinatoricsGraphDef_198 + 1) * Z * 1 ≤ (card combinatoricsGraphDef_198 + 1) * Z * (σ + 2) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    have a2 := Nat.mul_le_mul_left (card combinatoricsGraphDef_198 + 2) h1
    rw [Fintype.card_prod IsCoreArithmeticEqPred2670 MatrixLinearNs1998]
    nlinarith [Nat.zero_le (card combinatoricsGraphDef_198 * Z)]
  have up : (2 : ℝ) ^ (2 * s) ≤ 2 ^ (2 * s') := pow_le_pow_right₀ one_le_two (by omega)
  have norm_le_lem := fun c v y => @TensorLiouvilleNs122.abs_le_lem_2132 (mvpoly_poly_eq_lem i φ) _ _ _ _ _ _ (polynomial_rings_eq_lem_1446 c v) ok y
  have h_le_hyp_672 := fun b y => @TensorLiouvilleNs122.abs_le_lem_2132 (mvpoly_poly_eq_lem i φ) _ _ _ _ _ _ (mvpoly_poly_eq_lem_222 b) ok y
  refine ⟨S.ring i (Q none) q e, fun b X => S.abs_sum_exists_of_deg_lem i (Q (some b)) fun b v r => X (v, e (b, r)),
    fun c v => tensor_liouville_eq_lem_548 ((polynomial_rings_eq_lem_1446 c v).lift' le) hs', fun b => tensor_liouville_eq_lem_548 ((mvpoly_poly_eq_lem_222 b).lift' le) hs',
    fun c v y => ⟨@TensorLiouvilleNs122.tensor_liouville_eq_lem (mvpoly_poly_eq_lem i φ) _ _ _ _ _ _ (polynomial_rings_eq_lem_1446 c v) ok y, (norm_le_lem c v y).trans up⟩, fun b y => (h_le_hyp_672 b y).trans up,
    fun _ _ _ _ _ _ => WittSubspaceNs1120.core_arithmetic_eq_lem_22802, fun _ _ _ => WittSubspaceNs1120.core_arithmetic_eq_zero_lem_744 hm, fun X => ?_⟩
  have key : tensorLiouvilleDef_104 (S.ring i (Q none) q e) (fun b X => S.abs_sum_exists_of_deg_lem i (Q (some b)) fun b v r => X (v, e (b, r))) X =
      fun t => S.abs_sum_exists_of_deg_lem i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    rcases t with _ | b
    exacts [WittSubspaceNs1120.prod_eq_of_sum_lem_60 hw hm hN X, rfl]
  rw [key]
  refine det_eq_lem_342 X fun t => ?_
  rcases t with _ | b
  · rw [← congrFun key none]
    exact (tensor_liouville_le_lem_198 _ norm_le_lem X).trans (pow_le_pow_right₀ one_le_two hp)
  · exact (h_le_hyp_672 b X).trans (pow_le_pow_right₀ one_le_two (by omega))

lemma core_arithmetic_le_lem_104 (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * matrixLinearDef_900 w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 x.lt_two_pow_self) (Nat.lt_pow_succ_log_self one_lt_two w).le
  · rw [matrixLinearDef_900, ← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (x * Nat.log 2 w)]) 3

lemma exp_eventually_lem_18 {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have polynomial_rings_not_lem_24 : 66 * (x + 1) ≤ n := le_trans (by nlinarith) hn
  have convexMeasureDef_106 : 3 * x' * (b + 2) ≤ n := (Nat.mul_le_mul (show _ ≤ 3 * (x + 1) by omega) (show _ ≤ 2 * b by omega)).trans
    (by linarith)
  have complexAnalyticDef_128 := Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)
  have complexAnalyticDef_66 := Nat.mul_le_mul_right m convexMeasureDef_106
  have linear_recurrence_eq_lem_486 := Nat.div_mul_le_self w (12 * n)
  have linear_recurrence_eq_lem_500 := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  exact ⟨by omega, by linarith, w / (12 * n), by linarith, by linarith⟩

lemma tensor_liouville_le_lem_102 {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have c1 := Nat.div_mul_le_self (C * w) 32
  have c2 := Nat.div_mul_le_self (C' * w) 32
  have matrix_linear_eq_lem_12938 := Nat.mul_le_mul_left C h2
  have combinatoricsGraphDef_634 := Nat.mul_le_mul_left C' h2
  have combinatoricsGraphDef_290 := Nat.mul_le_mul_right w hC
  have polynomial_rings_prop_lem_1164 := Nat.mul_le_mul_right w ((Nat.mul_le_mul_right _ (show 32 * x ≤ _ by omega)).trans hC')
  exact ⟨by linarith, by linarith⟩

lemma tensor_liouville_le_lem_208 {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have a1 := Nat.mul_le_mul_left (6 * (x + 1) * w) hl
  have a2 := Nat.mul_le_mul_right w hx
  have a3 := Nat.mul_le_mul_left x' hw
  nlinarith [Nat.zero_le (x * w)]

theorem tensor_liouville_prop_lem_66 {x C C' β n b J K : ℕ} {B : WittSubspaceNs122 (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, HasBoundedEdgeChannelSignFactorization (CoreArithmeticNs2748 := fun _ => Fin (2 ^ n)) fourCycleEndpoints ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (matrix_eq_zero_lem_168 : card (ComplexAnalyticNs18 J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, IsAbsLePred90 x (8 * K + 6 * (x + 1)) C C' β n φ := by
  obtain ⟨S, sf, st, matrix_linear_le_lem_2338, linear_recurrence_exists_of_matrix_lem_4, zmodDef_400⟩ := core_arithmetic_eq_lem_5154 (R := (C + C' + β) * n) hG hB (Nat.mul_le_mul_right _ (by omega))
    ((add_mul ..).ge.trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨enc⟩ : Nonempty (ComplexAnalyticNs18 J (β * n) ↪ (Fin (b + 2) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_fun, ZMod.card, Fintype.card_fin] using matrix_eq_zero_lem_168)
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin (b + 2) → F) → ComplexAnalyticNs18 J (β * n), ∀ s, dec (enc s) = s :=
    ⟨_, Function.leftInverse_invFun enc.injective⟩
  have n1 : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right _ (by omega)) hn
  obtain ⟨φ, f1, f2⟩ := (S.tensorLiouvilleDef_16 enc dec).abs_le_lem_1108 (a := 8 * n) (R := (C + C' + β) * n) (by simp; omega)
    (by simp; omega) fun v c y d => by
      simp only [WittSubspaceNs1120.tensorLiouvilleDef_16]
      split_ifs
      exacts [zmodDef_400 .., Int.natCast_nonneg _]
  refine ⟨φ, f1, fun V D i w x' hφ hD ⟨m, hm⟩ hw hx => ?_⟩
  obtain ⟨σ, s1, s2⟩ := core_arithmetic_le_lem_104 x w
  obtain ⟨e⟩ : Nonempty (Fin (x' * m) × Fin n ≃ CoreArithmeticNs1946 x' w) := Fintype.card_eq.1 (by simp [hm]; ring)
  obtain ⟨polynomial_rings_lt_lem_158, complexAnalyticDef_128, κ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := exp_eventually_lem_18 hb hn hm hw hx
  have abelianHeightsDef_260 : x' * m * n = x' * w := by rw [hm]; ring
  have complexAnalyticDef_38 : x' * w ≤ x * w := Nat.mul_le_mul_right _ hx
  have h_le_hyp_11112 : card (Fin (x' * m) × AlgClosureLoc10 n) = 6 * (x' * w) := by simp [← abelianHeightsDef_260]; ring
  have mvpolyPolyDef_388 : 8 * (x + 1) * w = 8 * (x * w) + 8 * w := by ring
  refine tensor_liouville_prop_of_abs_lem (N := 8 * (n * κ)) (Z := 8 * (x + 1) * w) (s := K * w * matrixLinearDef_900 w)
    hφ (fun y => (f1 y).trans (by exact_mod_cast hD)) f2 (IsTensorLiouvilleIffPred2 κ) e polynomial_rings_lt_lem_158 (by simpa using linear_recurrence_eq_lem_486) (fun cd => ?_)
    (fun cd h => ?_) (by rw [Fintype.card_fin]; omega) (by omega) (by rw [h_le_hyp_11112, add_mul x']; omega)
    (by rw [h_le_hyp_11112]; omega) s1 ((Nat.mul_le_mul_left _ s2).trans_eq (by simp [hK]; ring)) (by gcongr; omega)
    (tensor_liouville_le_lem_208 hx polynomial_rings_lt_lem_158 (Nat.pow_pos (by omega))) fun X h => ?_
  · rw [WittSubspaceNs1120.sum_prod_eq_lem_154, WittSubspaceNs1120.sum_prod_eq_lem_154, ← sum_add_distrib]
    exact (sum_le_card_nsmul _ _ n fun c _ => matrix_linear_le_lem_2338 _).trans_eq (by simp [abelianHeightsDef_260])
  · have h' : MatrixLinearNs2364 κ none fun c => dec (cd c) := (tensor_liouville_iff_lem_14 ..).1 (by simpa only [WittSubspaceNs1120.PolynomialRingsNs410, WittSubspaceNs1120.tensorLiouvilleDef_16, sf] using h)
    rw [WittSubspaceNs1120.sum_prod_eq_lem_154]
    refine (sum_le_sum fun c _ => linear_recurrence_exists_of_matrix_lem_4 (dec (cd c))).trans ?_
    rw [← sum_filter, sum_const, smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (abs_le_lem_414 h')).trans_eq (by ring)
  have key : ∀ t, (S.tensorLiouvilleDef_16 enc dec).abs_sum_exists_of_deg_lem i (IsTensorLiouvilleIffPred2 κ t) (fun c v r => X (v, e (c, r))) = B.abs_sum_exists_of_deg_lem ((C + β) * n) (C' * n)
      i κ (fun y => y 0 = y 2 ∧ y 1 = y 3) (fun c v => sum_exists_of_lin_indep_lem n fun r => X (v, e (c, r))) t := fun t => by
    rw [WittSubspaceNs1120.tensor_liouville_eq_lem_726 _ hd]
    simp only [WittSubspaceNs1120.abs_sum_exists_of_deg_lem, WittSubspaceNs122.abs_sum_exists_of_deg_lem, st, WittSubspaceNs1120.PolynomialRingsNs410, sf, tensor_liouville_iff_lem_14]
  simp only [key] at h ⊢
  have matrix_linear_prop_lem_1382 : (C + β) * n * (x' * m) ≤ (C + β) * x * w := by
    rw [mul_assoc, mul_assoc, mul_comm n, abelianHeightsDef_260]
    exact Nat.mul_le_mul_left _ complexAnalyticDef_38
  obtain ⟨c1, c2⟩ := tensor_liouville_le_lem_102 hC hC' complexAnalyticDef_128 linear_recurrence_eq_lem_500 matrix_linear_prop_lem_1382
  convert tensor_liouville_prop_lem_98 hB (by rwa [Fintype.card_fin, mul_assoc C]) (by rwa [Fintype.card_fin])
    (by rwa [Fintype.card_fin, mul_assoc C']) _ h using 1
  simp only [(sum_exists_of_lin_indep_lem n).injective.eq_iff, funext_iff, e.surjective.forall, Prod.forall, forall_and]

end TensorLiouvilleNs94
end
end PlacedTensorLiouville.PlaquetteModels
