module
public import Proofs.TensorLiouville.PlaquetteModelsSumExistsLinPart2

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

private lemma sum_le_of_card_lem_8 {ι : Type} [Fintype ι] {D a b : ℕ} {f : ι → ConvexMeasureNs1494} (ha : card ι ≤ 2 ^ a)
    (hb : ∀ i, norm_integral_eq_of_measurable_lem D (f i) ≤ 2 ^ b) : norm_integral_eq_of_measurable_lem D (∑ i, f i) ≤ 2 ^ (a + b) :=
  calc norm_integral_eq_of_measurable_lem D (∑ i, f i) ≤ ∑ i, norm_integral_eq_of_measurable_lem D (f i) := sum_prod_le_lem_34 _ _
    _ ≤ ∑ _i : ι, (2 : ℝ) ^ b := Finset.sum_le_sum fun i _ => hb i
    _ = card ι * (2 : ℝ) ^ b := by simp
    _ ≤ 2 ^ a * 2 ^ b := by gcongr; exact_mod_cast ha
    _ = 2 ^ (a + b) := (pow_add _ _ _).symm

private lemma prod_le_lem_246 {ι : Type} [Fintype ι] {D b : ℕ} {f : ι → ConvexMeasureNs1494} (hb : ∀ i, norm_integral_eq_of_measurable_lem D (f i) ≤ 2 ^ b) :
    norm_integral_eq_of_measurable_lem D (∏ i, f i) ≤ 2 ^ (card ι * b) :=
  calc norm_integral_eq_of_measurable_lem D (∏ i, f i) ≤ ∏ i, norm_integral_eq_of_measurable_lem D (f i) := abs_prod_le_lem_24 _ _
    _ ≤ ∏ _i : ι, (2 : ℝ) ^ b := by gcongr with i; exacts [fun i _ => convex_measure_eq_zero_lem_728 _ _, hb i]
    _ = 2 ^ (card ι * b) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]

lemma tensor_liouville_le_lem_198 {x w D s : ℕ} {A : Fin (x + 1) → Fin 4 → (Fin w ⊕ CoreArithmeticNs1946 x w ⊕ Bool × CoreArithmeticNs1946 (x + 1) w → F) → ConvexMeasureNs1494}
    (G : Bool → (Fin 4 × CoreArithmeticNs1946 x w → F) → ConvexMeasureNs1494) (h : ∀ c v y, norm_integral_eq_of_measurable_lem D (A c v y) ≤ 2 ^ (2 * s)) (X) :
    norm_integral_eq_of_measurable_lem D (tensorLiouvilleDef_104 A G X none) ≤ 2 ^ (x + w + 4 * ((x + 1) * w) + 8 * s) := by
  have key : norm_integral_eq_of_measurable_lem D (tensorLiouvilleDef_104 A G X none) ≤ 2 ^ (x + (w + (4 * ((x + 1) * w) + 4 * (2 * s)))) := by
    show norm_integral_eq_of_measurable_lem D (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → CoreArithmeticNs1946 (x + 1) w → F, ∏ v, A c v _) ≤ _
    refine sum_le_of_card_lem_8 (by simpa using Nat.lt_two_pow_self (n := x)) fun c => ?_
    refine sum_le_of_card_lem_8 ?_ fun θ => ?_
    · simp
    refine sum_le_of_card_lem_8 ?_ fun u => ?_
    · simp [← pow_mul, mul_comm]
    exact prod_le_lem_246 (ι := Fin 4) fun v => h c v _
  refine key.trans_eq ?_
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
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le (α := IsCoreArithmeticEqPred2670 × MatrixLinearNs1998 ⊕ Fin N) (β := Fin w)
    (by simpa [Fintype.card_sum, Fintype.card_prod] using hq)
  have hle : (mvpoly_poly_eq_lem i φ).Le V := fun _ => hφ
  have h_step_hyp_7150 : (mvpoly_poly_eq_lem i φ).ConvexMeasureSitesNs2 D i (i + 1) := fun _ => ⟨le_rfl, Nat.lt_succ_self i, hD⟩
  have hR : S.SchemesCurvesNs180 (mvpoly_poly_eq_lem i φ) i := hS _ _ ⟨(), Function.Embedding.refl _, rfl, fun _ => rfl⟩
  have polynomial_rings_eq_lem_1446 : ∀ c v, TensorLiouvilleNs122 (V := mvpoly_poly_eq_lem i φ) s (S.ring i (Q none) q e c v) := fun c v =>
    tensor_liouville_eq_lem_548 (V₀ := mvpoly_poly_eq_lem i φ) (WittSubspaceNs1120.core_arithmetic_prop_lem_3916 (V := mvpoly_poly_eq_lem i φ) hR hw h1 h2 h3 h4 hσ c v) hs
  have mvpoly_poly_eq_lem_222 : ∀ b, TensorLiouvilleNs122 (V := mvpoly_poly_eq_lem i φ) s fun X : Fin 4 × CoreArithmeticNs1946 x w → F =>
      S.abs_sum_exists_of_deg_lem i (Q (some b)) fun matrixLinearDef_486 v r => X (v, e (matrixLinearDef_486, r)) := by
    intro b
    have h := WittSubspaceNs1120.tensor_liouville_eq_lem_234 (V := mvpoly_poly_eq_lem i φ) (ι := Unit ⊕ (Fin 4 × CoreArithmeticNs1946 x w)) hR (Q (some b))
      (y := fun X matrixLinearDef_486 v r => X (.inr (v, e (matrixLinearDef_486, r)))) fun matrixLinearDef_486 v r => Comp.LinearRecurrenceNs152.polynomialRingsDef_42 _
    refine tensor_liouville_eq_lem_548 (V₀ := mvpoly_poly_eq_lem i φ) (@core_arithmetic_eq_lem_15958 (mvpoly_poly_eq_lem i φ) _ _ _ _ h fun _ => 0) ?_
    simp only [Fintype.card_prod] at h3 ⊢
    have hP : 1 ≤ (σ + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
    have a1 : 10 ^ 6 * (card combinatoricsGraphDef_198 + 1) * Z * 1 ≤ 10 ^ 6 * (card combinatoricsGraphDef_198 + 1) * Z * (σ + 2) ^ 3 := Nat.mul_le_mul_left _ hP
    have a2 : (card combinatoricsGraphDef_198 + 2) * (card IsCoreArithmeticEqPred2670 + 1) ≤ (card combinatoricsGraphDef_198 + 2) * Z := Nat.mul_le_mul_left _ h1
    have a3 : card IsCoreArithmeticEqPred2670 * card MatrixLinearNs1998 ≤ Z := le_trans (le_trans (Nat.le_add_right _ _) hq) h2
    nlinarith
  refine ⟨fun c v => S.ring i (Q none) q e c v, fun b X => S.abs_sum_exists_of_deg_lem i (Q (some b)) fun matrixLinearDef_486 v r => X (v, e (matrixLinearDef_486, r)),
    fun c v => tensor_liouville_eq_lem_548 (TensorLiouvilleNs122.lift' hle (polynomial_rings_eq_lem_1446 c v)) hs', fun b => tensor_liouville_eq_lem_548 (TensorLiouvilleNs122.lift' hle (mvpoly_poly_eq_lem_222 b)) hs',
    fun c v y => ⟨TensorLiouvilleNs122.tensor_liouville_eq_lem (V := mvpoly_poly_eq_lem i φ) (polynomial_rings_eq_lem_1446 c v) h_step_hyp_7150 y,
      (TensorLiouvilleNs122.abs_le_lem_2132 (V := mvpoly_poly_eq_lem i φ) (polynomial_rings_eq_lem_1446 c v) h_step_hyp_7150 y).trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩,
    fun b y => (TensorLiouvilleNs122.abs_le_lem_2132 (V := mvpoly_poly_eq_lem i φ) (mvpoly_poly_eq_lem_222 b) h_step_hyp_7150 y).trans (pow_le_pow_right₀ (by norm_num) (by omega)),
    fun c c' v v' y y' h h' hy => WittSubspaceNs1120.core_arithmetic_eq_lem_22802 h h' hy, fun c v y h b j hj => WittSubspaceNs1120.core_arithmetic_eq_zero_lem_744 hm h b j hj, fun X => ?_⟩
  have hX : tensorLiouvilleDef_104 (fun c v => S.ring i (Q none) q e c v)
      (fun b X => S.abs_sum_exists_of_deg_lem i (Q (some b)) fun matrixLinearDef_486 v r => X (v, e (matrixLinearDef_486, r))) X =
      fun t => S.abs_sum_exists_of_deg_lem i (Q t) fun b v r => X (v, e (b, r)) := by
    funext t
    cases t with
    | none => exact WittSubspaceNs1120.prod_eq_of_sum_lem_60 hw hm hN X
    | some b => rfl
  rw [hX]
  refine det_eq_lem_342 X fun t => ?_
  cases t with
  | none =>
    have h := tensor_liouville_le_lem_198 (D := D) (fun b X => S.abs_sum_exists_of_deg_lem i (Q (some b)) fun matrixLinearDef_486 v r => X (v, e (matrixLinearDef_486, r)))
      (fun c v y => TensorLiouvilleNs122.abs_le_lem_2132 (V := mvpoly_poly_eq_lem i φ) (polynomial_rings_eq_lem_1446 c v) h_step_hyp_7150 y) X
    rw [congrFun hX none] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) hp)
  | some b => exact (TensorLiouvilleNs122.abs_le_lem_2132 (V := mvpoly_poly_eq_lem i φ) (mvpoly_poly_eq_lem_222 b) h_step_hyp_7150 X).trans (pow_le_pow_right₀ (by norm_num) (by omega))

lemma core_arithmetic_le_lem_104 (x w : ℕ) : ∃ σ, 8 * (x + 1) * w ≤ 2 ^ σ ∧ (σ + 2) ^ 3 ≤ (x + 6) ^ 3 * matrixLinearDef_900 w := by
  refine ⟨3 + x + (Nat.log 2 w + 1), ?_, ?_⟩
  · have h1 : x + 1 ≤ 2 ^ x := Nat.lt_two_pow_self
    have h2 : w ≤ 2 ^ (Nat.log 2 w + 1) := (Nat.lt_pow_succ_log_self (by norm_num) w).le
    rw [pow_add, pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 8 h1) h2
  · have : 3 + x + (Nat.log 2 w + 1) + 2 ≤ (x + 6) * (Nat.log 2 w + 1) := by nlinarith
    calc (3 + x + (Nat.log 2 w + 1) + 2) ^ 3 ≤ ((x + 6) * (Nat.log 2 w + 1)) ^ 3 := by gcongr
      _ = (x + 6) ^ 3 * matrixLinearDef_900 w := by rw [mul_pow]; rfl

lemma exp_eventually_lem_18 {x x' b n m w : ℕ} (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n) (hm : w = n * m) (hw : 48 * n ≤ w)
    (hx : x' ≤ x) : 0 < w ∧ 64 * (x' * m) ≤ w ∧ ∃ κ, x' * m * (b + 2) + 8 * (n * κ) ≤ w ∧ w ≤ 16 * (n * κ) := by
  have hn' : 66 * (x + 1) ≤ n := by nlinarith
  have hnp : 0 < n := by omega
  have hxb : 3 * (x' * (b + 2)) ≤ n := by nlinarith
  have p1 : 3 * (x' * m * (b + 2)) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m hxb]
  have p2 : 64 * (x' * m) ≤ w := by
    rw [hm]; nlinarith [Nat.mul_le_mul_right m (show 64 * x' ≤ n by omega)]
  have linear_recurrence_eq_lem_486 := Nat.div_mul_le_self w (12 * n)
  have linear_recurrence_eq_lem_500 := Nat.lt_div_mul_add (a := w) (show 0 < 12 * n by omega)
  refine ⟨by omega, p2, w / (12 * n), by nlinarith, by nlinarith⟩

lemma tensor_liouville_le_lem_102 {x C C' β N L V w : ℕ} (hC : 1 ≤ C) (hC' : 32 * (x + 1) * (C + β) ≤ C') (h1 : 64 * N ≤ w)
    (h2 : w ≤ 16 * L) (h3 : V ≤ (C + β) * x * w) : C * w / 32 + 2 * N ≤ C * L ∧ C' * w / 32 + V ≤ C' * L := by
  have d1 := Nat.div_mul_le_self (C * w) 32
  have d2 := Nat.div_mul_le_self (C' * w) 32
  have e1 : w ≤ C * w := Nat.le_mul_of_pos_left w hC
  have e2 : (C + β) * x * 32 ≤ C' := by nlinarith
  constructor <;> nlinarith

lemma tensor_liouville_le_lem_208 {x x' w l K : ℕ} (hx : x' ≤ x) (hw : 0 < w) (hl : 0 < l) :
    x' + w + 4 * ((x' + 1) * w) + 8 * (K * w * l) ≤ (8 * K + 6 * (x + 1)) * w * l := by
  have h1 : w ≤ w * l := Nat.le_mul_of_pos_right w hl
  have h2 : x' * w ≤ x * (w * l) := Nat.mul_le_mul hx h1
  nlinarith

theorem tensor_liouville_prop_lem_66 {x C C' β n b J K : ℕ} {B : WittSubspaceNs122 (Fin 4 → Fin (2 ^ n)) J (β * n)}
    (hG : ∀ j, ∃ p ≤ n, HasBoundedEdgeChannelSignFactorization (CoreArithmeticNs2748 := fun _ => Fin (2 ^ n)) fourCycleEndpoints ![p, p, n - p, n - p] (B.t j))
    (hB : B.Spec ((C + β) * n) (C' * n) (C * n) fun y => y 0 = y 2 ∧ y 1 = y 3) (hC : 1 ≤ C)
    (hC' : 32 * (x + 1) * (C + β) ≤ C') (hb : 11 ≤ b) (hn : 6 * (x + 1) * b ≤ n)
    (matrix_eq_zero_lem_168 : card (ComplexAnalyticNs18 J (β * n)) ≤ 2 ^ (b + 2)) (hK : K = 48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) :
    ∃ φ, IsAbsLePred90 x (8 * K + 6 * (x + 1)) C C' β n φ := by
  have h_le_hyp_11416 : 6 * b ≤ n := le_trans (Nat.mul_le_mul_right b (by omega)) hn
  obtain ⟨S, hfl, h_abs_hyp_36, h_step_hyp_10982, hnone, hτ⟩ := core_arithmetic_eq_lem_5154 (R := (C + C' + β) * n) hG hB
    (Nat.mul_le_mul_right n (by omega)) (by rw [← add_mul]; exact Nat.mul_le_mul_right n (by omega))
  have : Nonempty (ComplexAnalyticNs18 J (β * n)) := ⟨.inr none⟩
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le (α := ComplexAnalyticNs18 J (β * n)) (β := Fin (b + 2) → F)
    (by simpa using matrix_eq_zero_lem_168)
  have hde : ∀ st, Function.invFun enc (enc st) = st := Function.leftInverse_invFun enc.injective
  obtain ⟨φ, h_mem_hyp_384, h_step_hyp_32750⟩ := (S.tensorLiouvilleDef_16 enc (Function.invFun enc)).abs_le_lem_1108 (a := 8 * n) (R := (C + C' + β) * n)
    (by simp; omega) (by simp; omega) fun v c y d => by
      simp only [WittSubspaceNs1120.tensorLiouvilleDef_16]; split_ifs
      · exact hτ _ _ _ _
      · simp; positivity
  refine ⟨φ, h_mem_hyp_384, fun V D i w x' hφ hD h_step_hyp_41738 h_le_hyp_4810 hx' => ?_⟩
  obtain ⟨m, rfl⟩ := h_step_hyp_41738
  obtain ⟨hw0, h_le_hyp_118, κ, h_le_hyp_2576, h_step_hyp_44066⟩ := exp_eventually_lem_18 hb hn rfl h_le_hyp_4810 hx'
  obtain ⟨σ, hσ1, hσ2⟩ := core_arithmetic_le_lem_104 x (n * m)
  have e : Fin (x' * m) × Fin n ≃ CoreArithmeticNs1946 x' (n * m) := Fintype.equivOfCardEq (by simp; ring)
  have core_arithmetic_le_lem_1142 : 0 < n := by omega
  have hxm : (C + β) * n * (x' * m) ≤ (C + β) * x * (n * m) := by
    rw [show (C + β) * n * (x' * m) = (C + β) * x' * (n * m) by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx')
  have h_exists_hyp_164 : x' * m * n ≤ x * (n * m) := by
    rw [show x' * m * n = x' * (n * m) by ring]; exact Nat.mul_le_mul_right _ hx'
  have hxz := Nat.zero_le (x * (n * m))
  have h_step_hyp_33190 : 8 * (n * κ) ≤ n * m := le_trans (Nat.le_add_left _ _) h_le_hyp_2576
  refine tensor_liouville_prop_of_abs_lem (IsCoreArithmeticEqPred2670 := Fin (x' * m)) (MatrixLinearNs1998 := Fin (b + 2)) (N := 8 * (n * κ)) (σ := σ)
    (Z := 8 * (x + 1) * (n * m)) (s := K * (n * m) * matrixLinearDef_900 (n * m)) hφ ?hD h_step_hyp_32750 (IsTensorLiouvilleIffPred2 κ) e hw0 ?hq ?hm ?hN ?h1 ?h2 ?h3 ?h4
    ?hσ ?hs ?hs' ?hp ?det_eq_lem_342
  case hD => exact fun y => (h_mem_hyp_384 y).trans (by exact_mod_cast hD)
  case hq => simpa using h_le_hyp_2576
  case h1 => simp; linarith [Nat.le_mul_of_pos_right (x' * m) core_arithmetic_le_lem_1142]
  case h2 => exact Nat.le_mul_of_pos_left (n * m) (by positivity)
  case h3 => simp; linarith
  case h4 => simp; linarith
  case hσ => exact hσ1
  case hs =>
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    rw [hK]
    calc _ ≤ 10 ^ 6 * (3 + 2 + 1) * (8 * (x + 1) * (n * m)) * ((x + 6) ^ 3 * matrixLinearDef_900 (n * m)) := Nat.mul_le_mul_left _ hσ2
      _ = _ := by ring
  case hs' => exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  case hp => exact tensor_liouville_le_lem_208 hx' hw0 (by unfold matrixLinearDef_900; positivity)
  case hm =>
    intro cd
    rw [WittSubspaceNs1120.sum_prod_eq_lem_154, WittSubspaceNs1120.sum_prod_eq_lem_154, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ _b : Fin (x' * m), n := Finset.sum_le_sum fun b _ => h_step_hyp_10982 _
      _ = x' * (n * m) := by simp; ring
  case hN =>
    intro cd matrix_linear_ne_zero_lem_686
    have hA : MatrixLinearNs2364 κ none fun b => Function.invFun enc (cd b) :=
      (tensor_liouville_iff_lem_14 κ none _).1 fun k => by simpa [WittSubspaceNs1120.PolynomialRingsNs410, WittSubspaceNs1120.tensorLiouvilleDef_16, hfl] using matrix_linear_ne_zero_lem_686 k
    rw [WittSubspaceNs1120.sum_prod_eq_lem_154]
    calc _ ≤ ∑ b, if (Function.invFun enc (cd b)).isRight then 4 * n else 0 := Finset.sum_le_sum fun b _ => hnone _
      _ = 4 * n * #{b | (Function.invFun enc (cd b)).isRight} := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 4 * n * (2 * κ) := Nat.mul_le_mul_left _ (abs_le_lem_414 hA)
      _ = 8 * (n * κ) := by ring
  case det_eq_lem_342 =>
    intro X hX
    have hW : ∀ t, (S.tensorLiouvilleDef_16 enc (Function.invFun enc)).abs_sum_exists_of_deg_lem i (IsTensorLiouvilleIffPred2 κ t) (fun b v r => X (v, e (b, r))) =
        B.abs_sum_exists_of_deg_lem ((C + β) * n) (C' * n) i κ (fun y => y 0 = y 2 ∧ y 1 = y 3)
          (fun b v => sum_exists_of_lin_indep_lem n fun r => X (v, e (b, r))) t := by
      intro t
      rw [S.tensor_liouville_eq_lem_726 hde]
      unfold WittSubspaceNs1120.abs_sum_exists_of_deg_lem WittSubspaceNs122.abs_sum_exists_of_deg_lem
      refine Finset.sum_congr rfl fun st _ => ?_
      have matrix_linear_ne_zero_lem_686 : S.PolynomialRingsNs410 (IsTensorLiouvilleIffPred2 κ t) st ↔ MatrixLinearNs2364 κ t st := by
        rw [← tensor_liouville_iff_lem_14]; simp only [WittSubspaceNs1120.PolynomialRingsNs410, hfl]
      simp only [matrix_linear_ne_zero_lem_686]
      congr 1
      exact Finset.prod_congr rfl fun b _ => h_abs_hyp_36 _ _ _
    simp only [hW] at hX ⊢
    have h_eq_hyp_4688 := tensor_liouville_le_lem_102 (N := x' * m) (L := n * κ) hC hC' h_le_hyp_118 h_step_hyp_44066 hxm
    have h := tensor_liouville_prop_lem_98 (D := D) (i := i) (κ := κ) (p := tensorLiouvilleDef_116 (8 * K + 6 * (x + 1)) x C C' β (n * m)) hB
      (by simp only [tensorLiouvilleDef_116, Fintype.card_fin]; rw [show C * n * κ = C * (n * κ) by ring]; exact h_eq_hyp_4688.1)
      (by simpa [tensorLiouvilleDef_116] using hxm)
      (by simp only [tensorLiouvilleDef_116, Fintype.card_fin]; rw [show C' * n * κ = C' * (n * κ) by ring]; exact h_eq_hyp_4688.2)
      (fun b v => sum_exists_of_lin_indep_lem n fun r => X (v, e (b, r))) hX
    convert h using 1
    simp only [(sum_exists_of_lin_indep_lem n).apply_eq_iff_eq, funext_iff]
    constructor
    · rintro ⟨h_ne_hyp_266, h13⟩ b
      exact ⟨fun r => h_ne_hyp_266 _, fun r => h13 _⟩
    · intro h
      exact ⟨e.surjective.forall.2 fun matrix_linear_le_of_matrix_lem_2 => (h matrix_linear_le_of_matrix_lem_2.1).1 matrix_linear_le_of_matrix_lem_2.2, e.surjective.forall.2 fun matrix_linear_le_of_matrix_lem_2 => (h matrix_linear_le_of_matrix_lem_2.1).2 matrix_linear_le_of_matrix_lem_2.2⟩

end TensorLiouvilleNs94
end
end PlacedTensorLiouville.PlaquetteModels
