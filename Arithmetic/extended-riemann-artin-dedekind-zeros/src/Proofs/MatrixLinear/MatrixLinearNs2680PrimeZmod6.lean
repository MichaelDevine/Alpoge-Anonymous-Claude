module
public import Proofs.ConvexMeasure.ConvexMeasureNs1312AbelianHeights530
public import Proofs.MatrixLinear.CoreArithmeticNs2200MatrixLinearCard
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureZmod
public import Proofs.ConvexMeasure.PolynomialRingsNs50CharPConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeFieldConvexMeasureEq
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumLe692
public import Proofs.ConvexMeasure.ConeConvexMeasureInj
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2200CombinatoricsGraphNs282Part2
public import Proofs.MatrixLinear.CoreArithmeticNs962ZmodEq400Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs2680

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 AnalyticZeroFree.Cone ArtinDedekindLSeries.PolynomialRingsNs34

def primeZmodDef_6 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} (e : CombinatoricsGraphPairNs Unit Empty σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (σ' : ℝ≥0) (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (v : OnePoint (ZMod P)) :
    (w.core P).W'.M.F :=
  zmodDef_164 (w.sys P h7) n (σ' • st (e.up ())) (σ' • st (e.lo ())) (E (e.up ())) (E (e.lo ())) v

def primeZmodDef_12 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ : Type} (e : CombinatoricsGraphPairNs Unit Empty σ)
    (st : σ → ℕ → ℝ → ℝ≥0) (σ' : ℝ≥0) (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) (x : OnePoint (PrimeZmodPrimeStruct P)) :
    (w.A.res P).M.F :=
  (w.core P).convexMeasureDef_4 (primeZmodDef_6 w P h7 n e st σ' E (Function.invFun (linear_recurrence_le_lem (P : ℕ)) x))

theorem matrix_linear_ne_lem_48 {σ : Type} [Fintype σ] [DecidableEq σ] (e : CombinatoricsGraphPairNs Unit Empty σ) :
    (Finset.univ : Finset σ) = {e.up (), e.lo ()} ∧ e.up () ≠ e.lo () := by
  refine ⟨?_, ?_⟩
  · ext α
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨⟨⟩, i⟩ | x
    · fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · exact x.elim
  · intro h
    have := e.injective h
    simp at this

theorem zmod_eq_of_prime_lem_10 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}
    (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (h : ∀ m, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (v : ℤ) :
    zmodDef_164 S n a c E₁ E₂ (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22 p v) =
      primeZmodDef_20 S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ primeZmodDef_20 S n c E₂ := by
  rw [zmod_eq_lem_1078 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

theorem matrix_linear_prop_of_prime_inj_lem {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}
    (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ} (hW : IsConvexMeasureIffPred8) {σ : Type} [Fintype σ] [DecidableEq σ]
    (e : CombinatoricsGraphPairNs Unit Empty σ) {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, ConvexMeasureNs1910 n (st α)) (matrix_linear_eq_lem_8968 : IsConvexMeasureLePred78 e st)
    {b : ℕ → ℝ → ℝ≥0} (hb : ConvexMeasureNs1910 n b) (hle : ∀ α m μ, st α m μ ≤ b m μ)
    {lo hi : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    {k : ℕ} (ν : Fin k → ℤ) (hk : 3 ≤ k) (h_le_hyp_846 : Function.Injective fun v => (ν v : ZMod p))
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (h_le_hyp_11510 : (σ' : ℝ) ≤ lo) (h_le_hyp_4526 : 4 * hi ≤ k * σ') (s : ℤ)
    {E : towerBound → σ → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) {Γ : Type} {V : towerBound → Γ} (hV : Loc V) :
    tensorLiouvilleDef_126 (((k : ℝ≥0) * σ')⁻¹ • zmodDef_6 p (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.convexMeasureDef_14 p ν) (fun v => zmodDef_164 S n (σ' • st (e.up ())) (σ' • st (e.lo ()))
             (fun ω => E ω (e.up ())) (fun ω => E ω (e.lo ())) v) (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22 p s)) (IsMvpolyPolyIdealEqZeroPred12 W V) ≤
      tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ => b) E) (IsMvpolyPolyIdealEqZeroPred12 W V) := by
  classical
  obtain ⟨huniv, coeff_ne_zero_of_val_lem⟩ := matrix_linear_ne_lem_48 e
  set a := st (e.up ()) with h_step_hyp_7092
  set c := st (e.lo ()) with h_step_hyp_13634
  set E₁ : towerBound → ZMod (p ^ n) := fun ω => E ω (e.up ()) with h_step_hyp_23638
  set E₂ : towerBound → ZMod (p ^ n) := fun ω => E ω (e.lo ()) with h_step_hyp_29610
  set N := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.convexMeasureDef_14 p ν with hN
  have h_step_hyp_44968 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962.prime_integral_eq_lem (E := fun α ω => E ω α) hE coeff_ne_zero_of_val_lem
  have h_le_hyp_9864 : N.card = k := PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.card_zmod_eq_lem_24 h_le_hyp_846
  have prop_fld_1940 : 3 ≤ N.card := h_le_hyp_9864 ▸ hk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h_le_hyp_11494 : (0 : ℝ) < σ' := lt_of_lt_of_le one_pos (by exact_mod_cast hσ1)
  have ha : ConvexMeasureNs1910 n a := hst _
  have hc : ConvexMeasureNs1910 n c := hst _
  have hac : ∀ i, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ := fun i μ _ =>
    ⟨(matrix_linear_eq_lem_8968 () i μ).1, (matrix_linear_eq_lem_8968 () i μ).2.1⟩
  have hd : ∀ m, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, σ' * a m μ = σ' * c m μ ∨
      (2 * μ / N.card ≤ ((σ' * a m μ : ℝ≥0) : ℝ) - (σ' * c m μ : ℝ≥0) ∧
        ((σ' * a m μ : ℝ≥0) : ℝ) - (σ' * c m μ : ℝ≥0) ≤ μ) := by
    intro m μ _
    obtain ⟨h1, -, h3, h4⟩ := matrix_linear_eq_lem_8968 () m μ
    rcases h4 with h4 | h4
    · left
      change σ' * st (e.up ()) m μ = σ' * st (e.lo ()) m μ
      rw [h4]
    · right
      have hc0 : (0 : ℝ) ≤ c m μ := (c m μ).2
      have polynomial_rings_lt_lem_106 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h3
      have hane : a m μ ≠ 0 := by
        intro h0
        have : (a m μ : ℝ) = 0 := by exact_mod_cast h0
        change (1 : ℝ) / 2 ≤ (a m μ : ℝ) - c m μ at h4
        linarith
      obtain ⟨hlo, hhi⟩ := hsupp (e.up ()) m μ hane
      rw [h_le_hyp_9864]
      push_cast
      change (1 : ℝ) / 2 ≤ (a m μ : ℝ) - c m μ at h4
      constructor
      · rw [div_le_iff₀ core_arithmetic_exists_lem_758]
        nlinarith
      · nlinarith
  have IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) (fun _ : towerBound => ()) := ConvexMeasureNs72.convex_measure_eq_lem_6748 h_step_hyp_44968.1
  have hy : ∀ v ∈ N, ConvexMeasureConeNs2 (fun _ : towerBound => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => Chain2.zmod_eventually_lem_12 _
  have hs := ArtinDedekindLSeries.CoreArithmeticNs2200.matrix_linear_prop_of_card_zmod_lem S hW ha hc hac σ' prop_fld_1940 hd h_step_hyp_44968 IsConvexMeasureExistsPred82 hy (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22 p s)
  simp only [CoreArithmeticNs3666.convex_measure_eq_lem_2852, ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662] at hs
  rw [hs, smul_smul, show ((N.card : ℝ≥0)) = (k : ℝ≥0) by rw [h_le_hyp_9864]]
  have h_le_hyp_568 : ((k : ℝ≥0)) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h_step_hyp_5378 : σ' ≠ 0 := by
    intro h0
    rw [h0] at hσ1
    exact absurd hσ1 (by norm_num)
  have mvpoly_poly_supp_mem_lem_114 : ((k : ℝ≥0) * σ')⁻¹ * (k : ℝ≥0) = σ'⁻¹ := by
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ h_le_hyp_568, one_mul]
  rw [mvpoly_poly_supp_mem_lem_114]
  set sh := IsCardLePred66 N.card (σ' • a) (σ' • c) with h_coeff_eq_hyp_48
  have h_le_hyp_14182 : ∀ i, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, (σ' • c) i μ ≤ (σ' • a) i μ ∧ (σ' • a) (i + 1) μ ≤ (σ' • c) i μ :=
    fun i μ hμ => ⟨mul_le_mul_of_nonneg_left (hac i μ hμ).1 (by positivity), mul_le_mul_of_nonneg_left (hac i μ hμ).2 (by positivity)⟩
  obtain ⟨h_step_hyp_55504, hC'', h_eq_hyp_9134⟩ := card_mem_lem_24 (N := N) hW (ConvexMeasureNs1702.combinatorics_graph_eq_lem_3096 ha σ') (ConvexMeasureNs1702.combinatorics_graph_eq_lem_3096 hc σ')
    h_le_hyp_14182 prop_fld_1940 hd
  set A'' : ℕ → ℝ → ℝ≥0 := fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((σ' • a) m - sh m) with h_step_hyp_26806
  set C'' : ℕ → ℝ → ℝ≥0 := fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((σ' • c) m + sh m) with h_step_hyp_8550
  have val_fld_5668 : zmodDef_164 S n (σ' • a - sh) (σ' • c + sh) E₁ E₂ (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22 p s) =
      zmodDef_164 S n A'' C'' E₁ E₂ (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22 p s) :=
    CoreArithmeticNs2430.convex_measure_eq_of_zmod_lem_166 S (fun i μ hμ => by simp [h_step_hyp_26806, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ])
      (fun i μ hμ => by simp [h_step_hyp_8550, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]) _
  have hX : MatrixLinearNs1134 (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) :=
    (CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 h_step_hyp_44968 (s : ZMod (p ^ n))).computable_eq_lem_10
  rw [val_fld_5668, zmod_eq_of_prime_lem_10 S h_step_hyp_55504 hC'' (fun m μ hμ => (h_eq_hyp_9134 m μ hμ).2) h_step_hyp_44968 s, CoreArithmeticNs3666.convex_measure_eq_lem_5054,
    ← artin_galois_mem_lem_746 S h_step_hyp_55504 _ hX, ← artin_galois_mem_lem_746 S hC'' _ h_step_hyp_44968.snd]
  set g : Matrix σ σ ℤ := Matrix.transvection (e.up ()) (e.lo ()) s with hg
  set b'' : σ → ℕ → ℝ → ℝ≥0 := fun α => if α = e.up () then σ'⁻¹ • A'' else σ'⁻¹ • C'' with h_eq_hyp_5382
  have h_cont_hyp_126 : ∀ ω, (Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) (e.up ()) =
      E ω (e.up ()) + (s : ZMod (p ^ n)) * E ω (e.lo ()) ∧
      (Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) (e.lo ()) = E ω (e.lo ()) := by
    intro ω
    simp [hg, Matrix.mulVec, dotProduct, Matrix.transvection, huniv, Finset.sum_pair coeff_ne_zero_of_val_lem, coeff_ne_zero_of_val_lem, coeff_ne_zero_of_val_lem.symm,
      Matrix.one_apply]
  have h_ncard_lt_hyp : ideal_mem_of_mvpoly_poly_lem S n b'' (fun ω => Matrix.mulVec (g.map (Int.cast : ℤ → ZMod (p ^ n))) (E ω)) =
      primeZmodDef_20 S n (σ'⁻¹ • A'') (fun ω => E₁ ω + (s : ZMod (p ^ n)) * E₂ ω) ⊞₂ primeZmodDef_20 S n (σ'⁻¹ • C'') E₂ := by
    rw [ideal_mem_of_mvpoly_poly_lem, huniv, ConvexMeasureNs878.convex_measure_eq_lem_6586 coeff_ne_zero_of_val_lem]
    congr 1
    · simp only [h_eq_hyp_5382, ite_true]
      congr 1
      funext ω
      exact (h_cont_hyp_126 ω).1
    · simp only [h_eq_hyp_5382, coeff_ne_zero_of_val_lem.symm, ite_false]
      congr 1
      funext ω
      exact (h_cont_hyp_126 ω).2
  have h_step_hyp_40428 : ∀ α, ConvexMeasureNs1910 n (b'' α) := by
    intro α
    by_cases h : α = e.up ()
    · simp only [h_eq_hyp_5382, h, ite_true]; exact ConvexMeasureNs1702.combinatorics_graph_eq_lem_3096 h_step_hyp_55504 _
    · simp only [h_eq_hyp_5382, h, ite_false]; exact ConvexMeasureNs1702.combinatorics_graph_eq_lem_3096 hC'' _
  have h_eq_hyp_4572 : ∀ (f : ℝ → ℝ≥0) μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ ≤ f μ := fun f μ => by
    unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
    exact Set.indicator_le_self _ _ μ
  have h_lt_hyp_774 : 0 < σ' := pos_iff_ne_zero.2 h_step_hyp_5378
  have h_step_hyp_40222 : ∀ α m μ, b'' α m μ ≤ b m μ := by
    intro α m μ
    have mvpoly_poly_ideal_exists_lem_42 : σ'⁻¹ * A'' m μ ≤ a m μ := by
      rw [inv_mul_le_iff₀ h_lt_hyp_774]
      refine (h_eq_hyp_4572 _ μ).trans ?_
      exact tsub_le_self
    by_cases h : α = e.up ()
    · simp only [h_eq_hyp_5382, h, ite_true, Pi.smul_apply, smul_eq_mul]
      exact mvpoly_poly_ideal_exists_lem_42.trans (hle _ m μ)
    · simp only [h_eq_hyp_5382, h, ite_false, Pi.smul_apply, smul_eq_mul]
      refine le_trans ?_ (hle (e.up ()) m μ)
      by_cases hμ : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
      · exact le_trans (mul_le_mul_of_nonneg_left (h_eq_hyp_9134 m μ hμ).1 (by positivity)) mvpoly_poly_ideal_exists_lem_42
      · simp [h_step_hyp_8550, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
  have diff_det_eq_of_matrix_lem_6 : IsUnit ((g.det : ℤ) : ZMod p) := by
    rw [hg, Matrix.det_transvection_of_ne _ _ coeff_ne_zero_of_val_lem]
    simp
  rw [← h_ncard_lt_hyp]
  exact ArtinDedekindLSeries.PolynomialRingsNs50.zmod_le_of_matrix_det_lem S h_step_hyp_40428 hb h_step_hyp_40222 g diff_det_eq_of_matrix_lem_6 hE hV

theorem matrix_linear_eq_of_prime_zmod_lem {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    {F : towerBound → σ → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) {α γ : σ} (hαγ : α ≠ γ) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => F ω α) fun ω => F ω γ) :=
  hF.comp (convex_measure_prop_of_surj_lem_8 ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) γ)) fun q =>
      ⟨Function.update (fun _ => q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

theorem matrix_linear_eq_lem_1446 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) : ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · simp [hz m hm']

theorem prime_zmod_eq_lem_12 {p n : ℕ} [Fact p.Prime] {A B : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) : MatrixLinearNs1134 A :=
  h.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.fst (ZMod (p ^ n)) (ZMod (p ^ n))) fun q => ⟨(q, 0), rfl⟩)

theorem zmod_ne_of_prime_lem_6 {p n : ℕ} [Fact p.Prime] {A B : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) : MatrixLinearNs1134 B :=
  h.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.snd (ZMod (p ^ n)) (ZMod (p ^ n))) fun q => ⟨(0, q), rfl⟩)

theorem matrix_linear_ne_lem_100 {σ : Type} (e : CombinatoricsGraphPairNs Unit Empty σ) : e.up () ≠ e.lo () := by
  intro h
  have := e.injective h
  simp at this

theorem zmod_eq_of_prime_lem_66 {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}
    (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (h : ∀ m, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p, a (m + 1) μ ≤ c m μ) {E₁ E₂ : towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : ℤ) :
    zmodDef_164 S n a c E₁ E₂ (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22 p v) =
      primeZmodDef_20 S n a (fun ω => E₁ ω + (v : ZMod (p ^ n)) * E₂ ω) ⊞₂ primeZmodDef_20 S n c E₂ := by
  rw [zmod_eq_lem_1078 S ha hc h hE (v' := (((v : ZMod p).val : ℕ) : ℤ)) (by simp)]
  simp only [Int.cast_natCast]
  rfl

open Classical in
theorem core_arithmetic_le_lem_5394 (w : AnalyticZeroFree.CombinatoricsGraphNs232) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] (e : CombinatoricsGraphPairNs Unit Empty σ) {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, ConvexMeasureNs1910 n (st α))
    (matrix_linear_eq_lem_8968 : IsConvexMeasureLePred78 e st) {k : ℕ} (ν : Fin k → ℤ)
    (σ' : ℝ≥0) (s : ℤ) {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    (∀ v, primeZmodDef_12 w P h7 n e st σ' E (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) =
      σ' • (w.cone_2 P n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) ⊞₂
        w.cone_2 P n (st (e.lo ())) (E (e.lo ())))) ∧
    convexMeasureDef_844 (P : ℕ) (Finset.univ.image fun v => (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) (primeZmodDef_12 w P h7 n e st σ' E)
        (((s : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) =
      (w.core P).convexMeasureDef_4 (zmodDef_6 (P : ℕ) (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.convexMeasureDef_14 P ν) (primeZmodDef_6 w P h7 n e st σ' E) (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22 P s)) := by
  have h_eq_hyp_6414 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E (e.up ())) (E (e.lo ()))) := matrix_linear_eq_of_prime_zmod_lem hE (matrix_linear_ne_lem_100 e)
  have hsa : ConvexMeasureNs1910 n (σ' • st (e.up ())) := matrix_linear_eq_lem_1446 (hst _) σ'
  have mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1910 n (σ' • st (e.lo ())) := matrix_linear_eq_lem_1446 (hst _) σ'
  have hint : ∀ m, ∀ μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ), (σ' • st (e.up ())) (m + 1) μ ≤ (σ' • st (e.lo ())) m μ :=
    fun m μ _ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (matrix_linear_eq_lem_8968 () m μ).2.1 (by positivity)
  refine ⟨fun v => ?_, ?_⟩
  · have hr : (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) = linear_recurrence_le_lem (P : ℕ) (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.coreArithmeticDef_22 P (ν v)) :=
      (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.zmod_eq_lem_690 (ν v)).symm
    simp only [primeZmodDef_12]
    rw [hr, Function.leftInverse_invFun (linear_recurrence_le_lem (P : ℕ)).injective]
    simp only [primeZmodDef_6]
    rw [zmod_eq_of_prime_lem_66 (w.sys P h7) hsa mvpoly_poly_supp_mem_lem_114 hint h_eq_hyp_6414 (ν v)]
    have hu1 : MatrixLinearNs1134 (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ n)) * E (e.lo ()) ω) :=
      prime_zmod_eq_lem_12 (PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 h_eq_hyp_6414 _)
    have hu2 : MatrixLinearNs1134 (E (e.lo ())) := zmod_ne_of_prime_lem_6 h_eq_hyp_6414
    rw [artin_galois_mem_lem_746 (w.sys P h7) (hst _) σ' hu1, artin_galois_mem_lem_746 (w.sys P h7) (hst _) σ' hu2, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054,
      Core.convex_measure_eq_zero_lem_566, Core.convex_measure_eq_lem_510]
    simp only [CombinatoricsGraphNs232.cone_2, h7, dite_true]
  · simp only [PlacedTensorLiouville.MatrixLinearNs370.zmodDef_6, Core.convexMeasureDef_4]
    rw [← convex_measure_prop_lem_1358]
    congr 1
    rw [PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2200.convexMeasureDef_14, Finset.map_eq_image, Finset.image_image]
    congr 1

theorem inj_zmod_ne_of_log_lem (c : ℕ) (hc : 1 ≤ c) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (hR : ConvexMeasureNs326 c sc g) {k : ℕ}
    (ν : Fin k → ℤ) (hν : Function.Injective ν) (h_mem_hyp_2636 : (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100)) {H : ℝ} (hH : 1 ≤ H)
    (h_log_hyp_368 : Real.log H ≤ sc.T ^ ((1 : ℝ) / 100)) (h_step_hyp_12624 : ∀ v, (|ν v| : ℝ) ≤ H) (s : ℤ)
    (hs : PolynomialRingsNs52.IsInjNeZeroPred ν (s, 1)) (h_exp_le_hyp_142 : (|s| : ℝ) ≤ H) :
    sc.ω.ConvexMeasureNs2124 (1 / 8) fun P => 7 ≤ (P : ℕ) ∧ Function.Injective (fun v => (ν v : ZMod P)) ∧
      ∀ v, (s : ZMod P) ≠ (ν v : ZMod P) := by
  obtain ⟨⟨_, _⟩, _, _, h_step_hyp_55652, h_le_hyp_10894, _, _, _, _⟩ := hR
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hc0 : c ≠ 0 := by omega
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
  have h_mem_hyp_3552 : 100 ≤ g.β * sc.T := by nlinarith
  have hlo : (7 : ℝ) ≤ sc.lo :=
    le_trans (by linarith) (le_trans (le_self_pow₀ (by linarith) hc0) h_le_hyp_10894)
  have h7 : ∀ P ∈ sc.ω.S, 7 ≤ (P : ℕ) := fun P hP => by
    have := (sc.computable_exists_lem_38 P hP).1
    exact_mod_cast (show (7 : ℝ) ≤ (P : ℕ) by linarith)
  have h_le_hyp_5486 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_hyp_11818 : (k : ℝ) ≤ sc.T := h_mem_hyp_2636.trans h_le_hyp_5486
  set N : Finset ℤ := Finset.univ.image ν with hN
  have hsN : s ∉ N := by
    rw [hN, Finset.mem_image]
    rintro ⟨v, _, core_arithmetic_eq_lem_15176⟩
    exact hs.2 v (by rw [core_arithmetic_eq_lem_15176]; ring)
  have h_abs_hyp_8 : ∀ v ∈ N, |(v : ℝ)| ≤ H := by
    intro v core_arithmetic_eq_lem_15176
    rw [hN, Finset.mem_image] at core_arithmetic_eq_lem_15176
    obtain ⟨u, _, rfl⟩ := core_arithmetic_eq_lem_15176
    exact_mod_cast h_step_hyp_12624 u
  have hM := log_card_eq_of_abs_lem sc.ω hH h_abs_hyp_8 hsN (by exact_mod_cast h_exp_le_hyp_142)
  have hcard : (N.card : ℝ) ≤ k := by
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin k))) (f := ν)
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have h_le_hyp_12062 : sc.T ^ 2 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he0]
    have h_ideal_eq_hyp_18 : sc.e ≤ 1 / sc.T := sc.tot_deg_le_lem_36
    calc sc.T ^ 2 * sc.e ≤ sc.T ^ 2 * (1 / sc.T) := by gcongr
      _ = sc.T := by field_simp
      _ ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have hΛ : sc.T ^ 4 ≤ sc.ω.Λ := by
    calc sc.T ^ 4 ≤ sc.T ^ 40 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      _ = (sc.T ^ 2) ^ 20 := by ring
      _ ≤ (sc.G / sc.e) ^ 20 := by gcongr
      _ ≤ sc.ω.Λ := sc.prop_fld_1558
  have h_le_hyp_6862 : 0 < sc.ω.Λ := lt_of_lt_of_le (by positivity) hΛ
  have diff_on_diff_exists_lem_8 : Real.log (2 * H) ≤ sc.T + 1 := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hw : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ ≤ 1 / 8 := by
    rw [div_le_iff₀ h_le_hyp_6862]
    have h1 : ((N.card : ℝ) + 1) ^ 2 ≤ (sc.T + 1) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) (by linarith) 2
    have h2 : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * H) ≤ (sc.T + 1) ^ 2 * (sc.T + 1) :=
      mul_le_mul h1 diff_on_diff_exists_lem_8 h_log_le_hyp_998 (by positivity)
    have h3 : (sc.T + 1) ^ 2 * (sc.T + 1) ≤ 8 * sc.T ^ 3 := by nlinarith
    have h4 : 64 * sc.T ^ 3 ≤ sc.T ^ 4 := by
      have : 0 ≤ sc.T ^ 3 := by positivity
      nlinarith
    nlinarith
  refine (ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω hM hw fun P hP hinj => ⟨h7 P hP, fun v u hvu => ?_, fun v artin_galois_eq_lem_4258 => ?_⟩)
  · apply hν
    exact hinj (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ v)))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ u))) hvu
  · have := hinj (Finset.mem_insert_self s N)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ν (Finset.mem_univ v))) artin_galois_eq_lem_4258
    exact hs.2 v (by rw [this]; ring)


end ArtinDedekindLSeries.MatrixLinearNs2680
