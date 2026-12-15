import Proofs.MatrixLinear.MatrixLinearNs1216MatrixLinearNs2678
import Proofs.CombinatoricsGraph.ComplexAnalyticNs108CombinatoricsGraphLe
import Proofs.CombinatoricsGraph.ComplexAnalyticNs108SumNeZero
import Proofs.MatrixLinear.ComplexAnalyticNs108MatrixLinearEqPart2
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsEqPart5
import Proofs.MatrixLinear.ComplexAnalyticNs108DetEqMatrix
import Proofs.CombinatoricsGraph.ComplexAnalyticNs108MatrixEq640
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsEqPart7
import Proofs.MatrixLinear.ComplexAnalyticNs108CardMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
open Matrix Complex PureShimura.PolynomialRingsNs280 PureShimura.H Filter Topology Metric
open MvPolynomial (eval)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs908 IsMvpolyPolyNormEqZeroPred polynomial_rings_eq_lem_776 matrix_linear_eventually_lem_124 ConvexMeasureNs2124 PolynomialRingsNs10 mvpolyPolyMvpolyDef_446 convex_measure_eq_lem_4730 ConvexMeasureNs104 ArtinGaloisClosureNs IsMatrixLinearExistsPred384 CoreArithmeticNs1746 card_prop_of_matrix_lem matrix_linear_eq_of_matrix_lem_1150 finrank_exists_of_submodule_lem_12)
open MatrixLinearNs2372.MatrixLinearNs1428 (MatrixLinearNs4)
open PureShimura.ComplexAnalyticNs6 (CoreArithmeticNs1034 WittSubspaceNs134 TensorLiouvilleUltraNs AnalyticMvpolyPolyStruct IsAbsEqPred26 complexAnalyticDef_36 IsMultiplicativeSpectrumPoint complexAnalyticDef_90)

theorem core_arithmetic_eq_lem_12564 : MatrixStruct100 := fun κ _ _ T C c h4 h => by
  have hb : ∀ n : ℕ, AbelianHeightsNs314 (|C| * (n + 1) ^ c) (T ^ n) := fun n => matrix_linear_eq_of_matrix_lem_1150 (h n)
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have C0 := abs_nonneg C
  generalize |C| = C at hb C0
  constructor
  · have d : ∀ k j : ℕ, AbelianHeightsNs314 (2 ^ k * (C * (j + k + 1) ^ c)) ((T - 1) ^ k * T ^ j) := fun k => by
      induction k with
      | zero => simpa using hb
      | succ k ih =>
        intro j a b
        rw [pow_succ (T - 1), mul_assoc, sub_one_mul, ← pow_succ', mul_sub, Matrix.sub_apply, pow_succ' (2 : ℝ), mul_assoc (2 : ℝ),
          two_mul]
        refine (norm_sub_le _ _).trans (add_le_add ((ih _ a b).trans_eq (by push_cast; ring)) ((ih _ a b).trans ?_))
        gcongr
        exact k.le_succ
    obtain ⟨k, hk⟩ := (((((tendsto_pow_const_div_const_pow_of_one_lt c one_lt_two).const_mul C).comp
      (tendsto_add_atTop_nat 1)).eventually_lt_const (by rw [mul_zero]; exact one_half_pos))).exists
    choose A hA using h4
    have e : T - 1 = (4 : ℤ) • of A := Matrix.ext hA
    refine ⟨k, Matrix.ext fun a b => ?_⟩
    have := d k 0 a b
    rw [pow_zero, mul_one] at this
    rw [e, smul_pow, Matrix.smul_apply, smul_eq_mul] at this ⊢
    refine mul_eq_zero_of_right _ (Int.abs_lt_one_iff.1 (Int.cast_lt.1 (lt_of_mul_lt_mul_left (a := (2 : ℝ) ^ k * 2 ^ k) ?_
      (by positivity))))
    rw [norm_mul, norm_pow, Int.norm_eq_abs, Int.norm_eq_abs, show |((4 : ℤ) : ℝ)| = 2 * 2 by norm_num, mul_pow] at this
    rw [Function.comp_apply, ← mul_div_assoc, div_lt_iff₀ (by positivity), pow_succ (2 : ℝ)] at hk
    push_cast at this hk ⊢
    rw [zero_add] at this
    exact this.trans_lt (by rw [mul_one]; exact mul_lt_mul_of_pos_left (by linarith) (by positivity))
  · rintro rfl
    simp only [pow_zero, mul_one] at hb
    have e := MatrixLinearNs2372.ComplexAnalyticNs108.abs_eq_lem_734 _ (MatrixLinearNs2372.ComplexAnalyticNs108.threeSiteGhzOrWittVar κ T C h4 fun n => matrix_linear_eq_of_matrix_lem_1150 (hb n) (le_mul_of_one_le_right C0 (by simp)))
    obtain ⟨n, hn⟩ := exists_nat_gt (C + C)
    refine sub_eq_zero.1 (Matrix.ext fun a b => Int.abs_lt_one_iff.1 (Int.cast_lt.1 (lt_of_mul_lt_mul_left (a := (n : ℝ)) ?_
      n.cast_nonneg)))
    have := (norm_sub_le _ _).trans (add_le_add (hb n a b) (hb 0 a b))
    rw [add_sub_cancel] at e
    rw [← Matrix.sub_apply, e, pow_zero, add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul, norm_mul, Int.norm_natCast,
      Int.norm_eq_abs] at this
    push_cast
    linarith

theorem mvpolyPolySumDef : IsPolynomialRingsIffPred := by
  classical
  intro n
  let p := Fin n × Fin n
  obtain ⟨c₀, hc₀⟩ := MatrixLinearNs2372.ComplexAnalyticNs108.matrixMatrixDef_4 p
  refine ⟨(Fintype.card p + 1) * Fintype.card p + 1 + c₀ + Fintype.card p, fun G _ y A K B hA hy hB hb => ?_⟩
  let u : CoreArithmeticNs1920 n ℤ →+ (p → ℤ) := AddMonoidHom.mk' (fun z x => z x.1 x.2) fun _ _ => rfl
  let u' : (p → ℤ) →+ CoreArithmeticNs1920 n ℤ := AddMonoidHom.mk' (fun z => Matrix.of fun a b => z (a, b)) fun _ _ => rfl
  have hu : ∀ z, u' (u z) = z := fun _ => rfl
  have hy' : IsMatrixLinearExistsPred384 fun γ => u (y γ) := by
    intro γ
    obtain ⟨M, hM⟩ := hy γ
    refine ⟨u.comp (M.comp u'), fun δ => ?_⟩
    simp only [AddMonoidHom.comp_apply, hu, hM, map_add, map_nsmul]
  obtain ⟨w, hw, hs⟩ := MatrixLinearNs2372.ComplexAnalyticNs108.nat_deg_exists_lem_2 MatrixLinearNs2372.ComplexAnalyticNs108.mvpoly_poly_eq_lem_1530 MatrixLinearNs2372.ComplexAnalyticNs108.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 G p _ A K hA hy'
  set ℓ := ((K + 1) ^ Fintype.card p + 1) ^ Fintype.card p with hℓ
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have hB' : 2 ≤ B ^ (ℓ + 1) := hB.trans (le_self_pow₀ hB1 (Nat.succ_ne_zero _))
  have h1 := fun s : Finset (Fin K) => (hc₀ _ hB').2 ((fun j => u (y (w j))) '' s) (by
    rintro _ ⟨j, _, rfl⟩ a
    have := hb _ _ (hw j) a.1 a.2
    rwa [Int.norm_eq_abs] at this)
  choose Δ h0 hle hΔ using h1
  refine ⟨∏ s ∈ Finset.univ.powersetCard (Fintype.card p), Δ s, Finset.prod_pos fun s _ => h0 s, ?_, ?_⟩
  · rw [Nat.cast_prod]
    refine le_trans (b := ∏ _s ∈ (Finset.univ : Finset (Fin K)).powersetCard (Fintype.card p), (B ^ (ℓ + 1)) ^ c₀)
      (by gcongr with s; exact hle s) ?_
    rw [Finset.prod_const, ← pow_mul, ← pow_mul, ← mul_assoc]
    refine pow_le_pow_right₀ hB1 (le_trans (Nat.mul_le_mul_left _ ?_) (MatrixLinearNs2372.ComplexAnalyticNs108.combinatorics_graph_le_lem_1966 K _ c₀))
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  intro l hl hN φ
  by_cases hF : ∀ γ, {j | φ (y (γ * w j)) = 0}.ncard ≤ Fintype.card p
  · exact Or.inr ⟨w, fun γ => (hF γ).trans (Nat.le_add_left _ _)⟩
  left
  obtain ⟨γ, hγ⟩ := not_forall.1 hF
  rw [Set.ncard_eq_toFinset_card'] at hγ
  obtain ⟨s, hsub, hcard⟩ := Finset.exists_subset_card_eq (not_le.1 hγ).le
  obtain ⟨M, hM⟩ := hy γ
  intro δ
  haveI := Fact.mk hl
  let ψ : (p → ℤ) →+ CoreArithmeticNs1920 n (ZMod l) := φ.comp ((AddMonoidHom.id _ + 4 • M).comp u')
  have hψ : ∀ ε, ψ (u (y ε)) = φ (y (γ * ε)) := fun ε => by
    rw [hM]
    rfl
  have h4 : ψ _ = 0 := (Submodule.span_le (p := LinearMap.ker ψ.toIntLinearMap)).2 (by
    rintro _ ⟨j, hj, rfl⟩
    exact (hψ _).trans (Set.mem_toFinset.1 (hsub hj) :)) (hΔ s (u (y (γ⁻¹ * δ))) (by rw [Set.image_image]; exact hs s hcard.ge _))
  rw [map_zsmul, hψ, mul_inv_cancel_left, natCast_zsmul, ← Nat.cast_smul_eq_nsmul (ZMod l)] at h4
  exact (smul_eq_zero.1 h4).resolve_left fun h => hN (((ZMod.natCast_eq_zero_iff _ _).1 h).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hcard⟩)))

theorem artin_galois_le_of_submodule_sum_lem : IsLinIndepExistsPred20 := by
  intro D
  have hmul : ∀ γ δ : D.core_arithmetic_eq_of_matrix_lem_476 3, (γ * δ).1.1 = γ.1.1 * δ.1.1 := fun _ _ => rfl
  set N := Fintype.card (Fin D.n) with hN
  refine ⟨Module.finrank ℝ (CoreArithmeticNs1920 D.n ℝ) + 2 * (N + 2), fun G _ σ σ' A y B hB hy hA hA' => ⟨?_, ?_⟩⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : AbelianHeightsNs314 1 (1 : CoreArithmeticNs1920 D.n ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* D.core_arithmetic_eq_of_matrix_lem_476 3, PolynomialRingsNs1658 τ A B → ∀ k γ, ConvexMeasureNs104 A k γ →
        AbelianHeightsNs314 (B ^ ((N + 2) * k)) ((τ γ).1.1) ∧ AbelianHeightsNs314 (B ^ ((N + 2) * k)) ((τ γ)⁻¹.1.1) := by
      rintro τ hτ k _ ⟨L, hL, h_step_hyp_36432, rfl⟩
      suffices h : AbelianHeightsNs314 (B ^ ((N + 2) * L.length)) ((τ L.prod).1.1) ∧ AbelianHeightsNs314 (B ^ ((N + 2) * L.length)) ((τ L.prod)⁻¹.1.1) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨matrix_linear_eq_of_matrix_lem_1150 h.1 this, matrix_linear_eq_of_matrix_lem_1150 h.2 this⟩
      clear hL
      induction L with
      | nil =>
        rw [List.prod_nil, map_one, _root_.inv_one, List.length_nil, mul_zero, pow_zero]
        exact ⟨h1, h1⟩
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => h_step_hyp_36432 x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (h_step_hyp_36432 δ List.mem_cons_self)
        have core_arithmetic_eq_lem_23628 : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨matrix_linear_eq_of_matrix_lem_1150 (card_prop_of_matrix_lem (matrix_linear_eq_of_matrix_lem_1150 h4 (le_self_pow₀ hB1 two_ne_zero)) h2) core_arithmetic_eq_lem_23628,
          matrix_linear_eq_of_matrix_lem_1150 (card_prop_of_matrix_lem h3 (matrix_linear_eq_of_matrix_lem_1150 h5 (le_self_pow₀ hB1 two_ne_zero))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ hA k γ hγ
    obtain ⟨-, h4⟩ := word σ' hA' k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (CoreArithmeticNs1920 D.n ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨matrix_linear_eq_of_matrix_lem_1150 (card_prop_of_matrix_lem (card_prop_of_matrix_lem h2 hy) h4) ?_, fun _ e => Set.eq_of_mem_singleton e ▸ ⟨matrix_linear_eq_of_matrix_lem_1150 h2 h5, matrix_linear_eq_of_matrix_lem_1150 h3 h5⟩⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (CoreArithmeticNs1920 D.n ℝ) * (k + 1))])
  set o : G → CoreArithmeticNs1920 D.n ℤ := fun γ => (σ γ).1.1 * y * (σ' γ)⁻¹.1.1 with ho
  have tmul : ∀ a b : CoreArithmeticNs1920 D.n ℤ, submoduleDef_244 (a * b) = submoduleDef_244 a * submoduleDef_244 b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (CoreArithmeticNs1920 D.n ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // ConvexMeasureNs104 A k γ} => submoduleDef_244 (o γ))
  have matrix_linear_mem_lem_2754 : ∀ k m γ, k ≤ m → ConvexMeasureNs104 A k γ → ConvexMeasureNs104 A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := finrank_exists_of_submodule_lem_12 U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, matrix_linear_mem_lem_2754 _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have core_arithmetic_exists_lem_630 : ∀ a γ, submoduleDef_244 (o (a * γ)) = submoduleDef_244 ((σ a).1.1) * submoduleDef_244 (o γ) * submoduleDef_244 ((σ' a)⁻¹.1.1) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have core_arithmetic_eq_lem_7230 : ∀ γ ∈ Submonoid.closure A, submoduleDef_244 (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [core_arithmetic_exists_lem_630]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (submoduleDef_244 ((σ' a)⁻¹.1.1))).comp
        (LinearMap.mulLeft ℝ (submoduleDef_244 ((σ a).1.1))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, core_arithmetic_exists_lem_630 _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // ConvexMeasureNs104 A k γ} => submoduleDef_244 (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => matrix_linear_mem_lem_2754 _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (mvpoly_poly_submodule_exists_lem_6.symm.le (core_arithmetic_eq_lem_7230 γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩

end PureShimura.MatrixLinearNs1216.PolynomialRingsNs1260
