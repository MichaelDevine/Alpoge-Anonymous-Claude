import Proofs.ArtinGalois.ACoreArithmetic2
import Proofs.MatrixLinear.AMatrixLinear1552
import Proofs.LinearRecurrence.HCoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.A
open Matrix Finset Filter Topology PureShimura.TensorLiouvilleNs180 PureShimura.L Polynomial Complex
open CoreArithmeticNs1734 (LinearRecurrenceNs158 LinearRecurrenceNs20)
open CoreArithmeticNs1734.H (combinatorics_graph_eq_zero_of_mvpoly_poly_lem core_arithmetic_eq_lem_20068)
open PolynomialRingsNs1684 (ArtinGaloisNs2550 Eqv)

variable {n : ℕ} {U : MatrixLinearNs1520 n}
theorem artin_galois_iff_lem_156 (σ : LinearRecurrenceNs94) {v : IsPolynomialRingsEqPred490 n ℂ} (h : v ∈ core_arithmetic_le_lem U) : σ ∘ v ∈ core_arithmetic_le_lem U := convex_measure_iff_lem_52.2 fun φ => convex_measure_iff_lem_52.1 h (φ ∘ₗ (coeff_sum_mem_lem_80 σ).toLinearMap)
theorem matrix_linear_iff_lem_426 {x : IsPolynomialRingsEqPred490 n ℝ} : mvpoly_poly_eq_lem_10 x ∈ core_arithmetic_le_lem U ↔ x ∈ matrixLinearDef_666 U := ⟨fun h => matrix_linear_iff_lem_1258.2 fun φ => convex_measure_iff_lem_52.1 h (φ ∘ₗ reLm.restrictScalars ℚ),
  fun h => convex_measure_iff_lem_52.2 fun φ => matrix_linear_iff_lem_1258.1 h (φ ∘ₗ ofRealHom.toRatAlgHom.toLinearMap)⟩
theorem submodule_le_lem_38 {W : CoreArithmeticNs3798 n ℂ} (h : ∀ a ∈ U, polynomial_rings_eq_lem_1228 ℂ a ∈ W) : core_arithmetic_le_lem U ≤ W := Submodule.span_le.2 (Set.forall_mem_image.2 h)
theorem artin_galois_iff_lem_52 {δ : CoreArithmeticNs1920 n ℚ} {b : ℂ} : b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ ↔ b ∈ IsMvpolyPolyCoeffNeZeroPred δ := CoreArithmeticNs1734.H.linear_recurrence_iff_lem_60.trans (mem_rootSet_of_ne (CoreArithmeticNs1734.H.mvpoly_poly_nat_deg_iff_lem δ)).symm
theorem rel {ι : Type} [Fintype ι] {δ : CoreArithmeticNs1920 n ℚ} {k : Top.CoreArithmeticNs2402} {wt : ℂ → ℤ} {q : ℕ} {w : ArtinGaloisNs2550 q} {Q : ℚ[X]} {u : ℕ → CoreArithmeticNs1920 n ℤ}
    (hr : ∀ b ∈ IsMvpolyPolyCoeffNeZeroPred δ, b ∈ k ∧ ‖b‖ = 1) (f : ConvexMeasureConeNs2 k w.σ) (convexMeasureDef_106 : ¬ q ∣ 3) (h3 : MatrixLinearNs774 3 (u 3) 1)
    (h1 : ∀ b ∈ IsMvpolyPolyCoeffNeZeroPred δ, ‖aeval b Q‖ = 1 ∧ w.ν (aeval b Q) = w.ν q ^ wt b)
    (h2 : ∀ M, 0 < M → M.Coprime q → Eqv q M (aeval δ Q) (PolynomialRingsNs1684.matrixMatrixDef_106 (u M))) (b : ι → ℂ) (hb : ∀ i, b i ∈ IsMvpolyPolyCoeffNeZeroPred δ) (m : ι → ℤ) :
    ((∀ σ : LinearRecurrenceNs94, ∑ i, m i * wt (σ (b i)) = 0) → ∏ i, aeval (b i) Q ^ m i = 1) ∧
      ∀ t, 0 < t → (∏ i, aeval (b i) Q ^ m i) ^ t = 1 → ∀ σ : LinearRecurrenceNs94, ∑ i, m i * wt (σ (b i)) = 0 := by
  classical
  have q0 := w.ν.pos (Nat.cast_ne_zero.2 w.hp.1.ne_zero : (q : ℂ) ≠ 0)
  have e : ∀ σ : LinearRecurrenceNs94, σ (∏ i, aeval (b i) Q ^ m i) = ∏ i, aeval (σ (b i)) Q ^ m i := fun σ => by simp only [map_prod, map_zpow₀, mvpoly_poly_supp_le_lem_98]
  have v : ∀ σ : LinearRecurrenceNs94, w.ν (σ (∏ i, aeval (b i) Q ^ m i)) = w.ν q ^ ∑ i, m i * wt (σ (b i)) := fun σ => by
    rw [e]
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i S a ih => rw [prod_insert a, sum_insert a, map_mul, ih, zpow_add₀ q0.ne', map_zpow₀, (h1 _ (zmodZmodDef_8 σ (hb i))).2,
        ← _root_.zpow_mul, mul_comm (m i)]
  have y := artin_galois_le_of_coprime_norm_lem (wt := 0) (u := fun _ => u) (fun b m => ⟨(hr b m).1, (hr b m).2, rfl⟩) (fun _ _ => h3) w convexMeasureDef_106 f (fun b m => (h1 b m).1) h2
  refine ⟨fun h => tensorKronecker (mem_algebraicClosure_iff.1 (prod_mem fun i _ => zpow_mem (IntermediateField.adjoin_simple_le_iff.2
    (mem_algebraicClosure_iff.2 ⟨_, mem_rootSet.1 (hb i)⟩) (IntermediateField.algebra_adjoin_le_adjoin _ _
      (aeval_mem_adjoin_singleton ℚ _))) _)) (fun r p => ?_) (fun σ => by simp [e, fun i => (h1 _ (zmodZmodDef_8 σ (hb i))).1, -map_prod])
    fun z => prod_le_lem_242 (val_le_of_mvpoly_poly_lem z) (z.ν.nonneg _) fun i => abs_le_lem_938 (val_le_of_mvpoly_poly_lem z) ((y 3 z fun x => convexMeasureDef_106 x.symm.dvd).2 _ (hb i)).2 _, fun t t0 h σ =>
      (zpow_eq_one_iff_right₀ q0.le (val_le_of_mvpoly_poly_lem w).ne).1 ((v σ).symm.trans (artin_galois_lt_lem_298 t0.ne' (by rw [← map_pow, h, map_one])))⟩
  rcases eq_or_ne r q with rfl | x
  · exact ⟨w, fun σ => by rw [v, h, zpow_zero]⟩
  · exact (tot_deg_le_lem_108 p).imp fun z _ σ => by rw [e]; simp [map_prod, fun i => ((y r z x).2 _ (zmodZmodDef_8 σ (hb i))).1]

variable {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {x : IsPolynomialRingsEqPred490 D.n ℝ} {δ : CoreArithmeticNs1920 D.n ℚ}
theorem artin_galois_exists_lem_1018 {U : MatrixLinearNs1520 D.n} (h : x ∈ D.X) (m : x ∈ matrixLinearDef_666 U) (a : U ≤ D.cen U) : ∃ 𝔱, LinearRecurrenceNs158 D 𝔱 x ∧ U ≤ 𝔱 := by
  obtain ⟨M, ⟨l, c⟩, z⟩ := set_has_maximal_iff_noetherian.2 inferInstance {W : MatrixLinearNs1520 D.n | U ≤ W ∧ W ≤ D.cen W} ⟨U, le_rfl, a⟩
  refine ⟨M, ⟨⟨h, fun a p b q => matrix_linear_iff_lem_1120.1 (c q) a p ▸ zero_mem _, matrix_linear_iff_lem_238.2 l m⟩, fun b => ⟨fun p => matrix_linear_iff_lem_1120.1 (c p), fun p =>
    (le_sup_left.eq_of_not_lt (z (M ⊔ ℚ ∙ b) ⟨l.trans le_sup_left, fun s hs => matrix_linear_iff_lem_1120.2 fun t ht => ?_⟩)).ge
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))⟩⟩, l⟩
  obtain ⟨s, hs', _, r, rfl⟩ := Submodule.mem_sup.1 hs
  obtain ⟨t, ht', _, r', rfl⟩ := Submodule.mem_sup.1 ht
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 r
  obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 r'
  simp [matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, matrix_linear_eq_zero_lem_986, matrix_eq_lem_1910 b s, p s hs', p t ht',
    matrix_linear_iff_lem_1120.1 (c hs') t ht']
theorem card_le_lem_176 (mt : LinearRecurrenceNs158 D 𝔱 x) : core_arithmetic_le_lem (D.submoduleDef_14 x) = .span ℂ (Set.range fun σ : LinearRecurrenceNs94 => σ ∘ (I • mvpoly_poly_eq_lem_10 x)) := by
  have c : ∀ U, x ∈ matrixLinearDef_666 U → Submodule.span ℂ (Set.range fun σ : LinearRecurrenceNs94 => σ ∘ (I • mvpoly_poly_eq_lem_10 x)) ≤ core_arithmetic_le_lem U := fun U h =>
    Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => artin_galois_iff_lem_156 σ (Submodule.smul_mem _ _ (matrix_linear_iff_lem_426.2 h)))
  refine le_antisymm (submodule_le_lem_38 fun a h => (sInf_le (s := {U | D.Sub U ∧ x ∈ matrixLinearDef_666 U})
    (a := 𝔱 ⊓ ((Submodule.span ℂ (Set.range fun σ : LinearRecurrenceNs94 => σ ∘ (I • mvpoly_poly_eq_lem_10 x))).restrictScalars ℚ).comap
      ((Algebra.linearMap ℚ ℂ).compLeft _))
    ⟨fun a p b q => (mt.2 b).1 q.1 a p.1 ▸ zero_mem _, matrix_linear_iff_lem_426.1 ((Submodule.smul_mem_iff _ I_ne_zero).1 (finrank_exists_of_card_abs_lem
      (V := .span ℂ (Set.range fun σ : LinearRecurrenceNs94 => σ ∘ (I • mvpoly_poly_eq_lem_10 x))) (fun σ v h => ?_)
      (fun m h => ?_) (Submodule.subset_span ⟨1, rfl⟩)))⟩ h).2) (c _ (matrix_linear_eq_lem_13516 mt.1.1).2.2)
  · induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨τ, rfl⟩ := h; exact Submodule.subset_span ⟨σ * τ, rfl⟩
    | zero => exact (_root_.funext fun _ => map_zero σ : σ ∘ (0 : IsPolynomialRingsEqPred490 D.n ℂ) = 0).symm ▸ zero_mem _
    | add a b _ _ p q => exact (_root_.funext fun _ => map_add σ _ _ : σ ∘ (a + b) = σ ∘ a + σ ∘ b) ▸ add_mem p q
    | smul c a _ p => exact (_root_.funext fun _ => map_mul σ _ _ : σ ∘ (c • a) = σ c • σ ∘ a) ▸ Submodule.smul_mem _ _ p
  · rw [show (Int.cast ∘ m : IsPolynomialRingsEqPred490 D.n ℂ) = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 m)) from _root_.funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248]] at h ⊢
    exact matrix_linear_iff_lem_426.2 (submodule_iff_lem_144 ⟨matrix_linear_iff_lem_854.1 (matrix_linear_iff_lem_426.1 (c _ mt.1.2.2 h)), h⟩)
theorem tor (mt : LinearRecurrenceNs158 D 𝔱 x) (sp : CoreArithmeticNs82 D 𝔱 δ) : ∃ (ω : ℂ → IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] ℂ) (wt : ℂ → ℤ), ∀ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, (∀ t ∈ core_arithmetic_le_lem 𝔱, ∀ v,
    core_arithmetic_eq_lem_20068 ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω b t • v) ∧ ∀ σ : LinearRecurrenceNs94, ω b (σ.symm ∘ (I • mvpoly_poly_eq_lem_10 x)) = wt (σ b) := by
  have : ∀ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, ∃ ω : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] ℂ, ∀ t ∈ core_arithmetic_le_lem 𝔱, ∀ v, core_arithmetic_eq_lem_20068 ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω t • v := fun b m => by
    obtain ⟨z, z0, e⟩ := CoreArithmeticNs1734.H.linear_recurrence_exists_lem_80 m
    obtain ⟨φ, p⟩ := Module.Projective.exists_dual_eq_one ℂ z0
    refine ⟨φ ∘ₗ toLin'.toLinearMap.flip z ∘ₗ matrixDef_478 D.L ℂ, fun t h v w => submodule_le_lem_38 (W := LinearMap.eqLocus
      (toLin'.toLinearMap.flip v ∘ₗ matrixDef_478 D.L ℂ) ((φ ∘ₗ toLin'.toLinearMap.flip z ∘ₗ matrixDef_478 D.L ℂ).smulRight v)) (fun a h => ?_) h⟩
    obtain ⟨c, k⟩ := (CoreArithmeticNs1734.H.polynomial_rings_exists_of_prime_lem sp.2.2.1 sp.1.2.2 sp.2.2.2).2 (ad D.L ℚ a + 1) (by
      rw [add_mul, mul_add, sp.1.1.1, sp.1.2.2 a h, one_mul, mul_one]) (fun s p => by
        rw [add_mulVec, (mt.2 s).1 p a h, zero_add, one_mulVec]) b m
    simp only [map_add, map_one, add_mulVec, one_mulVec, ← eq_sub_iff_add_eq, show core_arithmetic_eq_lem_20068 ℂ (ad D.L ℚ a) = ad D.L ℂ (polynomial_rings_eq_lem_1228 ℂ a) from
      val_eq_lem_8 (algebraMap ℚ ℂ) a] at k
    change ad D.L ℂ (polynomial_rings_eq_lem_1228 ℂ a) *ᵥ v = φ (ad D.L ℂ (polynomial_rings_eq_lem_1228 ℂ a) *ᵥ z) • v
    rw [k v w, k z e, map_sub, map_smul, p, smul_eq_mul, mul_one, sub_smul, one_smul]
  choose! ω h using this
  have μ : I • mvpoly_poly_eq_lem_10 x ∈ core_arithmetic_le_lem 𝔱 := Submodule.smul_mem _ _ (matrix_linear_iff_lem_426.2 mt.1.2.2)
  have : ∀ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, ∃ w : ℤ, ω b (I • mvpoly_poly_eq_lem_10 x) = w := fun b m => by
    obtain ⟨z, z0, e⟩ := CoreArithmeticNs1734.H.linear_recurrence_exists_lem_80 m
    have c := congrArg (· *ᵥ z) (show ad D.L ℂ (I • mvpoly_poly_eq_lem_10 x) ^ 3 = ad D.L ℂ (I • mvpoly_poly_eq_lem_10 x) by
      rw [matrix_linear_eq_zero_lem_1314, _root_.smul_pow, matrix_linear_eq_lem_2648 (WittSubspaceNs26.matrix_mem_lem_114 mt.1.1), I_pow_three, neg_smul_neg])
    simp only [pow_three, ← mulVec_mulVec, h b m _ μ z e, mulVec_smul, smul_smul] at c
    replace c := smul_left_injective ℂ z0 c
    generalize ω b _ = s at c
    rcases mul_eq_zero.1 (show s * ((s - 1) * (s + 1)) = 0 by linear_combination c) with h | h
    · exact ⟨0, by simp [h]⟩
    exact (mul_eq_zero.1 h).elim (fun h => ⟨1, by simp [sub_eq_zero.1 h]⟩) fun h => ⟨-1, by simp [eq_neg_of_add_eq_zero_left h]⟩
  choose! wt hw using this
  refine ⟨ω, wt, fun b m => ⟨h b m, fun σ => ?_⟩⟩
  obtain ⟨z, z0, e⟩ := CoreArithmeticNs1734.H.linear_recurrence_exists_lem_80 m
  have m' := artin_galois_iff_lem_52.2 (zmodZmodDef_8 σ (artin_galois_iff_lem_52.1 m))
  have := congrArg (σ.symm.toRingHom ∘ ·) (h _ m' _ μ (σ ∘ z) (((congrArg (· *ᵥ _) (Matrix.ext fun _ _ =>
    (map_ratCast σ _).symm)).trans (matrix_linear_eq_of_matrix_lem_70 σ.toRingHom _ z).symm).trans (e ▸ _root_.funext fun _ => map_mul σ _ _)))
  simp only [matrix_linear_eq_of_matrix_lem_70, val_eq_lem_8, hw _ m', show σ.symm.toRingHom ∘ σ ∘ z = z from _root_.funext fun _ => σ.symm_apply_apply _] at this
  exact smul_left_injective ℂ z0 ((h b m _ (artin_galois_iff_lem_156 σ.symm μ) z e).symm.trans (this.trans (_root_.funext fun i => by simp)))

theorem convexMeasureDef_48 {l : ℕ} [Fact l.Prime] {F : Type} [NormedField F] (J : ℚ_[l] →+* F) (h : ∀ a, ‖J a‖ = ‖a‖)
    (sum_le_lem_288 : IsNonarchimedean (norm : F → ℝ)) : IsUltrametricDist F ∧ Continuous J :=
  ⟨IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm sum_le_lem_288, (AddMonoidHomClass.isometry_of_norm J h).continuous⟩
section
variable {ω : ℂ → IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] ℂ} {wt : ℂ → ℤ} (mt : LinearRecurrenceNs158 D 𝔱 x) (hω : ∀ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, (∀ t ∈ core_arithmetic_le_lem 𝔱, ∀ v,
  core_arithmetic_eq_lem_20068 ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω b t • v) ∧ ∀ σ : LinearRecurrenceNs94, ω b (σ.symm ∘ (I • mvpoly_poly_eq_lem_10 x)) = wt (σ b))
include mt hω
theorem sum_eq_lem_20 {l : ℕ} [Fact l.Prime] (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (P : CoreArithmeticNs226 l) {F : Type} [NormedField F] [CharZero F] (e : ℂ →+* F)
    (linearRecurrenceDef_38 : Continuous (e.comp P.j)) (Q : ℕ → ℚ[X]) (g : CoreArithmeticNs1920 D.n ℚ_[l]) (y : IsPolynomialRingsEqPred490 D.n ℚ_[l]) (i : ∀ s, LinearRecurrenceNs20 D 𝔱 (aeval δ (Q s)))
    (h : MatrixLinearNs1324 g (ad D.L _ y)) (t : Tendsto (fun s => (aeval δ (Q s)).map (Rat.castHom ℚ_[l])) atTop (𝓝 g)) : P.j ∘ y ∈ core_arithmetic_le_lem 𝔱 ∧
      ∀ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, ∃ t, Tendsto (fun s => e (aeval b (Q s))) atTop (𝓝 t) ∧ CoreArithmeticNs428 l t (e (ω b (P.j ∘ y))) := by
  have core_arithmetic_le_lem_1694 : P.j ∘ y ∈ core_arithmetic_le_lem 𝔱 := submodule_abs_mem_lem_14 _ (matrix_linear_mem_of_submodule_lem_112.2 fun φ => (mt.2 _).2 fun a m => _root_.funext fun c => by
    have f : g *ᵥ polynomial_rings_eq_lem_1228 ℚ_[l] a = polynomial_rings_eq_lem_1228 _ a := tendsto_nhds_unique
      (((continuous_id.matrix_mulVec (continuous_const (y := polynomial_rings_eq_lem_1228 ℚ_[l] a))).tendsto g).comp t) (tendsto_const_nhds.congr fun s =>
        (congrArg (polynomial_rings_eq_lem_1228 ℚ_[l]) ((i s).2.2 a m)).symm.trans (matrix_linear_eq_of_matrix_lem_70 (Rat.castHom ℚ_[l]) (aeval δ (Q s)) a))
    have := congrArg φ (congrFun ((matrix_eq_lem_1910 (polynomial_rings_eq_lem_1228 ℚ_[l] a) y).trans (neg_eq_zero.2 ((matrix_linear_le_lem_12 matrixLinearDef_900 P h).matrix_linear_eq_zero_of_det_lem f))) c)
    rw [← show (ad D.L ℚ a).map (Rat.castHom ℚ_[l]) = ad D.L _ (polynomial_rings_eq_lem_1228 ℚ_[l] a) from val_eq_lem_8 _ a] at this
    simpa [mulVec, dotProduct, ← Rat.smul_def] using this)
  refine ⟨core_arithmetic_le_lem_1694, fun b m => ?_⟩
  obtain ⟨z, z0, w⟩ := CoreArithmeticNs1734.H.linear_recurrence_exists_lem_80 m
  obtain ⟨c, zc⟩ := Function.ne_iff.1 z0
  replace zc := (_root_.map_ne_zero e).2 zc
  have e1 : ∀ A : CoreArithmeticNs1920 D.n ℚ, (A.map (Rat.castHom ℚ_[l])).map (e.comp P.j) *ᵥ (e ∘ z) = e ∘ (core_arithmetic_eq_lem_20068 ℂ A *ᵥ z) := fun A => by
    rw [matrix_linear_eq_of_matrix_lem_70]
    exact congrArg (· *ᵥ (e ∘ z)) (Matrix.ext fun a b => (map_ratCast (e.comp P.j) (A a b)).trans (map_ratCast e (A a b)).symm)
  have t' : ∀ c, Tendsto (fun s => e (aeval b (Q s)) * e (z c)) atTop (𝓝 ((g.map (e.comp P.j) *ᵥ (e ∘ z)) c)) := fun c =>
    (tendsto_pi_nhds.1 ((((continuous_id.matrix_map linearRecurrenceDef_38).matrix_mulVec (continuous_const (y := e ∘ z))).tendsto g).comp t) c).congr
      fun s => (congrFun (e1 (aeval δ (Q s))) c).trans (by rw [CoreArithmeticNs1734.H.linear_recurrence_eq_lem_100 w]; exact map_mul e _ _)
  have t1 := ((t' c).div_const (e (z c))).congr fun s => mul_div_cancel_right₀ _ zc
  refine ⟨_, t1, artin_galois_prop_of_tendsto_lem (π := of fun i _ => e (z i)) ((matrix_linear_le_lem_12 matrixLinearDef_900 P h).map linearRecurrenceDef_38) (fun p => zc (congrFun (congrFun p c) c))
    (Matrix.ext fun i _ => tendsto_nhds_unique (t' i) (t1.mul_const _)) (Matrix.ext fun i _ => ?_)⟩
  show ((ad D.L _ y).map (e.comp P.j) *ᵥ (e ∘ z)) i = _
  rw [RingHom.coe_comp, ← Matrix.map_map, ← matrix_linear_eq_of_matrix_lem_70, val_eq_lem_8, (hω b m).1 _ core_arithmetic_le_lem_1694 z w]
  exact map_mul e _ _
theorem poly_deriv_ne_zero_of_inf_place_finrank_lem (sp : CoreArithmeticNs82 D 𝔱 δ) {y : IsPolynomialRingsEqPred490 D.n ℂ} (core_arithmetic_le_lem_1694 : y ∈ core_arithmetic_le_lem 𝔱) (r : ∀ c : combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ → ℤ, (∀ σ : LinearRecurrenceNs94, ∑ b, c b * wt (σ b) = 0) →
    ∑ b, c b * ω b y = 0) : y ∈ core_arithmetic_le_lem (D.submoduleDef_14 x) := by
  classical
  have le : D.submoduleDef_14 x ≤ 𝔱 := sInf_le mt.1.2
  let Ω : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ → ℂ := LinearMap.pi fun b => ω b
  obtain ⟨y', m', z⟩ : Ω y ∈ (core_arithmetic_le_lem (D.submoduleDef_14 x)).map Ω := by
    by_contra z
    obtain ⟨φ, p, p'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem z inferInstance
    obtain ⟨c, rfl⟩ := (dotProductEquiv ℂ (combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ)).surjective φ
    refine p ((dotProduct_comm _ _).trans (finrank_exists_of_card_abs_lem (V := ⨅ σ : LinearRecurrenceNs94, LinearMap.ker (dotProductEquiv ℂ _ fun b : combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ => (wt (σ b) : ℂ)))
      (W := LinearMap.ker (dotProductEquiv ℂ _ (Ω y))) (fun τ v h => (Submodule.mem_iInf _).2 fun σ => by
        simpa [dotProduct] using congrArg τ ((Submodule.mem_iInf _).1 h σ)) (fun c h => ?_)
      ((Submodule.mem_iInf _).2 fun σ => (dotProduct_comm _ _).trans ((congrArg (c ⬝ᵥ ·) (_root_.funext fun b =>
        ((hω b b.2).2 σ).symm)).trans (p'.le ⟨_, ⟨_, (card_le_lem_176 mt).ge (Submodule.subset_span ⟨σ.symm, rfl⟩), rfl⟩, rfl⟩)))))
    simpa [dotProduct, mul_comm, Ω] using r c fun σ => Int.cast_injective (α := ℂ) (by
      simpa [dotProduct, mul_comm] using (Submodule.mem_iInf _).1 h σ)
  obtain rfl : y' = y := matrix_inj_exists_lem (WittSubspaceNs26.matrix_mem_lem_114 mt.1.1) (toLin'.injective (LinearMap.ext ((CoreArithmeticNs1734.H.linear_recurrence_eq_of_separable_lem_2 sp.2.2.1).ext fun b m v w =>
    ((hω b m).1 _ (Submodule.span_mono (Set.image_mono le) m') v w).trans ((congrArg (· • v) (congrFun z ⟨b, m⟩)).trans
      ((hω b m).1 _ core_arithmetic_le_lem_1694 v w).symm))))
  exact m'
theorem IsConvexMeasureLtPred44 (sp : CoreArithmeticNs82 D 𝔱 δ) {w : IsPolynomialRingsEqPred490 D.n ℂ} {χ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] ℂ} (hw : w ≠ 0 ∧ ∀ z ∈ core_arithmetic_le_lem (D.submoduleDef_14 x), Lie.matrix_linear_le_of_matrix_lem_2 D.L ℂ z w = χ z • w) :
    ∃ b ∈ combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ, ∀ z ∈ core_arithmetic_le_lem (D.submoduleDef_14 x), χ z = ω b z := by
  have le : D.submoduleDef_14 x ≤ 𝔱 := sInf_le mt.1.2
  have K := CoreArithmeticNs1734.H.linear_recurrence_eq_of_separable_lem_2 sp.2.2.1
  obtain ⟨b, coreArithmeticDef_2492, p⟩ := exists_ne_zero_of_sum_ne_zero ((sum_mulVec _ _ _).symm.trans_ne (by rw [K.mvpoly_poly_eq_lem, one_mulVec]; exact hw.1))
  refine ⟨b, coreArithmeticDef_2492, fun z a => smul_left_injective ℂ p ?_⟩
  have a' := Submodule.span_mono (Set.image_mono le) a
  have c : ad D.L ℂ z * core_arithmetic_eq_lem_20068 ℂ δ = core_arithmetic_eq_lem_20068 ℂ δ * ad D.L ℂ z := toLin'.injective (LinearMap.ext <| K.ext fun c m v w => by
    simp only [toLin'_apply, ← mulVec_mulVec, w, mulVec_smul, (hω c m).1 z a' v w, smul_comm c])
  simp only [← mulVec_smul, ← hw.2 z a, Lie.matrix_linear_le_of_matrix_lem_2]
  rw [mulVec_smul, ← (hω b coreArithmeticDef_2492).1 z a' _ (K.norm_le_of_matrix_abs_lem_2 b _), mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ _) (linear_recurrence_eq_of_matrix_lem_42 c _).symm
end

theorem artin_galois_le_lem_1594 (matrixLinearDef_900 : IsPolynomialRingsEqPred1598) (pl : IsValIffPred16) (matrix_linear_lt_lem_352 : MatrixLinearNs806.PolynomialRingsNs736) (artin_galois_lt_lem_126 : IsLinearRecurrenceExistsPred54) (sep : IsPolyCoeffNatDegNeZeroPred8) (artinGaloisDef_260 : IsDetSeparableNormNeZeroPred2) (fin : IsMvpolyPolyMatrixEventuallyPred) (S : WittSubspaceNs1120) (ord : IsContNormAbsExistsPred S) : IsMatrixLinearEqPred140 S :=
    fun D x k l _ P core_arithmetic_prop_lem_2620 IsCoreArithmeticExistsPred526 cm => by
  classical
  have matrixLinearDef_184 : D.submoduleDef_14 x ≤ D.cen (D.submoduleDef_14 x) := fun a p => matrix_linear_iff_lem_1120.2 fun b q => cm.2.le (Submodule.subset_span ⟨b, q, a, p, rfl⟩)
  obtain ⟨𝔱, mt, le⟩ := artin_galois_exists_lem_1018 cm.1 (matrix_linear_eq_lem_13516 cm.1).2.2 matrixLinearDef_184
  obtain ⟨k₁, _, ord⟩ := ord D IsCoreArithmeticExistsPred526
  obtain ⟨δ, sp, matrix_linear_eq_of_mvpoly_poly_lem_274, -⟩ := sep D 𝔱 x mt
  obtain ⟨N, MatrixLinearNs996, ord⟩ := ord 𝔱 x δ mt sp
  obtain ⟨ω, wt, hω⟩ := tor mt sp
  obtain ⟨E₀, _, abs_exists_lem_12, dp⟩ := deep matrixLinearDef_900 P matrix_linear_lt_lem_352 fin core_arithmetic_prop_lem_2620
  have := (artin_galois_ne_zero_lem_834 δ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := IsMvpolyPolyCoeffNeZeroPred δ) fun b h => IsAlgebraic.isIntegral ⟨_, mem_rootSet.1 h⟩
  obtain ⟨E, _, convexMeasureDef_642, l1⟩ : ∃ E : Top.CoreArithmeticNs2402, FiniteDimensional ℚ E ∧ E₀ ≤ E ∧ k₁ ⊔ IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ) ≤ E :=
    ⟨E₀ ⊔ _, inferInstance, le_sup_left, le_sup_right⟩
  rw [← abs_eq_lem_1274 matrixLinearDef_900 P (abs_exists_lem_12.trans convexMeasureDef_642), ComplexAnalyticNs174, submoduleDef_176, inf_eq_left.2 matrixLinearDef_184]
  have nm : ∀ ψ, LinearRecurrenceNs20 D 𝔱 ψ → ∀ b ∈ IsMvpolyPolyCoeffNeZeroPred ψ, ‖b‖ = 1 := fun ψ h => (artinGaloisDef_260 D x mt.1.1 ψ h.1.1 h.2.1 (submodule_iff_lem_198 (W := LinearMap.eqLocus
    (submoduleMatrixMatrixDef_2 ψ).mulVecLin LinearMap.id).2 (fun a m => (matrix_eq_lem_1592 ψ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (h.2.2 a m))) mt.1.2.2)).2.2.1
  have H : ∀ q (w : ArtinGaloisNs2550 q) u, ¬ q ∣ 3 * N * l → One w E → (S.C D).SchemesCurvesNs244 w.σ x x u → ∃ Q : ℚ[X], LinearRecurrenceNs20 D 𝔱 (aeval δ Q) ∧
      (∀ s, ∃ q, l.Coprime q ∧ Eqv q (l ^ s) (aeval δ Q) (PolynomialRingsNs1684.matrixMatrixDef_106 (u (l ^ s)))) ∧ ∀ (ι : Type) [Fintype ι] (b : ι → ℂ),
        (∀ i, b i ∈ IsMvpolyPolyCoeffNeZeroPred δ) → ∀ m : ι → ℤ, ((∀ σ : LinearRecurrenceNs94, ∑ i, m i * wt (σ (b i)) = 0) → ∏ i, aeval (b i) Q ^ m i = 1) ∧
          ∀ t, 0 < t → (∏ i, aeval (b i) Q ^ m i) ^ t = 1 → ∀ σ : LinearRecurrenceNs94, ∑ i, m i * wt (σ (b i)) = 0 := fun q w u nd o m => by
    obtain ⟨ψ, i, e, s⟩ := ord q w u (fun z => nd ((z.mul_left 3).mul_right l)) (o.mono l1) m
    obtain ⟨Q, rfl⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 ψ i
    have c := (w.hp.1.coprime_iff_not_dvd.2 fun z => nd (z.mul_left _)).symm
    refine ⟨Q, i, fun s => ⟨q, c, e _ (abs_exists_lem_148 s) (c.pow_left s)⟩, fun ι _ => rel (fun b m => ⟨l1 (le_sup_right (a := k₁)
      (IntermediateField.subset_adjoin _ _ m)), nm δ sp.1 b m⟩) o.polynomial_rings_exists_lem (fun z => nd ((z.mul_right N).mul_right l))
      ((S.C D).wf _ _ _ _ m).2.2.1 (fun b m => ?_) e⟩
    obtain ⟨z, z0, h⟩ := CoreArithmeticNs1734.H.linear_recurrence_exists_lem_80 (artin_galois_iff_lem_52.2 m)
    exact ⟨nm _ i _ (mem_rootSet.2 ⟨CoreArithmeticNs1734.H.mvpoly_poly_nat_deg_iff_lem _, (smul_eq_zero.1 ((CoreArithmeticNs1734.H.linear_recurrence_eq_lem_100 (CoreArithmeticNs1734.H.linear_recurrence_eq_lem_100 h Q) _).symm.trans (by
      rw [minpoly.aeval, map_zero, zero_mulVec]))).resolve_right z0⟩), s z _ _ z0 (((hω b (artin_galois_iff_lem_52.2 m)).1 _ (Submodule.smul_mem _ _
        (matrix_linear_iff_lem_426.2 mt.1.2.2)) z h).trans (congrArg (· • z) ((hω b (artin_galois_iff_lem_52.2 m)).2 1))) (CoreArithmeticNs1734.H.linear_recurrence_eq_lem_100 h Q)⟩
  obtain ⟨F, _, e, _, linearRecurrenceDef_38, n1⟩ : ∃ (F : Type) (_ : NormedField F) (e : ℂ →+* F), IsUltrametricDist F ∧ Continuous (e.comp P.j) ∧
      ‖(l : F)‖ < 1 := by
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (pl l).2 P (.refl ℂ)
    have := @convexMeasureDef_48 l _ ℂ v.ν.toNormedField P.j core_arithmetic_eq_lem_15176 v.sum_le_lem_288
    exact ⟨ℂ, v.ν.toNormedField, RingHom.id ℂ, this.1, this.2, val_le_of_mvpoly_poly_lem v⟩
  have := charZero_of_injective_ringHom e.injective
  have key := sum_eq_lem_20 mt hω matrixLinearDef_900 P e linearRecurrenceDef_38
  have h1 : tensorLiouvilleDef_12 (S.C D) E x P ≤ core_arithmetic_le_lem (D.submoduleDef_14 x) := deg_le_lem_12.2 fun σ g y f ⟨⟨u, m, t⟩, h⟩ => by
    have : ∀ s, ∃ Q : ℚ[X], LinearRecurrenceNs20 D 𝔱 (aeval δ Q) ∧ (∃ q, l.Coprime q ∧ Eqv q (l ^ s) (aeval δ Q) (PolynomialRingsNs1684.matrixMatrixDef_106 (u (l ^ s)))) ∧
        ∀ c : combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ → ℤ, (∀ σ : LinearRecurrenceNs94, ∑ b, c b * wt (σ b) = 0) → ∏ b, aeval b.1 Q ^ c b = 1 := fun s => by
      obtain ⟨E', _, hE⟩ := (fin D _ k x core_arithmetic_prop_lem_2620 _ (abs_exists_lem_148 (l := l) s)).2
      obtain ⟨q, w, nd, o, a⟩ := artin_galois_lt_lem_126 E (E ⊔ E') σ (3 * N * l) inferInstance le_sup_left f (mul_pos (by omega) (abs_exists_lem_148 1 |>.trans_eq (pow_one l)))
      have f' : ConvexMeasureConeNs2 (E ⊔ E') (σ⁻¹ * w.σ) := fun b m => σ.symm_apply_eq.2 (a b m)
      obtain ⟨u₁, m₁⟩ := (matrix_linear_lt_lem_352 D _ k x core_arithmetic_prop_lem_2620).2.1 _ fun b m => f' b (le_sup_left (b := E') (convexMeasureDef_642 (abs_exists_lem_12 m)))
      obtain ⟨Q, i, v, r⟩ := H q w (fun N => u N * u₁ N) nd o
        ((congrArg ((S.C D).SchemesCurvesNs244 · x x _) (mul_inv_cancel_left σ w.σ)).mp ((S.C D).mul _ _ _ _ _ _ _ m₁ m))
      exact ⟨Q, i, (v s).imp fun _ v => ⟨v.1, abs_le_lem_1372 dvd_rfl (matrix_eq_lem_658.1 (by
        rw [map_mul, matrix_eq_lem_658.2 (hE _ _ (fun b m => f' b (le_sup_right (a := E) m)) m₁), map_one, mul_one])) v.2⟩,
        fun c => (r _ _ (fun b : combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ => artin_galois_iff_lem_52.1 b.2) c).1⟩
    choose Q i v r using this
    obtain ⟨core_arithmetic_le_lem_1694, p⟩ := key Q g y i h (t.sum_eq_lem_4 v)
    choose τ p1 p2 using fun b : combinatorics_graph_eq_zero_of_mvpoly_poly_lem δ => p b b.2
    refine poly_deriv_ne_zero_of_inf_place_finrank_lem mt hω sp core_arithmetic_le_lem_1694 fun c h => e.injective ?_
    have a := abs_sum_prod_exists_lem n1 p2 c
    have t0 : ∀ b, τ b ≠ 0 := fun b z => one_ne_zero (tendsto_nhds_unique ((p2 b).mvpoly_poly_eq_lem n1) (by
      simp only [z, zero_pow (abs_exists_lem_148 _).ne']; exact tendsto_const_nhds))
    rw [tendsto_nhds_unique (tendsto_finset_prod univ fun b _ => (p1 b).zpow₀ (c b) (.inl (t0 b))) (tendsto_const_nhds.congr fun s => by
      simpa only [map_prod, map_zpow₀, map_one] using congrArg e (r s c h).symm)] at a
    simpa using tendsto_nhds_unique a tendsto_norm_lt_lem
  refine ⟨h1, fun s m w χ hw h => ?_⟩
  choose b coreArithmeticDef_2492 hb using fun i => IsConvexMeasureLtPred44 mt hω sp (hw i)
  obtain ⟨q, v, nd, o, -⟩ := artin_galois_lt_lem_126 E E 1 (3 * N * l) ‹_› le_rfl (fun _ _ => rfl) (mul_pos (by omega) (abs_exists_lem_148 1 |>.trans_eq (pow_one l)))
  obtain ⟨g, y, ⟨u, mu, t⟩, lo⟩ := dp _ (o.mono convexMeasureDef_642).polynomial_rings_exists_lem
  obtain ⟨Q, i, ev, r⟩ := H q v u nd o mu
  have sumDef_200 := deg_le_lem_12.1 (le_refl (tensorLiouvilleDef_12 (S.C D) E x P)) _ g y o.polynomial_rings_exists_lem ⟨⟨u, mu, t⟩, lo⟩
  choose τ p1 p2 using fun i' => (key (fun _ => Q) g y (fun _ => i) lo (t.sum_eq_lem_4 ev)).2 _ (coreArithmeticDef_2492 i')
  have a := abs_sum_prod_exists_lem n1 p2 m
  rw [show ∑ i, m i * e (ω (b i) (P.j ∘ y)) = 0 by
    simpa [fun i => hb i _ (h1 sumDef_200)] using congrArg e (h _ ⟨h1 sumDef_200, Submodule.mem_sup_left sumDef_200⟩)] at a
  obtain ⟨c, c0, a⟩ := a.fin n1
  have := (r _ b (fun i => artin_galois_iff_lem_52.1 (coreArithmeticDef_2492 i)) m).2 c c0 (e.injective (by
    simpa only [map_pow, map_prod, map_zpow₀, map_one, fun i => tendsto_nhds_unique tendsto_const_nhds (p1 i)] using a))
  intro z witt_subspace_eq_lem_2366
  simp only [fun i => hb i z witt_subspace_eq_lem_2366]
  simpa using ((card_le_lem_176 mt).le.trans (Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => by
    simpa [← fun i => (hω _ (coreArithmeticDef_2492 i)).2 σ.symm] using congrArg (Int.cast : ℤ → ℂ) (this σ.symm))) :
      _ ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω (b i))) witt_subspace_eq_lem_2366

end PureShimura.BinaryPolynomial.A
