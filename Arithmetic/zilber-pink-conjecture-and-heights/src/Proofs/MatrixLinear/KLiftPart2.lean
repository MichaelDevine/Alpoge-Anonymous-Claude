import Proofs.LinearRecurrence.KCoreArithmeticNs90
import Proofs.LinearRecurrence.PolynomialRingsNs606LinearRecurrenceExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A.K
open Matrix PureShimura.L Module Polynomial
open PureShimura.PolynomialRingsNs606 (CoreArithmeticNs2466 wt abs_exists_lem matrix_linear_prop_lem_2132 PolynomialRingsNs1070 matrix_linear_eq_lem_3254 WittSubspaceNs20 IsSeparableNcardExistsPred IsLinearRecurrenceExistsPred58)
open Algebra (adjoin)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] {A M N : CoreArithmeticNs1920 n K} {V W I h_step_hyp_13098 : CoreArithmeticNs2466 n K} {a b c s h u v w x y z : IsPolynomialRingsEqPred490 n K}
  {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L)
theorem lift (G : ℤ → CoreArithmeticNs2466 n K) {l : ℤ} (e : ∀ k, l ≤ k → G k ≤ ⊥) (f : ∀ k, ∀ v ∈ G k, ad L K h *ᵥ v - (k : K) • v ∈ G (k + 1)) (k : ℤ) :
    G k ≤ CoreArithmeticNs4008 L h (k ≤ ·) := by
  obtain t | t := le_total l k
  · exact (e k t).trans bot_le
  induction k, t using Int.le_induction_down with
  | base => exact (e l le_rfl).trans bot_le
  | pred k _ ih =>
    intro v m
    obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := linear_recurrence_le_lem_38 ((CoreArithmeticNs4008 L h (k - 1 ≤ ·)).map (MatrixLinearNs2220 L h - ((k - 1 : ℤ) : K) • .id)) (fun i t w g =>
      ⟨((i : K) - (k - 1 : ℤ))⁻¹ • w, Submodule.smul_mem _ _ (submodule_mem_lem_198 (by omega) g), by
        rw [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, show MatrixLinearNs2220 L h w = _ from g, ← sub_smul,
          inv_smul_smul₀ (sub_ne_zero.2 (Int.cast_injective.ne (by omega)))]⟩)
      (ih (by simpa only [sub_add_cancel] using f _ v m))
    replace complexAnalyticDef_38 : ad L K h *ᵥ w - ((k - 1 : ℤ) : K) • w = _ := complexAnalyticDef_38
    rw [← sub_add_cancel v w]
    exact add_mem (submodule_mem_lem_198 le_rfl (by rw [mulVec_sub]; linear_combination (norm := module) -complexAnalyticDef_38)) abelianHeightsDef_260
omit [CharZero K] in
theorem matrix_linear_eq_lem_192 {k : ℤ} (m : v ∈ CoreArithmeticNs4008 L h (k ≤ ·)) : ad L K h *ᵥ v - (k : K) • v ∈ CoreArithmeticNs4008 L h (k + 1 ≤ ·) :=
  linear_recurrence_le_lem_38 ((CoreArithmeticNs4008 L h (k + 1 ≤ ·)).comap (MatrixLinearNs2220 L h - (k : K) • LinearMap.id (R := K) (M := IsPolynomialRingsEqPred490 n K))) (fun i t w g => by
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, show MatrixLinearNs2220 L h w = _ from g, ← sub_smul]
    obtain rfl | t := t.eq_or_lt
    exacts [by rw [sub_self, zero_smul]; exact zero_mem _, Submodule.smul_mem _ _ (submodule_mem_lem_198 t g)]) m
variable (L h) in
theorem artin_galois_iff_lem_64 : ∃ π ∈ adjoin K {ad L K h}, (∀ x ∈ CoreArithmeticNs4008 L h (0 ≤ ·), ad L K h *ᵥ π *ᵥ x = 0 ∧ x - π *ᵥ x ∈ CoreArithmeticNs4008 L h (· > 0)) ∧
    ∀ x y, ad L K h *ᵥ y = 0 → x - y ∈ CoreArithmeticNs4008 L h (· > 0) → π *ᵥ x = y := by
  obtain ⟨π, p1, p2⟩ := matrix_linear_iff_of_submodule_lem_24 L h (· = 0)
  refine ⟨π, p1, fun x m => ⟨linear_recurrence_eq_zero_lem_2 (fun _ => And.right) (p2 _ x m).1, linear_recurrence_iff_lem_40 (fun i t => by omega) (p2 _ x m).2⟩, fun x y e m => ?_⟩
  rw [← sub_add_cancel x y, mulVec_add, show π *ᵥ (x - y) = 0 from linear_recurrence_le_lem_38 ⊥ (fun i t => by omega) (p2 _ _ m).1, zero_add]
  exact (sub_eq_zero.1 (linear_recurrence_le_lem_38 ⊥ (fun i t => by omega) (p2 (· = 0) y (submodule_mem_lem_292 rfl e)).2)).symm
include matrix_eq_zero_lem_168
theorem matrix_linear_exists_lem_454 (i : CoreArithmeticNs90 L I) (d : PolynomialRingsNs64 (ad L K a)) (matrix_eq_lem_2602 : a ∈ I) (f : abs_exists_lem L h = ⊤) (m : a ∈ CoreArithmeticNs4008 L h (0 ≤ ·)) : ∃ h' ∈ I, abs_exists_lem L h' = ⊤ ∧
    ad L K h' *ᵥ a = 0 ∧ ∀ k, CoreArithmeticNs4008 L h (k ≤ ·) ⊓ I ≤ CoreArithmeticNs4008 L h' (k ≤ ·) := by
  obtain ⟨M, m1, log_sum_prod_exists_lem⟩ := d.prod_mem_of_submodule_lem_12
  have u : M *ᵥ ad L K a *ᵥ h ∈ CoreArithmeticNs4008 L h (1 ≤ ·) := artin_galois_exists_of_submodule_lem m1 (fun v => linear_recurrence_ne_zero_lem_42 (fun i j s t => by omega) m) _ (by
    rw [matrix_eq_lem_1910]; simpa using matrix_linear_eq_lem_192 m)
  obtain ⟨h', h1, h2⟩ := linear_recurrence_exists_lem_42 matrix_eq_zero_lem_168 i (h - M *ᵥ ad L K a *ᵥ h)
  have e : ∀ w ∈ I, ad L K h' *ᵥ w = ad L K (h - M *ᵥ ad L K a *ᵥ h) *ᵥ w := fun w t => by
    rw [eq_comm, ← sub_eq_zero, ← sub_mulVec, ← matrix_linear_eq_lem_7996, (h2 w t).2]
  obtain ⟨l, g⟩ := linear_recurrence_le_lem_82 (ad L K h).mulVecLin
  have k := lift (L := L) (h := h') (fun k => CoreArithmeticNs4008 L h (k ≤ ·) ⊓ I) (l := l) (fun k t => inf_le_left.trans
    (iSup₂_le fun j s => (g j (by omega)).le)) fun k v t => ⟨by
      rw [e v t.2, matrix_linear_eq_lem_7996, sub_mulVec, sub_right_comm]
      exact sub_mem (matrix_linear_eq_lem_192 t.1) (linear_recurrence_ne_zero_lem_42 (fun i j s t => by omega) u t.1), sub_mem (i _ v t.2) (I.smul_mem _ t.2)⟩
  refine ⟨h', h1, Submodule.eq_top_iff'.2 fun v => linear_recurrence_iff_lem_2.2 ?_, (e a matrix_eq_lem_2602).trans (linear_recurrence_eq_zero_lem_76 (log_sum_prod_exists_lem h).1), k⟩
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := linear_recurrence_exists_lem_42 matrix_eq_zero_lem_168 i v
  rw [← sub_add_cancel v w]
  exact add_mem (submodule_mem_lem_292 trivial (linear_recurrence_eq_zero_lem_76 (complexAnalyticDef_38 h' h1).2)) (linear_recurrence_iff_lem_40 (fun _ _ => trivial) (k (-l) ⟨linear_recurrence_le_lem_38 _ (fun j _ x s =>
    (le_or_gt (-l : ℤ) j).elim (fun t => submodule_mem_lem_198 t s) fun t => (g j (by omega)).le.trans bot_le (End.mem_eigenspace_iff.2 s))
    (linear_recurrence_mem_lem_88 f w), abelianHeightsDef_260⟩))
omit matrix_eq_zero_lem_168
theorem matrix_linear_eq_lem_13684 : IsSeparableNcardExistsPred := by
  rintro n L K _ _ _ I ⟨J, matrix_eq_zero_lem_168⟩ hI h_step_hyp_13098 lt a matrix_eq_lem_2602 s - sp IsMatrixLinearLePred76
  have i := submodule_iff_lem_182.1 hI.prop.2
  have d := linear_recurrence_exists_of_separable_lem sp
  have polynomial_rings_exists_of_coeff_lem_6 := linear_recurrence_exists_lem_106 matrix_eq_zero_lem_168 i d lt.le matrix_eq_lem_2602 IsMatrixLinearLePred76 (s a matrix_eq_lem_2602)
  have ta : ∀ t ∈ sumDef_210 L I a, ad L K a *ᵥ t = 0 := fun s m => linear_recurrence_eq_zero_lem_76 (linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 m.2 (matrix_linear_eq_zero_lem_986 a))
  have mvpoly_poly_eq_lem_1986 : ∀ x ∈ h_step_hyp_13098 ⊔ sumDef_210 L I a, ∀ y ∈ h_step_hyp_13098 ⊔ sumDef_210 L I a, ad L K x *ᵥ y ∈ h_step_hyp_13098 := fun x e' y f' => by
    obtain ⟨x, e, t, g, rfl⟩ := Submodule.mem_sup.1 e'
    obtain ⟨y, f, u, k, rfl⟩ := Submodule.mem_sup.1 f'
    rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 g.2 (ta u k), add_zero, matrix_eq_lem_1910 x u]
    exact add_mem (add_mem (s x e y f) (neg_mem (artin_galois_exists_of_submodule_lem k.2 (s a matrix_eq_lem_2602) x e))) (artin_galois_exists_of_submodule_lem g.2 (s a matrix_eq_lem_2602) y f)
  have l1 : h_step_hyp_13098 ≤ h_step_hyp_13098 ⊔ sumDef_210 L I a := le_sup_left
  have sqrtNormIntegralDef : sumDef_210 L I a ≤ h_step_hyp_13098 ⊔ sumDef_210 L I a := le_sup_right
  have core_arithmetic_le_lem_1308 : h_step_hyp_13098 ⊔ sumDef_210 L I a ≤ I := sup_le lt.le inf_le_left
  have core_arithmetic_le_lem_2090 : h_step_hyp_13098 ⊔ sumDef_210 L I a = h_step_hyp_13098 ⊔ Submodule.span K (matrix_linear_eq_lem_3254 L I a) := congrArg _ (Submodule.span_eq (sumDef_210 L I a)).symm
  generalize h_step_hyp_13098 ⊔ sumDef_210 L I a = H at polynomial_rings_exists_of_coeff_lem_6 mvpoly_poly_eq_lem_1986 l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090
  have polynomial_rings_eq_lem_4406 := fun x e y f => l1 (mvpoly_poly_eq_lem_1986 x e y f)
  obtain ⟨o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := submodule_iff_lem_82 (K := K) matrix_eq_zero_lem_168
  replace matrix_linear_le_lem_2040 : ∀ V z, z ∈ o V ↔ ∀ x ∈ V, absSumDef_12 L x z = 0 := matrix_linear_le_lem_2040
  have norm_sum_eq_lem_28 : ∀ w, (∀ x ∈ H, ad L K w *ᵥ x ∈ H) → ∀ x ∈ H ⊓ o H, ad L K w *ᵥ x ∈ H ⊓ o H := fun w e x f =>
    ⟨e x f.1, (matrix_linear_le_lem_2040 _ _).2 fun y g => neg_eq_zero.1 ((matrix_linear_eq_lem_1504 w y x).symm.trans ((matrix_linear_le_lem_2040 _ x).1 f.2 _ (e y g)))⟩
  obtain ⟨M, m1, log_sum_prod_exists_lem⟩ := d.prod_mem_of_submodule_lem_12
  have log_height_discr_finrank_exists_lem := fun x e => artin_galois_exists_of_submodule_lem m1 (polynomial_rings_eq_lem_4406 a (l1 matrix_eq_lem_2602)) x e
  have artin_galois_iff_lem_86 := fun x e => artin_galois_exists_of_submodule_lem m1 (norm_sum_eq_lem_28 a (polynomial_rings_eq_lem_4406 a (l1 matrix_eq_lem_2602))) x e
  have nz : ∀ w, (∀ x ∈ H, ad L K w *ᵥ x ∈ H) → ad L K a *ᵥ w = 0 → ∀ x ∈ H ⊓ o H ⊓ LinearMap.ker (MatrixLinearNs2220 L a),
      ad L K w *ᵥ x ∈ H ⊓ o H ⊓ LinearMap.ker (MatrixLinearNs2220 L a) := fun w e f x g => ⟨norm_sum_eq_lem_28 w e x g.1, show ad L K a *ᵥ ad L K w *ᵥ x = 0 by
    rw [matrix_linear_eq_lem_128, f, show ad L K a *ᵥ x = 0 from g.2, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero]⟩
  obtain ⟨h₀, h1, h2, h3⟩ := matrix_linear_eq_lem_11516 matrix_eq_zero_lem_168 (V := H ⊓ o H) (fun x e => norm_sum_eq_lem_28 x (polynomial_rings_eq_lem_4406 x e.1)) fun z e => matrix_linear_prop_lem_1802 matrix_eq_zero_lem_168 (polynomial_rings_eq_lem_4406 z e.1) fun w f => by
    have matrix_linear_iff_lem_906 : ad L K a *ᵥ w ∈ H := by rw [matrix_eq_lem_1910]; exact neg_mem (f a (l1 matrix_eq_lem_2602))
    have z0 := sub_mem e (artin_galois_iff_lem_86 _ (norm_sum_eq_lem_28 a (polynomial_rings_eq_lem_4406 a (l1 matrix_eq_lem_2602)) z e))
    have := matrix_linear_eq_zero_lem_392 (V := H ⊓ o H ⊓ LinearMap.ker (MatrixLinearNs2220 L a)) (fun x g => nz x (polynomial_rings_eq_lem_4406 x g.1.1) g.2) (fun x g => by
      obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := polynomial_rings_exists_of_coeff_lem_6 x g.1.1 g.2
      rwa [ncard_exists_lem_10 matrix_eq_zero_lem_168 i d t1 fun u k => by simpa [linear_recurrence_eq_lem_432 t, (matrix_linear_le_lem_2040 _ x).1 g.1.2 u (sqrtNormIntegralDef k)] using matrix_linear_le_lem_2088 u (sqrtNormIntegralDef k), sub_zero] at t2)
      (nz _ (fun x g => by rw [matrix_linear_eq_lem_7996, sub_mulVec]; exact sub_mem (f x g) (polynomial_rings_eq_lem_4406 _ (log_height_discr_finrank_exists_lem _ matrix_linear_iff_lem_906) x g)) (log_sum_prod_exists_lem w).1) ⟨z0, (log_sum_prod_exists_lem z).1⟩
    rw [map_sub (absSumDef_12 L), LinearMap.sub_apply, (matrix_linear_le_lem_2040 _ _).1 z0.2 _ (log_height_discr_finrank_exists_lem _ matrix_linear_iff_lem_906), sub_zero, map_sub, (log_sum_prod_exists_lem z).2, sub_eq_add_neg, ← matrix_linear_eq_lem_1504,
      (matrix_linear_le_lem_2040 _ _).1 (artin_galois_iff_lem_86 z e).2 _ matrix_linear_iff_lem_906, add_zero] at this
    exact this
  obtain ⟨h, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := matrix_linear_exists_lem_454 matrix_eq_zero_lem_168 i d (lt.le matrix_eq_lem_2602) h1 (h3 a (norm_sum_eq_lem_28 a (polynomial_rings_eq_lem_4406 a (l1 matrix_eq_lem_2602))))
  have hg : ∀ x ∈ H, x ∈ CoreArithmeticNs4008 L h (0 ≤ ·) := fun x e => artin_galois_eq_lem_10278 0 ⟨h3 x (norm_sum_eq_lem_28 x (polynomial_rings_eq_lem_4406 x e)), core_arithmetic_le_lem_1308 e⟩
  have polynomial_rings_eq_lem_3886 : ∀ x ∈ H ⊓ o H, x ∈ CoreArithmeticNs4008 L h (· > 0) := fun x e => artin_galois_eq_lem_10278 1 ⟨h2 e, core_arithmetic_le_lem_1308 e.1⟩
  obtain ⟨π, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := artin_galois_iff_lem_64 L h
  have matrix_linear_le_lem_512 := fun x e => p2 x (hg x e)
  have core_arithmetic_iff_lem_736 : ∀ x ∈ H, π *ᵥ x ∈ CoreArithmeticNs4008 L h (0 ≤ ·) := fun x e => submodule_mem_lem_292 le_rfl (matrix_linear_le_lem_512 x e).1
  have mvpolyPolyDef_720 : ∀ t ∈ sumDef_210 L I a, ad L K h *ᵥ t = 0 := fun t e => linear_recurrence_eq_zero_lem_76 (linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 e.2 (linear_recurrence_eq_zero_lem_76 coreArithmeticDef_2204))
  refine ⟨h, H.map π.mulVecLin, ⟨g1, g2, ?_, fun e => lt.not_ge fun x f => (polynomial_rings_le_lem_1078 h_step_hyp_13098).le ((matrix_linear_le_lem_2040 _ x).2 fun z g => ?_), ?_⟩,
    ⟨fun x e => Submodule.mem_sup.2 ⟨_, ⟨x, l1 e, rfl⟩, _, (matrix_linear_le_lem_512 x (l1 e)).2, add_sub_cancel _ _⟩, ?_⟩, ?_, sp,
    fun b => ⟨fun e => ⟨⟨b, sqrtNormIntegralDef e, core_arithmetic_ne_zero_lem_70 b b (mvpolyPolyDef_720 b e) (by rw [sub_self]; exact zero_mem _)⟩, ta b e⟩, ?_⟩,
    fun t e => linear_recurrence_mem_lem_62 matrix_eq_zero_lem_168 (d.convexMeasureDef_16 e.2) fun u f g => Submodule.subset_span ⟨⟨has_deriv_norm_le_of_abs_lem matrix_eq_zero_lem_168 i e.1 f, linear_recurrence_exists_lem_72 e.2 f⟩, g⟩⟩
  · rintro _ ⟨x, e, rfl⟩
    exact ⟨artin_galois_exists_of_submodule_lem p1 (i h) x (core_arithmetic_le_lem_1308 e), End.mem_eigenspace_iff.2 ((matrix_linear_le_lem_512 x e).1.trans (by simp))⟩
  · have ih : ∀ y ∈ I, y ∈ H := fun y k₀ => by
      obtain ⟨y, k, rfl⟩ := e.ge k₀
      obtain ⟨w, k', t⟩ := e.ge (core_arithmetic_le_lem_1308 k)
      rwa [mulVecLin_apply, core_arithmetic_ne_zero_lem_70 y y (by rw [← t]; exact (matrix_linear_le_lem_512 w k').1) (by rw [sub_self]; exact zero_mem _)]
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := linear_recurrence_exists_lem_42 matrix_eq_zero_lem_168 i z
    obtain rfl := linear_recurrence_eq_zero_lem_22 matrix_eq_zero_lem_168 i u1 fun y k => linear_recurrence_eq_zero_lem_76 (linear_recurrence_exists_lem_98 matrix_eq_zero_lem_168 i _ (i y u u1) fun w t => by
      have := (core_arithmetic_eq_lem_20322 _ (i y w t)).1
      rwa [map_sub, LinearMap.sub_apply, linear_recurrence_eq_lem_432, (matrix_linear_le_lem_2040 _ z).1 g _ (mvpoly_poly_eq_lem_1986 y (ih y k) w (ih w t)), zero_sub, ← matrix_linear_eq_lem_1504] at this)
    simpa using (core_arithmetic_eq_lem_20322 x f).1
  · rintro _ ⟨x, e, rfl⟩ _ ⟨y, f, rfl⟩
    refine ⟨_, polynomial_rings_eq_lem_4406 x e y f, core_arithmetic_ne_zero_lem_70 _ (ad L K (π *ᵥ x) *ᵥ π *ᵥ y) (by
      rw [matrix_linear_eq_lem_128, (matrix_linear_le_lem_512 x e).1, (matrix_linear_le_lem_512 y f).1, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero, add_zero]) ?_⟩
    rw [← sub_add_sub_cancel _ (ad L K (π *ᵥ x) *ᵥ y), ← sub_mulVec, ← matrix_linear_eq_lem_7996, ← mulVec_sub]
    exact add_mem (linear_recurrence_ne_zero_lem_42 (fun i j s t => by omega) (matrix_linear_le_lem_512 x e).2 (hg y f)) (linear_recurrence_ne_zero_lem_42 (fun i j s t => by omega) (core_arithmetic_iff_lem_736 x e) (matrix_linear_le_lem_512 y f).2)
  · rintro _ ⟨x, e, rfl⟩
    exact Submodule.mem_sup.2 ⟨x, core_arithmetic_le_lem_2090.le e, _, neg_mem (matrix_linear_le_lem_512 x e).2, by rw [neg_sub, add_sub_cancel]; rfl⟩
  · rintro _ ⟨x, e, rfl⟩ f
    refine core_arithmetic_ne_zero_lem_70 x 0 (mulVec_zero _) (by
      rw [sub_zero]
      refine polynomial_rings_eq_lem_3886 x ⟨e, (matrix_linear_le_lem_2040 _ x).2 fun y g => ?_⟩
      rw [← sub_add_cancel x (π *ᵥ x), map_add, linear_recurrence_eq_zero_lem_62 (fun i j s t => by omega) (hg y g) (matrix_linear_le_lem_512 x e).2, ← sub_add_cancel y (π *ᵥ y),
        map_add, LinearMap.add_apply, linear_recurrence_eq_zero_lem_62 (fun i j s t => by omega) (matrix_linear_le_lem_512 y g).2 (core_arithmetic_iff_lem_736 x e), zero_add, zero_add, linear_recurrence_eq_lem_432]
      exact f _ ⟨y, g, rfl⟩)
  · rintro ⟨⟨x, e, rfl⟩, f : ad L K a *ᵥ π *ᵥ x = 0⟩
    have x0 := sub_mem e (log_height_discr_finrank_exists_lem _ (polynomial_rings_eq_lem_4406 a (l1 matrix_eq_lem_2602) x e))
    obtain ⟨t, t1, -, matrix_linear_le_lem_2088⟩ := polynomial_rings_exists_of_coeff_lem_6 _ x0 (log_sum_prod_exists_lem x).1
    have complex_analytic_eq_lem_432 := fun v => linear_recurrence_ne_zero_lem_42 (r := (· > 0)) (q := (· > 0)) (y := v) (fun i j s t => by omega) (hg a (l1 matrix_eq_lem_2602))
    have := artin_galois_exists_of_submodule_lem m1 complex_analytic_eq_lem_432 _ (complex_analytic_eq_lem_432 _ (matrix_linear_le_lem_512 x e).2)
    rw [mulVec_sub (ad L K a), f, sub_zero] at this
    rwa [mulVecLin_apply, core_arithmetic_ne_zero_lem_70 x t (mvpolyPolyDef_720 t t1) (by
      rw [← sub_add_cancel (x - t) (M *ᵥ ad L K a *ᵥ x), sub_right_comm]
      exact add_mem (polynomial_rings_eq_lem_3886 _ ⟨sub_mem x0 (sqrtNormIntegralDef t1), (matrix_linear_le_lem_2040 _ _).2 matrix_linear_le_lem_2088⟩) this)]

theorem matrix_linear_eq_lem_7754 : PolynomialRingsNs606.IsLinearRecurrenceExistsPred18 := by
  rintro n L K _ _ _ I ⟨J, matrix_eq_zero_lem_168⟩ - h_step_hyp_13098 a matrix_eq_lem_2602 h V ⟨⟨-, -, v1, -, s⟩, ⟨le, -⟩, nd, sp, tor, -⟩ b m'
  obtain ⟨b, m, u, u1, rfl⟩ := Submodule.mem_sup.1 (le m')
  have s0 : CoreArithmeticNs1194 L (b + u) b := submodule_exists_lem_46 (submodule_mem_lem_198 le_rfl (End.mem_eigenspace_iff.1 (v1 m).2)) (by rwa [add_sub_cancel_left])
  have IsIntegralExistsPred := s a ((tor a).1 ⟨matrix_eq_lem_2602, Algebra.self_mem_adjoin_singleton K _⟩).1
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ := matrixDef_8 matrix_eq_zero_lem_168 (linear_recurrence_exists_of_separable_lem sp)
  obtain ⟨c, c1, c2, matrix_linear_eq_lem_12938⟩ := linear_recurrence_exists_lem_88 matrix_eq_zero_lem_168 b
  obtain ⟨t', r1, r2, matrix_linear_le_lem_238⟩ := matrixDef_8 matrix_eq_zero_lem_168 c2
  have IsNormLePred22 := artin_galois_exists_of_submodule_lem c1 (s b m)
  have IsCoreArithmeticLtPred24 := linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 c1 (matrix_linear_eq_zero_lem_986 b)
  have c0 := linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 r1 (matrix_linear_eq_zero_lem_986 c)
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := matrix_linear_exists_lem_22 s nd IsNormLePred22
  have matrixLinearDef_216 : IsNilpotent (ad L K (c - w)) := matrix_linear_prop_lem_1802 matrix_eq_zero_lem_168 (N := V) (fun x e => by rw [(complexAnalyticDef_38 x e).2]; exact zero_mem _) fun z e => by
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := matrix_linear_exists_lem_22 s nd e
    have := linear_recurrence_eq_zero_lem_96 (x := z - y) (by rw [mulVec_sub, (y2 b m).2, linear_recurrence_eq_zero_lem_76 (linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 c1 (linear_recurrence_eq_zero_lem_76 (y2 b m).2)), sub_self]) matrix_linear_eq_lem_12938
    rw [map_sub, (y2 b m).1, zero_sub, neg_eq_zero] at this
    show absSumDef_12 L z (c - w) = 0
    rw [← sub_add_cancel z y, map_add, LinearMap.add_apply, linear_recurrence_eq_lem_432 y, (complexAnalyticDef_38 y core_arithmetic_le_lem_1694).1, map_sub, this, (y2 w abelianHeightsDef_260).1, sub_self, add_zero]
  obtain ⟨o, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := submodule_iff_lem_82 (K := K) matrix_eq_zero_lem_168
  replace matrix_linear_le_lem_2040 : ∀ V z, z ∈ o V ↔ ∀ x ∈ V, absSumDef_12 L x z = 0 := matrix_linear_le_lem_2040
  obtain ⟨π, -, p2, -⟩ := artin_galois_iff_lem_64 L t'
  obtain ⟨x, ⟨x1, core_arithmetic_le_lem_5742⟩, y, ⟨-, y2⟩, rfl⟩ := Submodule.mem_sup.1 ((polynomial_rings_le_lem_1078 (V ⊓ CoreArithmeticNs4008 L t (0 ≤ ·) ⊔ V ⊓ CoreArithmeticNs4008 L t' (· > 0))).le ((matrix_linear_le_lem_2040 _ w).2
    fun z e => by
      obtain ⟨v, f, g⟩ := complex_analytic_exists_of_submodule_lem V nd z
      replace g : ∀ x ∈ V, absSumDef_12 L z x = absSumDef_12 L v x := fun x k => by rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]; exact g x k
      have k := fun x k k' => (g x k).symm.trans ((linear_recurrence_eq_lem_432 z x).trans ((matrix_linear_le_lem_2040 _ z).1 e x k'))
      have n1 := linear_recurrence_eq_zero_lem_30 (core_arithmetic_eq_of_tendsto_lem t2 nd (artin_galois_exists_of_submodule_lem t1 IsIntegralExistsPred) f fun x i j => k x i (Submodule.mem_sup_left ⟨i, linear_recurrence_iff_lem_40 (fun i j => by omega) j⟩))
      obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := p2 v (core_arithmetic_eq_of_tendsto_lem r2 nd (artin_galois_exists_of_submodule_lem r1 IsNormLePred22) f fun x i j =>
        k x i (Submodule.mem_sup_right ⟨i, linear_recurrence_iff_lem_40 (fun i j => by omega) j⟩))
      have := (complexAnalyticDef_38 v f).1
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at this
      rw [g w abelianHeightsDef_260, linear_recurrence_eq_lem_432, ← this, ← sub_add_cancel v (π *ᵥ v), map_add, linear_recurrence_eq_zero_lem_62 (p := (· = 0)) (fun i j s t => by omega) (submodule_mem_lem_292 rfl c0) core_arithmetic_exists_lem_182,
        linear_recurrence_eq_zero_lem_96 (matrix_linear_le_lem_238 _ witt_subspace_eq_lem_336) (linear_recurrence_iff_lem_28.2 ((submodule_exists_lem_46 (submodule_mem_lem_292 le_rfl witt_subspace_eq_lem_336) core_arithmetic_exists_lem_182).ad.symm.trans (linear_recurrence_iff_lem_28.1 n1))), add_zero]))
  obtain ⟨π, p1, p2, -⟩ := artin_galois_iff_lem_64 L t
  exact ⟨π *ᵥ x, (tor _).2 ⟨artin_galois_exists_of_submodule_lem p1 (artin_galois_exists_of_submodule_lem t1 IsIntegralExistsPred) x x1, matrix_linear_le_lem_2088 _ (p2 x core_arithmetic_le_lem_5742).1⟩, s0.trans ((linear_recurrence_eq_zero_lem_60 matrix_eq_zero_lem_168 IsCoreArithmeticLtPred24 matrix_linear_eq_lem_12938).trans
    ((submodule_exists_lem_46 (y := c - y) (submodule_mem_lem_292 le_rfl c0) (by rw [sub_sub_cancel_left]; exact neg_mem y2)).symm.trans ((linear_recurrence_eq_zero_lem_60 matrix_eq_zero_lem_168 (linear_recurrence_eq_zero_lem_76 (by
      rw [← sub_add_cancel (c - y) x, matrix_linear_eq_lem_7480, add_mulVec, matrix_linear_eq_zero_lem_986, sub_sub, add_comm y, (complexAnalyticDef_38 x x1).2, add_zero]))
      (by rwa [sub_sub, add_comm y])).trans (submodule_exists_lem_46 (submodule_mem_lem_292 le_rfl (p2 x core_arithmetic_le_lem_5742).1) (p2 x core_arithmetic_le_lem_5742).2))))⟩

end PureShimura.LT.A.K
