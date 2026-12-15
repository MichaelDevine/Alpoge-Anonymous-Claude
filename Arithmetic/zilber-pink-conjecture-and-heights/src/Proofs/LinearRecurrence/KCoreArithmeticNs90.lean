import Proofs.LinearRecurrence.KMatrixLinearNs2194

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A.K
open Matrix PureShimura.L Module Polynomial
open PureShimura.PolynomialRingsNs606 (CoreArithmeticNs2466 wt abs_exists_lem matrix_linear_prop_lem_2132 PolynomialRingsNs1070 matrix_linear_eq_lem_3254 WittSubspaceNs20 IsSeparableNcardExistsPred IsLinearRecurrenceExistsPred58)
open Algebra (adjoin)
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] {A M N : CoreArithmeticNs1920 n K} {V W I h_step_hyp_13098 : CoreArithmeticNs2466 n K} {a b c s h u v w x y z : IsPolynomialRingsEqPred490 n K}
  {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L)
variable (L I) in
def CoreArithmeticNs90 : Prop := ∀ x, ∀ y ∈ I, ad L K x *ᵥ y ∈ I
omit [CharZero K] in
theorem submodule_iff_lem_76 : x ∈ matrix_linear_prop_lem_2132 L V ↔ ∀ y ∈ V, ad L K x *ᵥ y ∈ V := by
  simp only [matrix_linear_prop_lem_2132, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, matrix_eq_lem_1910 x, neg_mem_iff]
omit [CharZero K] in
theorem submodule_iff_lem_182 : matrix_linear_prop_lem_2132 L I = ⊤ ↔ CoreArithmeticNs90 L I := Submodule.eq_top_iff'.trans (forall_congr' fun _ => submodule_iff_lem_76)
omit [CharZero K] in
theorem CoreArithmeticNs90.r (i : CoreArithmeticNs90 L I) (m : x ∈ I) (y : IsPolynomialRingsEqPred490 n K) : ad L K x *ᵥ y ∈ I := by rw [matrix_eq_lem_1910]; exact neg_mem (i y x m)
omit [CharZero K] in
theorem matrix_linear_exists_lem_22 (s : Lie.Sub L V) (nd : ∀ x ∈ V, (∀ y ∈ V, absSumDef_12 L x y = 0) → x = 0) (e : ∀ w ∈ V, ad L K z *ᵥ w ∈ V) :
    ∃ u ∈ V, ∀ w ∈ V, absSumDef_12 L (z - u) w = 0 ∧ ad L K (z - u) *ᵥ w = 0 := by
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := complex_analytic_exists_of_submodule_lem V nd z
  refine ⟨u, u1, fun w d => ⟨core_arithmetic_eq_lem_20322 w d, nd _ (by rw [matrix_linear_eq_lem_7996, sub_mulVec]; exact sub_mem (e w d) (s u u1 w d)) fun x f => ?_⟩⟩
  rw [matrix_eq_lem_1910, map_neg, LinearMap.neg_apply, matrix_linear_eq_lem_1504, neg_neg]
  exact core_arithmetic_eq_lem_20322 _ (s w d x f)
variable (L I a) in
def sumDef_210 : CoreArithmeticNs2466 n K := I ⊓ (adjoin K {ad L K a}).toSubmodule.comap (matrixDef_478 L K)
include matrix_eq_zero_lem_168
theorem core_arithmetic_eq_lem_10736 (d : PolynomialRingsNs64 A) (e : ∀ μ ν u v, A *ᵥ u = (μ : K) • u → A *ᵥ v = (ν : K) • v →
    M *ᵥ ad L K u *ᵥ v = ad L K (M *ᵥ u) *ᵥ v + ad L K u *ᵥ M *ᵥ v) : ∃ s, M = ad L K s :=
  matrix_linear_exists_of_matrix_lem_38 matrix_eq_zero_lem_168 (d (LinearMap.eqLocus (matrixDef_478 L K ∘ₗ M.mulVecLin) ((LinearMap.mulLeft K M - LinearMap.mulRight K M) ∘ₗ matrixDef_478 L K))
    fun μ u f => d.ext (M := ad L K (M *ᵥ u)) (N := M * ad L K u - ad L K u * M) fun ν v g => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e μ ν u v f g, add_sub_cancel_right])
theorem rep (d : PolynomialRingsNs64 (ad L K s)) (f : K →+ K) : ∃ t, MatrixLinearNs2194 (ad L K s) (ad L K t) f := by
  obtain ⟨M, -, k⟩ := linear_recurrence_exists_lem_100 (ad L K s) f
  obtain ⟨t, rfl⟩ := core_arithmetic_eq_lem_10736 matrix_eq_zero_lem_168 d (M := M) fun μ ν u v g g' => by
    rw [k (μ + ν) _ (by rw [matrix_linear_eq_lem_128, g, g', matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, add_smul]), k μ u g, k ν v g', matrix_linear_eq_zero_lem_1314, smul_mulVec,
      mulVec_smul, map_add, add_smul]
  exact ⟨t, k⟩
theorem linear_recurrence_exists_lem_68 (d : PolynomialRingsNs64 (ad L K s)) (φ : K →ₗ[ℚ] ℚ) :
    ∃ (k : ℤ) (t : IsPolynomialRingsEqPred490 n K), k ≠ 0 ∧ abs_exists_lem L t = ⊤ ∧ MatrixLinearNs2194 (ad L K s) (ad L K t) fun μ => k * φ μ := by
  have := (ad L K s).finite_spectrum.to_subtype
  obtain ⟨⟨k, linear_recurrence_eq_lem_476⟩, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun μ : spectrum K (ad L K s) => φ μ
  obtain ⟨t, f⟩ := rep matrix_eq_zero_lem_168 d (.mk' (fun μ => k * φ μ) fun _ _ => by rw [map_add, Rat.cast_add, mul_add])
  refine ⟨k, t, nonZeroDivisors.ne_zero linear_recurrence_eq_lem_476, Submodule.eq_top_iff'.2 (d _ fun μ v g => ?_), f⟩
  obtain rfl | v0 := eq_or_ne v 0
  · exact zero_mem _
  obtain ⟨i, e⟩ := e ⟨μ, combinatorics_graph_iff_lem_154.2 ⟨v, v0, g⟩⟩
  replace e : (i : ℚ) = k * φ μ := e.trans (zsmul_eq_mul _ _)
  exact linear_recurrence_iff_lem_2.2 (submodule_mem_lem_198 (i := i) trivial ((f μ v g).trans (congrArg (· • v) (show (k : K) * φ μ = i by exact_mod_cast e.symm))))
theorem linear_recurrence_eq_lem_400 {m : ℕ} (e : Basis (Fin m) K (IsPolynomialRingsEqPred490 n K)) (k : ∀ i, ad L K x *ᵥ e i = ad L K y *ᵥ e i) : x = y :=
  matrix_inj_exists_lem matrix_eq_zero_lem_168 (ext_iff_mulVec.2 (LinearMap.congr_fun (e.ext (f₁ := MatrixLinearNs2220 L x) (f₂ := MatrixLinearNs2220 L y) k)))
theorem artin_galois_eq_lem_9484 (d : PolynomialRingsNs64 (ad L K s)) (k : ∀ t, ad L K t ∈ adjoin K {ad L K s} → absSumDef_12 L s t = 0) : s = 0 := by
  obtain ⟨m, e, t, f⟩ := d.matrix_linear_eq_of_mvpoly_poly_lem
  refine linear_recurrence_eq_lem_400 matrix_eq_zero_lem_168 e fun i => ?_
  rw [f, (forall_dual_apply_eq_zero_iff ℚ (t i)).1 fun φ => ?_, sum_eq_zero_lem_176, zero_smul, zero_mulVec]
  obtain ⟨u, g⟩ := rep matrix_eq_zero_lem_168 d (.mk' (fun μ => φ μ) fun _ _ => by rw [map_add, Rat.cast_add])
  have := congrArg φ ((matrix_sum_iff_lem_8 e (t := fun i => φ (t i) • t i) fun i => by
    rw [← mulVec_mulVec, g _ _ (f i), mulVec_smul, f, smul_smul, Rat.smul_def]; rfl).symm.trans ((matrix_linear_eq_lem_12614 s u).symm.trans (k u (d.convex_measure_mem_lem_12 g))))
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at this
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 this i (Finset.mem_univ i))
theorem linear_recurrence_mem_lem_62 (d : PolynomialRingsNs64 (ad L K s)) (k : ∀ t, ad L K t ∈ adjoin K {ad L K s} → abs_exists_lem L t = ⊤ → t ∈ W) : s ∈ W := by
  obtain ⟨m, e, t, f⟩ := d.matrix_linear_eq_of_mvpoly_poly_lem
  let P : Submodule K (Fin m → K) := (W.map (LinearMap.pi fun i => (MatrixLinearNs2220 L).flip (e i))).comap
    (LinearMap.pi fun i => (LinearMap.proj i : (Fin m → K) →ₗ[K] K).smulRight (e i))
  obtain ⟨u, g, g'⟩ : t ∈ P := Submodule.span_le.2 (by rintro _ ⟨x, g, rfl⟩; exact g) ((matrix_linear_mem_of_submodule_lem_112
    (U := (P.restrictScalars ℚ).comap ((Algebra.linearMap ℚ K).compLeft _))).2 fun φ => by
      obtain ⟨l, u, convexMeasureDef_642, g, g'⟩ := linear_recurrence_exists_lem_68 matrix_eq_zero_lem_168 d φ
      exact ⟨(l : K)⁻¹ • u, W.smul_mem _ (k u (d.convex_measure_mem_lem_12 g') g), funext fun i => show ad L K _ *ᵥ e i = (φ (t i) : K) • e i by
        rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, g' _ _ (f i), smul_smul, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 convexMeasureDef_642)]⟩)
  rwa [linear_recurrence_eq_lem_400 matrix_eq_zero_lem_168 e fun i => (f i).trans (congrFun g' i).symm]
theorem matrixDef_8 (d : PolynomialRingsNs64 (ad L K s)) : ∃ t, ad L K t ∈ adjoin K {ad L K s} ∧ abs_exists_lem L t = ⊤ ∧ ∀ v, ad L K t *ᵥ v = 0 → ad L K s *ᵥ v = 0 := by
  have := ((ad L K s).finite_spectrum.diff (t := {0})).to_subtype
  obtain ⟨φ, e⟩ := exists_dual_forall_apply_ne_zero (K := ℚ) (fun μ : ↥(spectrum K (ad L K s) \ {0}) => μ.1) fun μ => μ.2.2
  obtain ⟨k, t, linear_recurrence_eq_lem_476, f, g⟩ := linear_recurrence_exists_lem_68 matrix_eq_zero_lem_168 d φ
  obtain ⟨M, -, l⟩ := linear_recurrence_exists_lem_100 (ad L K s) fun μ => μ / (k * φ μ)
  refine ⟨t, d.convex_measure_mem_lem_12 g, f, fun v o => ?_⟩
  rw [d.ext (M := ad L K s) (N := M * ad L K t) fun μ v o => ?_, ← mulVec_mulVec, o, mulVec_zero]
  rw [← mulVec_mulVec, g μ v o, mulVec_smul, l μ v o, o, smul_smul]
  obtain rfl | v0 := eq_or_ne v 0
  · simp
  obtain rfl | m0 := eq_or_ne μ 0
  · simp
  rw [mul_div_cancel₀ _ (mul_ne_zero (Int.cast_ne_zero.2 linear_recurrence_eq_lem_476) (Rat.cast_ne_zero.2 (e ⟨μ, combinatorics_graph_iff_lem_154.2 ⟨v, v0, o⟩, m0⟩)))]
theorem linear_recurrence_exists_lem_88 [IsAlgClosed K] (b : IsPolynomialRingsEqPred490 n K) : ∃ s, ad L K s ∈ adjoin K {ad L K b} ∧ PolynomialRingsNs64 (ad L K s) ∧ IsNilpotent (ad L K (b - s)) := by
  obtain ⟨S, s1, s2, l, witt_subspace_eq_lem_2272⟩ : ∃ S ∈ adjoin K {ad L K b}, PolynomialRingsNs64 S ∧ IsNilpotent (ad L K b - S) := by
    obtain ⟨u, -, t, t1, u1, t2, e⟩ := End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' (ad L K b))
    rw [Algebra.adjoin_singleton_eq_range_aeval] at t1
    obtain ⟨f, rfl⟩ := t1
    have k := aeval_algHom_apply toLinAlgEquiv' (ad L K b) f
    exact ⟨_, aeval_mem_adjoin_singleton K _, det_lt_of_prime_lem (k ▸ t2), (IsNilpotent.map_iff toLinAlgEquiv'.injective).1 (by
      rw [map_sub, ← k]; exact (sub_eq_of_eq_add e).symm ▸ u1)⟩
  obtain ⟨N, e⟩ : ∃ N, ad L K b = N + S := ⟨_, (sub_add_cancel _ S).symm⟩
  have c : Commute N S := by
    rw [eq_sub_of_add_eq e.symm]
    exact (Algebra.commute_of_mem_adjoin_singleton_of_commute s1 (.refl _)).sub_left (.refl S)
  rw [e, add_sub_cancel_right] at witt_subspace_eq_lem_2272
  have deriv_norm_integral_le_lem : ∀ (μ : K) v, S *ᵥ v = μ • v → S *ᵥ N *ᵥ v = μ • N *ᵥ v := fun μ v f => by
    rw [mulVec_mulVec, ← c.eq, ← mulVec_mulVec, f, mulVec_smul]
  have k : ∀ (μ ν : K) (i j : ℕ) u v, S *ᵥ u = μ • u → S *ᵥ v = ν • v → N ^ i *ᵥ u = 0 → N ^ j *ᵥ v = 0 →
      (S - (μ + ν) • 1) *ᵥ ad L K u *ᵥ v = 0 := fun μ ν i => by
    obtain ⟨M, m1, log_sum_prod_exists_lem⟩ := s2.core_arithmetic_eq_lem_90 (μ + ν)
    have un := mulVec_injective_iff_isUnit.2 ((Algebra.commute_of_mem_adjoin_singleton_of_commute m1 c).symm.isNilpotent_mul_left
      ⟨l, witt_subspace_eq_lem_2272⟩).isUnit_one_add
    have mkPlacedTensor := (c.sub_right ((Commute.one_right N).smul_right (μ + ν))).eq
    induction i with
    | zero => exact fun j u v _ _ f _ => by rw [← one_mulVec u, ← pow_zero N, f, sum_eq_zero_lem_176, zero_mulVec, mulVec_zero]
    | succ i ih =>
      intro j u
      induction j with
      | zero => exact fun v _ _ _ f => by rw [← one_mulVec v, ← pow_zero N, f, mulVec_zero, mulVec_zero]
      | succ j ih' =>
        intro v f g f' g'
        have t := matrix_linear_eq_lem_128 (L := L) b u v
        rw [e, add_mulVec, add_mulVec, add_mulVec, f, g, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul] at t
        have t' : (S - (μ + ν) • 1) *ᵥ ad L K u *ᵥ v + N *ᵥ ad L K u *ᵥ v = ad L K (N *ᵥ u) *ᵥ v + ad L K u *ᵥ N *ᵥ v := by
          rw [sub_mulVec, smul_mulVec, one_mulVec]; linear_combination (norm := module) t
        refine un ?_
        rw [add_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_mulVec _ N, mkPlacedTensor, ← mulVec_mulVec, ← log_sum_prod_exists_lem, ← mulVec_add, ← mulVec_add, t',
          mulVec_add, ih _ _ v (deriv_norm_integral_le_lem μ u f) g (by rwa [mulVec_mulVec, ← pow_succ]) g',
          ih' _ f (deriv_norm_integral_le_lem ν v g) f' (by rwa [mulVec_mulVec, ← pow_succ]), add_zero, mulVec_zero, mulVec_zero]
  obtain ⟨s, rfl⟩ := core_arithmetic_eq_lem_10736 matrix_eq_zero_lem_168 s2 (M := S) fun μ ν u v f g => by
    have := k μ ν l l u v f g (by rw [witt_subspace_eq_lem_2272, zero_mulVec]) (by rw [witt_subspace_eq_lem_2272, zero_mulVec])
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this
    rw [this, f, g, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, add_smul]
  exact ⟨s, s1, s2, l, by rw [matrix_linear_eq_lem_7996, e, add_sub_cancel_right, witt_subspace_eq_lem_2272]⟩

variable (i : CoreArithmeticNs90 L I)
include i
theorem linear_recurrence_eq_zero_lem_22 (m : w ∈ I) (e : ∀ y ∈ I, ad L K w *ᵥ y = 0) : w = 0 := linear_recurrence_eq_zero_lem_42 matrix_eq_zero_lem_168 fun z => (matrix_linear_eq_lem_12614 w z).trans
  (isNilpotent_trace_of_isNilpotent ⟨2, ext_iff_mulVec.2 fun v => by
    rw [sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e _ (i z _ (i.r m _)), zero_mulVec]⟩).eq_zero
theorem linear_recurrence_exists_lem_98 : ∀ w ∈ I, (∀ y ∈ I, absSumDef_12 L w y = 0) → w = 0 := fun _ m e => linear_recurrence_eq_zero_lem_22 matrix_eq_zero_lem_168 i m fun y f => linear_recurrence_eq_zero_lem_76 (linear_recurrence_eq_zero_lem_42 matrix_eq_zero_lem_168 fun z => by
  rw [matrix_linear_eq_lem_1504, e _ (i.r f z), neg_zero])
theorem linear_recurrence_exists_lem_42 (z : IsPolynomialRingsEqPred490 n K) : ∃ u ∈ I, ∀ w ∈ I, absSumDef_12 L (z - u) w = 0 ∧ ad L K (z - u) *ᵥ w = 0 :=
  matrix_linear_exists_lem_22 (fun x _ => i x) (linear_recurrence_exists_lem_98 matrix_eq_zero_lem_168 i) (i z)
theorem has_deriv_norm_le_of_abs_lem (m : b ∈ I) (e : ad L K s ∈ adjoin K {ad L K b}) : s ∈ I := by
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := linear_recurrence_exists_lem_42 matrix_eq_zero_lem_168 i s
  rwa [sub_eq_zero.1 (matrix_linear_eq_zero_lem_210 matrix_eq_zero_lem_168 (x := s - u) (ext_iff_mulVec.2 fun y => ?_))]
  obtain ⟨v, v1, v2⟩ := linear_recurrence_exists_lem_42 matrix_eq_zero_lem_168 i y
  rw [← sub_add_cancel y v, zero_mulVec, mulVec_add, (core_arithmetic_eq_lem_20322 v v1).2, matrix_linear_eq_lem_7996, sub_mulVec, linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 e (linear_recurrence_eq_zero_lem_76 (v2 b m).2),
    linear_recurrence_eq_zero_lem_76 (v2 u u1).2, sub_self, add_zero]
variable (d : PolynomialRingsNs64 (ad L K a))
include d
theorem ncard_exists_lem_10 (m : s ∈ sumDef_210 L I a) (e : ∀ t ∈ sumDef_210 L I a, absSumDef_12 L s t = 0) : s = 0 :=
  artin_galois_eq_lem_9484 matrix_eq_zero_lem_168 (d.convexMeasureDef_16 m.2) fun t f => e t ⟨has_deriv_norm_le_of_abs_lem matrix_eq_zero_lem_168 i m.1 f, linear_recurrence_exists_lem_72 m.2 f⟩
variable [IsAlgClosed K] (le : h_step_hyp_13098 ≤ I) (matrix_eq_lem_2602 : a ∈ h_step_hyp_13098)
  (IsMatrixLinearLePred76 : ∀ b ∈ h_step_hyp_13098, (spectrum K (ad L K b)).ncard ≤ (spectrum K (ad L K a)).ncard)
include le matrix_eq_lem_2602 IsMatrixLinearLePred76
theorem matrix_linear_prop_of_matrix_lem (m : b ∈ h_step_hyp_13098) (e : ad L K a *ᵥ b = 0) : ∃ s ∈ sumDef_210 L I a, IsNilpotent (ad L K (b - s)) := by
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := linear_recurrence_exists_lem_88 matrix_eq_zero_lem_168 b
  refine ⟨s, ⟨has_deriv_norm_le_of_abs_lem matrix_eq_zero_lem_168 i (le m) s1, ?_⟩, witt_subspace_eq_lem_2272⟩
  have polynomialRingsDef_692 := linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 s1 (linear_recurrence_eq_zero_lem_76 e)
  have st : ∀ μ : K, ∀ v ∈ End.eigenspace (ad L K a).mulVecLin μ, ad L K s *ᵥ v ∈ End.eigenspace (ad L K a).mulVecLin μ :=
    fun μ v f => End.mem_eigenspace_iff.2 (show ad L K a *ᵥ _ = _ by
      rw [matrix_linear_eq_lem_128, linear_recurrence_eq_zero_lem_76 polynomialRingsDef_692, sum_eq_zero_lem_176, zero_mulVec, zero_add, show ad L K a *ᵥ v = _ from End.mem_eigenspace_iff.1 f, mulVec_smul])
  let P := {q : K × K | ∃ v, v ≠ 0 ∧ ad L K a *ᵥ v = q.1 • v ∧ ad L K s *ᵥ v = q.2 • v}
  have artin_galois_mem_lem_526 : P.Finite := ((ad L K a).finite_spectrum.prod (ad L K s).finite_spectrum).subset fun q ⟨v, f, g⟩ =>
    ⟨combinatorics_graph_iff_lem_154.2 ⟨v, f, g.1⟩, combinatorics_graph_iff_lem_154.2 ⟨v, f, g.2⟩⟩
  obtain ⟨τ, t⟩ := (artin_galois_mem_lem_526.image2 (fun q r => (r.1 - q.1) / (q.2 - r.2)) artin_galois_mem_lem_526).infinite_compl.nonempty
  have matrix_linear_le_lem_2338 := (linear_recurrence_eq_zero_lem_60 matrix_eq_zero_lem_168 (x := a + τ • s) (y := a + τ • b) (by
    simp only [matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, matrix_linear_eq_zero_lem_986, e, polynomialRingsDef_692, linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 s1 (matrix_linear_eq_zero_lem_986 b), smul_zero,
      add_zero]) (by rw [add_sub_add_left_eq_sub, ← smul_sub, matrix_linear_eq_zero_lem_1314]; exact witt_subspace_eq_lem_2272.smul τ)).ad
  have inj : Set.InjOn Prod.fst P := Set.injOn_of_ncard_image_eq ((Set.ncard_image_le artin_galois_mem_lem_526).antisymm ((Set.ncard_le_ncard_of_injOn
    (fun q => q.1 + τ * q.2) (t := spectrum K (ad L K (a + τ • b))) (fun q f => by
      obtain ⟨v, f, g⟩ := f
      rw [mem_spectrum_iff_isRoot_charpoly, matrix_linear_le_lem_2338, ← mem_spectrum_iff_isRoot_charpoly]
      exact combinatorics_graph_iff_lem_154.2 ⟨v, f, by rw [matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, add_mulVec, smul_mulVec, g.1, g.2, add_smul, mul_smul]⟩) (fun q f r g o => by
      have : q.2 = r.2 := by_contra fun z => t ⟨q, f, r, g, (div_eq_iff (sub_ne_zero.2 z)).2 (by linear_combination -o)⟩
      exact Prod.ext (by linear_combination o - τ * this) this) (finite_spectrum _)).trans ((IsMatrixLinearLePred76 _ (add_mem matrix_eq_lem_2602 (h_step_hyp_13098.smul_mem τ m))).trans
    (Set.ncard_le_ncard (fun μ f => by
      obtain ⟨w, polynomial_rings_lt_lem_158, f⟩ := combinatorics_graph_iff_lem_154.1 f
      obtain ⟨v, g, v0, ν, g'⟩ := linear_recurrence_eq_lem_468 (st μ) (End.mem_eigenspace_iff.2 f) polynomial_rings_lt_lem_158
      exact ⟨(μ, ν), ⟨v, v0, End.mem_eigenspace_iff.1 g, g'⟩, rfl⟩) (artin_galois_mem_lem_526.image _))))) artin_galois_mem_lem_526
  refine d.convex_measure_mem_lem_12 (ψ := fun μ => (Function.invFunOn Prod.fst P μ).2) fun μ v f => ?_
  show ad L K s *ᵥ v = (Function.invFunOn Prod.fst P μ).2 • v
  generalize hν : (Function.invFunOn Prod.fst P μ).2 = ν
  have T : ∀ v, (ad L K s - ν • 1) *ᵥ v = ad L K s *ᵥ v - ν • v := fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec]
  refine sub_eq_zero.1 ((T v).symm.trans (by_contra fun z => ?_))
  obtain ⟨_, ⟨u, u1, rfl⟩, u0, ν', g⟩ := linear_recurrence_eq_lem_468 (A := ad L K s) (W := (End.eigenspace (ad L K a).mulVecLin μ).map
    (ad L K s - ν • 1).mulVecLin) (by
      rintro _ ⟨u, g, rfl⟩
      exact ⟨_, st μ u g, by rw [mulVecLin_apply, mulVecLin_apply, T, T, mulVec_sub, mulVec_smul]⟩) ⟨v, End.mem_eigenspace_iff.2 f, rfl⟩ z
  rw [mulVecLin_apply] at u0 g
  obtain rfl : ν = ν' := hν.symm.trans (congrArg Prod.snd (inj.leftInvOn_invFunOn (x := (μ, ν')) ⟨_, u0,
    by rw [T]; exact End.mem_eigenspace_iff.1 (sub_mem (st μ u u1) (Submodule.smul_mem _ _ u1)), g⟩))
  obtain ⟨M, -, k⟩ := s2.core_arithmetic_eq_lem_90 ν
  exact u0 (by rw [← k, T, g, sub_self, mulVec_zero])
theorem linear_recurrence_exists_lem_106 (st : ∀ y ∈ h_step_hyp_13098, ad L K a *ᵥ y ∈ h_step_hyp_13098) : ∀ b ∈ h_step_hyp_13098 ⊔ sumDef_210 L I a, ad L K a *ᵥ b = 0 → ∃ s ∈ sumDef_210 L I a,
    IsNilpotent (ad L K (b - s)) ∧ ∀ y ∈ h_step_hyp_13098 ⊔ sumDef_210 L I a, absSumDef_12 L y (b - s) = 0 := by
  have ta : ∀ s ∈ sumDef_210 L I a, ad L K a *ᵥ s = 0 := fun s m => linear_recurrence_eq_zero_lem_76 (linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 m.2 (matrix_linear_eq_zero_lem_986 a))
  have c1 : ∀ b ∈ h_step_hyp_13098 ⊔ sumDef_210 L I a, ad L K a *ᵥ b = 0 → ∃ s ∈ sumDef_210 L I a, (b - s ∈ h_step_hyp_13098 ⊔ sumDef_210 L I a ∧ ad L K a *ᵥ (b - s) = 0) ∧
      IsNilpotent (ad L K (b - s)) := fun b m e => by
    obtain ⟨u, f, t, g, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨s, s1, s2⟩ := matrix_linear_prop_of_matrix_lem matrix_eq_zero_lem_168 i d le matrix_eq_lem_2602 IsMatrixLinearLePred76 f (by rwa [mulVec_add, ta t g, add_zero] at e)
    exact ⟨s + t, add_mem s1 g, ⟨sub_mem m (Submodule.mem_sup_right (add_mem s1 g)), by rw [mulVec_sub, e, ta _ (add_mem s1 g),
      sub_self]⟩, by rwa [add_sub_add_right_eq_sub]⟩
  have c2 : ∀ x, ad L K a *ᵥ x = 0 → IsNilpotent (ad L K x) → ∀ t ∈ sumDef_210 L I a, absSumDef_12 L t x = 0 := fun x e k t m =>
    linear_recurrence_eq_zero_lem_96 (linear_recurrence_exists_lem_12 matrix_eq_zero_lem_168 m.2 e) k
  intro b m e
  obtain ⟨s, s1, ⟨s2, witt_subspace_eq_lem_2272⟩, witt_subspace_eq_lem_3180⟩ := c1 b m e
  refine ⟨s, s1, witt_subspace_eq_lem_3180, fun y f => ?_⟩
  generalize b - s = x at *
  obtain ⟨M, m1, log_sum_prod_exists_lem⟩ := d.prod_mem_of_submodule_lem_12
  have st' : ∀ y ∈ h_step_hyp_13098 ⊔ sumDef_210 L I a, ad L K a *ᵥ y ∈ h_step_hyp_13098 ⊔ sumDef_210 L I a := fun y f' => by
    obtain ⟨u, f, t, g, rfl⟩ := Submodule.mem_sup.1 f'
    rw [mulVec_add, ta t g, add_zero]; exact Submodule.mem_sup_left (st u f)
  obtain ⟨t, t1, ⟨t2, matrix_linear_le_lem_2088⟩, matrix_linear_lt_lem_352⟩ := c1 _ (sub_mem f (artin_galois_exists_of_submodule_lem m1 st' _ (st' y f))) (log_sum_prod_exists_lem y).1
  rw [← sub_add_cancel y (M *ᵥ ad L K a *ᵥ y), ← sub_add_cancel (y - _) t]
  generalize y - M *ᵥ ad L K a *ᵥ y - t = z at *
  obtain ⟨u, u1, ⟨-, wittMvpolyPolyDef_84⟩, u4⟩ := c1 _ (add_mem t2 s2) (by rw [mulVec_add, matrix_linear_le_lem_2088, witt_subspace_eq_lem_2272, add_zero])
  obtain rfl := ncard_exists_lem_10 matrix_eq_zero_lem_168 i d u1 fun v g => by
    have := c2 _ wittMvpolyPolyDef_84 u4 v g
    rwa [map_sub, map_add, c2 z matrix_linear_le_lem_2088 matrix_linear_lt_lem_352 v g, c2 x witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 v g, add_zero, zero_sub, neg_eq_zero, linear_recurrence_eq_lem_432] at this
  have := linear_recurrence_eq_zero_lem_96 (matrix_linear_eq_zero_lem_986 _) u4
  simp only [sub_zero, map_add, LinearMap.add_apply, linear_recurrence_eq_zero_lem_96 (matrix_linear_eq_zero_lem_986 _) matrix_linear_lt_lem_352, linear_recurrence_eq_zero_lem_96 (matrix_linear_eq_zero_lem_986 _) witt_subspace_eq_lem_3180, linear_recurrence_eq_lem_432 x z, (log_sum_prod_exists_lem y).2, matrix_linear_eq_lem_1504, witt_subspace_eq_lem_2272,
    c2 x witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 t t1, map_zero] at this ⊢
  linear_combination this / 2

end PureShimura.LT.A.K
