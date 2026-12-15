import Mathlib
import Proofs.MatrixLinear.ConvexMeasureNs2090MatrixLinearIff

set_option autoImplicit false

namespace CoreArithmeticNs1418.ConvexMeasureNs2090

open MatrixLinearNs610.K MatrixLinearNs610.K.CoreArithmeticNs1292 MatrixLinearNs610.K.CombinatoricsGraphNs926 MatrixLinearNs610.K.MatrixLinearNs2240 MatrixLinearNs610.K.CoreArithmeticNs2598 MatrixLinearNs610.K.MatrixLinearNs2344 Set Module Function Filter Topology
open MatrixLinearNs2726 (CoreArithmeticNs2252 W pull CoreArithmeticNs3798)

section
variable {X V Λ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Λ]

theorem card_frequently_of_finrank_lem (hd : finrank ℝ X = finrank ℝ V) {Φ : X → V} (h : ContDiff ℝ 1 Φ) {D : Set X} (h_step_hyp_41280 : IsOpen D)
    (core_arithmetic_lt_lem_528 : Dense D) (Z : Finset X) {y : V} (IsConvexMeasureExistsPred82 : ∀ x ∈ Z, x ∈ MatrixLinearNs2330 univ Φ ∧ Φ x = y) {O : Set X} (h_step_hyp_61580 : IsOpen O)
    (hO : ∀ x ∈ Z, x ∈ O) : ∃ᶠ v in 𝓝 y, v ∈ IsClosedSchemeExistsPred (O ∩ D) Φ Z.card := by
  classical
  induction Z using Finset.induction_on generalizing O with
  | empty => exact Frequently.of_forall fun v => ⟨∅, le_rfl, by simp⟩
  | insert x Z hx ih =>
    obtain ⟨A, B, h_step_hyp_42044, h_step_hyp_28960, hA, hB, sum_eq_lem_1946⟩ := SeparatedNhds.of_singleton_finset hx
    have m := IsConvexMeasureExistsPred82 x (Finset.mem_insert_self x Z)
    have e : IsClosedSchemeExistsPred (O ∩ A) Φ 1 ∈ 𝓝 y := (convex_measure_eq_of_finrank_lem hd (h_step_hyp_61580.inter h_step_hyp_42044) h.contDiffOn).mem_nhds ⟨{x}, le_rfl, fun z hz =>
      Finset.mem_singleton.1 hz ▸ ⟨⟨⟨hO x (Finset.mem_insert_self x Z), hA rfl⟩, m.1.2⟩, m.2⟩⟩
    refine frequently_iff.2 fun {T} hT => ?_
    obtain ⟨v, ⟨v1, Y, core_arithmetic_le_lem_1694, y2⟩, v2⟩ := frequently_iff.1 (ih (fun z hz => IsConvexMeasureExistsPred82 z (Finset.mem_insert_of_mem hz)) (h_step_hyp_61580.inter h_step_hyp_28960)
      fun z hz => ⟨hO z (Finset.mem_insert_of_mem hz), hB hz⟩) (inter_mem (interior_mem_nhds.2 hT) e)
    obtain ⟨z, hz⟩ := Finset.card_pos.1 core_arithmetic_le_lem_1694
    obtain ⟨w, ⟨abelianHeightsDef_260, complexAnalyticDef_38, Y', complexAnalyticDef_128, complexAnalyticDef_66⟩, h_le_hyp_11112⟩ := core_arithmetic_lt_lem_528.inter_open_nonempty _ ((finrank_cont_deriv_eq_lem hd (h_step_hyp_61580.inter h_step_hyp_42044) h.contDiffOn).1.inter
      (((isOpen_interior (s := T)).inter (convex_measure_eq_of_finrank_lem (N := Z.card) hd ((h_step_hyp_61580.inter h_step_hyp_28960).inter h_step_hyp_41280) h.contDiffOn)).preimage h.continuous))
      ⟨z, (y2 z hz).1, by rw [mem_preimage, (y2 z hz).2]; exact ⟨v1, v2⟩⟩
    refine ⟨Φ w, interior_subset complexAnalyticDef_38, insert w Y', ?_, Finset.forall_mem_insert _ _ _ |>.2
      ⟨⟨⟨⟨abelianHeightsDef_260.1.1, h_le_hyp_11112⟩, abelianHeightsDef_260.2⟩, rfl⟩, fun u hu => ⟨⟨⟨(complexAnalyticDef_66 u hu).1.1.1.1, (complexAnalyticDef_66 u hu).1.1.2⟩, (complexAnalyticDef_66 u hu).1.2⟩, (complexAnalyticDef_66 u hu).2⟩⟩⟩
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem fun hw =>
      disjoint_left.1 sum_eq_lem_1946 abelianHeightsDef_260.1.2 (complexAnalyticDef_66 w hw).1.1.1.2]
    exact Nat.succ_le_succ complexAnalyticDef_128

theorem combinatorics_graph_le_of_finrank_diff_lem {C : CoreArithmeticNs812 X} {d B N : ℕ} (hC : Smooth2 C) (hU : C.U = univ) (hB : MatrixLinearNs2450 (C.ext Λ) d B)
    (hd : finrank ℝ X = finrank ℝ V) {r : X → Λ} (hr : Differentiable ℝ r) {p : X × Λ → Λ} (pp : IsCoreArithmeticEqPred2632 (C.ext Λ) d p)
    (p0 : ∀ x, p (x, r x) = 0) {F : X × Λ → V} (polynomial_rings_eq_lem_4284 : IsCoreArithmeticEqPred2632 (C.ext Λ) d F) {D : Set X} {y : V}
    (hD : ∀ x ∈ D, ∀ τ, HasDerivAt (fun t : ℝ => p (x, r x + t • τ)) 0 0 → τ = 0)
    (hy : y ∈ IsClosedSchemeExistsPred D (fun x => F (x, r x)) N) : N ≤ B := by
  classical
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hy
  have m : ∀ q, q ∈ (C.ext Λ).U := fun q => ⟨hU ▸ trivial, trivial⟩
  refine (matrix_linear_mem_lem_1776.trans (Finset.card_image_of_injective Z (f := fun x => (x, r x)) fun _ _ e => congrArg Prod.fst e).ge).trans
    (hB _ (fun q => (F q - y, p q)) (core_arithmetic_eq_lem_16082 (fun l => .congr (fun q _ => (map_sub l _ _).trans (sub_eq_add_neg _ _))
      (.add (polynomial_rings_eq_lem_4284 l) (.mono d.zero_le (.const (-l y))))) pp) _ fun q hq => ?_)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
  have polynomial_rings_eq_lem_3844 := (diff_prop_lem_26 matrix_linear_eq_lem_2720 (abs_eq_lem_1166 hC) polynomial_rings_eq_lem_4284 (m (x, r x))).hasFDerivAt
  have dp := (diff_prop_lem_26 matrix_linear_eq_lem_2720 (abs_eq_lem_1166 hC) pp (m (x, r x))).hasFDerivAt
  have IsConvexMeasureLePred102 := (hasFDerivAt_id x).prodMk (hr x).hasFDerivAt
  refine ⟨m _, Prod.ext (sub_eq_zero.2 (matrix_linear_ne_zero_lem_38 x hx).2) (p0 x), finrank_bij_eq_of_inj_lem (by simp [hd]) ?_⟩
  rw [((polynomial_rings_eq_lem_3844.sub_const y).prodMk dp).fderiv, injective_iff_map_eq_zero]
  intro ζ e
  have e1 : fderiv ℝ p (x, r x) (ζ.1, fderiv ℝ r x ζ.1) = 0 := DFunLike.congr_fun ((dp.comp x IsConvexMeasureLePred102).unique
    ((hasFDerivAt_const 0 x).congr_of_eventuallyEq (Eventually.of_forall p0))) ζ.1
  have e2 := sub_eq_zero.1 (hD x (matrix_linear_ne_zero_lem_38 x hx).1.1 (ζ.2 - fderiv ℝ r x ζ.1) ((dp.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 x).prodMk (((hasDerivAt_id 0).smul_const _).const_add (r x))) (by simp)).congr_deriv (by
      rw [show ((0 : X), (1 : ℝ) • (ζ.2 - fderiv ℝ r x ζ.1)) = ζ - (ζ.1, fderiv ℝ r x ζ.1) from Prod.ext (by simp) (by simp),
        map_sub, e1, sub_zero]
      exact congrArg Prod.snd e)))
  have matrix_linear_eq_lem_9940 : ζ.1 = 0 := (injective_iff_map_eq_zero _).1 (matrix_linear_ne_zero_lem_38 x hx).1.2 _ (by
    rw [HasFDerivAt.fderiv (f := fun x => F (x, r x)) (polynomial_rings_eq_lem_3844.comp x IsConvexMeasureLePred102)]
    exact (congrArg (fderiv ℝ F (x, r x)) (show (ζ.1, fderiv ℝ r x ζ.1) = ζ from Prod.ext rfl e2.symm)).trans
      (congrArg Prod.fst e))
  exact Prod.ext matrix_linear_eq_lem_9940 (e2.trans (by rw [matrix_linear_eq_lem_9940, map_zero]; rfl))

omit [FiniteDimensional ℝ Λ] in
theorem combinatorics_graph_eq_lem_5486 {I κ ν : Type} [Fintype I] [Fintype κ] {n S : ℕ} {L L' : List (CoreArithmeticNs2252 I)} {φ : ν → polynomialRingsDef_1176 I} (hE : Ext L φ L')
    (hL : ∀ f ∈ L, CoreArithmeticNs3798 f) (hφ : ∀ a, IsPolynomialRingsEqPred1404 (φ a)) (e : Fin n × I ↪ κ) (r : (κ → ℝ) → Λ)
    (hr : ∀ i a, ∃ l : Λ →L[ℝ] ℂ, ∀ x, φ a (x ∘ fun j => e (i, j)) = l (r x)) {H : κ → CoreArithmeticNs2252 κ} {P : Finset (κ → ℝ)}
    (hH : ∀ i, H i ∈ W (core_arithmetic_eq_of_prime_lem_4 e L') ^ S) (hP : ∀ p ∈ P, (∀ i, H i p = 0) ∧ MatrixLinearNs2726.MatrixLinearNs2330 H p) :
    ∃ F : (κ → ℝ) × Λ → κ → ℝ, IsCoreArithmeticEqPred2632 ((absDef_460 (core_arithmetic_eq_of_prime_lem_4 e L)).ext Λ) S F ∧ ContDiff ℝ 1 (fun x => F (x, r x)) ∧
      ∀ x ∈ P, x ∈ MatrixLinearNs2330 univ (fun x => F (x, r x)) ∧ F (x, r x) = 0 := by
  have matrix_linear_le_lem_2338 := abs_mem_lem_68 (matrix_linear_mem_lem_2400 e (L := L') fun f hf k => by
    rcases hE f hf with u | ⟨a, rfl | rfl⟩
    exacts [hL f u k, Complex.reCLM.contDiff.comp (hφ a k), Complex.imCLM.contDiff.comp (hφ a k)])
  have h_step_hyp_51980 := fun i => matrix_linear_mem_lem_756 S _ (hH i)
  obtain ⟨F, f1, f2⟩ := combinatorics_graph_exists_lem_116 (C := (absDef_460 (core_arithmetic_eq_of_prime_lem_4 e L)).ext Λ) (fun x => (x, r x)) 1 (by
    rintro _ (⟨i, rfl⟩ | u)
    · exact ⟨_, .gen (Or.inl ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩), fun _ _ => rfl⟩
    obtain ⟨i, f, hf, rfl⟩ := matrix_linear_iff_lem_616.1 u
    rcases hE f hf with u | ⟨a, rfl | rfl⟩
    · exact ⟨_, .gen (Or.inl ⟨_, Or.inr (matrix_linear_iff_lem_616.2 ⟨i, f, u, rfl⟩), rfl⟩), fun _ _ => rfl⟩
    · exact (hr i a).elim fun l h => ⟨_, .gen (Or.inr ⟨Complex.reCLM.comp l, rfl⟩), fun x _ => congrArg Complex.re (h x)⟩
    · exact (hr i a).elim fun l h => ⟨_, .gen (Or.inr ⟨Complex.imCLM.comp l, rfl⟩), fun x _ => congrArg Complex.im (h x)⟩)
    (convex_measure_eq_lem_2312 (F := fun x i => H i x) h_step_hyp_51980)
  refine ⟨F, one_mul S ▸ f1, ?_⟩
  simp only [← f2 _ trivial]
  exact ⟨contDiffOn_univ.1 (matrix_linear_prop_lem_1638 matrix_linear_le_lem_2338 (convex_measure_eq_lem_2312 h_step_hyp_51980)), fun x hx =>
    ⟨⟨trivial, (deriv_inj_iff_lem matrix_linear_le_lem_2338 h_step_hyp_51980 x).1 (hP x hx).2⟩, funext (hP x hx).1⟩⟩
end

theorem combinatorics_graph_eq_lem_1192 : IsMatrixLinearEqZeroPred12 := by
  intro I _ _ L L' c b ν _ φ q hb h hL hν hφ hq h0 hD hE κ _ _ n e S H P h1 h2 h3 hH hP
  classical
  have a := matrix_linear_le_lem_512 (hb.trans h1)
  have s : S * S * 2 + S + S ≤ S ^ 4 := by
    nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  have matrix_linear_le_lem_2338 := abs_mem_lem_68 (matrix_linear_mem_lem_2400 e hL)
  have val_fld_1126 : ∀ w : Fin n × ν, ContDiff ℝ 1 fun x : κ → ℝ => φ w.2 (x ∘ fun j => e (w.1, j)) := fun w =>
    (hφ w.2 1).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)
  obtain ⟨F, f1, f2, linear_recurrence_eq_lem_228⟩ := combinatorics_graph_eq_lem_5486 hE hL hφ e (fun x (w : Fin n × ν) => φ w.2 (x ∘ fun j => e (w.1, j)))
    (fun i a => ⟨.proj (i, a), fun _ => rfl⟩) hH hP
  let D : Fin n × ν → Set (κ → ℝ) := fun w => (fun x => x ∘ fun j => e (w.1, j)) ⁻¹'
    {x | ∑ k ∈ Finset.range b, (k + 1) * q w.2 (k + 1) x * φ w.2 x ^ k ≠ 0}
  have h_step_hyp_41280 : ∀ w, IsOpen (D w) := fun w => isOpen_ne_fun (continuous_finset_sum _ fun k _ => (continuous_const.mul
    (contDiffOn_univ.1 (matrix_linear_prop_lem_1638 matrix_linear_le_lem_2338 (matrix_linear_eq_lem_13096 e w.1 (hq w.2 (k + 1))))).continuous).mul ((val_fld_1126 w).continuous.pow k))
    continuous_const
  obtain ⟨y, hy⟩ := (card_frequently_of_finrank_lem rfl f2 (isOpen_iInter_of_finite h_step_hyp_41280) (dense_iInter_of_isOpen h_step_hyp_41280 fun w => (hD w.2).preimage
    ((ContinuousLinearMap.pi fun j => (.proj (e (w.1, j)) : (κ → ℝ) →L[ℝ] ℝ)).isOpenMap
      (Injective.surjective_comp_right (e.injective.comp (Prod.mk_right_injective w.1))))) P linear_recurrence_eq_lem_228 isOpen_univ
    fun _ _ => trivial).exists
  have mul := (matrix_linear_eq_lem_2720 _ ((absDef_460 (core_arithmetic_eq_of_prime_lem_4 e L)).ext (Fin n × ν → ℂ))).2.2.2.2.2.2
  have tensorPower : ∀ w k, IsCoreArithmeticEqPred2632 ((absDef_460 (core_arithmetic_eq_of_prime_lem_4 e L)).ext (Fin n × ν → ℂ)) k fun p => p.2 w ^ k := fun w k => by
    induction k with
    | zero => exact fun l => .congr (fun _ _ => congrArg l (pow_zero _)) (.const (l 1))
    | succ k ih => simpa only [pow_succ] using mul k 1 _ (fun p => p.2 w) ih fun l => .gen (Or.inr ⟨l.comp (.proj w), rfl⟩)
  refine (combinatorics_graph_le_of_finrank_diff_lem matrix_linear_le_lem_2338 rfl (matrix_linear_eq_lem_3104 h hL e h1 h3 (2 ^ S) _ ?_) rfl (differentiable_pi.2 fun w => (val_fld_1126 w).differentiable one_ne_zero)
    (p := fun p w => ∑ k ∈ Finset.range (b + 1), q w.2 k (p.1 ∘ fun j => e (w.1, j)) * p.2 w ^ k) (fun l => ?_)
    (fun x => funext fun w => h0 _ _) (core_arithmetic_prop_lem_1040 f1 (by omega)) (fun x hx τ u => funext fun w => ?_) hy).trans ?_
  · have := Nat.mul_le_mul h3 (hν.trans h1)
    simp only [finrank_pi_fintype, Complex.finrank_real_complex, finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Fintype.card_prod, Fintype.card_fin]
    omega
  · refine .congr (fun p _ => ?_) (sum_mem_lem_332 Finset.univ fun w => sum_mem_lem_332 Finset.univ fun k : Fin (b + 1) =>
      (mul b k _ _ (fun l => combinatorics_graph_eq_lem_1230 (matrix_linear_eq_lem_13096 e w.1 (hq w.2 k) l)) (tensorPower w k) (l.comp (.single ℝ (fun _ => ℂ) w))).mono (by omega))
    rw [← ContinuousLinearMap.sum_comp_single (L := l)]
    exact Finset.sum_congr rfl fun w _ => (congrArg _ (Finset.sum_range _)).trans (map_sum _ _ _)
  · have v := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (b + 1)) => ((((hasDerivAt_id (0 : ℝ)).smul_const (τ w)).const_add
      (φ w.2 (x ∘ fun j => e (w.1, j)))).fun_pow k).const_mul (q w.2 k (x ∘ fun j => e (w.1, j)))).unique
        (hasDerivAt_pi.1 u w)
    refine (mul_eq_zero.1 (Eq.trans ?_ v)).resolve_left (mem_iInter.1 hx.2 w)
    rw [Finset.sum_range_succ', Finset.sum_mul]
    simp [mul_assoc, mul_left_comm]
  · exact (abs_le_lem_734 le_rfl (max_le le_rfl (by omega))).trans (witt_subspace_eq_lem_1726 c 1 S).le

end CoreArithmeticNs1418.ConvexMeasureNs2090
