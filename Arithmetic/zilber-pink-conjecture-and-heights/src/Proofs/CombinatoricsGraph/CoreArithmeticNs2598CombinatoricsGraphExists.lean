import Mathlib
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs926CombinatoricsGraphEq
import Proofs.MatrixLinear.MatrixLinearNs2240SumMem332

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K.CoreArithmeticNs2598

open Metric Set Module Filter Topology CoreArithmeticNs1292 CombinatoricsGraphNs926 MatrixLinearNs2240

theorem combinatorics_graph_exists_lem_350 {X Y : Type} {C : CoreArithmeticNs812 X} {D : CoreArithmeticNs812 Y} (φ : Y → X) (e : ℕ)
    (hG : ∀ h ∈ D.G, ∃ f, MatrixLinearNs2040 C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) {d : ℕ} {h : Y → ℝ} (hh : MatrixLinearNs2040 D d h) :
    ∃ f, MatrixLinearNs2040 C (e * d) f ∧ ∀ y ∈ D.U, h y = f (φ y) := by
  induction hh with
  | const c => exact ⟨_, .const c, fun _ _ => rfl⟩
  | gen hg => rw [mul_one]; exact hG _ hg
  | add _ _ h1 h2 =>
    obtain ⟨f, hf, e1⟩ := h1
    obtain ⟨g, hg, e2⟩ := h2
    exact ⟨_, .add hf hg, fun y hy => by simp only [e1 y hy, e2 y hy]⟩
  | mul _ _ h1 h2 =>
    obtain ⟨f, hf, e1⟩ := h1
    obtain ⟨g, hg, e2⟩ := h2
    exact ⟨_, .mono (by rw [mul_add]) (.mul hf hg), fun y hy => by simp only [e1 y hy, e2 y hy]⟩
  | mono hle _ h1 =>
    obtain ⟨f, hf, e1⟩ := h1
    exact ⟨f, .mono (Nat.mul_le_mul_left _ hle) hf, e1⟩
  | congr he _ h1 =>
    obtain ⟨f, hf, e1⟩ := h1
    exact ⟨f, hf, fun y hy => (he y hy).trans (e1 y hy)⟩

theorem combinatorics_graph_exists_lem_116 {X Y V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {C : CoreArithmeticNs812 X} {D : CoreArithmeticNs812 Y} (φ : Y → X) (e : ℕ)
    (hG : ∀ h ∈ D.G, ∃ f, MatrixLinearNs2040 C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) {d : ℕ} {F : Y → V} (hF : IsCoreArithmeticEqPred2632 D d F) :
    ∃ F', IsCoreArithmeticEqPred2632 C (e * d) F' ∧ ∀ y ∈ D.U, F y = F' (φ y) := by
  let B := Module.finBasis ℝ V
  choose f hf he using fun i => combinatorics_graph_exists_lem_350 φ e hG (hF (co B i))
  refine ⟨fun x => ∑ i, f i x • B i, fun l => ?_, fun y hy => ?_⟩
  · refine .congr (fun x _ => ?_) (sum_mem_lem_332 Finset.univ fun i => matrix_linear_eq_lem_13268 (hf i) (l (B i)))
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  · conv_lhs => rw [← B.sum_repr (F y)]
    exact Finset.sum_congr rfl fun i _ => by rw [← he i y hy]; rfl

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ Y] in
theorem combinatorics_graph_prop_of_diff_deriv_lem {C : CoreArithmeticNs812 X} {D : CoreArithmeticNs812 Y} (φ : Y → X) (e d n : ℕ) (hC : Smooth2 C) (hD : IsOpen D.U)
    (hm : MapsTo φ D.U C.U) (hi : InjOn φ D.U)
    (hφ : ∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y))
    (hG : ∀ h ∈ D.G, ∃ f, MatrixLinearNs2040 C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) (h : MatrixLinearNs2450 C (e * d) n) : MatrixLinearNs2450 D d n := by
  classical
  intro V _ _ _ F hF Z IsConvexMeasureExistsPred82
  obtain ⟨F', hF', he⟩ := combinatorics_graph_exists_lem_116 φ e hG hF
  rw [← Finset.card_image_of_injOn (f := φ) fun a ha b hb => hi (IsConvexMeasureExistsPred82 a ha).1 (IsConvexMeasureExistsPred82 b hb).1]
  refine h V F' hF' _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨h1, h2, h3⟩ := IsConvexMeasureExistsPred82 y hy
  refine ⟨hm h1, (he y h1).symm.trans h2, ?_⟩
  have e1 := (((diff_prop_lem_26 matrix_linear_eq_lem_2720 hC hF' (hm h1)).hasFDerivAt.comp y
    (hφ y h1).1.hasFDerivAt).congr_of_eventuallyEq (f₁ := F) (mem_of_superset (hD.mem_nhds h1) he)).fderiv
  rw [e1] at h3
  exact (Function.Bijective.of_comp_iff (⇑(fderiv ℝ F' (φ y))) (hφ y h1).2).1 h3

theorem combinatorics_graph_eq_lem_1230 {X W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {C : CoreArithmeticNs812 X} {d : ℕ} {f : X → ℝ}
    (h : MatrixLinearNs2040 C d f) : MatrixLinearNs2040 (C.ext W) d (fun p => f p.1) :=
  combinatorics_graph_eq_lem_1116 (C := C) (D := C.ext W) Prod.fst (fun _ hp => hp.1) (fun g hg => Or.inl ⟨g, hg, rfl⟩) h

theorem combinatorics_graph_eq_of_diff_deriv_lem {C : CoreArithmeticNs812 X} {D : CoreArithmeticNs812 Y} {b : ℕ → ℕ} (φ : Y → X) (e : ℕ) (he : 1 ≤ e) (hC : Smooth2 C)
    (hD : IsOpen D.U) (hm : MapsTo φ D.U C.U) (hi : InjOn φ D.U)
    (hφ : ∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y))
    (hG : ∀ h ∈ D.G, ∃ f, MatrixLinearNs2040 C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) (h : IsFinrankLePred52 C b) :
    IsFinrankLePred52 D (fun M => b (e * M)) := by
  intro M W _ _ _ hM
  rcases D.U.eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
  · intro V _ _ _ F _ Z IsConvexMeasureExistsPred82
    rw [Finset.eq_empty_of_forall_notMem (s := Z) fun x hx => by
      have := (IsConvexMeasureExistsPred82 x hx).1.1; rw [h0] at this; exact this]
    exact Nat.zero_le _
  have hd : finrank ℝ Y = finrank ℝ X :=
    (LinearEquiv.ofBijective (fderiv ℝ φ y₀).toLinearMap (hφ y₀ hy₀).2).finrank_eq
  refine combinatorics_graph_prop_of_diff_deriv_lem (C := C.ext W) (D := D.ext W) (Prod.map φ id) e M _ (abs_eq_lem_1166 hC)
    (hD.prod isOpen_univ) (fun p hp => ⟨hm hp.1, mem_univ _⟩)
    (fun p hp q hq hpq => Prod.ext (hi hp.1 hq.1 (congrArg Prod.fst hpq)) (Prod.ext_iff.1 hpq).2)
    (fun p hp => ?_) ?_ (h (e * M) W (by nlinarith))
  · have := (hφ p.1 hp.1).1.hasFDerivAt.prodMap p (hasFDerivAt_id p.2)
    refine ⟨this.differentiableAt, ?_⟩
    rw [this.fderiv]
    exact (hφ p.1 hp.1).2.prodMap Function.bijective_id
  · rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
    · obtain ⟨f, hf, e1⟩ := hG g hg
      exact ⟨_, combinatorics_graph_eq_lem_1230 hf, fun p hp => e1 _ hp.1⟩
    · exact ⟨_, .mono he (.gen (Or.inr ⟨l, rfl⟩)), fun _ _ => rfl⟩

theorem combinatorics_graph_eq_lem_2836 {C : CoreArithmeticNs812 X} {b : ℕ → ℕ} (hC : Smooth2 C) (h : IsFinrankLePred52 C b) : IsFinrankLePred52 (C.ext Y) b := by
  intro M W _ _ _ hM
  let φ := ContinuousLinearEquiv.prodAssoc ℝ X Y W
  refine combinatorics_graph_prop_of_diff_deriv_lem (C := C.ext (Y × W)) (D := (C.ext Y).ext W) φ 1 M _ (abs_eq_lem_1166 hC)
    (abs_eq_lem_1166 (abs_eq_lem_1166 hC)).1 (fun p hp => ⟨hp.1.1, mem_univ _⟩) φ.injective.injOn
    (fun p _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact φ.bijective⟩) ?_ ?_
  · rintro _ (⟨_, (⟨g, hg, rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr ⟨l.comp (.fst ℝ Y W), rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr ⟨l.comp (.snd ℝ Y W), rfl⟩), fun _ _ => rfl⟩
  · rw [one_mul]
    exact h M (Y × W) (by rw [finrank_prod] at hM ⊢; omega)

theorem combinatorics_graph_prop_of_finrank_lem_2 {C : CoreArithmeticNs812 X} {b : ℕ → ℕ} (hC : Smooth2 C) (h : IsFinrankLePred52 C b) (M : ℕ) (hM : finrank ℝ X ≤ M) :
    MatrixLinearNs2450 C M (b M) := by
  let φ := ContinuousLinearMap.inl ℝ X (Fin 0 → ℝ)
  have hb : Function.Bijective φ :=
    ⟨fun _ _ h => congrArg Prod.fst h, fun p => ⟨p.1, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩
  refine combinatorics_graph_prop_of_diff_deriv_lem (C := C.ext (Fin 0 → ℝ)) (D := C) φ 1 M _ (abs_eq_lem_1166 hC) hC.1
    (fun p hp => ⟨hp, mem_univ _⟩) hb.1.injOn
    (fun p _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact hb⟩)
    (fun g hg => ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩) ?_
  rw [one_mul]
  exact h M _ (by simpa using hM)

omit [FiniteDimensional ℝ X] in
theorem combinatorics_graph_eq_lem_1938 {C D : CoreArithmeticNs812 X} {b : ℕ → ℕ} (hU : D.U = C.U) (hG : D.G ⊆ C.G) (h : IsFinrankLePred52 C b) : IsFinrankLePred52 D b := by
  intro M W _ _ _ hM V _ _ _ F hF Z IsConvexMeasureExistsPred82
  refine h M W hM V F (fun l => core_arithmetic_prop_lem_2896 (C := D.ext W) (C' := C.ext W)
    (fun p hp => ⟨hU ▸ hp.1, hp.2⟩) ?_ (hF l)) Z fun x hx =>
      ⟨⟨hU ▸ (IsConvexMeasureExistsPred82 x hx).1.1, mem_univ _⟩, (IsConvexMeasureExistsPred82 x hx).2⟩
  rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
  · exact Or.inl ⟨g, hG hg, rfl⟩
  · exact Or.inr ⟨l, rfl⟩

omit [FiniteDimensional ℝ X] in
theorem combinatorics_graph_eq_lem_6268 {C : CoreArithmeticNs812 X} {b : ℕ → ℕ} (n : ℕ) (O : Fin n → Set X) (hO : C.U ⊆ ⋃ i, O i)
    (h : ∀ i, IsFinrankLePred52 ⟨C.U ∩ O i, C.G⟩ b) : IsFinrankLePred52 C (fun M => n * b M) := by
  classical
  intro M W _ _ _ hM V _ _ _ F hF Z IsConvexMeasureExistsPred82
  have hsub : Z ⊆ Finset.univ.biUnion fun i => Z.filter fun p => p.1 ∈ O i := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hO (IsConvexMeasureExistsPred82 p hp).1.1)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _i : Fin n, b M := Finset.sum_le_sum fun i _ =>
        h i M W hM V F (fun l => core_arithmetic_prop_lem_2896 (C := C.ext W) (C' := (⟨C.U ∩ O i, C.G⟩ : CoreArithmeticNs812 X).ext W)
          (fun p hp => ⟨hp.1.1, hp.2⟩) (fun _ hg => hg) (hF l)) _ fun p hp =>
          ⟨⟨⟨(IsConvexMeasureExistsPred82 p (Finset.mem_filter.1 hp).1).1.1, (Finset.mem_filter.1 hp).2⟩, mem_univ _⟩,
            (IsConvexMeasureExistsPred82 p (Finset.mem_filter.1 hp).1).2⟩
    _ = _ := by simp

theorem subst {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {C : CoreArithmeticNs812 X}
    (r : X → ℂ) {e : ℕ} {F : X → V} (hF : IsCoreArithmeticEqPred2632 (C.matrix_linear_eventually_lem_2 r) e F) :
    ∃ F' : X × ℂ → V, IsCoreArithmeticEqPred2632 (C.ext ℂ) e F' ∧ ∀ x ∈ C.U, F x = F' (x, r x) := by
  have := combinatorics_graph_exists_lem_116 (C := C.ext ℂ) (D := C.matrix_linear_eventually_lem_2 r) (fun x => (x, r x)) 1 (by
    rintro g (rfl | rfl | hg)
    · exact ⟨_, .gen (Or.inr ⟨Complex.reCLM, rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr ⟨Complex.imCLM, rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩) hF
  rwa [one_mul] at this

theorem mvpoly_poly_card_iff_lem_2 {C : CoreArithmeticNs812 X} {d n : ℕ} (hC : Smooth2 C) (r : X → ℂ) (p : X × ℂ → ℂ)
    (hr : ∀ x ∈ C.U, DifferentiableAt ℝ r x) (hp : IsCoreArithmeticEqPred2632 (C.ext ℂ) d p)
    (hpr : ∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x)))
    (h : MatrixLinearNs2450 (C.ext ℂ) d n) : MatrixLinearNs2450 (C.matrix_linear_eventually_lem_2 r) d n := by
  classical
  intro V _ _ _ F hF Z IsConvexMeasureExistsPred82
  obtain ⟨F', hF', he⟩ := subst r hF
  rw [← Finset.card_image_of_injective Z (f := fun x => (x, r x)) fun _ _ h => congrArg Prod.fst h]
  refine h (V × ℂ) _ (core_arithmetic_eq_lem_16082 hF' hp) _ fun q hq => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨h1, h2, h3⟩ := IsConvexMeasureExistsPred82 x hx
  have hU : (x, r x) ∈ (C.ext ℂ).U := ⟨h1, mem_univ _⟩
  refine ⟨hU, Prod.ext ((he x h1).symm.trans h2) (hpr x h1).1, ?_⟩
  have polynomial_rings_eq_lem_3844 := (diff_prop_lem_26 matrix_linear_eq_lem_2720 (abs_eq_lem_1166 hC) hF' hU).hasFDerivAt
  have dp := (diff_prop_lem_26 matrix_linear_eq_lem_2720 (abs_eq_lem_1166 hC) hp hU).hasFDerivAt
  have val_fld_4212 : HasFDerivAt (fun x => (x, r x)) ((ContinuousLinearMap.id ℝ X).prod (fderiv ℝ r x)) x :=
    (hasFDerivAt_id x).prodMk (hr x h1).hasFDerivAt
  have h_eq_hyp_2362 := hC.1.mem_nhds h1
  have e1 := ((polynomial_rings_eq_lem_3844.comp x val_fld_4212).congr_of_eventuallyEq (f₁ := F) (mem_of_superset h_eq_hyp_2362 he)).fderiv
  have e2 := ((dp.comp x val_fld_4212).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ))
    (mem_of_superset h_eq_hyp_2362 fun y hy => (hpr y hy).1.symm)).unique (hasFDerivAt_const 0 x)
  have matrix_linear_eq_lem_9940 : fderiv ℝ (fun y => p (x, y)) (r x) = _ :=
    (HasFDerivAt.comp (r x) (f := fun y : ℂ => (x, y)) dp (hasFDerivAt_prodMk_right x _)).fderiv
  have hinj : Function.Injective (fderiv ℝ (fun q => (F' q, p q)) (x, r x)) := by
    rw [(polynomial_rings_eq_lem_3844.prodMk dp).fderiv, injective_iff_map_eq_zero]
    rintro ⟨z, y⟩ hζ
    have linear_recurrence_eq_lem_486 : fderiv ℝ p (x, r x) (z, fderiv ℝ r x z) = 0 := DFunLike.congr_fun e2 z
    have linear_recurrence_eq_lem_500 : fderiv ℝ p (x, r x) (z, y) = 0 := congrArg Prod.snd hζ
    rw [show (z, y) = (z, fderiv ℝ r x z) + (0, y - fderiv ℝ r x z) by simp, map_add, linear_recurrence_eq_lem_486,
      zero_add] at linear_recurrence_eq_lem_500
    have linear_recurrence_eq_lem_844 : y = fderiv ℝ r x z := sub_eq_zero.1 ((hpr x h1).2.1 (by rw [matrix_linear_eq_lem_9940, map_zero]; exact linear_recurrence_eq_lem_500))
    have linear_recurrence_eq_lem_372 : z = 0 := h3.1 (by
      rw [e1, map_zero]
      have := congrArg Prod.fst hζ
      rw [linear_recurrence_eq_lem_844] at this
      exact this)
    rw [linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, map_zero]; rfl
  have hV : finrank ℝ X = finrank ℝ V :=
    (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap h3).finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (fun q => (F' q, p q)) (x, r x)).toLinearMap)
    (by rw [finrank_prod, finrank_prod, hV])).1 hinj⟩

theorem combinatorics_graph_eq_of_deriv_bij_lem {C : CoreArithmeticNs812 X} {b : ℕ → ℕ} {e : ℕ} (hC : Smooth2 C) (r : X → ℂ) (p : X × ℂ → ℂ)
    (hr : ContDiffOn ℝ 1 r C.U) (hp : IsCoreArithmeticEqPred2632 (C.ext ℂ) e p)
    (hpr : ∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x)))
    (h : IsFinrankLePred52 C b) : IsFinrankLePred52 (C.matrix_linear_eventually_lem_2 r) (fun M => b (M + e + 2)) := by
  intro M W _ _ _ hM V _ _ _ F hF Z IsConvexMeasureExistsPred82
  refine mvpoly_poly_card_iff_lem_2 (C := C.ext W) (d := M + e + 2) (abs_eq_lem_1166 hC) (fun q => r q.1)
    (fun q => p (q.1.1, q.2)) (fun q hq => ((hr.differentiableOn one_ne_zero).differentiableAt
      (hC.1.mem_nhds hq.1)).comp q differentiableAt_fst) (fun l => .mono (d := e) (by omega) ?_)
    (fun q hq => hpr q.1 hq.1) (combinatorics_graph_eq_lem_2836 hC h _ ℂ (by
      rw [finrank_prod, Complex.finrank_real_complex]; omega)) V F (fun l => .mono (d := M) (by omega) ?_) Z IsConvexMeasureExistsPred82
  · refine combinatorics_graph_eq_lem_1116 (C := C.ext ℂ) (D := (C.ext W).ext ℂ) (fun q => (q.1.1, q.2))
      (fun q hq => ⟨hq.1.1, mem_univ _⟩) ?_ (hp l)
    rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨g, hg, rfl⟩, rfl⟩
    · exact Or.inr ⟨l, rfl⟩
  · refine core_arithmetic_prop_lem_2896 (C := (C.matrix_linear_eventually_lem_2 r).ext W) (C' := (C.ext W).matrix_linear_eventually_lem_2 fun q => r q.1) (fun _ hq => hq) ?_ (hF l)
    rintro _ (⟨_, (rfl | rfl | hg), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨_, hg, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))

theorem deriv_bij_prop_of_has_deriv_lem {f : ℂ → ℂ} {w y : ℂ} (h : HasDerivAt f w y) (hw : w ≠ 0) :
    Function.Bijective (fderiv ℝ f y) := by
  have : ⇑(fderiv ℝ f y) = fun z => z * w := by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; funext z; simp
  rw [this]
  exact (Equiv.mulRight₀ w hw).bijective

theorem combinatorics_graph_eq_lem_118 {C : CoreArithmeticNs812 X} {b : ℕ → ℕ} {e : ℕ} (hC : Smooth2 C) {g : X → ℝ} (hg : MatrixLinearNs2040 C e g)
    (h : IsFinrankLePred52 C b) : IsFinrankLePred52 (C.core_arithmetic_eq_lem_236 g) (fun M => b (M + e + 3)) := by
  have hL := combinatorics_graph_prop_lem_1396 hC (matrix_linear_prop_lem_970 hC hg)
  let MatrixLinearNs774 : CoreArithmeticNs812 X := ⟨(C.core_arithmetic_eq_lem_236 g).U, C.G⟩
  have hS : Smooth2 MatrixLinearNs774 := ⟨hL.1, fun f hf => hL.2 f (Or.inr hf)⟩
  have h1 : IsFinrankLePred52 MatrixLinearNs774 (fun M => b (1 * M)) := combinatorics_graph_eq_of_diff_deriv_lem (C := C) (D := MatrixLinearNs774) id 1 le_rfl hC hL.1
    (fun _ hx => hx.1) (injOn_id _)
    (fun y _ => ⟨differentiableAt_id, by rw [fderiv_id]; exact Function.bijective_id⟩)
    (fun f hf => ⟨f, .gen hf, fun _ _ => rfl⟩) h
  have hg' : MatrixLinearNs2040 (MatrixLinearNs774.ext ℂ) e (fun q => g q.1) :=
    combinatorics_graph_eq_lem_1230 (core_arithmetic_prop_lem_2896 (C := C) (C' := MatrixLinearNs774) (fun _ hx => hx.1) (fun _ hf => hf) hg)
  have h2 := combinatorics_graph_eq_of_deriv_bij_lem (e := e + 1) hS (fun x => (((g x)⁻¹ : ℝ) : ℂ)) (fun q => (g q.1 : ℂ) * q.2 - 1)
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hL.2 _ (Or.inl rfl)))
    ((matrix_linear_iff_lem_216 _ _).2 ⟨.congr (fun q _ => by simp [sub_eq_add_neg])
        (.add (.mul hg' (.gen (Or.inr ⟨Complex.reCLM, rfl⟩))) (.mono (Nat.zero_le _) (.const (-1)))),
      .congr (fun q _ => by simp) (.mul hg' (.gen (Or.inr ⟨Complex.imCLM, rfl⟩)))⟩)
    (fun x hx => by
      have hx' : (g x : ℂ) ≠ 0 := by exact_mod_cast hx.2
      refine ⟨by simp [hx'], deriv_bij_prop_of_has_deriv_lem (w := g x) ?_ hx'⟩
      exact (((hasDerivAt_id _).const_mul (g x : ℂ)).sub_const 1).congr_deriv (mul_one _)) h1
  have e1 : (fun M => b (M + e + 3)) = fun M => b (1 * (M + (e + 1) + 2)) := by
    funext M; congr 1; omega
  rw [e1]
  refine combinatorics_graph_eq_lem_1938 (C := MatrixLinearNs774.matrix_linear_eventually_lem_2 fun x => (((g x)⁻¹ : ℝ) : ℂ)) rfl ?_ h2
  rintro f (rfl | hf)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr hf)

end MatrixLinearNs610.K.CoreArithmeticNs2598

namespace MatrixLinearNs610.K

open CoreArithmeticNs2598

theorem combinatorics_graph_eq_lem_2508 : DiffDerivBijStruct := fun _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun φ e he hC hD hm hi hφ hG h => combinatorics_graph_eq_of_diff_deriv_lem φ e he hC hD hm hi hφ hG h, combinatorics_graph_eq_lem_2836, combinatorics_graph_prop_of_finrank_lem_2, combinatorics_graph_eq_lem_6268⟩

theorem combinatorics_graph_eq_lem_5810 : DerivBijStruct := fun _ _ _ _ _ _ _ hC =>
  ⟨fun r p hr hp hpr h => combinatorics_graph_eq_of_deriv_bij_lem hC r p hr hp hpr h, fun _ hg h => combinatorics_graph_eq_lem_118 hC hg h,
    fun r _ _ _ _ _ hF => subst r hF⟩

end MatrixLinearNs610.K
