import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs1292CoreArithmetic2958

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs610.K.CombinatoricsGraphNs926

open Metric Set Module Filter Topology CoreArithmeticNs1292

theorem combinatorics_graph_eq_lem_1116 {X Y : Type} {C : CoreArithmeticNs812 X} {D : CoreArithmeticNs812 Y} (φ : Y → X) (hU : MapsTo φ D.U C.U)
    (hG : ∀ g ∈ C.G, (fun y => g (φ y)) ∈ D.G) {d : ℕ} {f : X → ℝ} (h : MatrixLinearNs2040 C d f) :
    MatrixLinearNs2040 D d (fun y => f (φ y)) := by
  induction h with
  | const c => exact .const c
  | gen hg => exact .gen (hG _ hg)
  | add _ _ h1 h2 => exact .add h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2
  | mono hle _ h1 => exact .mono hle h1
  | congr he _ h1 => exact .congr (fun x hx => he _ (hU hx)) h1

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem abs_eq_lem_1512 {C : CoreArithmeticNs812 X} {D : CoreArithmeticNs812 Y} (hC : Smooth2 C) (hD : Smooth2 D) : Smooth2 (C.sum_prod_mem_of_mvpoly_poly_lem D) := by
  refine ⟨hC.1.prod hD.1, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (hD.2 g hg).comp contDiff_snd.contDiffOn fun p hp => hp.2

theorem abs_eq_lem_1166 {C : CoreArithmeticNs812 X} (hC : Smooth2 C) : Smooth2 (C.ext Y) := by
  refine ⟨hC.1.prod isOpen_univ, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (l.contDiff.comp contDiff_snd).contDiffOn

theorem combinatorics_graph_prop_lem_1396 {C : CoreArithmeticNs812 X} (hC : Smooth2 C) {g : X → ℝ} (hg : ContDiffOn ℝ 1 g C.U) :
    Smooth2 (C.core_arithmetic_eq_lem_236 g) := by
  refine ⟨hg.continuousOn.isOpen_inter_preimage hC.1 (isOpen_compl_singleton (x := (0 : ℝ))), ?_⟩
  rintro h (rfl | hh)
  · exact (hg.mono fun x hx => hx.1).inv fun x hx => hx.2
  · exact (hC.2 h hh).mono fun x hx => hx.1

theorem combinatorics_graph_prop_lem_1084 {C : CoreArithmeticNs812 X} {α α' K : ℕ} {ξ : X → X →L[ℝ] X} {c : X → ℂ} (h : PolynomialRingsNs1144 C α ξ K c)
    (hα : α ≤ α') : PolynomialRingsNs1144 C α' ξ K c := by
  obtain ⟨μ, A, k, g, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := h.ex
  exact ⟨h.diff, μ, A, k, g, h1.trans hα, h2, h3, fun e => core_arithmetic_prop_lem_1040 (h4 e) hα,
    fun i => ⟨.mono hα (h5 i).1, (h5 i).2⟩, core_arithmetic_eq_lem_23628⟩

def matrix_linear_eq_lem_2540 (X W : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ((X × W) × (ℂ × ℂ)) ≃L[ℝ] (((X × ℂ) × W) × ℂ) where
  toFun p := (((p.1.1, p.2.1), p.1.2), p.2.2)
  invFun q := ((q.1.1.1, q.1.2), (q.1.1.2, q.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end MatrixLinearNs610.K.CombinatoricsGraphNs926

namespace MatrixLinearNs610.K

open Metric Set Module Filter Topology CoreArithmeticNs1292 CombinatoricsGraphNs926

theorem combinatorics_graph_eq_lem_5286 (h1 : CoreArithmeticNs124) (h_step_hyp_34306 : DiffDerivBijStruct) (h2b : DerivBijStruct) (h_step_hyp_60864 : CoreArithmeticStruct48) (h7 : ArtinGaloisNs934) : MonoAbsStruct := by
  classical
  intro X _ _ _ C D K b ξ η r g c hK hb hN hD hr hg h_ne_zero_hyp_1574 hFI hc h_step_hyp_35992 M W _ _ _ hM V _ _ _ F hF Z IsConvexMeasureExistsPred82
  set Dg : CoreArithmeticNs812 (ℂ × ℂ) := ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).core_arithmetic_eq_lem_236 g).G⟩ with h_eq_hyp_986
  have hSP := abs_eq_lem_1512 hN.smooth hD
  have hS0 : Smooth2 ((C.sum_prod_mem_of_mvpoly_poly_lem D).ext W) := abs_eq_lem_1166 hSP
  have hS1 : Smooth2 (((C.sum_prod_mem_of_mvpoly_poly_lem D).ext W).ext ℂ) := abs_eq_lem_1166 hS0
  have hK0 : IsFinrankLePred52 ((C.sum_prod_mem_of_mvpoly_poly_lem D).ext W) b := (h_step_hyp_34306 _ W (C.sum_prod_mem_of_mvpoly_poly_lem D) ⟨univ, ∅⟩ b).2.1 hSP h_step_hyp_35992
  have hK1 : IsFinrankLePred52 (((C.sum_prod_mem_of_mvpoly_poly_lem D).ext W).ext ℂ) b := (h_step_hyp_34306 _ ℂ _ D b).2.1 hS0 hK0
  have hg1 : MatrixLinearNs2040 (((C.sum_prod_mem_of_mvpoly_poly_lem D).ext W).ext ℂ) 2 (fun q => g (q.1.1.2, q.2)) := by
    refine combinatorics_graph_eq_lem_1116 (C := D.ext ℂ) (D := ((C.sum_prod_mem_of_mvpoly_poly_lem D).ext W).ext ℂ) (fun q : ((X × ℂ) × W) × ℂ => (q.1.1.2, q.2))
      (fun q hq => ⟨hq.1.1.2, mem_univ _⟩) ?_ hg
    rintro h (⟨f, hf, rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨_, Or.inr ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨l, rfl⟩
  have hK2 := (h2b _ _ b 2 hS1).2.1 _ hg1 hK1
  have hS2 := combinatorics_graph_prop_lem_1396 hS1 ((h1 _ _).1 hS1 ℝ 2 _ (deriv_eq_lem_876 h1 hg1))
  have h_eq_hyp_4796 := (h_step_hyp_60864 X W C 30 ξ (by norm_num) hN).2.1
  obtain ⟨hN', h_step_hyp_10652⟩ := (h_step_hyp_60864 _ _ (C.ext W) 30 _ (by norm_num) h_eq_hyp_4796).2.2 Dg η h_ne_zero_hyp_1574
  have hK' : IsFinrankLePred52 ((C.ext W).sum_prod_mem_of_mvpoly_poly_lem Dg) (fun m => b (1 * m + 2 + 3)) := by
    refine (h_step_hyp_34306 _ _ _ ((C.ext W).sum_prod_mem_of_mvpoly_poly_lem Dg) _).1 (matrix_linear_eq_lem_2540 X W) 1 le_rfl hS2 hN'.smooth.1
      (fun p hp => ⟨⟨⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩, mem_univ _⟩, hp.2.2.ne'⟩)
      (matrix_linear_eq_lem_2540 X W).injective.injOn (fun p _ => ⟨(matrix_linear_eq_lem_2540 X W).differentiableAt, by
        rw [(matrix_linear_eq_lem_2540 X W).fderiv]; exact (matrix_linear_eq_lem_2540 X W).bijective⟩) ?_ hK2
    rintro h (⟨_, (⟨f, hf, rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨_, (rfl | ⟨f, hf, rfl⟩ | ⟨l, rfl⟩), rfl⟩)
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inl rfl), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inl ⟨_, Or.inr ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inr ⟨l, rfl⟩)), fun _ _ => rfl⟩
  have val_fld_1424 : IsCoreArithmeticEqPred2632 (((C.sum_prod_mem_of_mvpoly_poly_lem D).ext W).matrix_linear_eventually_lem_2 fun x => r x.1.2) M F := by
    intro l
    refine core_arithmetic_prop_lem_2896 (C := (C.sum_prod_mem_of_mvpoly_poly_lem (D.matrix_linear_eventually_lem_2 r)).ext W)
      (C' := ((C.sum_prod_mem_of_mvpoly_poly_lem D).ext W).matrix_linear_eventually_lem_2 fun x => r x.1.2) (fun x hx => hx) ?_ (hF l)
    rintro h (⟨_, (⟨f, hf, rfl⟩ | ⟨_, (rfl | rfl | hf), rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inr ⟨_, hf, rfl⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))
  obtain ⟨F', hF', h_mem_hyp_2840⟩ := (h2b _ _ b M hS0).2.2 _ V F val_fld_1424
  have h_step_hyp_49672 : IsCoreArithmeticEqPred2632 ((C.ext W).sum_prod_mem_of_mvpoly_poly_lem Dg) (M + 30) (fun p => F' (matrix_linear_eq_lem_2540 X W p)) := by
    intro l
    refine .mono (by omega) (combinatorics_graph_eq_lem_1116 (C := ((C.sum_prod_mem_of_mvpoly_poly_lem D).ext W).ext ℂ) (D := (C.ext W).sum_prod_mem_of_mvpoly_poly_lem Dg) (matrix_linear_eq_lem_2540 X W)
      (fun p hp => ⟨⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩, mem_univ _⟩) ?_ (hF' l))
    rintro h (⟨_, (⟨_, (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩), rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inl ⟨f, hf, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inr ⟨l, rfl⟩), rfl⟩
  set ι : (X × ℂ) × W → (X × W) × (ℂ × ℂ) := fun x => (matrix_linear_eq_lem_2540 X W).symm (x, r x.1.2) with hι
  have h_inj_hyp_116 : Function.Injective ι := fun x y h =>
    congrArg Prod.fst ((matrix_linear_eq_lem_2540 X W).symm.injective h)
  have hfr : finrank ℝ ((X × W) × (ℂ × ℂ)) = finrank ℝ ((X × ℂ) × W) + 2 := by
    simp only [finrank_prod, Complex.finrank_real_complex]; omega
  have hres := h7 _ V ((C.ext W).sum_prod_mem_of_mvpoly_poly_lem Dg) (M + 30) K _ _ (fun p => c p.2) (fun p => F' (matrix_linear_eq_lem_2540 X W p))
    (Z.image ι) (by omega) hK (by rw [hfr, finrank_prod]; omega) (fun _ _ h => hb (by omega)) hK'
    (core_arithmetic_prop_lem_2958 hN' (by omega)) (combinatorics_graph_prop_lem_1084 (h_step_hyp_10652 K c hFI) (by omega)) h_step_hyp_49672 ?_
  · rw [Finset.card_image_of_injective _ h_inj_hyp_116] at hres
    refine hres.trans (Nat.mul_le_mul_left _ (hb ?_))
    have h_step_hyp_48100 : 1 ≤ (M + 30) ^ 10 := Nat.one_le_pow _ _ (by omega)
    have : 30 * (M + 30) ^ 10 ≤ (M + 30) ^ 11 := by
      rw [pow_succ' (M + 30) 10]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨hxU, hx0, hxb⟩ := IsConvexMeasureExistsPred82 x hx
  have h_mem_hyp_3344 : x ∈ ((C.sum_prod_mem_of_mvpoly_poly_lem D).ext W).U := hxU
  have hz : x.1.2 ∈ D.U := hxU.1.2
  have hpU : ι x ∈ ((C.ext W).sum_prod_mem_of_mvpoly_poly_lem Dg).U := ⟨⟨hxU.1.1, mem_univ _⟩, hz, (hc _ hz).1⟩
  refine ⟨hpU, Prod.ext ((h_mem_hyp_2840 x h_mem_hyp_3344).symm.trans hx0) (hc _ hz).2.1, ?_⟩
  have polynomial_rings_eq_lem_3844 := (diff_prop_lem_26 h1 hN'.smooth h_step_hyp_49672 hpU).hasFDerivAt
  have supp_coeff_eq_lem_16 : DifferentiableAt ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) :=
    ((h_step_hyp_10652 K c hFI).diff.differentiableOn one_ne_zero).differentiableAt (hN'.smooth.1.mem_nhds hpU)
  have IsConvexMeasureLePred102 : DifferentiableAt ℝ (fun y : (X × ℂ) × W => r y.1.2) x :=
    ((hr.differentiableOn one_ne_zero).differentiableAt (hD.1.mem_nhds hz)).comp x (by fun_prop)
  have val_fld_4212 : HasFDerivAt ι (((matrix_linear_eq_lem_2540 X W).symm : _ →L[ℝ] _).comp ((ContinuousLinearMap.id ℝ _).prod
      (fderiv ℝ (fun y : (X × ℂ) × W => r y.1.2) x))) x :=
    (matrix_linear_eq_lem_2540 X W).symm.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk IsConvexMeasureLePred102.hasFDerivAt)
  have h_eq_hyp_2362 := hS0.1.mem_nhds h_mem_hyp_3344
  have e1 := ((polynomial_rings_eq_lem_3844.comp x val_fld_4212).congr_of_eventuallyEq (f₁ := F)
    (mem_of_superset h_eq_hyp_2362 fun y hy => h_mem_hyp_2840 y hy)).fderiv
  have e2 := ((supp_coeff_eq_lem_16.hasFDerivAt.comp x val_fld_4212).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ))
    (mem_of_superset h_eq_hyp_2362 fun y hy => (hc _ hy.1.2).2.1.symm)).unique (hasFDerivAt_const 0 x)
  have sum_eq_lem_1946 : HasFDerivAt (fun y : ℂ => (matrix_linear_eq_lem_2540 X W).symm (x, y)) (((matrix_linear_eq_lem_2540 X W).symm : _ →L[ℝ] _).comp
      (ContinuousLinearMap.inr ℝ ((X × ℂ) × W) ℂ)) (r x.1.2) :=
    (matrix_linear_eq_lem_2540 X W).symm.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right x _)
  have matrix_linear_eq_lem_9940 : fderiv ℝ (fun y => c (x.1.2, y)) (r x.1.2) = _ :=
    (HasFDerivAt.comp (r x.1.2) (f := fun y : ℂ => (matrix_linear_eq_lem_2540 X W).symm (x, y)) supp_coeff_eq_lem_16.hasFDerivAt sum_eq_lem_1946).fderiv
  have hinj : Function.Injective
      (fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => (F' (matrix_linear_eq_lem_2540 X W p), c p.2)) (ι x)) := by
    rw [(polynomial_rings_eq_lem_3844.prodMk supp_coeff_eq_lem_16.hasFDerivAt).fderiv, injective_iff_map_eq_zero]
    intro ζ hζ
    obtain ⟨⟨z, y⟩, rfl⟩ := (matrix_linear_eq_lem_2540 X W).symm.surjective ζ
    set y' := fderiv ℝ (fun y : (X × ℂ) × W => r y.1.2) x z with hy'
    have h_exists_hyp_268 : (matrix_linear_eq_lem_2540 X W).symm (z, y) = (matrix_linear_eq_lem_2540 X W).symm (z, y') + (matrix_linear_eq_lem_2540 X W).symm (0, y - y') := by
      rw [← map_add]; simp
    have linear_recurrence_eq_lem_486 : fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) ((matrix_linear_eq_lem_2540 X W).symm (z, y')) = 0 :=
      DFunLike.congr_fun e2 z
    have linear_recurrence_eq_lem_500 : fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) ((matrix_linear_eq_lem_2540 X W).symm (z, y)) = 0 :=
      congrArg Prod.snd hζ
    rw [h_exists_hyp_268, map_add, linear_recurrence_eq_lem_486, zero_add] at linear_recurrence_eq_lem_500
    have linear_recurrence_eq_lem_320 : y - y' = 0 := (hc _ hz).2.2.1 (by rw [matrix_linear_eq_lem_9940, map_zero]; exact linear_recurrence_eq_lem_500)
    have linear_recurrence_eq_lem_844 : y = y' := sub_eq_zero.1 linear_recurrence_eq_lem_320
    have linear_recurrence_eq_lem_372 : z = 0 := hxb.1 (by
      rw [e1, map_zero]
      have := congrArg Prod.fst hζ
      rw [linear_recurrence_eq_lem_844] at this
      exact this)
    rw [linear_recurrence_eq_lem_844, hy', linear_recurrence_eq_lem_372, map_zero]
    exact map_zero _
  have hV : finrank ℝ ((X × ℂ) × W) = finrank ℝ V :=
    (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap hxb).finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => (F' (matrix_linear_eq_lem_2540 X W p), c p.2)) (ι x)).toLinearMap)
    (by rw [hfr, hV, finrank_prod, Complex.finrank_real_complex])).1 hinj⟩

end MatrixLinearNs610.K
