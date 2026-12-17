import Mathlib
import Proofs.LinearMap.FinrankLinearMapComplex

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K.FinrankLinearMapNs2

open Metric Set Module Filter Topology AuxNs2291

theorem aux_lem_6654 {X Y : Type} {C : AuxStruct76 X} {D : AuxStruct76 Y} (φ : Y → X) (hU : MapsTo φ D.U C.U)
    (hG : ∀ g ∈ C.G, (fun y => g (φ y)) ∈ D.G) {d : ℕ} {f : X → ℝ} (h : aux_sym_7951 C d f) :
    aux_sym_7951 D d (fun y => f (φ y)) := by
  induction h with
  | const c => exact .const c
  | gen hg => exact .gen (hG _ hg)
  | add _ _ h1 h2 => exact .add h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2
  | mono hle _ h1 => exact .mono hle h1
  | congr he _ h1 => exact .congr (fun x hx => he _ (hU hx)) h1

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem aux_lem_32313 {C : AuxStruct76 X} {D : AuxStruct76 Y} (hC : auxDef_101 C) (hD : auxDef_101 D) : auxDef_101 (C.aux_decl_100 D) := by
  refine ⟨hC.1.prod hD.1, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (hD.2 g hg).comp contDiff_snd.contDiffOn fun p hp => hp.2

theorem aux_lem_25043 {C : AuxStruct76 X} (hC : auxDef_101 C) : auxDef_101 (C.ext Y) := by
  refine ⟨hC.1.prod isOpen_univ, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (l.contDiff.comp contDiff_snd).contDiffOn

theorem aux_lem_28003 {C : AuxStruct76 X} (hC : auxDef_101 C) {g : X → ℝ} (hg : ContDiffOn ℝ 1 g C.U) :
    auxDef_101 (C.aux_decl_367 g) := by
  refine ⟨hg.continuousOn.isOpen_inter_preimage hC.1 (isOpen_compl_singleton (x := (0 : ℝ))), ?_⟩
  rintro h (rfl | hh)
  · exact (hg.mono fun x hx => hx.1).inv fun x hx => hx.2
  · exact (hC.2 h hh).mono fun x hx => hx.1

theorem of_complex_lem_629 {C : AuxStruct76 X} {α α' K : ℕ} {ξ : X → X →L[ℝ] X} {c : X → ℂ} (h : aux_sym_5238 C α ξ K c)
    (hα : α ≤ α') : aux_sym_5238 C α' ξ K c := by
  obtain ⟨μ, A, k, g, h1, h2, h3, h4, h5, aux_sym_10106⟩ := h.ex
  exact ⟨h.diff, μ, A, k, g, h1.trans hα, h2, h3, fun e => of_norm_lem_11 (h4 e) hα,
    fun i => ⟨.mono hα (h5 i).1, (h5 i).2⟩, aux_sym_10106⟩

def aux_sym_2220 (X W : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ((X × W) × (ℂ × ℂ)) ≃L[ℝ] (((X × ℂ) × W) × ℂ) where
  toFun p := (((p.1.1, p.2.1), p.1.2), p.2.2)
  invFun q := ((q.1.1.1, q.1.2), (q.1.1.2, q.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end AuxNs1566.K.FinrankLinearMapNs2

namespace AuxNs1566.K

open Metric Set Module Filter Topology AuxNs2291 FinrankLinearMapNs2

theorem aux_lem_27886 (h1 : AuxNs249) (h_step_30231 : normDef_35) (h2b : complexDerivNormDef_6) (h_step_53852 : normDef_3) (h7 : aux_sym_3205) : auxDef_2202 := by
  classical
  intro X _ _ _ C D K b ξ η r g c hK hb hN hD hr hg h_step_43032 hFI hc h_step_31753 M W _ _ _ hM V _ _ _ F hF Z aux_sym_5944
  set Dg : AuxStruct76 (ℂ × ℂ) := ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).aux_decl_367 g).G⟩ with h_step_5815
  have hSP := aux_lem_32313 hN.smooth hD
  have hS0 : auxDef_101 ((C.aux_decl_100 D).ext W) := aux_lem_25043 hSP
  have hS1 : auxDef_101 (((C.aux_decl_100 D).ext W).ext ℂ) := aux_lem_25043 hS0
  have hK0 : aux_sym_8569 ((C.aux_decl_100 D).ext W) b := (h_step_30231 _ W (C.aux_decl_100 D) ⟨univ, ∅⟩ b).2.1 hSP h_step_31753
  have hK1 : aux_sym_8569 (((C.aux_decl_100 D).ext W).ext ℂ) b := (h_step_30231 _ ℂ _ D b).2.1 hS0 hK0
  have hg1 : aux_sym_7951 (((C.aux_decl_100 D).ext W).ext ℂ) 2 (fun q => g (q.1.1.2, q.2)) := by
    refine aux_lem_6654 (C := D.ext ℂ) (D := ((C.aux_decl_100 D).ext W).ext ℂ) (fun q : ((X × ℂ) × W) × ℂ => (q.1.1.2, q.2))
      (fun q hq => ⟨hq.1.1.2, mem_univ _⟩) ?_ hg
    rintro h (⟨f, hf, rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨_, Or.inr ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨l, rfl⟩
  have hK2 := (h2b _ _ b 2 hS1).2.1 _ hg1 hK1
  have hS2 := aux_lem_28003 hS1 ((h1 _ _).1 hS1 ℝ 2 _ (aux_sym_10963 h1 hg1))
  have h_step_27826 := (h_step_53852 X W C 30 ξ (by norm_num) hN).2.1
  obtain ⟨hN', h_step_9366⟩ := (h_step_53852 _ _ (C.ext W) 30 _ (by norm_num) h_step_27826).2.2 Dg η h_step_43032
  have hK' : aux_sym_8569 ((C.ext W).aux_decl_100 Dg) (fun m => b (1 * m + 2 + 3)) := by
    refine (h_step_30231 _ _ _ ((C.ext W).aux_decl_100 Dg) _).1 (aux_sym_2220 X W) 1 le_rfl hS2 hN'.smooth.1
      (fun p hp => ⟨⟨⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩, mem_univ _⟩, hp.2.2.ne'⟩)
      (aux_sym_2220 X W).injective.injOn (fun p _ => ⟨(aux_sym_2220 X W).differentiableAt, by
        rw [(aux_sym_2220 X W).fderiv]; exact (aux_sym_2220 X W).bijective⟩) ?_ hK2
    rintro h (⟨_, (⟨f, hf, rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨_, (rfl | ⟨f, hf, rfl⟩ | ⟨l, rfl⟩), rfl⟩)
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inl rfl), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inl ⟨_, Or.inr ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inr ⟨l, rfl⟩)), fun _ _ => rfl⟩
  have aux_sym_2568 : normDef_36 (((C.aux_decl_100 D).ext W).aux_decl_76 fun x => r x.1.2) M F := by
    intro l
    refine aux_sym_8257 (C := (C.aux_decl_100 (D.aux_decl_76 r)).ext W)
      (C' := ((C.aux_decl_100 D).ext W).aux_decl_76 fun x => r x.1.2) (fun x hx => hx) ?_ (hF l)
    rintro h (⟨_, (⟨f, hf, rfl⟩ | ⟨_, (rfl | rfl | hf), rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inr ⟨_, hf, rfl⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))
  obtain ⟨F', hF', h_step_36822⟩ := (h2b _ _ b M hS0).2.2 _ V F aux_sym_2568
  have h_step_43978 : normDef_36 ((C.ext W).aux_decl_100 Dg) (M + 30) (fun p => F' (aux_sym_2220 X W p)) := by
    intro l
    refine .mono (by omega) (aux_lem_6654 (C := ((C.aux_decl_100 D).ext W).ext ℂ) (D := (C.ext W).aux_decl_100 Dg) (aux_sym_2220 X W)
      (fun p hp => ⟨⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩, mem_univ _⟩) ?_ (hF' l))
    rintro h (⟨_, (⟨_, (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩), rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inl ⟨f, hf, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inr ⟨l, rfl⟩), rfl⟩
  set ι : (X × ℂ) × W → (X × W) × (ℂ × ℂ) := fun x => (aux_sym_2220 X W).symm (x, r x.1.2) with hι
  have h_step_18950 : Function.Injective ι := fun x y h =>
    congrArg Prod.fst ((aux_sym_2220 X W).symm.injective h)
  have hfr : finrank ℝ ((X × W) × (ℂ × ℂ)) = finrank ℝ ((X × ℂ) × W) + 2 := by
    simp only [finrank_prod, Complex.finrank_real_complex]; omega
  have hres := h7 _ V ((C.ext W).aux_decl_100 Dg) (M + 30) K _ _ (fun p => c p.2) (fun p => F' (aux_sym_2220 X W p))
    (Z.image ι) (by omega) hK (by rw [hfr, finrank_prod]; omega) (fun _ _ h => hb (by omega)) hK'
    (aux_lem_25196 hN' (by omega)) (of_complex_lem_629 (h_step_9366 K c hFI) (by omega)) h_step_43978 ?_
  · rw [Finset.card_image_of_injective _ h_step_18950] at hres
    refine hres.trans (Nat.mul_le_mul_left _ (hb ?_))
    have h_step_42554 : 1 ≤ (M + 30) ^ 10 := Nat.one_le_pow _ _ (by omega)
    have : 30 * (M + 30) ^ 10 ≤ (M + 30) ^ 11 := by
      rw [pow_succ' (M + 30) 10]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨hxU, hx0, hxb⟩ := aux_sym_5944 x hx
  have h_step_43544 : x ∈ ((C.aux_decl_100 D).ext W).U := hxU
  have hz : x.1.2 ∈ D.U := hxU.1.2
  have hpU : ι x ∈ ((C.ext W).aux_decl_100 Dg).U := ⟨⟨hxU.1.1, mem_univ _⟩, hz, (hc _ hz).1⟩
  refine ⟨hpU, Prod.ext ((h_step_36822 x h_step_43544).symm.trans hx0) (hc _ hz).2.1, ?_⟩
  have aux_sym_5884 := (deriv_lem_12 h1 hN'.smooth h_step_43978 hpU).hasFDerivAt
  have aux_sym_7769 : DifferentiableAt ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) :=
    ((h_step_9366 K c hFI).diff.differentiableOn one_ne_zero).differentiableAt (hN'.smooth.1.mem_nhds hpU)
  have aux_sym_8177 : DifferentiableAt ℝ (fun y : (X × ℂ) × W => r y.1.2) x :=
    ((hr.differentiableOn one_ne_zero).differentiableAt (hD.1.mem_nhds hz)).comp x (by fun_prop)
  have h_step_34716 : HasFDerivAt ι (((aux_sym_2220 X W).symm : _ →L[ℝ] _).comp ((ContinuousLinearMap.id ℝ _).prod
      (fderiv ℝ (fun y : (X × ℂ) × W => r y.1.2) x))) x :=
    (aux_sym_2220 X W).symm.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk aux_sym_8177.hasFDerivAt)
  have h_step_13461 := hS0.1.mem_nhds h_step_43544
  have e1 := ((aux_sym_5884.comp x h_step_34716).congr_of_eventuallyEq (f₁ := F)
    (mem_of_superset h_step_13461 fun y hy => h_step_36822 y hy)).fderiv
  have e2 := ((aux_sym_7769.hasFDerivAt.comp x h_step_34716).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ))
    (mem_of_superset h_step_13461 fun y hy => (hc _ hy.1.2).2.1.symm)).unique (hasFDerivAt_const 0 x)
  have aux_sym_8253 : HasFDerivAt (fun y : ℂ => (aux_sym_2220 X W).symm (x, y)) (((aux_sym_2220 X W).symm : _ →L[ℝ] _).comp
      (ContinuousLinearMap.inr ℝ ((X × ℂ) × W) ℂ)) (r x.1.2) :=
    (aux_sym_2220 X W).symm.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right x _)
  have aux_sym_7858 : fderiv ℝ (fun y => c (x.1.2, y)) (r x.1.2) = _ :=
    (HasFDerivAt.comp (r x.1.2) (f := fun y : ℂ => (aux_sym_2220 X W).symm (x, y)) aux_sym_7769.hasFDerivAt aux_sym_8253).fderiv
  have hinj : Function.Injective
      (fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => (F' (aux_sym_2220 X W p), c p.2)) (ι x)) := by
    rw [(aux_sym_5884.prodMk aux_sym_7769.hasFDerivAt).fderiv, injective_iff_map_eq_zero]
    intro ζ hζ
    obtain ⟨⟨z, y⟩, rfl⟩ := (aux_sym_2220 X W).symm.surjective ζ
    set y' := fderiv ℝ (fun y : (X × ℂ) × W => r y.1.2) x z with hy'
    have h_step_31253 : (aux_sym_2220 X W).symm (z, y) = (aux_sym_2220 X W).symm (z, y') + (aux_sym_2220 X W).symm (0, y - y') := by
      rw [← map_add]; simp
    have aux_sym_5336 : fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) ((aux_sym_2220 X W).symm (z, y')) = 0 :=
      DFunLike.congr_fun e2 z
    have aux_sym_5555 : fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) ((aux_sym_2220 X W).symm (z, y)) = 0 :=
      congrArg Prod.snd hζ
    rw [h_step_31253, map_add, aux_sym_5336, zero_add] at aux_sym_5555
    have aux_sym_3657 : y - y' = 0 := (hc _ hz).2.2.1 (by rw [aux_sym_7858, map_zero]; exact aux_sym_5555)
    have aux_sym_9236 : y = y' := sub_eq_zero.1 aux_sym_3657
    have aux_sym_4183 : z = 0 := hxb.1 (by
      rw [e1, map_zero]
      have := congrArg Prod.fst hζ
      rw [aux_sym_9236] at this
      exact this)
    rw [aux_sym_9236, hy', aux_sym_4183, map_zero]
    exact map_zero _
  have hV : finrank ℝ ((X × ℂ) × W) = finrank ℝ V :=
    (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap hxb).finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => (F' (aux_sym_2220 X W p), c p.2)) (ι x)).toLinearMap)
    (by rw [hfr, hV, finrank_prod, Complex.finrank_real_complex])).1 hinj⟩

end AuxNs1566.K
