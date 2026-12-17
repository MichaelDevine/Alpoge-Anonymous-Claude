import Mathlib
import Proofs.LinearMap.FinrankLinearMapComplex2
import Proofs.Matrix.MatrixDetFinrankMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs1566.K.AuxNs4438

open Metric Set Module Filter Topology AuxNs2291 FinrankLinearMapNs2 MatrixDetNs42

theorem aux_eq_lem_11696 {X Y : Type} {C : AuxStruct76 X} {D : AuxStruct76 Y} (φ : Y → X) (e : ℕ)
    (hG : ∀ h ∈ D.G, ∃ f, aux_sym_7951 C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) {d : ℕ} {h : Y → ℝ} (hh : aux_sym_7951 D d h) :
    ∃ f, aux_sym_7951 C (e * d) f ∧ ∀ y ∈ D.U, h y = f (φ y) := by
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

theorem eq_of_norm_lem_6 {X Y V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {C : AuxStruct76 X} {D : AuxStruct76 Y} (φ : Y → X) (e : ℕ)
    (hG : ∀ h ∈ D.G, ∃ f, aux_sym_7951 C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) {d : ℕ} {F : Y → V} (hF : normDef_36 D d F) :
    ∃ F', normDef_36 C (e * d) F' ∧ ∀ y ∈ D.U, F y = F' (φ y) := by
  let B := Module.finBasis ℝ V
  choose f hf he using fun i => aux_eq_lem_11696 φ e hG (hF (co B i))
  refine ⟨fun x => ∑ i, f i x • B i, fun l => ?_, fun y hy => ?_⟩
  · refine .congr (fun x _ => ?_) (sum_lem_34 Finset.univ fun i => aux_lem_31517 (hf i) (l (B i)))
    simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
  · conv_lhs => rw [← B.sum_repr (F y)]
    exact Finset.sum_congr rfl fun i _ => by rw [← he i y hy]; rfl

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

omit [FiniteDimensional ℝ Y] in
theorem of_deriv_lem_4 {C : AuxStruct76 X} {D : AuxStruct76 Y} (φ : Y → X) (e d n : ℕ) (hC : auxDef_101 C) (hD : IsOpen D.U)
    (hm : MapsTo φ D.U C.U) (hi : InjOn φ D.U)
    (hφ : ∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y))
    (hG : ∀ h ∈ D.G, ∃ f, aux_sym_7951 C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) (h : AuxNs5826 C (e * d) n) : AuxNs5826 D d n := by
  classical
  intro V _ _ _ F hF Z aux_sym_5944
  obtain ⟨F', hF', he⟩ := eq_of_norm_lem_6 φ e hG hF
  rw [← Finset.card_image_of_injOn (f := φ) fun a ha b hb => hi (aux_sym_5944 a ha).1 (aux_sym_5944 b hb).1]
  refine h V F' hF' _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨h1, h2, h3⟩ := aux_sym_5944 y hy
  refine ⟨hm h1, (he y h1).symm.trans h2, ?_⟩
  have e1 := (((deriv_lem_12 aux_lem_6537 hC hF' (hm h1)).hasFDerivAt.comp y
    (hφ y h1).1.hasFDerivAt).congr_of_eventuallyEq (f₁ := F) (mem_of_superset (hD.mem_nhds h1) he)).fderiv
  rw [e1] at h3
  exact (Function.Bijective.of_comp_iff (⇑(fderiv ℝ F' (φ y))) (hφ y h1).2).1 h3

theorem aux_sym_2556 {X W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {C : AuxStruct76 X} {d : ℕ} {f : X → ℝ}
    (h : aux_sym_7951 C d f) : aux_sym_7951 (C.ext W) d (fun p => f p.1) :=
  aux_lem_6654 (C := C) (D := C.ext W) Prod.fst (fun _ hp => hp.1) (fun g hg => Or.inl ⟨g, hg, rfl⟩) h

theorem of_deriv_lem_5 {C : AuxStruct76 X} {D : AuxStruct76 Y} {b : ℕ → ℕ} (φ : Y → X) (e : ℕ) (he : 1 ≤ e) (hC : auxDef_101 C)
    (hD : IsOpen D.U) (hm : MapsTo φ D.U C.U) (hi : InjOn φ D.U)
    (hφ : ∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y))
    (hG : ∀ h ∈ D.G, ∃ f, aux_sym_7951 C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) (h : aux_sym_8569 C b) :
    aux_sym_8569 D (fun M => b (e * M)) := by
  intro M W _ _ _ hM
  rcases D.U.eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
  · intro V _ _ _ F _ Z aux_sym_5944
    rw [Finset.eq_empty_of_forall_notMem (s := Z) fun x hx => by
      have := (aux_sym_5944 x hx).1.1; rw [h0] at this; exact this]
    exact Nat.zero_le _
  have hd : finrank ℝ Y = finrank ℝ X :=
    (LinearEquiv.ofBijective (fderiv ℝ φ y₀).toLinearMap (hφ y₀ hy₀).2).finrank_eq
  refine of_deriv_lem_4 (C := C.ext W) (D := D.ext W) (Prod.map φ id) e M _ (aux_lem_25043 hC)
    (hD.prod isOpen_univ) (fun p hp => ⟨hm hp.1, mem_univ _⟩)
    (fun p hp q hq hpq => Prod.ext (hi hp.1 hq.1 (congrArg Prod.fst hpq)) (Prod.ext_iff.1 hpq).2)
    (fun p hp => ?_) ?_ (h (e * M) W (by nlinarith))
  · have := (hφ p.1 hp.1).1.hasFDerivAt.prodMap p (hasFDerivAt_id p.2)
    refine ⟨this.differentiableAt, ?_⟩
    rw [this.fderiv]
    exact (hφ p.1 hp.1).2.prodMap Function.bijective_id
  · rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
    · obtain ⟨f, hf, e1⟩ := hG g hg
      exact ⟨_, aux_sym_2556 hf, fun p hp => e1 _ hp.1⟩
    · exact ⟨_, .mono he (.gen (Or.inr ⟨l, rfl⟩)), fun _ _ => rfl⟩

theorem aux_lem_15360 {C : AuxStruct76 X} {b : ℕ → ℕ} (hC : auxDef_101 C) (h : aux_sym_8569 C b) : aux_sym_8569 (C.ext Y) b := by
  intro M W _ _ _ hM
  let φ := ContinuousLinearEquiv.prodAssoc ℝ X Y W
  refine of_deriv_lem_4 (C := C.ext (Y × W)) (D := (C.ext Y).ext W) φ 1 M _ (aux_lem_25043 hC)
    (aux_lem_25043 (aux_lem_25043 hC)).1 (fun p hp => ⟨hp.1.1, mem_univ _⟩) φ.injective.injOn
    (fun p _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact φ.bijective⟩) ?_ ?_
  · rintro _ (⟨_, (⟨g, hg, rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr ⟨l.comp (.fst ℝ Y W), rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr ⟨l.comp (.snd ℝ Y W), rfl⟩), fun _ _ => rfl⟩
  · rw [one_mul]
    exact h M (Y × W) (by rw [finrank_prod] at hM ⊢; omega)

theorem of_finrank_lem_11 {C : AuxStruct76 X} {b : ℕ → ℕ} (hC : auxDef_101 C) (h : aux_sym_8569 C b) (M : ℕ) (hM : finrank ℝ X ≤ M) :
    AuxNs5826 C M (b M) := by
  let φ := ContinuousLinearMap.inl ℝ X (Fin 0 → ℝ)
  have hb : Function.Bijective φ :=
    ⟨fun _ _ h => congrArg Prod.fst h, fun p => ⟨p.1, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩
  refine of_deriv_lem_4 (C := C.ext (Fin 0 → ℝ)) (D := C) φ 1 M _ (aux_lem_25043 hC) hC.1
    (fun p hp => ⟨hp, mem_univ _⟩) hb.1.injOn
    (fun p _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact hb⟩)
    (fun g hg => ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩) ?_
  rw [one_mul]
  exact h M _ (by simpa using hM)

omit [FiniteDimensional ℝ X] in
theorem aux_lem_10729 {C D : AuxStruct76 X} {b : ℕ → ℕ} (hU : D.U = C.U) (hG : D.G ⊆ C.G) (h : aux_sym_8569 C b) : aux_sym_8569 D b := by
  intro M W _ _ _ hM V _ _ _ F hF Z aux_sym_5944
  refine h M W hM V F (fun l => aux_sym_8257 (C := D.ext W) (C' := C.ext W)
    (fun p hp => ⟨hU ▸ hp.1, hp.2⟩) ?_ (hF l)) Z fun x hx =>
      ⟨⟨hU ▸ (aux_sym_5944 x hx).1.1, mem_univ _⟩, (aux_sym_5944 x hx).2⟩
  rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
  · exact Or.inl ⟨g, hG hg, rfl⟩
  · exact Or.inr ⟨l, rfl⟩

omit [FiniteDimensional ℝ X] in
theorem of_i_union_lem_3 {C : AuxStruct76 X} {b : ℕ → ℕ} (n : ℕ) (O : Fin n → Set X) (hO : C.U ⊆ ⋃ i, O i)
    (h : ∀ i, aux_sym_8569 ⟨C.U ∩ O i, C.G⟩ b) : aux_sym_8569 C (fun M => n * b M) := by
  classical
  intro M W _ _ _ hM V _ _ _ F hF Z aux_sym_5944
  have hsub : Z ⊆ Finset.univ.biUnion fun i => Z.filter fun p => p.1 ∈ O i := by
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hO (aux_sym_5944 p hp).1.1)
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc _ ≤ ∑ _i : Fin n, b M := Finset.sum_le_sum fun i _ =>
        h i M W hM V F (fun l => aux_sym_8257 (C := C.ext W) (C' := (⟨C.U ∩ O i, C.G⟩ : AuxStruct76 X).ext W)
          (fun p hp => ⟨hp.1.1, hp.2⟩) (fun _ hg => hg) (hF l)) _ fun p hp =>
          ⟨⟨⟨(aux_sym_5944 p (Finset.mem_filter.1 hp).1).1.1, (Finset.mem_filter.1 hp).2⟩, mem_univ _⟩,
            (aux_sym_5944 p (Finset.mem_filter.1 hp).1).2⟩
    _ = _ := by simp

theorem subst {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {C : AuxStruct76 X}
    (r : X → ℂ) {e : ℕ} {F : X → V} (hF : normDef_36 (C.aux_decl_76 r) e F) :
    ∃ F' : X × ℂ → V, normDef_36 (C.ext ℂ) e F' ∧ ∀ x ∈ C.U, F x = F' (x, r x) := by
  have := eq_of_norm_lem_6 (C := C.ext ℂ) (D := C.aux_decl_76 r) (fun x => (x, r x)) 1 (by
    rintro g (rfl | rfl | hg)
    · exact ⟨_, .gen (Or.inr ⟨Complex.reCLM, rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr ⟨Complex.imCLM, rfl⟩), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inl ⟨g, hg, rfl⟩), fun _ _ => rfl⟩) hF
  rwa [one_mul] at this

theorem aux_lem_15669 {C : AuxStruct76 X} {d n : ℕ} (hC : auxDef_101 C) (r : X → ℂ) (p : X × ℂ → ℂ)
    (hr : ∀ x ∈ C.U, DifferentiableAt ℝ r x) (hp : normDef_36 (C.ext ℂ) d p)
    (hpr : ∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x)))
    (h : AuxNs5826 (C.ext ℂ) d n) : AuxNs5826 (C.aux_decl_76 r) d n := by
  classical
  intro V _ _ _ F hF Z aux_sym_5944
  obtain ⟨F', hF', he⟩ := subst r hF
  rw [← Finset.card_image_of_injective Z (f := fun x => (x, r x)) fun _ _ h => congrArg Prod.fst h]
  refine h (V × ℂ) _ (of_norm_lem_26 hF' hp) _ fun q hq => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨h1, h2, h3⟩ := aux_sym_5944 x hx
  have hU : (x, r x) ∈ (C.ext ℂ).U := ⟨h1, mem_univ _⟩
  refine ⟨hU, Prod.ext ((he x h1).symm.trans h2) (hpr x h1).1, ?_⟩
  have aux_sym_5884 := (deriv_lem_12 aux_lem_6537 (aux_lem_25043 hC) hF' hU).hasFDerivAt
  have dp := (deriv_lem_12 aux_lem_6537 (aux_lem_25043 hC) hp hU).hasFDerivAt
  have h_step_34716 : HasFDerivAt (fun x => (x, r x)) ((ContinuousLinearMap.id ℝ X).prod (fderiv ℝ r x)) x :=
    (hasFDerivAt_id x).prodMk (hr x h1).hasFDerivAt
  have h_step_13461 := hC.1.mem_nhds h1
  have e1 := ((aux_sym_5884.comp x h_step_34716).congr_of_eventuallyEq (f₁ := F) (mem_of_superset h_step_13461 he)).fderiv
  have e2 := ((dp.comp x h_step_34716).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ))
    (mem_of_superset h_step_13461 fun y hy => (hpr y hy).1.symm)).unique (hasFDerivAt_const 0 x)
  have aux_sym_7858 : fderiv ℝ (fun y => p (x, y)) (r x) = _ :=
    (HasFDerivAt.comp (r x) (f := fun y : ℂ => (x, y)) dp (hasFDerivAt_prodMk_right x _)).fderiv
  have hinj : Function.Injective (fderiv ℝ (fun q => (F' q, p q)) (x, r x)) := by
    rw [(aux_sym_5884.prodMk dp).fderiv, injective_iff_map_eq_zero]
    rintro ⟨z, y⟩ hζ
    have aux_sym_5336 : fderiv ℝ p (x, r x) (z, fderiv ℝ r x z) = 0 := DFunLike.congr_fun e2 z
    have aux_sym_5555 : fderiv ℝ p (x, r x) (z, y) = 0 := congrArg Prod.snd hζ
    rw [show (z, y) = (z, fderiv ℝ r x z) + (0, y - fderiv ℝ r x z) by simp, map_add, aux_sym_5336,
      zero_add] at aux_sym_5555
    have aux_sym_9236 : y = fderiv ℝ r x z := sub_eq_zero.1 ((hpr x h1).2.1 (by rw [aux_sym_7858, map_zero]; exact aux_sym_5555))
    have aux_sym_4183 : z = 0 := h3.1 (by
      rw [e1, map_zero]
      have := congrArg Prod.fst hζ
      rw [aux_sym_9236] at this
      exact this)
    rw [aux_sym_9236, aux_sym_4183, map_zero]; rfl
  have hV : finrank ℝ X = finrank ℝ V :=
    (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap h3).finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (fun q => (F' q, p q)) (x, r x)).toLinearMap)
    (by rw [finrank_prod, finrank_prod, hV])).1 hinj⟩

theorem of_complex_deriv_lem_12 {C : AuxStruct76 X} {b : ℕ → ℕ} {e : ℕ} (hC : auxDef_101 C) (r : X → ℂ) (p : X × ℂ → ℂ)
    (hr : ContDiffOn ℝ 1 r C.U) (hp : normDef_36 (C.ext ℂ) e p)
    (hpr : ∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x)))
    (h : aux_sym_8569 C b) : aux_sym_8569 (C.aux_decl_76 r) (fun M => b (M + e + 2)) := by
  intro M W _ _ _ hM V _ _ _ F hF Z aux_sym_5944
  refine aux_lem_15669 (C := C.ext W) (d := M + e + 2) (aux_lem_25043 hC) (fun q => r q.1)
    (fun q => p (q.1.1, q.2)) (fun q hq => ((hr.differentiableOn one_ne_zero).differentiableAt
      (hC.1.mem_nhds hq.1)).comp q differentiableAt_fst) (fun l => .mono (d := e) (by omega) ?_)
    (fun q hq => hpr q.1 hq.1) (aux_lem_15360 hC h _ ℂ (by
      rw [finrank_prod, Complex.finrank_real_complex]; omega)) V F (fun l => .mono (d := M) (by omega) ?_) Z aux_sym_5944
  · refine aux_lem_6654 (C := C.ext ℂ) (D := (C.ext W).ext ℂ) (fun q => (q.1.1, q.2))
      (fun q hq => ⟨hq.1.1, mem_univ _⟩) ?_ (hp l)
    rintro _ (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨g, hg, rfl⟩, rfl⟩
    · exact Or.inr ⟨l, rfl⟩
  · refine aux_sym_8257 (C := (C.aux_decl_76 r).ext W) (C' := (C.ext W).aux_decl_76 fun q => r q.1) (fun _ hq => hq) ?_ (hF l)
    rintro _ (⟨_, (rfl | rfl | hg), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨_, hg, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))

theorem deriv_bijective_of_complex_lem {f : ℂ → ℂ} {w y : ℂ} (h : HasDerivAt f w y) (hw : w ≠ 0) :
    Function.Bijective (fderiv ℝ f y) := by
  have : ⇑(fderiv ℝ f y) = fun z => z * w := by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; funext z; simp
  rw [this]
  exact (Equiv.mulRight₀ w hw).bijective

theorem aux_lem_927 {C : AuxStruct76 X} {b : ℕ → ℕ} {e : ℕ} (hC : auxDef_101 C) {g : X → ℝ} (hg : aux_sym_7951 C e g)
    (h : aux_sym_8569 C b) : aux_sym_8569 (C.aux_decl_367 g) (fun M => b (M + e + 3)) := by
  have hL := aux_lem_28003 hC (aux_lem_13544 hC hg)
  let aux_sym_2711 : AuxStruct76 X := ⟨(C.aux_decl_367 g).U, C.G⟩
  have hS : auxDef_101 aux_sym_2711 := ⟨hL.1, fun f hf => hL.2 f (Or.inr hf)⟩
  have h1 : aux_sym_8569 aux_sym_2711 (fun M => b (1 * M)) := of_deriv_lem_5 (C := C) (D := aux_sym_2711) id 1 le_rfl hC hL.1
    (fun _ hx => hx.1) (injOn_id _)
    (fun y _ => ⟨differentiableAt_id, by rw [fderiv_id]; exact Function.bijective_id⟩)
    (fun f hf => ⟨f, .gen hf, fun _ _ => rfl⟩) h
  have hg' : aux_sym_7951 (aux_sym_2711.ext ℂ) e (fun q => g q.1) :=
    aux_sym_2556 (aux_sym_8257 (C := C) (C' := aux_sym_2711) (fun _ hx => hx.1) (fun _ hf => hf) hg)
  have h2 := of_complex_deriv_lem_12 (e := e + 1) hS (fun x => (((g x)⁻¹ : ℝ) : ℂ)) (fun q => (g q.1 : ℂ) * q.2 - 1)
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (hL.2 _ (Or.inl rfl)))
    ((iff_of_complex_lem_19 _ _).2 ⟨.congr (fun q _ => by simp [sub_eq_add_neg])
        (.add (.mul hg' (.gen (Or.inr ⟨Complex.reCLM, rfl⟩))) (.mono (Nat.zero_le _) (.const (-1)))),
      .congr (fun q _ => by simp) (.mul hg' (.gen (Or.inr ⟨Complex.imCLM, rfl⟩)))⟩)
    (fun x hx => by
      have hx' : (g x : ℂ) ≠ 0 := by exact_mod_cast hx.2
      refine ⟨by simp [hx'], deriv_bijective_of_complex_lem (w := g x) ?_ hx'⟩
      exact (((hasDerivAt_id _).const_mul (g x : ℂ)).sub_const 1).congr_deriv (mul_one _)) h1
  have e1 : (fun M => b (M + e + 3)) = fun M => b (1 * (M + (e + 1) + 2)) := by
    funext M; congr 1; omega
  rw [e1]
  refine aux_lem_10729 (C := aux_sym_2711.aux_decl_76 fun x => (((g x)⁻¹ : ℝ) : ℂ)) rfl ?_ h2
  rintro f (rfl | hf)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr hf)

end AuxNs1566.K.AuxNs4438

namespace AuxNs1566.K

open AuxNs4438

theorem aux_lem_13903 : normDef_35 := fun _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun φ e he hC hD hm hi hφ hG h => of_deriv_lem_5 φ e he hC hD hm hi hφ hG h, aux_lem_15360, of_finrank_lem_11, of_i_union_lem_3⟩

theorem aux_lem_30492 : complexDerivNormDef_6 := fun _ _ _ _ _ _ _ hC =>
  ⟨fun r p hr hp hpr h => of_complex_deriv_lem_12 hC r p hr hp hpr h, fun _ hg h => aux_lem_927 hC hg h,
    fun r _ _ _ _ _ hF => subst r hF⟩

end AuxNs1566.K
