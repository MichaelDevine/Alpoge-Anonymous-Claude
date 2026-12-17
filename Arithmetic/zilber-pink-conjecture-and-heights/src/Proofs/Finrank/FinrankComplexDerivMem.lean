import Mathlib
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleIff

set_option autoImplicit false

namespace aux_sym_3620.aux_sym_10360

open AuxNs1566.K AuxNs1566.K.AuxNs2291 AuxNs1566.K.FinrankLinearMapNs2 AuxNs1566.K.MatrixDetNs42 AuxNs1566.K.AuxNs4438 AuxNs1566.K.AuxNs5645 Set Module Function Filter Topology
open AuxNs6402 (aux_sym_6047 W pull aux_sym_10453)

section
variable {X V Λ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ X] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Λ]

theorem frequently_nhds_mem_of_finrank_lem (hd : finrank ℝ X = finrank ℝ V) {Φ : X → V} (h : ContDiff ℝ 1 Φ) {D : Set X} (h_step_36445 : IsOpen D)
    (aux_sym_6630 : Dense D) (Z : Finset X) {y : V} (aux_sym_5944 : ∀ x ∈ Z, x ∈ aux_sym_8954 univ Φ ∧ Φ x = y) {O : Set X} (h_step_54488 : IsOpen O)
    (hO : ∀ x ∈ Z, x ∈ O) : ∃ᶠ v in 𝓝 y, v ∈ auxDef_4963 (O ∩ D) Φ Z.card := by
  classical
  induction Z using Finset.induction_on generalizing O with
  | empty => exact Frequently.of_forall fun v => ⟨∅, le_rfl, by simp⟩
  | insert x Z hx ih =>
    obtain ⟨A, B, h_step_37086, h_step_25589, hA, hB, aux_sym_8253⟩ := SeparatedNhds.of_singleton_finset hx
    have m := aux_sym_5944 x (Finset.mem_insert_self x Z)
    have e : auxDef_4963 (O ∩ A) Φ 1 ∈ 𝓝 y := (of_finrank_lem_12 hd (h_step_54488.inter h_step_37086) h.contDiffOn).mem_nhds ⟨{x}, le_rfl, fun z hz =>
      Finset.mem_singleton.1 hz ▸ ⟨⟨⟨hO x (Finset.mem_insert_self x Z), hA rfl⟩, m.1.2⟩, m.2⟩⟩
    refine frequently_iff.2 fun {T} hT => ?_
    obtain ⟨v, ⟨v1, Y, aux_sym_2778, y2⟩, v2⟩ := frequently_iff.1 (ih (fun z hz => aux_sym_5944 z (Finset.mem_insert_of_mem hz)) (h_step_54488.inter h_step_25589)
      fun z hz => ⟨hO z (Finset.mem_insert_of_mem hz), hB hz⟩) (inter_mem (interior_mem_nhds.2 hT) e)
    obtain ⟨z, hz⟩ := Finset.card_pos.1 aux_sym_2778
    obtain ⟨w, ⟨aux_sym_3055, aux_sym_2416, Y', aux_sym_9490, aux_sym_4648⟩, h_step_39768⟩ := aux_sym_6630.inter_open_nonempty _ ((aux_sym_4925 hd (h_step_54488.inter h_step_37086) h.contDiffOn).1.inter
      (((isOpen_interior (s := T)).inter (of_finrank_lem_12 (N := Z.card) hd ((h_step_54488.inter h_step_25589).inter h_step_36445) h.contDiffOn)).preimage h.continuous))
      ⟨z, (y2 z hz).1, by rw [mem_preimage, (y2 z hz).2]; exact ⟨v1, v2⟩⟩
    refine ⟨Φ w, interior_subset aux_sym_2416, insert w Y', ?_, Finset.forall_mem_insert _ _ _ |>.2
      ⟨⟨⟨⟨aux_sym_3055.1.1, h_step_39768⟩, aux_sym_3055.2⟩, rfl⟩, fun u hu => ⟨⟨⟨(aux_sym_4648 u hu).1.1.1.1, (aux_sym_4648 u hu).1.1.2⟩, (aux_sym_4648 u hu).1.2⟩, (aux_sym_4648 u hu).2⟩⟩⟩
    rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem fun hw =>
      disjoint_left.1 aux_sym_8253 aux_sym_3055.1.2 (aux_sym_4648 w hw).1.1.1.2]
    exact Nat.succ_le_succ aux_sym_9490

theorem aux_lem_3279 {C : AuxStruct76 X} {d B N : ℕ} (hC : auxDef_101 C) (hU : C.U = univ) (hB : AuxNs5826 (C.ext Λ) d B)
    (hd : finrank ℝ X = finrank ℝ V) {r : X → Λ} (hr : Differentiable ℝ r) {p : X × Λ → Λ} (pp : normDef_36 (C.ext Λ) d p)
    (p0 : ∀ x, p (x, r x) = 0) {F : X × Λ → V} (aux_sym_6514 : normDef_36 (C.ext Λ) d F) {D : Set X} {y : V}
    (hD : ∀ x ∈ D, ∀ τ, HasDerivAt (fun t : ℝ => p (x, r x + t • τ)) 0 0 → τ = 0)
    (hy : y ∈ auxDef_4963 D (fun x => F (x, r x)) N) : N ≤ B := by
  classical
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := hy
  have m : ∀ q, q ∈ (C.ext Λ).U := fun q => ⟨hU ▸ trivial, trivial⟩
  refine (aux_sym_7014.trans (Finset.card_image_of_injective Z (f := fun x => (x, r x)) fun _ _ e => congrArg Prod.fst e).ge).trans
    (hB _ (fun q => (F q - y, p q)) (of_norm_lem_26 (fun l => .congr (fun q _ => (map_sub l _ _).trans (sub_eq_add_neg _ _))
      (.add (aux_sym_6514 l) (.mono d.zero_le (.const (-l y))))) pp) _ fun q hq => ?_)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
  have aux_sym_5884 := (deriv_lem_12 aux_lem_6537 (aux_lem_25043 hC) aux_sym_6514 (m (x, r x))).hasFDerivAt
  have dp := (deriv_lem_12 aux_lem_6537 (aux_lem_25043 hC) pp (m (x, r x))).hasFDerivAt
  have aux_sym_8177 := (hasFDerivAt_id x).prodMk (hr x).hasFDerivAt
  refine ⟨m _, Prod.ext (sub_eq_zero.2 (aux_sym_619 x hx).2) (p0 x), bijective_of_finrank_lem (by simp [hd]) ?_⟩
  rw [((aux_sym_5884.sub_const y).prodMk dp).fderiv, injective_iff_map_eq_zero]
  intro ζ e
  have e1 : fderiv ℝ p (x, r x) (ζ.1, fderiv ℝ r x ζ.1) = 0 := DFunLike.congr_fun ((dp.comp x aux_sym_8177).unique
    ((hasFDerivAt_const 0 x).congr_of_eventuallyEq (Eventually.of_forall p0))) ζ.1
  have e2 := sub_eq_zero.1 (hD x (aux_sym_619 x hx).1.1 (ζ.2 - fderiv ℝ r x ζ.1) ((dp.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 x).prodMk (((hasDerivAt_id 0).smul_const _).const_add (r x))) (by simp)).congr_deriv (by
      rw [show ((0 : X), (1 : ℝ) • (ζ.2 - fderiv ℝ r x ζ.1)) = ζ - (ζ.1, fderiv ℝ r x ζ.1) from Prod.ext (by simp) (by simp),
        map_sub, e1, sub_zero]
      exact congrArg Prod.snd e)))
  have aux_sym_7858 : ζ.1 = 0 := (injective_iff_map_eq_zero _).1 (aux_sym_619 x hx).1.2 _ (by
    rw [HasFDerivAt.fderiv (f := fun x => F (x, r x)) (aux_sym_5884.comp x aux_sym_8177)]
    exact (congrArg (fderiv ℝ F (x, r x)) (show (ζ.1, fderiv ℝ r x ζ.1) = ζ from Prod.ext rfl e2.symm)).trans
      (congrArg Prod.fst e))
  exact Prod.ext aux_sym_7858 (e2.trans (by rw [aux_sym_7858, map_zero]; rfl))

omit [FiniteDimensional ℝ Λ] in
theorem eq_zero_of_complex_finset_lem_5 {I κ ν : Type} [Fintype I] [Fintype κ] {n S : ℕ} {L L' : List (aux_sym_6047 I)} {φ : ν → aux_sym_10302 I} (hE : Ext L φ L')
    (hL : ∀ f ∈ L, aux_sym_10453 f) (hφ : ∀ a, auxDef_11768 (φ a)) (e : Fin n × I ↪ κ) (r : (κ → ℝ) → Λ)
    (hr : ∀ i a, ∃ l : Λ →L[ℝ] ℂ, ∀ x, φ a (x ∘ fun j => e (i, j)) = l (r x)) {H : κ → aux_sym_6047 κ} {P : Finset (κ → ℝ)}
    (hH : ∀ i, H i ∈ W (aux_sym_1175 e L') ^ S) (hP : ∀ p ∈ P, (∀ i, H i p = 0) ∧ AuxNs6402.aux_sym_8954 H p) :
    ∃ F : (κ → ℝ) × Λ → κ → ℝ, normDef_36 ((aux_sym_8582 (aux_sym_1175 e L)).ext Λ) S F ∧ ContDiff ℝ 1 (fun x => F (x, r x)) ∧
      ∀ x ∈ P, x ∈ aux_sym_8954 univ (fun x => F (x, r x)) ∧ F (x, r x) = 0 := by
  have aux_sym_10448 := of_list_lem_13 (aux_mem_lem_2366 e (L := L') fun f hf k => by
    rcases hE f hf with u | ⟨a, rfl | rfl⟩
    exacts [hL f u k, Complex.reCLM.contDiff.comp (hφ a k), Complex.imCLM.contDiff.comp (hφ a k)])
  have h_step_46027 := fun i => mem_of_list_lem_23 S _ (hH i)
  obtain ⟨F, f1, f2⟩ := eq_of_norm_lem_6 (C := (aux_sym_8582 (aux_sym_1175 e L)).ext Λ) (fun x => (x, r x)) 1 (by
    rintro _ (⟨i, rfl⟩ | u)
    · exact ⟨_, .gen (Or.inl ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩), fun _ _ => rfl⟩
    obtain ⟨i, f, hf, rfl⟩ := aux_iff_lem_1019.1 u
    rcases hE f hf with u | ⟨a, rfl | rfl⟩
    · exact ⟨_, .gen (Or.inl ⟨_, Or.inr (aux_iff_lem_1019.2 ⟨i, f, u, rfl⟩), rfl⟩), fun _ _ => rfl⟩
    · exact (hr i a).elim fun l h => ⟨_, .gen (Or.inr ⟨Complex.reCLM.comp l, rfl⟩), fun x _ => congrArg Complex.re (h x)⟩
    · exact (hr i a).elim fun l h => ⟨_, .gen (Or.inr ⟨Complex.imCLM.comp l, rfl⟩), fun x _ => congrArg Complex.im (h x)⟩)
    (aux_lem_10107 (F := fun x i => H i x) h_step_46027)
  refine ⟨F, one_mul S ▸ f1, ?_⟩
  simp only [← f2 _ trivial]
  exact ⟨contDiffOn_univ.1 (aux_lem_22232 aux_sym_10448 (aux_lem_10107 h_step_46027)), fun x hx =>
    ⟨⟨trivial, (aux_iff_lem_395 aux_sym_10448 h_step_46027 x).1 (hP x hx).2⟩, funext (hP x hx).1⟩⟩
end

theorem aux_lem_6998 : auxDef_3765 := by
  intro I _ _ L L' c b ν _ φ q hb h hL hν hφ hq h0 hD hE κ _ _ n e S H P h1 h2 h3 hH hP
  classical
  have a := aux_sym_2364 (hb.trans h1)
  have s : S * S * 2 + S + S ≤ S ^ 4 := by
    nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  have aux_sym_10448 := of_list_lem_13 (aux_mem_lem_2366 e hL)
  have aux_sym_2139 : ∀ w : Fin n × ν, ContDiff ℝ 1 fun x : κ → ℝ => φ w.2 (x ∘ fun j => e (w.1, j)) := fun w =>
    (hφ w.2 1).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)
  obtain ⟨F, f1, f2, aux_sym_2616⟩ := eq_zero_of_complex_finset_lem_5 hE hL hφ e (fun x (w : Fin n × ν) => φ w.2 (x ∘ fun j => e (w.1, j)))
    (fun i a => ⟨.proj (i, a), fun _ => rfl⟩) hH hP
  let D : Fin n × ν → Set (κ → ℝ) := fun w => (fun x => x ∘ fun j => e (w.1, j)) ⁻¹'
    {x | ∑ k ∈ Finset.range b, (k + 1) * q w.2 (k + 1) x * φ w.2 x ^ k ≠ 0}
  have h_step_36445 : ∀ w, IsOpen (D w) := fun w => isOpen_ne_fun (continuous_finset_sum _ fun k _ => (continuous_const.mul
    (contDiffOn_univ.1 (aux_lem_22232 aux_sym_10448 (aux_lem_31108 e w.1 (hq w.2 (k + 1))))).continuous).mul ((aux_sym_2139 w).continuous.pow k))
    continuous_const
  obtain ⟨y, hy⟩ := (frequently_nhds_mem_of_finrank_lem rfl f2 (isOpen_iInter_of_finite h_step_36445) (dense_iInter_of_isOpen h_step_36445 fun w => (hD w.2).preimage
    ((ContinuousLinearMap.pi fun j => (.proj (e (w.1, j)) : (κ → ℝ) →L[ℝ] ℝ)).isOpenMap
      (Injective.surjective_comp_right (e.injective.comp (Prod.mk_right_injective w.1))))) P aux_sym_2616 isOpen_univ
    fun _ _ => trivial).exists
  have mul := (aux_lem_6537 _ ((aux_sym_8582 (aux_sym_1175 e L)).ext (Fin n × ν → ℂ))).2.2.2.2.2.2
  have aux_sym_9569 : ∀ w k, normDef_36 ((aux_sym_8582 (aux_sym_1175 e L)).ext (Fin n × ν → ℂ)) k fun p => p.2 w ^ k := fun w k => by
    induction k with
    | zero => exact fun l => .congr (fun _ _ => congrArg l (pow_zero _)) (.const (l 1))
    | succ k ih => simpa only [pow_succ] using mul k 1 _ (fun p => p.2 w) ih fun l => .gen (Or.inr ⟨l.comp (.proj w), rfl⟩)
  refine (aux_lem_3279 aux_sym_10448 rfl (aux_lem_7467 h hL e h1 h3 (2 ^ S) _ ?_) rfl (differentiable_pi.2 fun w => (aux_sym_2139 w).differentiable one_ne_zero)
    (p := fun p w => ∑ k ∈ Finset.range (b + 1), q w.2 k (p.1 ∘ fun j => e (w.1, j)) * p.2 w ^ k) (fun l => ?_)
    (fun x => funext fun w => h0 _ _) (of_norm_lem_11 f1 (by omega)) (fun x hx τ u => funext fun w => ?_) hy).trans ?_
  · have := Nat.mul_le_mul h3 (hν.trans h1)
    simp only [finrank_pi_fintype, Complex.finrank_real_complex, finrank_self, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, Fintype.card_prod, Fintype.card_fin]
    omega
  · refine .congr (fun p _ => ?_) (sum_lem_34 Finset.univ fun w => sum_lem_34 Finset.univ fun k : Fin (b + 1) =>
      (mul b k _ _ (fun l => aux_sym_2556 (aux_lem_31108 e w.1 (hq w.2 k) l)) (aux_sym_9569 w k) (l.comp (.single ℝ (fun _ => ℂ) w))).mono (by omega))
    rw [← ContinuousLinearMap.sum_comp_single (L := l)]
    exact Finset.sum_congr rfl fun w _ => (congrArg _ (Finset.sum_range _)).trans (map_sum _ _ _)
  · have v := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range (b + 1)) => ((((hasDerivAt_id (0 : ℝ)).smul_const (τ w)).const_add
      (φ w.2 (x ∘ fun j => e (w.1, j)))).fun_pow k).const_mul (q w.2 k (x ∘ fun j => e (w.1, j)))).unique
        (hasDerivAt_pi.1 u w)
    refine (mul_eq_zero.1 (Eq.trans ?_ v)).resolve_left (mem_iInter.1 hx.2 w)
    rw [Finset.sum_range_succ', Finset.sum_mul]
    simp [mul_assoc, mul_left_comm]
  · exact (aux_le_lem_3308 le_rfl (max_le le_rfl (by omega))).trans (aux_eq_lem_7971 c 1 S).le

end aux_sym_3620.aux_sym_10360
