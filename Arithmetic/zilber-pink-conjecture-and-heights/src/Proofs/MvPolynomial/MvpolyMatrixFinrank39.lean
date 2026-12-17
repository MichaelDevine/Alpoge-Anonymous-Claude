import Proofs.MvPolynomial.MvpolyMatrixFinrank43

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.C
open Matrix Complex aux_sym_9078 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}

theorem of_ring_hom_complex_lem_9 (D : AuxNs462 g r M 𝔲) {σ : ℂ ≃+* ℂ} {p p' : aux_sym_3628 (g + r)} (h : F.AuxNs39 (aux_sym_10858 g r) (co M) σ p p') :
    F.AuxNs39 (aux_sym_10858 g r) D.θ σ p p' := by
  obtain ⟨N, hN⟩ := aux_eq_lem_16590 D
  refine ⟨h.1, h.2.1, ?_⟩
  rw [show (fun i => σ (D.θ p i)) = aux_sym_176 D.α fun i => σ (co M p i) from funext fun i => by
    simp only [AuxNs462.θ, aux_sym_176, map_finsuppProd, map_pow]]
  exact aux_lem_7989 hN h.2.2
theorem mem_of_complex_finset_lem_3 (cl : aux_sym_5538) {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hg : aux_sym_8606 g M c 𝒯) {𝔥 : Lie (g + r)} {T : aux_sym_3628 (g + r)}
    (a : aux_sym_7570 𝔥 T) {x : aux_sym_3063 g r M → ℂ} (o : aux_sym_10349 𝒯 x) (h : ∀ n P, P.IsHomogeneous n → Over F.aux_sym_4014 P →
      (∀ y ∈ aux_sym_179 𝔥 T, eval (co M y) P = 0) → eval x P = 0) : ∃ y ∈ aux_sym_179 𝔥 T, aux_sym_5591 (co M y) x := by
  obtain ⟨-, -, d, im⟩ := cl g r M c 𝒯 hg 𝔥 T a
  refine im x o fun n P hP z => ?_
  have := d n P hP z
  clear hP z
  induction this using Submodule.span_induction with
  | mem Q q => exact h n Q q.1 q.2.1 q.2.2
  | zero => exact map_zero _
  | add _ _ _ _ a b => rw [map_add, a, b, add_zero]
  | smul t _ _ a => rw [smul_eval, a, mul_zero]

variable (G : AuxStruct184) (l : aux_sym_3875)
include G l
theorem aux_lem_19605 {V W : Set (aux_sym_3628 (g + r))} (h : W ⊆ aux_sym_10858 g r) (s : V ⊆ aux_sym_1032 (aux_sym_5353 g r M) W) :
    aux_sym_1032 (aux_sym_5353 g r M) V ⊆ aux_sym_1032 (aux_sym_5353 g r M) W := by
  rintro _ ⟨γ, a, x, b, rfl⟩
  obtain ⟨δ, c, y, d, rfl⟩ := s b
  exact ⟨γ * δ, mul_mem a c, y, d, (aux_sym_10662 G l (aux_sym_9218 l c) (aux_sym_9218 l a) (h d)).symm⟩
theorem aux_le_lem_7532 {𝔥 : Lie (g + r)} {T p : aux_sym_3628 (g + r)} (a : aux_sym_7570 𝔥 T) (h : p ∈ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)) :
    ∃ h_step_36266, (aux_sym_7570 h_step_36266 p ∧ aux_sym_179 h_step_36266 p ⊆ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)) ∧ ∀ 𝔲, aux_decl_215 g 𝔲 ≤ 𝔥 → aux_decl_215 g 𝔲 ≤ h_step_36266 := by
  obtain ⟨γ, hγ, x, hx, rfl⟩ := h
  obtain ⟨h_step_36266, c⟩ := aux_exists_lem_379 G γ 𝔥
  obtain ⟨-, u, t⟩ := aux_lem_4573 G l (aux_sym_9218 l hγ) c
  refine ⟨h_step_36266, ⟨(t x hx.1).2.1 (a.aux_lem_26489.1 hx), ?_⟩, u⟩
  rw [← (t x hx.1).2.2.1, a.aux_eq_lem_15017 (a.aux_lem_26489.1 hx)]
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨γ, hγ, y, hy, rfl⟩

theorem aux_lem_19771 (aux_sym_8407 : aux_sym_10729) (good : auxDef_1748) (aux_sym_9404 : aux_sym_7922) (aux_sym_4629 : auxDef_2911) (gc : aux_sym_5553) (aux_sym_5615 : auxDef_11148) (cl : aux_sym_5538) (aux_sym_10135 : auxDef_9635) : schemeFinrankDef := by
  refine fun g => AuxNs1460.mono (good g) fun M _ ⟨c, 𝒯, hg⟩ r 𝔲 D => ?_
  have b := aux_sym_9404 g r M c 𝒯 hg
  obtain ⟨d0, q, -⟩ := aux_sym_10135 g r M c 𝒯 hg 𝔲 D
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := q F.aux_sym_4014
  have key : ∀ 𝔥 T, aux_sym_7570 𝔥 T → aux_decl_215 g 𝔲 ≤ 𝔥 → F.auxDef_14139 (aux_sym_10858 g r) D.aux_sym_4243 (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)) ∧
      F.dim (aux_sym_10858 g r) D.aux_sym_4243 (aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T)) + Module.finrank ℚ 𝔲 = aux_sym_5355 𝔥 T := fun 𝔥 T a u => by
    obtain ⟨x, hx, e, s⟩ := (cl g r M c 𝒯 hg 𝔥 T a).2.1
    have e1 : aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T) = F.aux_decl_367 (aux_sym_10858 g r) (co M) F.aux_sym_4014 x := by
      refine Set.Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨γ, hγ, y, hy, rfl⟩
        exact ⟨aux_sym_9938 G l (aux_sym_9218 l hγ) hy.1, fun f m z =>
          (aux_lem_28813 m (((b.mem γ).1 hγ).2 y hy.1)).2 ((s hy).2 f m z)⟩
      · obtain ⟨z, hz, p⟩ := mem_of_complex_finset_lem_3 cl hg a (b.off y hy.1) fun n P h o z => hy.2 _ ⟨n, P, h, o, rfl⟩ (z x hx)
        obtain ⟨γ, hγ, e⟩ := b.sep z hz.1 y hy.1 p
        exact ⟨γ, hγ, z, hz, e⟩
    have st : ∀ y ∈ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T), aux_sym_179 (aux_decl_215 g 𝔲) y ⊆ aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T) := fun y hy =>
      let ⟨_, h, h'⟩ := aux_le_lem_7532 G l a hy
      (aux_subset_lem_45 (h' 𝔲 u) y).trans h.2
    have e2 : aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_179 𝔥 T) = D.aux_decl_367 F.aux_sym_4014 x := Set.Subset.antisymm
      (fun y hy => ⟨(e1.le hy).1, fun f m => (e1.le hy).2 f (aux_sym_1323 m)⟩)
      (aux_lem_18486 ((aux_sym_1492 _).2 ⟨e1 ▸ aux_lem_14958 _ _ _ _, st⟩) (aux_mem_lem_2483 _ hx))
    rw [← e, (aux_sym_4257 x hx.1).2.2.2 (e1 ▸ st x (aux_mem_lem_2483 _ hx)), e2, (aux_sym_4257 x hx.1).2.2.1 inferInstance]
    exact ⟨((G.f.fld_1557 _ _ _ _ _ D.model).2 d0 _ inferInstance x hx.1).1, rfl⟩
  have aux_sym_1524 := fun T h => ((l.fld_1691 g r).2.2 T h).2.2.2.2.2 𝔲 D.symm
  refine ⟨⟨?_, ?_, fun p hp => ⟨⟨⟨_, p, (aux_sym_1524 p hp).1, le_sup_right, rfl⟩, aux_mem_lem_2483 _ (aux_mem_lem_1481 _ hp)⟩, ?_⟩,
    fun σ hσ p hp => ?_, fun N => ?_⟩, fun 𝔥 T a u => (key 𝔥 T a u).2⟩
  · obtain ⟨𝔭, T, a, e, h⟩ := aux_eq_lem_14569 G l (g := g) (r := r)
    refine ⟨𝔭, T, a, fun A m => h A ((aux_sym_1524 T a.1).2.1.2.1 A m), ?_⟩
    rw [e]
    refine Set.Subset.antisymm (fun _ => aux_mem_lem_2483 _) ?_
    rintro _ ⟨γ, hγ, y, hy, rfl⟩
    exact aux_sym_9938 G l (aux_sym_9218 l hγ) hy
  · rintro _ ⟨𝔥, T, a, u, rfl⟩
    exact ⟨(key 𝔥 T a u).1, of_finset_lem_339 G aux_sym_8407 hg b aux_sym_5615 D fun y hy => (aux_le_lem_7532 G l a hy).imp fun _ h => h.1⟩
  · rintro _ ⟨⟨𝔥, T, a, u, rfl⟩, m⟩
    obtain ⟨h_step_36266, h, h'⟩ := aux_le_lem_7532 G l a m
    exact aux_lem_19605 G l (fun _ h => h.1) ((aux_subset_lem_45 (sup_le (h.1.aux_le_lem_7911 l) (h' 𝔲 u)) p).trans h.2)
  · obtain ⟨p', u, mk, co⟩ := gc g r M hg.aux_sym_5190.1 hg.aux_sym_7594 σ hσ p hp
    exact ⟨p', of_ring_hom_complex_lem_9 D co, Nat.add_right_cancel ((key _ p' (aux_sym_1524 p' mk.tgt).1 le_sup_right).2.trans
      ((aux_sym_4629 g r σ p p' u 𝔲 mk D.symm).1.trans (key _ p (aux_sym_1524 p hp).1 le_sup_right).2.symm))⟩
  · obtain ⟨𝒩, f, h_step_34408⟩ := (l.aux_sym_3307 g r).2.1 c N hg.red.1
    obtain ⟨s, hs⟩ := b.fin
    refine ((s.finite_toSet.image2 (fun (γ : aux_sym_5458 (g + r)) 𝔥 => aux_sym_1032 (aux_sym_5353 g r M) (aux_sym_47 γ⁻¹.1 '' {x | aux_sym_7570 𝔥 x})) f)).subset ?_
    rintro _ ⟨-, 𝔥, T, a, z, rfl⟩
    obtain ⟨γ, hγ, red⟩ := (l.fld_558 g r).2.2.2.2.2.2 c hg.red.2 T a.1
    obtain ⟨h_step_36266, aux_sym_4629⟩ := aux_exists_lem_379 G γ 𝔥
    obtain ⟨t1, -, t⟩ := aux_lem_4573 G l hγ aux_sym_4629
    obtain ⟨δ, hδ, i, m⟩ := (hs γ hγ).2
    have a' := (t T a.1).2.1 a
    refine ⟨δ, hδ, h_step_36266, (h_step_34408 _ _ red (t1 N z)).1 a', ?_⟩
    dsimp only
    rw [show {x | aux_sym_7570 h_step_36266 x} = aux_sym_47 γ.1 '' aux_sym_179 𝔥 T from (t T a.1).2.2.1 ▸ Set.ext fun x => a'.aux_lem_26489.symm, Set.image_image,
      Set.image_congr fun x (h : x ∈ aux_sym_179 𝔥 T) => (aux_sym_10662 G l hγ (aux_lem_7420 l i) h.1).symm]
    refine Set.Subset.antisymm (aux_lem_19605 G l (fun _ h => h.1) ?_) (aux_lem_19605 G l ?_ fun y hy =>
      ⟨_, inv_mem m, _, ⟨y, hy, rfl⟩, (aux_sym_3653 G l (aux_sym_9218 l m) hy.1).symm⟩) <;> rintro _ ⟨y, hy, rfl⟩
    exacts [⟨_, m, y, hy, rfl⟩, aux_sym_9938 G l (aux_sym_9218 l m) hy.1]

theorem aux_lem_30023 (aux_sym_8407 : aux_sym_10729) (good : auxDef_1748) (aux_sym_9404 : aux_sym_7922) (gc : aux_sym_5553) (cl : aux_sym_5538) : auxDef_3002 := by
  refine fun g => AuxNs1460.mono (aux_sym_2832.AuxNs1460.aux_decl_400 (good g) (good (g + g))) ?_
  rintro M - ⟨⟨c, 𝒯, hg⟩, c₂, h_step_6179, hg₂⟩ r 𝔮 𝔟 h_step_15204 aux_sym_2540 a a' sl ha hw ha'
  have b := aux_sym_9404 g r M c 𝒯 hg
  obtain ⟨𝔥, h_step_39911⟩ := (l.fld_172 g r g r).2.2.2 𝔮 𝔟 h_step_15204 ha.2.1 sl.le.1 sl.le.2.1 sl.le.2.2.1
  have a₂ := (h_step_39911 _).2 ⟨a, a', rfl, ha, ha', hw⟩
  obtain ⟨π₁, π₂, hπ, aux_sym_6786⟩ := (aux_sym_8407 g r).2 g r M
  let 𝒜 : Set (MvPolynomial (aux_sym_3063 g r M × aux_sym_3063 g r M) ℂ) := {P | (Over F.aux_sym_4014 P ∧ ∃ n, P.IsHomogeneous n) ∧
    ∀ x y, aux_sym_7570 𝔮 x → aux_sym_7570 h_step_15204 y → y ∈ aux_sym_179 𝔟 x → eval (fun k => co M x k.1 * co M y k.2) P = 0}
  have pp : ∀ P ∈ 𝒜, ∀ {x x' y y' : aux_sym_3063 g r M → ℂ}, aux_sym_5591 x x' → aux_sym_5591 y y' → eval (fun k => x k.1 * y k.2) P = 0 →
      eval (fun k => x' k.1 * y' k.2) P = 0 := by
    rintro P ⟨⟨-, n, hP⟩, -⟩ x _ y _ ⟨s, -, rfl⟩ ⟨t, -, rfl⟩ e
    rw [← mul_eq_zero_of_right ((s * t) ^ n) e, ← aux_lem_5346 hP]
    congr 2
    exact funext fun k => mul_mul_mul_comm _ _ _ _
  have key : ∀ p ∈ aux_sym_10858 g r, ∀ p' ∈ aux_sym_10858 g r, (∀ P ∈ 𝒜, eval (fun k => co M p k.1 * co M p' k.2) P = 0) →
      ∃ γ ∈ aux_sym_5353 g r M, ∃ γ' ∈ aux_sym_5353 g r M, aux_sym_7570 𝔮 (aux_sym_47 γ.1 p) ∧ aux_sym_7570 h_step_15204 (aux_sym_47 γ'.1 p') ∧
        aux_sym_47 γ'.1 p' ∈ aux_sym_179 𝔟 (aux_sym_47 γ.1 p) := fun p hp p' hp' h => by
    obtain ⟨z, hz, s, s0, e⟩ := mem_of_complex_finset_lem_3 cl hg₂ a₂ ((aux_sym_9404 _ _ M c₂ h_step_6179 hg₂).off _ (((l.fld_172 g r g r).1 p p').1.2 ⟨hp, hp'⟩))
      fun n P hP o z => by
        rw [funext (hπ p hp p' hp')]
        refine (eval_rename (fun k => (π₁ k, π₂ k)) (fun k => co M p k.1 * co M p' k.2) P).symm.trans
          (h _ ⟨⟨of_mvpoly_subfield_lem_7 o _, n, hP.rename_isHomogeneous⟩,
          fun x y a1 a2 a3 => (eval_rename _ _ P).trans ?_⟩)
        have := z _ (a₂.aux_lem_26489.2 ((h_step_39911 _).2 ⟨x, y, rfl, a1, a2, a3⟩))
        rwa [funext (hπ x a1.1 y a2.1)] at this
    obtain ⟨x, y, rfl, a1, a2, a3⟩ := (h_step_39911 z).1 (a₂.aux_lem_26489.1 hz)
    have e1 : ∀ k k', k.1 = none ∨ k'.1 = none → co M p k * co M p' k' = s * (co M x k * co M y k') := fun k k' h => by
      obtain ⟨i, rfl, rfl⟩ := aux_sym_6786 k k' h
      rw [← hπ p hp p' hp', ← hπ x a1.1 y a2.1, e]; rfl
    obtain ⟨u, hu⟩ := (b.off p hp).2 none
    obtain ⟨u', hu'⟩ := (b.off p' hp').2 none
    have n0 := right_ne_zero_of_mul ((e1 (none, u) (none, u') (.inl rfl)).symm.trans_ne (mul_ne_zero hu hu'))
    obtain ⟨γ, hγ, e2⟩ := b.sep p hp x a1.1 (aux_lem_7253 ⟨_, div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hu',
      funext fun k => by rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu', e1 k (none, u') (.inr rfl)]; ring⟩)
    obtain ⟨γ', hγ', aux_sym_7858⟩ := b.sep p' hp' y a2.1 (aux_lem_7253 ⟨_, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hu,
      funext fun k => by
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hu, mul_comm, e1 (none, u) k (.inl rfl)]; ring⟩)
    exact ⟨γ, hγ, γ', hγ', e2 ▸ a1, aux_sym_7858 ▸ a2, e2 ▸ aux_sym_7858 ▸ a3⟩
  constructor
  · intro 𝔲 D D₁ u c₀ i
    refine (G.f.fld_2850 _ (of_subfield_complex_lem_17 _ _)).2.1 _ ((Set.countable_iUnion (ι := aux_sym_5458 (g + r)) (t := fun δ =>
      (fun y => D₁.θ y i / D₁.θ y c₀) '' {y | aux_sym_7570 𝔮 (aux_sym_47 δ.1 a) ∧ y ∈ aux_sym_179 𝔟 (aux_sym_47 δ.1 a) ∧ aux_sym_7570 h_step_15204 y})
      fun δ => Set.Subsingleton.countable ?_).mono ?_)
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
      exact aux_lem_30461 ((D₁.sep y' hy'.2.2.1 y hy.2.2.1).2 (aux_mem_lem_2483 _
        ((l.fld_1646 g r 𝔮 𝔟 h_step_15204 𝔲 aux_sym_2540 _ y' sl u hy'.1 hy'.2.1 hy'.2.2).2.2.le ⟨hy.2.1, hy'.2.2.aux_lem_26489.2 hy.2.2⟩))) _ _
    rintro _ ⟨σ, fx, rfl⟩
    have aux_sym_8277 : ∀ t ∈ F.aux_sym_4014, σ t = t := fun t h => fx t ((le_sup_left : F.aux_sym_4014 ≤ _) h)
    obtain ⟨p, -, -, c1⟩ := gc g r M hg.aux_sym_5190.1 hg.aux_sym_7594 σ (aux_sym_8277 _ (aux_mem_lem_50 hg.aux_sym_5190.1)) a ha.1
    obtain ⟨p', -, -, c2⟩ := gc g r M hg.aux_sym_5190.1 hg.aux_sym_7594 σ (aux_sym_8277 _ (aux_mem_lem_50 hg.aux_sym_5190.1)) a' ha'.1
    obtain ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ := key p c1.2.1 p' c2.2.1 fun P m => pp P m c1.2.2 c2.2.2 (by
      have := congrArg σ (m.2 a a' ha ha' hw)
      simp only [eval_eq, map_sum, map_mul, map_prod, map_pow, map_zero, aux_sym_8277 _ (m.1.1 _)] at this ⊢
      exact this)
    obtain ⟨δ, hδ, x, hx, e⟩ := (D.sep a ha.1 _ a1.1).1 (aux_lem_29024 (aux_lem_29024 (of_ring_hom_complex_lem_8 (D.aux_sym_82 ha.1) fx)
      (of_ring_hom_complex_lem_9 D c1).2.2) (D.aux_lem_21341 G l hγ c1.2.1))
    have aux_sym_7635 := aux_sym_9218 l hδ
    have w := aux_subset_lem_45 u _ (((aux_lem_4573 G l aux_sym_7635 ((l.fld_664 g r _ ((l.fld_164 g r).2.2.1 δ aux_sym_7635).1).2.1 𝔲)).2.2 a ha.1).2.2.1.le
      ⟨x, hx, e.symm⟩)
    refine Set.mem_iUnion.2 ⟨δ, _, ⟨⟨aux_sym_9938 G l aux_sym_7635 ha.1, ha.2.1, ?_⟩, ⟨a3.1, ?_⟩, a2⟩, ?_⟩
    · simpa using sub_mem a1.2.2 (aux_lem_27600 sl.le.1 w.2)
    · simpa using add_mem a3.2 w.2
    · rw [map_div₀]
      exact aux_lem_30461 (aux_lem_29024 (of_ring_hom_complex_lem_9 D₁ c2).2.2 (D₁.aux_lem_21341 G l hγ' c2.2.1)) _ _
  · obtain ⟨𝒬, s, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset 𝒜).1
      (IsNoetherian.noetherian (Ideal.span 𝒜))
    refine ⟨𝒬, fun P h => (s h).1, fun p hp p' hp' => ⟨fun h => key p hp p' hp' fun P m =>
      (Ideal.span_le (I := RingHom.ker (eval _))).2 h (e.le (Submodule.subset_span m)), ?_⟩⟩
    rintro ⟨γ, hγ, γ', hγ', a1, a2, a3⟩ P h
    exact pp P (s h) (aux_lem_7253 (((b.mem γ).1 hγ).2 p hp)) (aux_lem_7253 (((b.mem γ').1 hγ').2 p' hp')) ((s h).2 _ _ a1 a2 a3)

end aux_sym_2832.C
