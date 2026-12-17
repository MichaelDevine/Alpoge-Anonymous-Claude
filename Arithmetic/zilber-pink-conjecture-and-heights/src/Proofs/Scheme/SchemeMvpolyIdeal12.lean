import Proofs.MvPolynomial.MvpolyRingHomSubfield2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10271
open MvPolynomial Set aux_sym_9078.PolyRingHomNs2
open aux_sym_9078.F hiding aux_sym_223 auxDef_14139 dim aux_sym_3781 auxDef_1201 aux_decl_20
open aux_sym_9078 (aux_sym_5591)
open AuxNs383.aux_sym_5238 (aux_sym_9434)

def schemeComplexDef : Prop := ∀ (A κ : Type) [Fintype κ] (X : Set A) (θ : A → κ → ℂ) 𝒯 aux_sym_1043 sp AuxStruct232 ζ, AuxNs400 X θ 𝒯 → Spec X θ aux_sym_1043 sp AuxStruct232 ζ →
  AuxNs139 X θ sp AuxStruct232 → ∀ V, aux_sym_9078.F.aux_sym_223 X (aux_sym_4243 θ) V → (∃ c k : ℕ, ∀ S, aux_sym_9930 aux_sym_1043 V S → ∀ d, ∀ x ∈ S, AuxNs823 ⊥ d (θ x) → ∃ N ≤ c * d ^ k, AuxStruct232 S N) →
    {S | aux_sym_9930 aux_sym_1043 V S}.Finite
theorem aux_sym_5581 : Countable aux_sym_4014 ∧ IsAlgClosed aux_sym_4014 := ⟨((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype,
  IsAlgClosure.isAlgClosed (R := ℚ) (K := algebraicClosure ℚ ℂ)⟩

section
variable {A κ : Type} [Fintype κ] {X V W S : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} {aux_sym_1043 : Set A → Prop} {sp : A → Set A}
  {AuxStruct232 : Set A → ℕ → Prop} {ζ : ℂ} {σ : ℂ ≃+* ℂ} {p q : A} (p2 : aux_sym_3199) (aux_sym_838 : aux_sym_7320) (m : AuxNs400 X θ 𝒯) (s : Spec X θ aux_sym_1043 sp AuxStruct232 ζ)
include p2 aux_sym_838 m s
theorem gen {K : Subfield ℂ} (k : Countable K ∧ IsAlgClosed K) (h : aux_sym_1043 S) : ∃ p ∈ S, aux_decl_367 X θ K p = S ∧ sp p = S := by
  obtain ⟨p, u, l⟩ := (p2 _ _ X θ 𝒯 m).1 S K (s.sub S h).1 (countable_coe_iff.1 k.1)
  have x := (aux_sym_9434.1 (s.sub S h).1.1).1 u
  have b := ((aux_sym_838 _ _ X θ 𝒯 _ _ _ _ m s).2.1 K k.2 p x).1
  have d : sp p ⊆ S := (s.least p x).2 ⟨h, u⟩
  exact ⟨p, u, (b.trans d).antisymm l, d.antisymm (l.trans b)⟩
theorem aux_sym_7711 (s2 : mvpolySubfieldComplexDef) (aux_sym_5555 : AuxNs452) (t : Finset ℂ) : ∃ e : ℕ, ∀ d, ∀ p ∈ X, AuxNs823 (Subfield.closure (t : Set ℂ)) d (θ p) →
    ∃ x ∈ sp p, AuxNs823 ⊥ (e * d) (θ x) := by
  refine (s2 t).imp fun e he d p x g => ?_
  obtain ⟨c₀, c : θ p c₀ ≠ 0⟩ := Function.ne_iff.1 (m.ne p x)
  obtain ⟨T, t1, t2⟩ := m.aux_sym_4076 p x
  obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := he κ _ c₀ d (map aux_sym_4014.subtype (∏ i ∈ T, MvPolynomial.X i)) (div_self c) (of_complex_lem_412 g (aux_lem_30461 c))
    (fun μ => by rw [coeff_map]; exact Subtype.prop _) (by
      simpa [aux_sym_138, Finset.prod_eq_zero_iff, c] using t2)
  obtain ⟨z, aux_sym_7014, aux_sym_619, rfl⟩ := (((aux_sym_5555 _ _ X θ 𝒯 m).2 c₀).2 _ (le_trans (vanishingIdeal_anti_mono (image_mono fun τ h => ⟨h.1.1, h.2⟩))
    (((p2 _ _ X θ 𝒯 m).2 (s.sub X s.top).2 aux_sym_4014 aux_sym_5581.2 p x).2 c₀ c).1.le)).1 y aux_sym_2778 ⟨T, t1, by simpa using y2⟩
  refine ⟨z, ((aux_sym_838 _ _ X θ 𝒯 _ _ _ _ m s).2.1 aux_sym_4014 aux_sym_5581.2 p x).1 ⟨aux_sym_7014.1, ?_⟩, of_complex_lem_412 h_step_28263 (aux_lem_7253 (aux_lem_30461 aux_sym_619))⟩
  rintro _ ⟨k, P, a, b, rfl⟩ w
  exact aux_sym_7014.2 P (Ideal.subset_span ⟨b, (eval_iff_of_mvpoly_complex_lem (aux_lem_30461 c) a).2 w⟩) k a
variable (n1 : aux_sym_10678) (tr : aux_sym_10769) (aux_sym_6806 : aux_sym_8323)
include n1 tr aux_sym_6806
theorem aux_eq_lem_7696 (z : σ ζ = ζ) (h : aux_sym_1043 S) : aux_sym_1043 (aux_sym_4418 (AuxNs39 X θ σ) S) ∧ aux_sym_9078.F.dim X (aux_sym_4243 θ) (aux_sym_4418 (AuxNs39 X θ σ) S) = aux_sym_9078.F.dim X (aux_sym_4243 θ) S := by
  obtain ⟨p, u, e1, e2⟩ := gen p2 aux_sym_838 m s aux_sym_5581 h
  obtain ⟨q, c, d⟩ := s.aux_sym_7594 σ z p ((aux_sym_9434.1 (s.sub S h).1.1).1 u)
  obtain ⟨-, -, -, t1, t2⟩ := (tr _ _ _ _ ((aux_sym_838 _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ z).1).2 S (s.sub S h).1.1
  have aux_sym_9222 : aux_sym_9078.F.dim X (aux_sym_4243 θ) (aux_sym_4418 (AuxNs39 X θ σ) S) = aux_sym_9078.F.dim X (aux_sym_4243 θ) S := congrArg sSup t2
  have w := (s.least q c.2.1).1.1
  refine ⟨(aux_sym_5763 n1 (aux_sym_6806 _ _ X θ 𝒯 m).1 (t1 (s.sub S h).1) (s.sub _ w).1 ?_ (by rw [d, e2, aux_sym_9222])).symm ▸ w, aux_sym_9222⟩
  rintro y ⟨x, a, b⟩
  exact ((aux_sym_838 _ _ X θ 𝒯 _ _ _ _ m s).2.1 aux_sym_4014 aux_sym_5581.2 q c.2.1).1 (aux_mem_lem_1895 c b (e1.ge a))
theorem of_complex_lem_494 {K : Set ℂ} (v : aux_sym_9078.F.aux_sym_223 X (mvpolyComplexCoeffDef_14 θ K) V) (z : ζ ∈ K) (k : ∀ y ∈ K, σ y = y) (c : AuxNs39 X θ σ p q)
    (h : aux_sym_9930 aux_sym_1043 V (sp p)) : aux_sym_9930 aux_sym_1043 V (sp q) := by
  have aux_sym_6682 : ∀ {σ : ℂ ≃+* ℂ}, (∀ y ∈ K, σ y = y) → ∀ T ⊆ V, aux_sym_4418 (AuxNs39 X θ σ) T ⊆ V := fun {σ} k T l y ⟨x, a, b⟩ =>
    (((((aux_sym_838 _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ (k ζ z)).2 x y b).2 K k).2 V v).1.1 (l a)
  have k' : ∀ y ∈ K, σ.symm y = y := fun y a => σ.symm_apply_eq.2 (k y a).symm
  obtain ⟨aux_sym_7635, aux_sym_4725⟩ := aux_eq_lem_7696 p2 aux_sym_838 m s n1 tr aux_sym_6806 (k ζ z) h.1.1
  rw [aux_sym_5763 n1 (aux_sym_6806 _ _ X θ 𝒯 m).1 (s.sub _ (s.least q c.2.1).1.1).1 (s.sub _ aux_sym_7635).1
    ((s.least q c.2.1).2 ⟨aux_sym_7635, p, (s.least p c.1).1.2, c⟩)
    (aux_sym_4725.trans (((aux_sym_838 _ _ X θ 𝒯 _ _ _ _ m s).2.2 σ (k ζ z)).2 p q c).1.symm).le]
  refine ⟨⟨aux_sym_7635, aux_sym_6682 k _ h.1.2⟩, fun T t l y a => ?_⟩
  obtain ⟨x, b, -⟩ := s.aux_sym_7594 _ (k' ζ z) y ((aux_sym_9434.1 v).1 (t.2 a))
  refine ⟨x, h.2 ⟨(aux_eq_lem_7696 p2 aux_sym_838 m s n1 tr aux_sym_6806 (k' ζ z) t.1).1, aux_sym_6682 k' _ t.2⟩ (fun x' u => ?_) ⟨y, a, b⟩, aux_lem_23711 b⟩
  obtain ⟨y', b', -⟩ := s.aux_sym_7594 σ (k ζ z) x' ((aux_sym_9434.1 v).1 (h.1.2 u))
  exact ⟨y', l ⟨x', u, b'⟩, aux_lem_23711 b'⟩
theorem aux_sym_7726 (a2 : ringHomSubfieldComplexDef_3) (o : AuxNs139 X θ sp AuxStruct232) {E : Subfield ℂ} (ce : Countable E) (z : ζ ∈ E) (v : aux_sym_9078.F.aux_sym_223 X (mvpolyComplexCoeffDef_14 θ E) V)
    (w : aux_sym_9078.F.aux_sym_223 X (mvpolyComplexCoeffDef_14 θ E) W) {c k : ℕ} (h : ∀ d, ∀ p ∈ X, aux_sym_9930 aux_sym_1043 V (sp p) → AuxNs823 E d (θ p) → ∃ N ≤ c * d ^ k, AuxStruct232 (sp p) N) :
    {S | ∃ p ∈ W, (∀ c₀ c, IsAlgebraic E (aux_sym_138 θ c₀ p c)) ∧ ¬ AuxNs156 X θ sp W p ∧ aux_sym_9930 aux_sym_1043 V (sp p) ∧ S = sp p}.Finite := by
  classical
  obtain ⟨C, hC⟩ := o W (aux_lem_6224 (aux_sym_3982 θ (subset_univ _)) w) ((k + 1 + 1 : ℕ) : ℝ)⁻¹ (by positivity)
  obtain ⟨D, hD⟩ := aux_sym_4440 C c k
  refine ((finite_le_nat (c * D ^ k)).biUnion fun N _ => s.fin N).subset ?_
  rintro _ ⟨p, u, al, aux_sym_9867, aux_sym_4537, rfl⟩
  have x := (aux_sym_9434.1 w).1 u
  obtain ⟨d, σ, e, d1, d2, d3⟩ := (a2 E ce).2.2 κ (θ p) (m.ne p x) al
  choose q hq dq using fun i => s.aux_sym_7594 (σ i) (e i ζ z) p x
  have t := fun i => ((((aux_sym_838 _ _ X θ 𝒯 _ _ _ _ m s).2.2 _ (e i ζ z)).2 p _ (hq i)).2 E (e i)).2 W w
  have inj : ∀ i j, aux_sym_5591 (θ (q i)) (θ (q j)) → i = j := fun i j a =>
    d3 i j (aux_lem_29024 (aux_lem_29024 (hq i).2.2 a) (aux_lem_7253 (hq j).2.2))
  have : d ≤ D := hD d (not_lt.1 fun l => by
    obtain ⟨_, a, b⟩ := hC _ (c * d ^ k + 1) (Finset.univ.image q) (Nat.le_add_left 1 _) (Finset.forall_mem_image.2 fun i _ =>
      ⟨(t i).1.1 u, dq i, (h d _ (hq i).2.1 (of_complex_lem_494 p2 aux_sym_838 m s n1 tr aux_sym_6806 v z (e i) (hq i) aux_sym_4537) (of_complex_lem_412 (d1 i) (hq i).2.2)).imp
        fun N a => ⟨a.1.trans (Nat.le_succ _), a.2⟩⟩)
      (Finset.forall_mem_image.2 fun i _ => Finset.forall_mem_image.2 fun j _ a => congrArg q (inj i j a)) (by
        rwa [Finset.card_image_of_injective _ fun i j a => inj i j ⟨1, one_ne_zero, by rw [a, one_smul]⟩, Finset.card_univ,
          Fintype.card_fin])
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 a
    exact aux_sym_9867 ((t i).2 b))
  obtain ⟨N, a, b⟩ := h D p x aux_sym_4537 (d2.imp fun L a => ⟨a.1, a.2.1.trans this, a.2.2⟩)
  exact mem_biUnion a ⟨aux_sym_4537.1.1, b⟩
end

theorem aux_lem_3905 (aux_sym_1524 : auxDef_11238) (a2 : ringHomSubfieldComplexDef_3) (s2 : mvpolySubfieldComplexDef) (n1 : aux_sym_10678) (tr : aux_sym_10769) (aux_sym_5555 : AuxNs452) (aux_sym_6806 : aux_sym_8323) (aux_sym_3657 : aux_sym_5953) (p2 : aux_sym_3199) (aux_sym_838 : aux_sym_7320) (aux_sym_8279 : aux_sym_9809) :
    schemeComplexDef := by
  intro A κ _ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ m s o V v ⟨c, k, h⟩
  classical
  have n := (aux_sym_6806 A κ X θ 𝒯 m).1
  have aux_sym_7320 := aux_sym_838 _ _ X θ 𝒯 _ _ _ _ m s
  obtain ⟨r, hr⟩ := ((aux_sym_3657 A κ X θ).1 V v).1
  let E₀ : Subfield ℂ := Subfield.closure ((insert ζ r : Finset ℂ) : Set ℂ)
  have : Countable E₀ := subfield_complex_of_finset_lem _
  let K : Subfield ℂ := (algebraicClosure E₀ ℂ).toSubfield
  have aux_sym_2730 : Countable K ∧ IsAlgClosed K := ⟨complex_of_subfield_lem_5 E₀, complex_of_subfield_lem E₀⟩
  have aux_sym_6527 : (E₀ : Set ℂ) ⊆ K := fun x a => mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, a⟩ : E₀))
  have v0 : aux_sym_9078.F.aux_sym_223 X (mvpolyComplexCoeffDef_14 θ E₀) V := aux_lem_6224 (aux_sym_3982 θ (Subfield.closure_mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))) hr
  have z0 : ζ ∈ E₀ := Subfield.subset_closure (by simp)
  have aux_sym_3199 := (p2 A κ X θ 𝒯 m).2 (s.sub X s.top).2 K aux_sym_2730.2
  choose t ht using (aux_sym_1524 K aux_sym_2730.1).2
  let E : ℕ → Subfield ℂ := fun w => Subfield.closure ((insert ζ r ∪ Finset.univ.image (t w) : Finset ℂ) : Set ℂ)
  have e0 : ∀ w, E₀ ≤ E w := fun w => Subfield.closure_mono (Finset.coe_subset.2 Finset.subset_union_left)
  have aux_sym_7413 : ∀ w i, t w i ∈ E w := fun w i => Subfield.subset_closure (by simp)
  choose e he using aux_sym_7711 p2 aux_sym_838 m s s2 aux_sym_5555
  refine ((finite_Iic (aux_sym_9078.F.dim X (aux_sym_4243 θ) X)).biUnion fun w _ => finite_iUnion fun c₀ : κ => finite_iUnion fun j : Fin w → κ =>
    aux_sym_7726 p2 aux_sym_838 m s n1 tr aux_sym_6806 a2 o (E := E w) (subfield_complex_of_finset_lem _) (e0 w z0) (aux_lem_6224 (aux_sym_3982 θ (e0 w)) v0)
      (aux_sym_124 (aux_lem_6224 (aux_sym_3982 θ (e0 w)) v0) c₀ j (aux_sym_7413 w)) (c := c * e _ ^ k) (k := k) fun d p x a g =>
        let ⟨y, aux_sym_2778, y2⟩ := he _ d p x g
        (h _ a _ y aux_sym_2778 y2).imp fun N b => ⟨b.1.trans_eq (by rw [mul_pow, mul_assoc]), b.2⟩).subset fun S a => ?_
  obtain ⟨p, u, e1, e2⟩ := gen p2 aux_sym_838 m s aux_sym_2730 a.1.1
  have x := (aux_sym_9434.1 v).1 (a.1.2 u)
  obtain ⟨c₀, hc : θ p c₀ ≠ 0⟩ := Function.ne_iff.1 (m.ne p x)
  obtain ⟨j, hj⟩ := (((aux_sym_3199 p x).2 c₀ hc).2 (aux_sym_9078.F.dim X (aux_sym_4243 θ) S)).1 (by rw [e1])
  obtain ⟨σ, σ1, σ2⟩ := (a2 K aux_sym_2730.1).1 _ (aux_sym_138 θ c₀ p ∘ j) (t _) hj (ht _)
  obtain ⟨q, aux_sym_4629, -⟩ := s.aux_sym_7594 σ (σ1 ζ (aux_sym_6527 z0)) p x
  have lq : aux_decl_367 X θ K q = S := (((aux_sym_7320.2.2 σ (σ1 ζ (aux_sym_6527 z0))).2 p q aux_sym_4629).2 K σ1).1.trans e1
  obtain ⟨-, x', b, aux_sym_3389, aux_sym_7858⟩ := aux_sym_4629
  have hc' : θ q c₀ ≠ 0 := by rw [aux_sym_7858]; exact mul_ne_zero aux_sym_3389 ((map_ne_zero σ).2 hc)
  have aux_sym_1530 : aux_sym_138 θ c₀ q ∘ j = t _ := funext fun i => by
    rw [← σ2]
    simp only [aux_sym_138, aux_sym_7858, map_div₀, Function.comp_apply]
    exact mul_div_mul_left _ _ aux_sym_3389
  have qs : q ∈ S := lq.le ⟨x', fun _ _ h => h⟩
  have sq : sp q = S := ((s.least q x').2 ⟨a.1.1, qs⟩).antisymm (lq.ge.trans (aux_sym_7320.2.1 K aux_sym_2730.2 q x').1)
  have al : ∀ c, aux_sym_138 θ c₀ q c ∈ algebraicClosure (E (aux_sym_9078.F.dim X (aux_sym_4243 θ) S)) ℂ := fun c =>
    complex_mem_of_subfield_lem (t _)
      (fun k b => aux_lem_18188 (e0 _) (mem_algebraicClosure_iff.1 b)) (aux_sym_7413 _) (ht _) _ fun i => by
      have := (((aux_sym_3199 q x').2 c₀ hc').2 (aux_sym_9078.F.dim X (aux_sym_4243 θ) S + 1)).2 ⟨Fin.cons c j, by rw [Fin.comp_cons, aux_sym_1530]; exact i⟩
      rw [lq] at this
      omega
  refine mem_biUnion (x := aux_sym_9078.F.dim X (aux_sym_4243 θ) S) ((n1 _ _ _ n).2.2.2.1 _ _ (a.1.2.trans (aux_sym_9434.1 v).1)) (mem_iUnion.2 ⟨c₀,
    mem_iUnion.2 ⟨j, q, ⟨a.1.2 qs, fun i => by rw [← aux_sym_1530]; exact (div_mul_cancel₀ _ hc').symm⟩, fun c₁ c => ?_, ?_,
      sq.symm ▸ a, sq.symm⟩⟩)
  · rw [show aux_sym_138 θ c₁ q c = aux_sym_138 θ c₀ q c / aux_sym_138 θ c₀ q c₁ from (div_div_div_cancel_right₀ hc' _ _).symm]
    exact mem_algebraicClosure_iff.1 (div_mem (al c) (al c₁))
  · rw [← aux_sym_1530]
    subst lq
    exact aux_sym_8279 A κ X θ 𝒯 aux_sym_1043 sp AuxStruct232 ζ m s K aux_sym_2730.1 aux_sym_2730.2 V (aux_lem_6224 (aux_sym_3982 θ aux_sym_6527) v0) q x' (aux_lem_7003 n1 n aux_sym_7320.1 a) c₀ j hc' (aux_sym_1530 ▸ ht _)
end aux_sym_6671.aux_sym_10271
