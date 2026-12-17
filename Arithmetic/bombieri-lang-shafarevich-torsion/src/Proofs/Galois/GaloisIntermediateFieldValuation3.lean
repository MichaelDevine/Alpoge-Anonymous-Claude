import Proofs.Galois.GaloisIntermediateFieldValuation2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583.aux_sym_10725
open MvPolynomial IntermediateField AuxNs
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

def aux_sym_2072 (t : ι → Ω) (χ : Polynomial (MvPolynomial ι k)) : Polynomial Ω :=
  χ.map (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom
def AuxNs46 (k : Type) [Field k] [Algebra k Ω] (O : ValuationSubring Ω) (t : ι → Ω) (θ : Ω) : Prop :=
  ∃ χ : Polynomial (MvPolynomial ι k), χ.Monic ∧ (aux_sym_2072 t χ).eval θ = 0 ∧ O.valuation ((aux_sym_2072 t χ).derivative.eval θ) = 1
def aux_sym_8814 (t : ι → Ω) (u : ι → k) : MvPolynomial ι k →+* PowerSeries Ω :=
  (aeval fun i => PowerSeries.C (t i) + PowerSeries.C (algebraMap k Ω (u i)) * PowerSeries.X :
    MvPolynomial ι k →ₐ[k] PowerSeries Ω).toRingHom

variable {t : ι → Ω} {O : ValuationSubring Ω}

theorem aeval_mem_of_mvpoly_lem_56 (t : ι → Ω) (P : MvPolynomial ι k) : aeval t P ∈ aux_sym_5923 k t := by
  rw [aux_sym_5923, Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩

theorem aux_lem_28147 {b : Ω} (hb : b ∈ aux_sym_5923 k t) : IsIntegral (aux_sym_5923 k t) b :=
  isIntegral_algebraMap (R := aux_sym_5923 k t) (x := ⟨b, hb⟩)

theorem mvpoly_poly_eq_lem_70 {p : Polynomial (aux_sym_5923 k t)} (hp : p.Monic) : ∃ χ : Polynomial (MvPolynomial ι k), χ.Monic ∧
    aux_sym_2072 t χ = p.map (algebraMap (aux_sym_5923 k t) Ω) := by
  let f : MvPolynomial ι k →+* aux_sym_5923 k t :=
    (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom.codRestrict (aux_sym_5923 k t) (aeval_mem_of_mvpoly_lem_56 t)
  have hf : Function.Surjective f := by
    rintro ⟨a, ha⟩
    rw [aux_sym_5923, Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    exact ⟨P, rfl⟩
  obtain ⟨χ, h2, -, h3⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective f hf p)) hp
  refine ⟨χ, h3, ?_⟩
  rw [← h2, Polynomial.map_map]; rfl

theorem of_mvpoly_poly_lem_83 {χ : Polynomial (MvPolynomial ι k)} (hm : χ.Monic) {θ : Ω} (h : (aux_sym_2072 t χ).eval θ = 0) :
    IsIntegral (aux_sym_5923 k t) θ := by
  let f : MvPolynomial ι k →+* aux_sym_5923 k t :=
    (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom.codRestrict (aux_sym_5923 k t) (aeval_mem_of_mvpoly_lem_56 t)
  refine ⟨χ.map f, hm.map f, ?_⟩
  rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_eval_map]; exact h

theorem of_intermediate_field_lem_33 {E E' : IntermediateField k Ω} (h : E ≤ E') {a : Ω} (ha : IsSeparable E a) : IsSeparable E' a := by
  letI := (inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ha.tower_top E'

theorem of_intermediate_field_lem_53 {E E' : IntermediateField k Ω} (h : E ≤ E') (ha : Algebra.IsAlgebraic E Ω) :
    Algebra.IsAlgebraic E' Ω := by
  letI := (inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.IsAlgebraic.tower_top (K := E) E'

theorem aux_mem_lem_1432 (t : ι → Ω) (i : ι) : t i ∈ aux_decl_204 k t := subset_adjoin _ _ ⟨i, rfl⟩

theorem mem_of_intermediate_field_alg_hom_lem_3 [IsAlgClosed Ω] (E : IntermediateField k Ω) (hE : Algebra.IsAlgebraic E Ω) {a : Ω}
    (hs : IsSeparable E a) (h : ∀ τ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, τ x = x) → τ a = a) : a ∈ E := by
  have hi := hs.isIntegral
  have h1 : ((minpoly E a).map (algebraMap E Ω)).roots ≤ {a} := by
    rw [Multiset.le_iff_subset (Polynomial.nodup_roots (Polynomial.Separable.map hs))]
    intro b hb
    have := (Polynomial.mem_roots'.1 hb).2
    rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at this
    obtain ⟨τ, h1, h2⟩ := alg_hom_eq_of_intermediate_field_poly_lem E hE this
    rw [← h2, h τ h1]; simp
  have h2 := Multiset.card_le_card h1
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map, Multiset.card_singleton] at h2
  obtain ⟨x, hx⟩ := minpoly.natDegree_eq_one_iff.1 (le_antisymm h2 (minpoly.natDegree_pos hi))
  rw [← hx]; exact x.2

theorem mvpoly_poly_eq_lem_51 (hn : IsIntegrallyClosed (aux_sym_5923 k t)) {a : Ω} (ha : IsIntegral (aux_sym_5923 k t) a) :
    ∃ χ : Polynomial (MvPolynomial ι k), χ.Monic ∧ aux_sym_2072 t χ = (minpoly (aux_decl_204 k t) a).map (algebraMap (aux_decl_204 k t) Ω) := by
  open scoped algebraAdjoinAdjoin in
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' (R := aux_sym_5923 k t) (aux_decl_204 k t) ha
  obtain ⟨χ, h2, h3⟩ := mvpoly_poly_eq_lem_70 (minpoly.monic ha)
  refine ⟨χ, h2, ?_⟩
  rw [h3, h1, Polynomial.map_map]; rfl


theorem of_alg_hom_lem_59 [IsAlgClosed Ω] (ht : Algebra.IsAlgebraic (aux_decl_204 k t) Ω) (hn : IsIntegrallyClosed (aux_sym_5923 k t)) {θ : Ω}
    (hθ : IsIntegral (aux_sym_5923 k t) θ) (hs : IsSeparable (aux_decl_204 k t) θ)
    (h : ∀ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) → τ θ ≠ θ → O.valuation (τ θ - θ) = 1) : AuxNs46 k O t θ := by
  classical
  obtain ⟨χ, h1, h2⟩ := mvpoly_poly_eq_lem_51 hn hθ
  have hm : ((minpoly (aux_decl_204 k t) θ).map (algebraMap (aux_decl_204 k t) Ω)).Monic := (minpoly.monic hs.isIntegral).map _
  have h0 : ((minpoly (aux_decl_204 k t) θ).map (algebraMap (aux_decl_204 k t) Ω)).eval θ = 0 := by
    rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
  refine ⟨χ, h1, h2 ▸ h0, ?_⟩
  rw [h2, (IsAlgClosed.splits _).eval_root_derivative hm ((Polynomial.mem_roots hm.ne_zero).2 h0), map_multiset_prod,
    Multiset.map_map]
  refine Multiset.prod_eq_one fun x hx => ?_
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨hb1, hb2⟩ := (Polynomial.nodup_roots (Polynomial.Separable.map hs)).mem_erase_iff.1 hb
  have := (Polynomial.mem_roots'.1 hb2).2
  rw [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at this
  obtain ⟨τ, h3, rfl⟩ := alg_hom_eq_of_intermediate_field_poly_lem _ ht this
  show O.valuation (θ - τ θ) = 1
  rw [Valuation.map_sub_swap]
  exact h τ (fun i => h3 _ (aux_mem_lem_1432 t i)) hb1


theorem of_intermediate_field_subalgebra_lem_2 (R : Subalgebra k Ω) (L : IntermediateField k Ω) (h : ∀ x ∈ R, x ∈ L)
    (h' : ∀ x ∈ L, IsIntegral R x → x ∈ R) : IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  let φ : FractionRing R →ₐ[R] Ω := IsFractionRing.liftAlgHom (g := Algebra.ofId R Ω) Subtype.val_injective
  have h1 : φ x ∈ L := by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) x
    rw [map_div₀, φ.commutes, φ.commutes]
    exact div_mem (h _ a.2) (h _ b.2)
  refine ⟨⟨φ x, h' _ h1 (hx.map φ)⟩, φ.toRingHom.injective ?_⟩
  exact φ.commutes _

theorem aux_sym_1058 [IsAlgClosed Ω] [Infinite k] (ht : Algebra.IsAlgebraic (aux_decl_204 k t) Ω)
    (hn : IsIntegrallyClosed (aux_sym_5923 k t)) (hO : Over k O) (h_step_38711 : ∀ i, t i ∈ O) {a : Ω} (ha : IsIntegral (aux_sym_5923 k t) a)
    (hs : IsSeparable (aux_decl_204 k t) a) (h : ∀ τ ∈ aux_sym_10690 k O t, τ a = a) : ∃ θ, IsSeparable (aux_decl_204 k t) θ ∧ AuxNs46 k O t θ ∧
      AuxNs46 k O t (θ + a) ∧ a ∈ aux_decl_204 k t ⊔ k⟮θ⟯ := by
  classical
  let t' : Option ι → Ω := fun o => o.elim a t
  let R : Subalgebra k Ω := (aux_decl_204 k t').toSubalgebra ⊓ (integralClosure (aux_sym_5923 k t) Ω).restrictScalars k
  have hR : ∀ {x}, x ∈ R ↔ x ∈ aux_decl_204 k t' ∧ IsIntegral (aux_sym_5923 k t) x := Iff.rfl
  have h_step_11261 : IsIntegrallyClosed R := of_intermediate_field_subalgebra_lem_2 R (aux_decl_204 k t') (fun x hx => hx.1) fun x hx hi => hR.2 ⟨hx, by
    refine aux_sym_9195 (y := fun r : R => (r : Ω)) (fun r => r.2.2) ?_
    have : aux_sym_5923 k (fun r : R => (r : Ω)) = R := (congrArg (Algebra.adjoin k) Subtype.range_coe).trans (Algebra.adjoin_eq R)
    rw [this]; exact hi⟩
  have h_step_19706 : a ∈ R := hR.2 ⟨aux_mem_lem_1432 t' none, ha⟩
  have agree : ∀ τ τ' : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) → (∀ i, τ' (t i) = t i) → τ a = τ' a → ∀ b ∈ R, τ b = τ' b := by
    intro τ τ' h1 h2 h3 b hb
    have := eq_of_alg_hom_lem_90 (t := t') (τ := τ.trans τ'.symm) (by
      rintro (_ | i)
      · exact τ'.symm_apply_eq.2 h3
      · exact τ'.symm_apply_eq.2 ((h1 i).trans (h2 i).symm)) hb.1
    exact τ'.symm_apply_eq.1 this
  let I := {a' : Ω | a' ≠ a ∧ ∃ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) ∧ τ a = a'}
  have hI : I.Finite := by
    refine ((minpoly (aux_decl_204 k t) a).rootSet_finite Ω).subset ?_
    rintro _ ⟨-, τ, h1, rfl⟩
    let τ' : Ω →ₐ[aux_decl_204 k t] Ω := { (τ : Ω →+* Ω) with commutes' := fun x => eq_of_alg_hom_lem_90 h1 x.2 }
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero hs.isIntegral, ?_⟩
    rw [show τ a = τ' a from rfl, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  haveI := hI.to_subtype
  let W : I → Submodule k R := fun a' =>
    { carrier := {b | ∀ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) → τ a = a' → O.valuation (τ b - b) < 1}
      zero_mem' := fun τ _ _ => by simp
      add_mem' := fun {b c} hb hc τ h1 h2 => by
        have : τ ((b + c : R) : Ω) - (b + c : R) = (τ b - b) + (τ c - c) := by push_cast; rw [map_add]; ring
        rw [this]; exact O.valuation.map_add_lt (hb τ h1 h2) (hc τ h1 h2)
      smul_mem' := fun c b hb τ h1 h2 => by
        have : τ ((c • b : R) : Ω) - (c • b : R) = (τ b - b) * algebraMap k Ω c := by
          rw [Subalgebra.coe_smul, map_smul, Algebra.smul_def, Algebra.smul_def]; ring
        rw [this, map_mul]
        exact mul_lt_one_of_lt_of_le (hb τ h1 h2) ((O.valuation_le_one_iff _).2 (hO c)) }
  have hW : ∀ a', W a' ≠ ⊤ := by
    rintro ⟨_, h0, τ, h1, rfl⟩ htop
    obtain ⟨τ', h2, h3⟩ := eq_of_alg_hom_subalgebra_lem ht hO h_step_38711 R h_step_11261
      (fun i => hR.2 ⟨aux_mem_lem_1432 t' (some i), aux_lem_28147 (Algebra.subset_adjoin ⟨i, rfl⟩)⟩) (fun b hb => hb.2) τ h1
      (fun b hb => (Submodule.eq_top_iff'.1 htop ⟨b, hb⟩) τ h1 rfl)
    exact h0 ((h3 a h_step_19706).symm.trans (h τ' h2))
  have good : ∀ b : R, (∀ a', b ∉ W a') → ∀ τ : Ω ≃ₐ[k] Ω, (∀ i, τ (t i) = t i) → τ a ≠ a →
      O.valuation (τ b - b) = 1 := by
    intro b hb τ h1 h2
    refine le_antisymm ((O.valuation_le_one_iff _).2 (sub_mem (aux_sym_321 hO h_step_38711 (aux_sym_221 h1 b.2.2))
      (aux_sym_321 hO h_step_38711 b.2.2))) (not_lt.1 fun hlt => hb ⟨τ a, h2, τ, h1, rfl⟩ fun τ' h3 h4 => ?_)
    rwa [agree τ' τ h3 h1 h4 b b.2]
  have hsep : ∀ b : R, IsSeparable (aux_decl_204 k t) (b : Ω) := fun b => by
    have : aux_decl_204 k t' ≤ (separableClosure (aux_decl_204 k t) Ω).restrictScalars k := adjoin_le_iff.2 (by
      rintro _ ⟨_ | i, rfl⟩
      · exact hs
      · exact (separableClosure (aux_decl_204 k t) Ω).algebraMap_mem ⟨_, aux_mem_lem_1432 t i⟩)
    exact this b.2.1
  have simple : ∀ b : R, (∀ a', b ∉ W a') → AuxNs46 k O t b := fun b hb =>
    of_alg_hom_lem_59 ht hn b.2.2 (hsep b) fun τ h1 h2 => good b hb τ h1 fun h3 =>
      h2 (agree τ 1 h1 (fun _ => rfl) h3 b b.2)
  obtain ⟨θ, hθ⟩ : ∃ θ : R, ∀ a', θ ∉ W a' := by
    by_contra hc
    push Not at hc
    obtain ⟨a', h'⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := W)
      (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (hc x))
    exact hW a' h'
  have hfin : (insert 0 (⋃ a', {c : k | c • θ + ⟨a, h_step_19706⟩ ∈ W a'})).Finite := by
    refine (Set.finite_iUnion fun a' => Set.Subsingleton.finite fun c hc c' hc' => ?_).insert 0
    by_contra aux_sym_8036
    have := (W a').sub_mem (x := c • θ + ⟨a, h_step_19706⟩) (y := c' • θ + ⟨a, h_step_19706⟩) hc hc'
    rw [add_sub_add_right_eq_sub, ← sub_smul, (W a').smul_mem_iff (sub_ne_zero.2 aux_sym_8036)] at this
    exact hθ a' this
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  simp only [Set.mem_insert_iff, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists] at hc
  have h_step_23956 : ∀ a', c • θ ∉ W a' := fun a' hh => hθ a' (((W a').smul_mem_iff hc.1).1 hh)
  refine ⟨(c • θ : R), hsep _, simple _ h_step_23956, simple _ hc.2, ?_⟩
  refine mem_of_intermediate_field_alg_hom_lem_3 _ (of_intermediate_field_lem_53 le_sup_left ht) (of_intermediate_field_lem_33 le_sup_left hs) fun τ hτ => ?_
  by_contra aux_sym_8036
  have := good _ h_step_23956 τ (fun i => hτ _ ((le_sup_left : aux_decl_204 k t ≤ _) (aux_mem_lem_1432 t i))) aux_sym_8036
  rw [hτ _ ((le_sup_right : k⟮((c • θ : R) : Ω)⟯ ≤ _) (mem_adjoin_simple_self k _))] at this
  simp at this


theorem le_of_alg_hom_comap_lem [IsAlgClosed Ω] [Infinite k] (ht : Algebra.IsAlgebraic (aux_decl_204 k t) Ω)
    (hn : IsIntegrallyClosed (aux_sym_5923 k t)) (hO : Over k O) (h_step_38711 : ∀ i, t i ∈ O) {a : Ω} (ha : IsIntegral (aux_sym_5923 k t) a)
    (hs : IsSeparable (aux_decl_204 k t) a) (h : ∀ τ ∈ aux_sym_10690 k O t, τ a = a) (v : aux_sym_9762 k (aux_decl_204 k t))
    (aux_sym_6589 : O.comap (algebraMap (aux_decl_204 k t) Ω) = aux_sym_8634 v) (h1 : O.valuation a < 1) :
    O.valuation a ≤ O.valuation (v.aux_sym_4795 : Ω) := by
  obtain ⟨θ, -, ⟨χ, h2, h3, h4⟩, -, h5⟩ := aux_sym_1058 ht hn hO h_step_38711 ha hs h
  obtain ⟨b, hb, hab⟩ := intermediate_field_of_poly_alg_hom_lem O (aux_decl_204 k t) v aux_sym_6589 (aux_sym_2072 t χ) (h2.map _) (fun i => by
    rw [aux_sym_2072, Polynomial.coeff_map]
    exact ⟨algebra_adjoin_le_adjoin _ _ (aeval_mem_of_mvpoly_lem_56 t _), aux_sym_321 hO h_step_38711 (aeval_of_mvpoly_lem_49 t _)⟩) h3 h4 a h5
  rw [hab] at h1 ⊢
  have e := v.val.isEquiv_valuation_valuationSubring
  have aux_sym_10106 := aux_iff_lem_1553 (algebraMap (aux_decl_204 k t) Ω) O ⟨b, hb⟩
  have h7 := comap_lem_5 (algebraMap (aux_decl_204 k t) Ω) O ⟨b, hb⟩ v.aux_sym_4795
  rw [aux_sym_6589] at aux_sym_10106 h7
  refine h7.1 ((e _ _).1 ?_)
  rw [v.exp_eq_lem_36]
  exact v.aux_iff_lem_631.2 (e.lt_one_iff_lt_one.2 (aux_sym_10106.2 h1))


theorem eq_of_galois_intermediate_field_lem_6 (hO : Over k O) (E E' M : IntermediateField k Ω) (h : E ≤ E') (h' : E' ≤ M)
    (hG : IsGalois E (extendScalars (h.trans h'))) (hp : ((E.relfinrank M : ℕ) : k) ≠ 0) (v : aux_sym_9762 k E)
    (aux_sym_6589 : O.comap (algebraMap E Ω) = aux_sym_8634 v) (τ : Ω ≃ₐ[k] Ω) (hE : ∀ a ∈ E, τ a = a)
    (hτ : ∀ b ∈ O, O.valuation (τ b - b) < 1)
    (aux_sym_1515 : ∀ a ∈ E', ∃ (r : ℕ) (b : Ω), τ b = b ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b) :
    ∀ a ∈ E', τ a = a := by
  set N := E.relfinrank M with hN
  have aux_sym_6804 : N ≠ 0 := fun h0 => hp (by rw [h0]; simp)
  have h_step_44754 : O.valuation ((N : Ω)⁻¹) ≤ 1 := by
    rw [O.valuation_le_one_iff, ← map_natCast (algebraMap k Ω), ← map_inv₀]; exact hO _
  have h_step_39432 : (N : Ω) ≠ 0 := by rw [← map_natCast (algebraMap k Ω)]; exact (map_ne_zero _).2 hp
  have hfr : Module.finrank E (extendScalars (h.trans h')) = N := (relfinrank_eq_finrank_of_le _).symm
  haveI : FiniteDimensional E (extendScalars (h.trans h')) := Module.finite_of_finrank_pos (by omega)
  let h_step_10445 : Ω ≃ₐ[E] Ω := { (τ : Ω ≃+* Ω) with commutes' := fun x => hE x x.2 }
  let ρ := h_step_10445.restrictNormal (extendScalars (h.trans h'))
  have hρ : ∀ (i : ℕ) (b : extendScalars (h.trans h')), (((ρ ^ i) b : extendScalars (h.trans h')) : Ω) = (τ ^ i) b := by
    intro i
    induction i with
    | zero => intro b; rfl
    | succ i ih =>
      intro b
      rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← ih]
      exact h_step_10445.restrictNormal_commutes (extendScalars (h.trans h')) ((ρ ^ i) b)
  have hM : ∀ (i : ℕ), ∀ b ∈ M, (τ ^ i) b ∈ M := fun i b hb => by
    rw [← hρ i ⟨b, hb⟩]; exact ((ρ ^ i) ⟨b, hb⟩).2
  have hper : ∀ b ∈ M, (τ ^ N) b = b := fun b hb => by
    rw [← hρ N ⟨b, hb⟩, ← hfr, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']; rfl
  have hfix : ∀ b, τ b = b → ∀ i : ℕ, (τ ^ i) b = b := fun b hb i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ, AlgEquiv.mul_apply, hb, ih]
  have hτi : ∀ b ∈ O, ∀ i : ℕ, O.valuation ((τ ^ i) b - b) < 1 := fun b hb i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 : (τ ^ i) b ∈ O := by
        have := add_mem ((O.valuation_le_one_iff _).1 ih.le) hb
        rwa [sub_add_cancel] at this
      have : (τ ^ (i + 1)) b - b = (τ ((τ ^ i) b) - (τ ^ i) b) + ((τ ^ i) b - b) := by
        rw [pow_succ', AlgEquiv.mul_apply]; ring
      rw [this]; exact O.valuation.map_add_lt (hτ _ h1) ih
  let aux_sym_3574 : Ω → Ω := fun a => (N : Ω)⁻¹ * ∑ i ∈ Finset.range N, (τ ^ i) a
  have hAv : ∀ a ∈ M, τ (aux_sym_3574 a) = aux_sym_3574 a := fun a ha => by
    have h1 := Finset.sum_range_succ' (fun i => (τ ^ i) a) N
    rw [Finset.sum_range_succ, hper a ha, pow_zero, AlgEquiv.one_apply, add_left_inj] at h1
    simp only [aux_sym_3574]
    rw [map_mul, map_inv₀, map_natCast, map_sum]
    conv_rhs => rw [h1]
    simp only [pow_succ', AlgEquiv.mul_apply]
  haveI : ExpChar Ω (ringExpChar k) := expChar_of_injective_algebraMap (algebraMap k Ω).injective _
  have key : ∀ (a b : Ω) (r : ℕ), τ b = b → O.valuation a ^ ringExpChar k ^ r = O.valuation b →
      O.valuation a = O.valuation (aux_sym_3574 a) := by
    intro a b r hb hab
    by_cases ha : a = 0
    · simp [ha, aux_sym_3574]
    have aux_sym_989 : b ≠ 0 := fun h0 => by
      rw [h0, map_zero, ← map_pow, Valuation.zero_iff] at hab
      exact pow_ne_zero _ ha hab
    have hw : O.valuation (a ^ ringExpChar k ^ r / b) = 1 := by
      rw [map_div₀, map_pow, hab, div_self ((Valuation.ne_zero_iff _).2 aux_sym_989)]
    have h1 : ∀ i : ℕ, O.valuation ((τ ^ i) a / a - 1) < 1 := fun i => by
      have h2 := hτi _ ((O.valuation_le_one_iff _).1 hw.le) i
      have h3 : (τ ^ i) (a ^ ringExpChar k ^ r / b) - a ^ ringExpChar k ^ r / b =
          ((τ ^ i) a / a - 1) ^ ringExpChar k ^ r * (a ^ ringExpChar k ^ r / b) := by
        rw [sub_pow_expChar_pow, map_div₀, map_pow, hfix b hb, div_pow, one_pow]
        field_simp
      rw [h3, map_mul, hw, mul_one, map_pow] at h2
      exact not_le.1 fun hle => not_le.2 h2 (one_le_pow₀ hle)
    have h4 : aux_sym_3574 a = a * (1 + (∑ i ∈ Finset.range N, ((τ ^ i) a / a - 1)) * (N : Ω)⁻¹) := by
      simp only [aux_sym_3574]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
      ring
    rw [h4, map_mul, O.valuation.map_one_add_of_lt, mul_one]
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le (O.valuation.map_sum_lt one_ne_zero fun i _ => h1 i) h_step_44754
  let E₁ : IntermediateField k Ω := M ⊓ fixedField (Subgroup.zpowers τ)
  have h_step_20940 : ∀ {x}, x ∈ E₁ ↔ x ∈ M ∧ τ x = x := fun {x} => by
    refine and_congr Iff.rfl ((mem_fixedField_iff _ x).trans ⟨fun H => H τ (Subgroup.mem_zpowers τ), fun H f hf => ?_⟩)
    exact (Subgroup.zpowers_le (H := MulAction.stabilizer (Ω ≃ₐ[k] Ω) x)).2 H hf
  have h_step_48328 : ∀ a ∈ M, aux_sym_3574 a ∈ E₁ := fun a ha =>
    h_step_20940.2 ⟨mul_mem (inv_mem (_root_.natCast_mem M N)) (sum_mem fun i _ => hM i a ha), hAv a ha⟩
  have hle : E ≤ E₁ := fun x hx => h_step_20940.2 ⟨h' (h hx), hE x hx⟩
  have hab := @intermediate_field_of_galois_alg_hom_lem k Ω _ _ _ O hO E E₁ E' M hle h inf_le_left h' hG hp v aux_sym_6589 (fun a ha => by
    obtain ⟨r, b, h1, h2⟩ := aux_sym_1515 a ha
    exact ⟨aux_sym_3574 a, h_step_48328 a (h' ha), key a b r h1 h2⟩)
  intro a ha
  obtain ⟨b, hb, h1⟩ := hab (a - aux_sym_3574 a)
    (sub_mem ((le_sup_right : E' ≤ E₁ ⊔ E') ha) ((le_sup_left : E₁ ≤ E₁ ⊔ E') (h_step_48328 a (h' ha))))
  have h2 := key (a - aux_sym_3574 a) b 0 (h_step_20940.1 hb).2 (by simpa using h1)
  have h3 : aux_sym_3574 (a - aux_sym_3574 a) = 0 := by
    have := hfix _ (hAv a (h' ha))
    show (N : Ω)⁻¹ * ∑ i ∈ Finset.range N, (τ ^ i) (a - aux_sym_3574 a) = 0
    simp only [map_sub, this]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ h_step_39432, one_mul]
    exact sub_self _
  rw [h3, map_zero, Valuation.zero_iff, sub_eq_zero] at h2
  rw [h2]; exact hAv a (h' ha)


theorem mvpoly_power_series_lem_3 (t : ι → Ω) (u : ι → k) : (PowerSeries.constantCoeff (R := Ω)).comp (aux_sym_8814 t u) =
    (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
  · simp [aux_sym_8814, PowerSeries.algebraMap_apply]
  · simp [aux_sym_8814]

theorem power_series_eval_eq_of_mvpoly_lem (t : ι → Ω) (u : ι → k) (χ : Polynomial (MvPolynomial ι k)) (x : PowerSeries Ω) :
    PowerSeries.constantCoeff ((χ.map (aux_sym_8814 t u)).eval x) = (aux_sym_2072 t χ).eval (PowerSeries.constantCoeff x) := by
  rw [aux_sym_2072, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, mvpoly_power_series_lem_3]

theorem ideal_ring_hom_eq_lem_2 {K L A : Type} [Field K] [Field L] [Algebra K L] [Algebra.IsSeparable K L] [CommRing A] (I : Ideal A)
    [IsAdicComplete I A] (φ : K →+* A) (f : L →+* A ⧸ I)
    (h : ∀ x, f (algebraMap K L x) = Ideal.Quotient.mk I (φ x)) :
    ∃ T : L →+* A, (∀ a, Ideal.Quotient.mk I (T a) = f a) ∧ ∀ x, T (algebraMap K L x) = φ x := by
  letI := φ.toAlgebra
  haveI : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  obtain ⟨T, hT⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (R := K) (A := L) (I := I)
    { f with commutes' := h }
  exact ⟨T, fun a => DFunLike.congr_fun hT a, T.commutes⟩

theorem aux_lem_27393 (ht : AlgebraicIndependent k t) (u : ι → k) : ∃ T : Ω → PowerSeries Ω,
    (∀ a b, IsSeparable (aux_decl_204 k t) a → IsSeparable (aux_decl_204 k t) b → T (a - b) = T a - T b) ∧
    ∀ a, IsSeparable (aux_decl_204 k t) a → PowerSeries.constantCoeff (T a) = a ∧
      ∀ χ : Polynomial (MvPolynomial ι k), (aux_sym_2072 t χ).eval a = 0 → (χ.map (aux_sym_8814 t u)).eval (T a) = 0 := by
  classical
  open scoped algebraAdjoinAdjoin in
  obtain ⟨φ, hφ, hφ'⟩ : ∃ φ : aux_decl_204 k t →+* PowerSeries Ω, (∀ x, PowerSeries.constantCoeff (φ x) = x) ∧
      ∀ P, φ ⟨aeval t P, algebra_adjoin_le_adjoin _ _ (aeval_mem_of_mvpoly_lem_56 t P)⟩ = aux_sym_8814 t u P := by
    let g : aux_sym_5923 k t →+* PowerSeries Ω := (aux_sym_8814 t u).comp ht.aevalEquiv.symm.toRingEquiv.toRingHom
    have hg0 : ∀ P, g (ht.aevalEquiv P) = aux_sym_8814 t u P := fun P => congrArg (aux_sym_8814 t u) (ht.aevalEquiv.symm_apply_apply P)
    have hg : ∀ x, PowerSeries.constantCoeff (g x) = x := fun x => by
      obtain ⟨P, rfl⟩ := ht.aevalEquiv.surjective x
      rw [hg0]
      exact DFunLike.congr_fun (mvpoly_power_series_lem_3 t u) P
    have hu : ∀ x : nonZeroDivisors (aux_sym_5923 k t), IsUnit (g x) := fun x => by
      rw [PowerSeries.isUnit_iff_constantCoeff, hg, isUnit_iff_ne_zero]
      exact fun h0 => nonZeroDivisors.ne_zero x.2 (Subtype.ext h0)
    refine ⟨IsLocalization.lift hu, fun x => ?_, fun P => ?_⟩
    · have : (PowerSeries.constantCoeff (R := Ω)).comp (IsLocalization.lift (S := aux_decl_204 k t) hu) = algebraMap _ Ω := by
        refine IsLocalization.ringHom_ext (nonZeroDivisors (aux_sym_5923 k t)) (RingHom.ext fun x => ?_)
        rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.lift_eq, hg]; rfl
      exact DFunLike.congr_fun this x
    · rw [← hg0]
      exact IsLocalization.lift_eq (S := aux_decl_204 k t) hu (ht.aevalEquiv P)
  let L := separableClosure (aux_decl_204 k t) Ω
  have hq : ∀ x y : PowerSeries Ω, Ideal.Quotient.mk (Ideal.span {PowerSeries.X}) x =
      Ideal.Quotient.mk (Ideal.span {PowerSeries.X}) y ↔ PowerSeries.constantCoeff x = PowerSeries.constantCoeff y :=
    fun x y => by rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero]
  obtain ⟨T, h1, h2⟩ := ideal_ring_hom_eq_lem_2 (K := aux_decl_204 k t) (L := L) (Ideal.span {(PowerSeries.X : PowerSeries Ω)}) φ
    ((Ideal.Quotient.mk _).comp ((PowerSeries.C (R := Ω)).comp (algebraMap L Ω))) fun x =>
      (hq _ _).2 (by rw [hφ]; exact PowerSeries.constantCoeff_C _)
  refine ⟨fun a => if h : a ∈ L then T ⟨a, h⟩ else 0, fun a b (ha : a ∈ L) (hb : b ∈ L) => ?_,
    fun a (ha : a ∈ L) => ⟨?_, fun χ hχ => ?_⟩⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (sub_mem ha hb)]
    exact map_sub T ⟨a, ha⟩ ⟨b, hb⟩
  · simp only [dif_pos ha]
    exact ((hq _ _).1 (h1 ⟨a, ha⟩)).trans (PowerSeries.constantCoeff_C _)
  · simp only [dif_pos ha]
    let g : MvPolynomial ι k →+* L := (algebraMap (aux_decl_204 k t) L).comp
      ((aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom.codRestrict (aux_decl_204 k t)
        fun P => algebra_adjoin_le_adjoin _ _ (aeval_mem_of_mvpoly_lem_56 t P))
    have h3 : T.comp g = aux_sym_8814 t u := RingHom.ext fun P => (h2 _).trans (hφ' P)
    have h4 : χ.eval₂ g ⟨a, ha⟩ = 0 := by
      refine (algebraMap L Ω).injective ?_
      rw [Polynomial.hom_eval₂, map_zero, ← hχ, aux_sym_2072, Polynomial.eval_map]; rfl
    rw [Polynomial.eval_map, ← h3, ← Polynomial.hom_eval₂, h4, map_zero]

theorem eq_of_mvpoly_poly_lem_14 (u : ι → k) {χ : Polynomial (MvPolynomial ι k)} {x x' : PowerSeries Ω}
    (hx : (χ.map (aux_sym_8814 t u)).eval x = 0) (hx' : (χ.map (aux_sym_8814 t u)).eval x' = 0)
    (h : PowerSeries.constantCoeff x = PowerSeries.constantCoeff x')
    (hd : (aux_sym_2072 t χ).derivative.eval (PowerSeries.constantCoeff x) ≠ 0) : x = x' := by
  obtain ⟨z, hz⟩ := (χ.map (aux_sym_8814 t u)).binomExpansion x (x' - x)
  rw [add_sub_cancel, hx, hx'] at hz
  have h1 : (x' - x) * ((χ.map (aux_sym_8814 t u)).derivative.eval x + z * (x' - x)) = 0 := by rw [hz]; ring
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact (sub_eq_zero.1 h2).symm
  · have h3 := congrArg PowerSeries.constantCoeff h2
    rw [map_add, map_mul, map_sub, h, sub_self, mul_zero, add_zero, map_zero, Polynomial.derivative_map,
      power_series_eval_eq_of_mvpoly_lem] at h3
    rw [aux_sym_2072, Polynomial.derivative_map] at hd
    exact absurd h3 hd

theorem mvpoly_power_series_eq_lem (hO : Over k O) (h_step_38711 : ∀ i, t i ∈ O) (u : ι → k) : ∃ g : MvPolynomial ι k →+* PowerSeries O,
    ∀ (K : Type) [Field K] [Algebra k K] (π : O →+* K), (∀ c, π ⟨_, hO c⟩ = algebraMap k K c) →
      (PowerSeries.map π).comp g = aux_sym_8814 (fun i => π ⟨_, h_step_38711 i⟩) u := by
  refine ⟨eval₂Hom ((PowerSeries.C (R := O)).comp ((algebraMap k Ω).codRestrict O hO)) fun i =>
    PowerSeries.C ⟨_, h_step_38711 i⟩ + PowerSeries.C ⟨_, hO (u i)⟩ * PowerSeries.X, fun K _ _ π hπ => ?_⟩
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
  · simp only [aux_sym_8814, RingHom.comp_apply, eval₂Hom_C, PowerSeries.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      algHom_C, PowerSeries.algebraMap_apply, ← hπ]
    rfl
  · simp [aux_sym_8814, hπ]

theorem power_series_eq_of_ring_hom_lem_2 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : PowerSeries A) :
    PowerSeries.constantCoeff (PowerSeries.map f x) = f (PowerSeries.constantCoeff x) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem mem_of_mvpoly_lem_65 (hO : Over k O) (h_step_38711 : ∀ i, t i ∈ O) (u : ι → k) {x : PowerSeries Ω} {θ : Ω} (hθ : AuxNs46 k O t θ)
    (h0 : PowerSeries.constantCoeff x = θ)
    (hx : ∀ χ : Polynomial (MvPolynomial ι k), (aux_sym_2072 t χ).eval θ = 0 → (χ.map (aux_sym_8814 t u)).eval x = 0) (j : ℕ) :
    PowerSeries.coeff j x ∈ O := by
  obtain ⟨χ, h1, h2, h3⟩ := hθ
  have h_step_41524 : θ ∈ O := aux_sym_321 hO h_step_38711 (of_mvpoly_poly_lem_83 h1 h2)
  obtain ⟨g, hg⟩ := mvpoly_power_series_eq_lem hO h_step_38711 u
  have hg' : (PowerSeries.map O.subtype).comp g = aux_sym_8814 t u := hg Ω O.subtype fun _ => rfl
  have aux_sym_398 : ∀ (Q : Polynomial (MvPolynomial ι k)) (a : PowerSeries O),
      PowerSeries.map O.subtype ((Q.map g).eval a) = (Q.map (aux_sym_8814 t u)).eval (PowerSeries.map O.subtype a) := fun Q a => by
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, hg']
  have hcc : ∀ Q : Polynomial (MvPolynomial ι k),
      O.subtype (PowerSeries.constantCoeff ((Q.map g).eval (PowerSeries.C ⟨θ, h_step_41524⟩))) = (aux_sym_2072 t Q).eval θ := fun Q => by
    rw [← power_series_eq_of_ring_hom_lem_2, aux_sym_398, power_series_eval_eq_of_mvpoly_lem, PowerSeries.map_C, PowerSeries.constantCoeff_C]; rfl
  obtain ⟨a, ha, ha'⟩ := HenselianRing.is_henselian (I := Ideal.span {(PowerSeries.X : PowerSeries O)}) (χ.map g)
    (h1.map g) (PowerSeries.C ⟨θ, h_step_41524⟩) (by
      rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
      exact Subtype.ext ((hcc χ).trans h2)) (by
      refine IsUnit.map _ ?_
      rw [PowerSeries.isUnit_iff_constantCoeff, O.valuation_eq_one_iff, Polynomial.derivative_map]
      rw [aux_sym_2072, Polynomial.derivative_map] at h3
      exact (congrArg O.valuation (hcc _)).trans h3)
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero, PowerSeries.constantCoeff_C] at ha'
  have : x = PowerSeries.map O.subtype a := eq_of_mvpoly_poly_lem_14 u (hx χ h2) (by rw [← aux_sym_398, ha.eq_zero, map_zero])
    (by rw [power_series_eq_of_ring_hom_lem_2, ha', h0]; rfl) (by
      rw [h0]; intro h; rw [h] at h3; simp at h3)
  rw [this, PowerSeries.coeff_map]
  exact (PowerSeries.coeff j a).2

theorem eq_zero_of_mvpoly_lem_30 [Infinite k] {P : MvPolynomial ι k} (h : ∀ u, aux_sym_8814 t u P = 0) : P = 0 := by
  refine MvPolynomial.map_injective _ (algebraMap k Ω).injective ?_
  refine MvPolynomial.funext_set (fun i => Set.range fun c : k => t i + algebraMap k Ω c)
    (fun i => Set.infinite_range_of_injective fun a b hab => (algebraMap k Ω).injective (add_left_cancel hab)) ?_
  intro x hx
  choose u hu using fun i => hx i (Set.mem_univ i)
  let g : MvPolynomial ι k →+* Polynomial Ω := eval₂Hom (Polynomial.C.comp (algebraMap k Ω)) fun i =>
    Polynomial.C (t i) + Polynomial.C (algebraMap k Ω (u i)) * Polynomial.X
  have h1 : Polynomial.coeToPowerSeries.ringHom.comp g = aux_sym_8814 t u := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · simp [aux_sym_8814, g, PowerSeries.algebraMap_apply]
    · simp [aux_sym_8814, g]
  have h2 : (Polynomial.evalRingHom 1).comp g = (eval x).comp (MvPolynomial.map (algebraMap k Ω)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
    · simp [g]
    · simp [g, ← hu i]
  have h3 : g P = 0 := Polynomial.coe_eq_zero_iff.1 ((DFunLike.congr_fun h1 P).trans (h u))
  have h4 := DFunLike.congr_fun h2 P
  rw [RingHom.comp_apply, h3, map_zero] at h4
  rw [map_zero, map_zero]
  exact h4.symm

theorem eq_zero_of_mvpoly_poly_lem_9 [Infinite k] [Finite ι] (hO : Over k O) (h_step_38711 : ∀ i, t i ∈ O) {δ : Ω}
    (hδ : IsIntegral (aux_sym_5923 k t) δ) (h : ∀ u : ι → k, ∃ x : PowerSeries Ω, (∀ j, O.valuation (PowerSeries.coeff j x) < 1) ∧
      ∀ χ : Polynomial (MvPolynomial ι k), (aux_sym_2072 t χ).eval δ = 0 → (χ.map (aux_sym_8814 t u)).eval x = 0) : δ = 0 := by
  letI : Algebra k (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp ((algebraMap k Ω).codRestrict O hO)).toAlgebra
  have key : ∀ χ : Polynomial (MvPolynomial ι k), (aux_sym_2072 t χ).eval δ = 0 → χ.coeff 0 = 0 := fun χ hχ => by
    refine eq_zero_of_mvpoly_lem_30 (t := fun i => IsLocalRing.residue O ⟨_, h_step_38711 i⟩) fun u => ?_
    obtain ⟨x, h1, h2⟩ := h u
    obtain ⟨g, hg⟩ := mvpoly_power_series_eq_lem hO h_step_38711 u
    have hg' : (PowerSeries.map O.subtype).comp g = aux_sym_8814 t u := hg Ω O.subtype fun _ => rfl
    let a : PowerSeries O := PowerSeries.mk fun j => ⟨_, (O.valuation_le_one_iff _).1 (h1 j).le⟩
    have ha : PowerSeries.map O.subtype a = x := by ext j; simp [a]
    have ha' : PowerSeries.map (IsLocalRing.residue O) a = 0 := by
      ext j
      rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, PowerSeries.coeff_mk]
      exact h1 j
    have h3 : χ.eval₂ g a = 0 := by
      refine PowerSeries.map_injective O.subtype Subtype.val_injective ?_
      rw [Polynomial.hom_eval₂, hg', ha, map_zero, ← Polynomial.eval_map, h2 χ hχ]
    have h4 := congrArg (PowerSeries.map (IsLocalRing.residue O)) h3
    rwa [Polynomial.hom_eval₂, hg _ _ (fun _ => rfl), ha', map_zero, Polynomial.eval₂_at_zero] at h4
  by_contra h0
  obtain ⟨p, hp, hp'⟩ := hδ
  obtain ⟨χ, h1, h2⟩ := mvpoly_poly_eq_lem_70 hp
  obtain ⟨Q, h3, h4⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd χ h1.ne_zero 0
  rw [map_zero, sub_zero] at h3 h4
  refine h4 (Polynomial.X_dvd_iff.2 (key Q ?_))
  rw [← Polynomial.eval_map, ← h2, h3, aux_sym_2072, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hp'
  exact (mul_eq_zero.1 hp').resolve_left (pow_ne_zero _ h0)


section sys
variable [IsAlgClosed k] {S : AuxStruct217 k} {y y' : S.ι → Ω} {D : Ideal S.R}

omit [IsAlgClosed k] in
theorem ne_zero_of_prime_lem_22 {m : ℕ} (hm : m ≠ 0) (h : ∀ p : ℕ, p.Prime → (p : k) = 0 → ¬ p ∣ m) : (m : k) ≠ 0 := by
  intro h0
  have h1 := (ringChar.spec k m).1 h0
  rcases CharP.char_is_prime_or_zero k (ringChar k) with h2 | h2
  · exact h _ h2 ((ringChar.spec k _).2 dvd_rfl) h1
  · rw [h2] at h1; exact hm (Nat.eq_zero_of_zero_dvd h1)

omit [IsAlgClosed k] in
theorem of_intermediate_field_prime_lem_6 {E E' : IntermediateField k Ω} (h : E ≤ E') (h0 : 0 < E.relfinrank E')
    (hp : ∀ p : ℕ, p.Prime → (p : k) = 0 → E.relfinrank E' < p) {a : Ω} (ha : a ∈ E') : IsSeparable E a := by
  rw [relfinrank_eq_finrank_of_le h] at h0 hp
  haveI : FiniteDimensional E (extendScalars h) := Module.finite_of_finrank_pos h0
  refine IsSeparable.map (x := (⟨a, ha⟩ : extendScalars h)) (extendScalars h).val Subtype.val_injective ?_
  set x : extendScalars h := ⟨a, ha⟩
  have hi : IsIntegral E x := Algebra.IsIntegral.isIntegral x
  have h1 := minpoly.natDegree_pos hi
  have h2 := Nat.le_of_dvd h0 (minpoly.degree_dvd hi)
  refine (Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hi)).2 fun h3 => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
  have h4 := Polynomial.coeff_derivative (minpoly E x) m
  have h5 : (minpoly E x).coeff (m + 1) = 1 := by
    have := (minpoly.monic hi).coeff_natDegree
    rwa [hm] at this
  rw [h3, h5, Polynomial.coeff_zero, one_mul, ← Nat.cast_succ, ← map_natCast (algebraMap k E), eq_comm,
    map_eq_zero] at h4
  exact ne_zero_of_prime_lem_22 (Nat.succ_ne_zero m) (fun p aux_sym_10106 h7 h_step_21241 => by
    have := Nat.le_of_dvd (Nat.succ_pos m) h_step_21241
    have := hp p aux_sym_10106 h7
    omega) h4

omit [IsAlgClosed k] in
theorem of_intermediate_field_lem_50 {E E' : IntermediateField k Ω} (h : E ≤ E') (h1 : ∀ b ∈ E', IsSeparable E b) {a : Ω}
    (ha : IsSeparable E' a) : IsSeparable E a := by
  letI := (inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsSeparable E E' := ⟨fun b => IsSeparable.tower_bot (E := Ω) (h1 b b.2)⟩
  exact IsSeparable.of_algebra_isSeparable_of_isSeparable E ha

omit [IsAlgClosed k] in
theorem aux_sym_7713 {a : Ω} (ha : IsIntegral (aux_sym_5923 k t) a) : IsIntegral (aux_decl_204 k t) a := by
  open scoped algebraAdjoinAdjoin in
  exact ha.tower_top

omit [IsAlgClosed k] in
theorem aux_le_lem_9578 (y : S.ι → Ω) : aux_decl_204 k (S.aux_sym_283 y) ≤ S.aux_sym_4696 y := adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)

theorem aux_le_lem_7617 (y : S.ι → Ω) (l : ℕ) : S.aux_sym_4696 (S.aux_sym_387^[l] y) ≤ S.aux_sym_4696 y :=
  adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact algebra_adjoin_le_adjoin _ _ (aux_sym_707 y l i))

theorem aux_lt_lem_210 (h : S.aux_sym_7508 y) : 0 < (aux_decl_204 k (S.aux_sym_283 y)).relfinrank (S.aux_sym_4696 y) := by
  rw [relfinrank_eq_finrank_of_le (aux_le_lem_9578 y), show extendScalars (aux_le_lem_9578 y) = _ from extendScalars_adjoin (aux_le_lem_9578 y)]
  haveI := finiteDimensional_adjoin (K := aux_decl_204 k (S.aux_sym_283 y)) (S := Set.range y)
    (by rintro _ ⟨j, rfl⟩; exact aux_sym_7713 (aux_sym_3443 h j))
  exact Module.finrank_pos

theorem aux_sym_5094 (hS : S.AuxNs5212) (h : S.AuxStruct27 y) {p : ℕ} (hp : p.Prime) (h0 : (p : k) = 0) :
    (aux_decl_204 k (S.aux_sym_283 y)).relfinrank (S.aux_sym_4696 y) < p ∧ S.d ^ S.n < p := by
  have h1 : (aux_decl_204 k (S.aux_sym_283 y)).relfinrank (S.aux_sym_4696 y) * S.d ^ S.n < p := hS p hp h0 Ω y h
  exact ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (pow_pos (lt_of_lt_of_le two_pos S.two_le) _)) h1,
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (aux_lt_lem_210 (aux_lem_16266 h))) h1⟩

theorem aux_lem_26149 (hS : S.AuxNs5212) (h : S.AuxStruct27 y) : ∀ a ∈ S.aux_sym_4696 y, IsSeparable (aux_decl_204 k (S.aux_sym_283 y)) a := by
  exact fun a ha => of_intermediate_field_prime_lem_6 (aux_le_lem_9578 y) (aux_lt_lem_210 (aux_lem_16266 h)) (fun p h1 h2 => (aux_sym_5094 hS h h1 h2).1) ha

theorem aux_mem_lem_2620 (hS : S.AuxNs5212) (l : ℕ) : ∀ {y : S.ι → Ω}, S.AuxStruct27 y → ∀ a ∈ S.aux_sym_4696 y,
    IsSeparable (S.aux_sym_4696 (S.aux_sym_387^[l] y)) a := by
  induction l with
  | zero => intro y _ a ha; exact isSeparable_algebraMap (F := S.aux_sym_4696 y) (K := Ω) ⟨a, ha⟩
  | succ l ih =>
    intro y h a ha
    refine of_intermediate_field_lem_50 (aux_le_lem_7617 (S.aux_sym_387 y) l) (ih ((S.aux_iff_lem_1917 (aux_lem_16266 h)).2 h)) (of_intermediate_field_prime_lem_6 (aux_le_lem_7617 y 1) ?_ ?_ ha)
    · exact (S.aux_eq_lem_13109 h).symm ▸ pow_pos (lt_of_lt_of_le two_pos S.two_le) _
    · exact fun p h1 h2 => (S.aux_eq_lem_13109 h).symm ▸ (aux_sym_5094 hS h h1 h2).2

omit [IsAlgClosed k] in
theorem eq_of_alg_hom_lem_21 {K : Type} [Field K] [Algebra k K] (φ : K →ₐ[k] Ω) (l : ℕ) : ∀ w : S.ι → K,
    S.aux_sym_387^[l] (φ ∘ w) = φ ∘ S.aux_sym_387^[l] w := by
  induction l with
  | zero => intro w; rfl
  | succ l ih =>
    intro w
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext i
    exact (comp_aeval_apply w φ (S.F i)).symm

omit [IsAlgClosed k] in
theorem iff_of_alg_hom_lem_35 {K : Type} [Field K] [Algebra k K] (φ : K →ₐ[k] Ω) (w : S.ι → K) : S.aux_sym_7508 (φ ∘ w) ↔ S.aux_sym_7508 w := by
  refine forall_congr' fun P => forall_congr' fun _ => ?_
  show aeval (φ ∘ w) P = 0 ↔ aeval w P = 0
  rw [← map_eq_zero_iff φ φ.injective, comp_aeval_apply]; rfl

theorem eq_of_alg_hom_prime_lem_2 [IsAlgClosed Ω] (hS : S.AuxNs5212) {K : Type} [Field K] [Algebra k K] (φ : K →ₐ[k] Ω)
    (ρ : K ≃ₐ[k] K) {p : ℕ} (hp : p.Prime) (h0 : (p : k) = 0) (hρ : ρ ^ p = 1) (l : ℕ) : ∀ w : S.ι → K,
    S.AuxStruct27 (φ ∘ w) → ρ ∘ S.aux_sym_387^[l] w = S.aux_sym_387^[l] w → ρ ∘ w = w := by
  induction l with
  | zero => exact fun w _ h => h
  | succ l ih =>
    intro w hw h
    have hg : S.AuxStruct27 (φ ∘ S.aux_sym_387 w) := eq_of_alg_hom_lem_21 φ 1 w ▸ (aux_iff_lem_798 (aux_lem_16266 hw) 1).2 hw
    have h1 := ih (S.aux_sym_387 w) hg h
    by_contra aux_sym_8036
    haveI := Fact.mk hp
    let f : (S.ι → K) → S.ι → K := fun w => ρ ∘ w
    have hf : ∀ i : ℕ, f^[i] w = (ρ ^ i) ∘ w := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl
    have hf' : ∀ i : ℕ, S.aux_sym_7508 (f^[i] w) ∧ S.aux_sym_387 (f^[i] w) = S.aux_sym_387 w := fun i => by
      induction i with
      | zero => exact ⟨(iff_of_alg_hom_lem_35 φ w).1 (aux_lem_16266 hw), rfl⟩
      | succ i ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨aux_lem_5924 ih.1 ρ, (eq_of_alg_hom_lem_267 ρ _ 1).trans ((congrArg (ρ ∘ ·) ih.2).trans h1)⟩
    have h2 : Function.minimalPeriod f w = p :=
      Function.minimalPeriod_eq_prime (show f^[p] w = w by rw [hf, hρ]; rfl) aux_sym_8036
    have h3 := Set.ncard_le_ncard_of_injOn (s := Set.Iio p) (fun i => φ ∘ f^[i] w)
      (t := {y | S.aux_sym_7508 y ∧ S.aux_sym_387^[1] y = φ ∘ S.aux_sym_387 w})
      (fun i _ => ⟨(iff_of_alg_hom_lem_35 φ _).2 (hf' i).1, (eq_of_alg_hom_lem_21 φ 1 _).trans (congrArg (φ ∘ ·) (hf' i).2)⟩)
      (fun i hi j hj hij => Function.iterate_injOn_Iio_minimalPeriod (f := f) (x := w) (h2 ▸ hi) (h2 ▸ hj)
        (funext fun a => φ.injective (congrFun hij a))) (S.aux_lem_16053 1 _)
    rw [S.aux_eq_lem_16463 hS 1 hg, one_mul, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range] at h3
    exact absurd (aux_sym_5094 hS hw hp h0).2 (not_lt.2 h3)

theorem galois_intermediate_field_ne_zero_lem [IsAlgClosed Ω] (hS : S.AuxNs5212) (l : ℕ) {z : S.ι → Ω} (hz : S.AuxStruct27 z) :
    ∃ (M : IntermediateField k Ω) (h : S.aux_sym_4696 z ≤ M), IsGalois (S.aux_sym_4696 z) (extendScalars h) ∧
      (((S.aux_sym_4696 z).relfinrank M : ℕ) : k) ≠ 0 ∧ ∀ w, S.aux_sym_7508 w → S.aux_sym_387^[l] w = z → S.aux_sym_4696 w ≤ M := by
  let s : Set Ω := ⋃ w ∈ {w | S.aux_sym_7508 w ∧ S.aux_sym_387^[l] w = z}, Set.range w
  have hs : ∀ {x}, x ∈ s ↔ ∃ w, (S.aux_sym_7508 w ∧ S.aux_sym_387^[l] w = z) ∧ ∃ i, w i = x := fun {x} => by simp [s]
  haveI : Finite s := ((S.aux_lem_16053 l z).biUnion fun w _ => Set.finite_range w).to_subtype
  have hsep : ∀ x ∈ s, IsSeparable (S.aux_sym_4696 z) x := fun x hx => by
    obtain ⟨w, ⟨h1, rfl⟩, i, rfl⟩ := hs.1 hx
    exact aux_mem_lem_2620 hS l ((aux_iff_lem_798 h1 l).1 hz) _ (aux_mem_lem_1432 w i)
  let M := adjoin (S.aux_sym_4696 z) s
  have hle : S.aux_sym_4696 z ≤ M.restrictScalars k := fun x hx => M.algebraMap_mem ⟨x, hx⟩
  have he : extendScalars hle = M := rfl
  haveI : FiniteDimensional (S.aux_sym_4696 z) M := finiteDimensional_adjoin fun x hx => (hsep x hx).isIntegral
  haveI : Algebra.IsSeparable (S.aux_sym_4696 z) M := (isSeparable_adjoin_iff_isSeparable _ _).2 hsep
  have lift : ∀ x ∈ s, ∃ (w : S.ι → M) (i : S.ι), (w i : Ω) = x ∧ S.AuxStruct27 (M.val.restrictScalars k ∘ w) ∧
      ∀ j, S.aux_sym_387^[l] w j = algebraMap (S.aux_sym_4696 z) M ⟨z j, aux_mem_lem_1432 z j⟩ := fun x hx => by
    obtain ⟨w, ⟨h1, h2⟩, i, rfl⟩ := hs.1 hx
    refine ⟨fun j => ⟨w j, subset_adjoin _ _ (hs.2 ⟨w, ⟨h1, h2⟩, j, rfl⟩)⟩, i, rfl,
      (aux_iff_lem_798 h1 l).1 (h2.symm ▸ hz), fun j => Subtype.ext ?_⟩
    exact (congrFun (eq_of_alg_hom_lem_21 (M.val.restrictScalars k) l _) j).symm.trans (congrFun h2 j)
  haveI : Normal (S.aux_sym_4696 z) M := by
    have h1 : normalClosure (S.aux_sym_4696 z) M Ω = M := by
      refine le_antisymm (normalClosure_le_iff.2 fun f => ?_) (le_normalClosure M)
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      refine adjoin_induction (S.aux_sym_4696 z) (p := fun x hx => f ⟨x, hx⟩ ∈ M) ?_ ?_ ?_ ?_ ?_ hx
      · intro x hx
        obtain ⟨w, i, rfl, h1, h2⟩ := lift x hx
        refine subset_adjoin _ _ (hs.2 ⟨f.restrictScalars k ∘ w,
          ⟨(iff_of_alg_hom_lem_35 _ w).2 ((iff_of_alg_hom_lem_35 _ w).1 (aux_lem_16266 h1)), ?_⟩, i, rfl⟩)
        rw [eq_of_alg_hom_lem_21]
        funext j
        exact (congrArg f (h2 j)).trans (f.commutes _)
      · intro x
        exact (f.commutes x).symm ▸ M.algebraMap_mem x
      · intro x y hx hy h1 h2
        exact (map_add f ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ add_mem h1 h2
      · intro x hx h1
        exact (map_inv₀ f ⟨x, hx⟩).symm ▸ inv_mem h1
      · intro x y hx hy h1 h2
        exact (map_mul f ⟨x, hx⟩ ⟨y, hy⟩).symm ▸ mul_mem h1 h2
    have h2 := (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := S.aux_sym_4696 z) (K := M) (L := Ω)
      fun x => IsAlgClosed.splits _).normal
    rwa [h1] at h2
  haveI hG : IsGalois (S.aux_sym_4696 z) M := {}
  refine ⟨M.restrictScalars k, hle, hG, ?_, fun w h1 h2 => adjoin_le_iff.2 ?_⟩
  · rw [relfinrank_eq_finrank_of_le hle, he]
    refine ne_zero_of_prime_lem_22 Module.finrank_pos.ne' fun p hp h0 hd => ?_
    haveI := Fact.mk hp
    rw [← IsGalois.card_aut_eq_finrank] at hd
    obtain ⟨ρ, hρ⟩ := exists_prime_orderOf_dvd_card' p hd
    have h1 : (ρ.restrictScalars k) ^ p = 1 := by
      ext1 x
      have := DFunLike.congr_fun (pow_orderOf_eq_one ρ) x
      rw [hρ, AlgEquiv.coe_pow] at this
      rw [AlgEquiv.coe_pow]
      exact this
    have h2 : (ρ : M →ₐ[S.aux_sym_4696 z] M) = AlgHom.id _ _ := adjoin_algHom_ext _ fun x hx => by
      obtain ⟨w, i, rfl, h3, h4⟩ := lift x hx
      exact congrFun (eq_of_alg_hom_prime_lem_2 hS _ _ hp h0 h1 l w h3 (funext fun j => by
        rw [Function.comp_apply, h4]; exact ρ.commutes _)) i
    have h3 : ρ = 1 := AlgEquiv.ext fun x => DFunLike.congr_fun h2 x
    rw [h3, orderOf_one] at hρ
    exact hp.one_lt.ne hρ
  · rintro _ ⟨i, rfl⟩
    exact subset_adjoin (S.aux_sym_4696 z) s (hs.2 ⟨w, ⟨h1, h2⟩, i, rfl⟩)

theorem aux_mem_lem_160 [IsAlgClosed Ω] (hS : S.AuxNs5212) (h : S.AuxStruct27 y) (h' : S.aux_sym_7508 y') {l : ℕ} (hl : S.aux_sym_387^[l] y' = S.aux_sym_387^[l] y) :
    ∀ a ∈ S.aux_sym_4696 y', IsSeparable (aux_decl_204 k (S.aux_sym_283 y)) a := by
  intro a ha
  have := aux_mem_lem_2620 hS l ((aux_iff_lem_798 h' l).1 (hl ▸ (aux_iff_lem_798 (aux_lem_16266 h) l).2 h)) a ha
  rw [hl] at this
  exact of_intermediate_field_lem_50 (aux_le_lem_9578 y) (aux_lem_26149 hS h) (of_intermediate_field_lem_33 (aux_le_lem_7617 y l) this)

omit [IsAlgClosed k] in
theorem eval_eq_of_mvpoly_poly_lem_8 {τ : Ω ≃ₐ[k] Ω} (h : ∀ i, τ (t i) = t i) (χ : Polynomial (MvPolynomial ι k)) (a : Ω) :
    (aux_sym_2072 t χ).eval (τ a) = τ ((aux_sym_2072 t χ).eval a) := by
  have : (τ : Ω →+* Ω).comp (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom =
      (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom :=
    RingHom.ext fun P => eq_of_alg_hom_lem_90 h (algebra_adjoin_le_adjoin _ _ (aeval_mem_of_mvpoly_lem_56 t P))
  have h2 := Polynomial.hom_eval₂ χ (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom (τ : Ω →+* Ω) a
  rw [this] at h2
  rw [aux_sym_2072, Polynomial.eval_map, Polynomial.eval_map]
  exact h2.symm

omit [IsAlgClosed k] in
theorem eq_of_mvpoly_poly_lem_3 (hO : Over k O) (h_step_38711 : ∀ i, t i ∈ O) {χ : Polynomial (MvPolynomial ι k)} {a b : Ω} (ha : a ∈ O)
    (h1 : (aux_sym_2072 t χ).eval a = 0) (h2 : (aux_sym_2072 t χ).eval b = 0) (h3 : O.valuation (b - a) < 1)
    (h4 : ¬ O.valuation ((aux_sym_2072 t χ.derivative).eval a) < 1) : b = a := by
  let g : MvPolynomial ι k →+* O := (aeval t : MvPolynomial ι k →ₐ[k] Ω).toRingHom.codRestrict O
    fun P => aux_sym_321 hO h_step_38711 (aeval_of_mvpoly_lem_49 t P)
  have hg : ∀ (Q : Polynomial (MvPolynomial ι k)) (x : O), O.subtype ((Q.map g).eval x) = (aux_sym_2072 t Q).eval (x : Ω) :=
    fun Q x => by rw [aux_sym_2072, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]; rfl
  obtain ⟨z, hz⟩ := (χ.map g).binomExpansion ⟨a, ha⟩ ⟨b - a, (O.valuation_le_one_iff _).1 h3.le⟩
  have h5 := congrArg O.subtype hz
  rw [map_add, map_add, map_mul, map_mul, map_pow, Polynomial.derivative_map, hg, hg, hg] at h5
  have aux_sym_10106 : (aux_sym_2072 t χ).eval (a + (b - a)) =
    (aux_sym_2072 t χ).eval a + (aux_sym_2072 t χ.derivative).eval a * (b - a) + (z : Ω) * (b - a) ^ 2 := h5
  rw [add_sub_cancel, h1, h2] at aux_sym_10106
  by_contra aux_sym_8036
  have h7 : (aux_sym_2072 t χ.derivative).eval a = -((b - a) * z) :=
    mul_right_cancel₀ (sub_ne_zero.2 aux_sym_8036) (by linear_combination -aux_sym_10106)
  rw [h7, Valuation.map_neg, map_mul] at h4
  exact h4 (mul_lt_one_of_lt_of_le h3 (O.valuation_le_one z))

theorem ideal_le_lem_12 (hS : S.AuxNs5212) : ∃ Δ ∉ S.I, ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω)
    (O : ValuationSubring Ω) (D : Ideal S.R), S.aux_sym_7508 y → auxDef_1495 O y D → Δ ∉ D → aux_sym_10690 k O (S.aux_sym_283 y) ≤ aux_sym_10690 k O y := by
  obtain ⟨K, _, _, z, hz, -⟩ := S.aux_lem_7490
  choose χ h1 h2 using fun j => mvpoly_poly_eq_lem_51 (aux_lem_26131 (aux_lem_12656 hz)) (aux_sym_3443 (aux_lem_16266 hz) j)
  let ev : Polynomial (MvPolynomial (Fin S.n) k) → S.ι → S.R := fun Q j =>
    Q.eval₂ (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (X j)
  have aux_sym_398 : ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (y : S.ι → Ω) Q j,
      aeval y (ev Q j) = (aux_sym_2072 (S.aux_sym_283 y) Q).eval (y j) := fun Ω _ _ y Q j => by
    have := Polynomial.hom_eval₂ Q (rename Sum.inl : _ →ₐ[k] S.R).toRingHom (aeval y : S.R →ₐ[k] Ω).toRingHom (X j)
    rw [aux_sym_2072, Polynomial.eval_map]
    refine this.trans ?_
    congr 1
    · exact RingHom.ext fun P => aeval_rename _ _ P
    · exact aeval_X y j
  have h3 : ∀ j, ev (χ j) j ∈ S.I := fun j => by
    rw [← hz]
    show aeval z _ = 0
    rw [aux_sym_398, h2, Polynomial.eval_map_algebraMap, minpoly.aeval]
  haveI := S.prime
  refine ⟨∏ j, ev (χ j).derivative j, fun h => ?_, fun Ω _ _ y O D hy hc hD τ hτ => ⟨fun j => ?_, fun b hb =>
    hτ.2 b (aux_sym_9195 (aux_sym_3443 hy) hb)⟩⟩
  · obtain ⟨j, -, hj⟩ := Ideal.IsPrime.prod_mem_iff.1 h
    rw [← hz] at hj
    have hj' : aeval z (ev (χ j).derivative j) = 0 := hj
    rw [aux_sym_398, aux_sym_2072, ← Polynomial.derivative_map, ← aux_sym_2072, h2, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap] at hj'
    exact Polynomial.Separable.aeval_derivative_ne_zero (aux_lem_26149 hS hz _ (aux_mem_lem_1432 z j)) (minpoly.aeval _ _) hj'
  · have h4 : (aux_sym_2072 (S.aux_sym_283 y) (χ j)).eval (y j) = 0 := (aux_sym_398 Ω y _ j).symm.trans (hy (h3 j))
    refine eq_of_mvpoly_poly_lem_3 (t := S.aux_sym_283 y) hc.1 (fun i => hc.2.1 _) (hc.2.1 j) h4 (by rw [eval_eq_of_mvpoly_poly_lem_8 hτ.1, h4, map_zero])
      (hτ.2 _ (aux_sym_3443 hy j)) fun h5 => hD ?_
    rw [← aux_sym_398, ← hc.2.2] at h5
    exact Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) h5

theorem aux_eq_lem_15759 [IsAlgClosed Ω] (hS : S.AuxNs5212) (h : S.AuxStruct27 y) (ha : Algebra.IsAlgebraic (S.aux_sym_4696 y) Ω) (h' : S.aux_sym_7508 y') {l : ℕ}
    (hl : S.aux_sym_387^[l] y' = S.aux_sym_387^[l] y) (hD : S.AuxNs190 D) (hc : auxDef_1495 O y D)
    (aux_sym_1515 : ∀ a ∈ S.aux_sym_4696 y', ∃ (r : ℕ) (b : Ω), b ∈ S.aux_sym_4696 y ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b) :
    ∀ τ ∈ aux_sym_10690 k O y, τ ∘ y' = y' := by
  intro τ hτ
  have hg := (aux_iff_lem_798 (aux_lem_16266 h) l).2 h
  obtain ⟨M, h1, h2, h3, h4⟩ := galois_intermediate_field_ne_zero_lem hS l hg
  obtain ⟨v, aux_sym_6589⟩ := alg_hom_comap_eq_of_ideal_lem hg (of_ideal_lem_71 hc hD l).2 (of_ideal_lem_71 hc hD l).1
  funext j
  refine eq_of_galois_intermediate_field_lem_6 hc.1 _ (S.aux_sym_4696 y') M (hl ▸ aux_le_lem_7617 y' l) (h4 y' h' hl) h2 h3 v aux_sym_6589 τ
    (fun a ha => eq_of_alg_hom_lem_90 hτ.1 (aux_le_lem_7617 y l ha)) (fun b hb => ?_) (fun a ha => ?_) _ (aux_mem_lem_1432 y' j)
  · obtain ⟨s, h5, aux_sym_10106, h7⟩ := eq_of_ideal_lem_25 h hD hc hb (ha.isAlgebraic b)
    have h_step_21241 := hτ.2 s aux_sym_10106
    have h_step_256 : O.valuation (τ s) = 1 := by
      rw [← h5]; exact O.valuation.map_eq_of_sub_lt (h5 ▸ h_step_21241)
    have : τ s * (τ b - b) = (τ (s * b) - s * b) - (τ s - s) * b := by rw [map_mul]; ring
    rw [← one_mul (O.valuation _), ← h_step_256, ← map_mul, this, h_step_256]
    refine O.valuation.map_sub_lt (hτ.2 _ h7) ?_
    rw [map_mul]
    exact mul_lt_one_of_lt_of_le h_step_21241 ((O.valuation_le_one_iff b).2 hb)
  · obtain ⟨r, b, h5, aux_sym_10106⟩ := aux_sym_1515 a ha
    exact ⟨r, b, eq_of_alg_hom_lem_90 hτ.1 h5, aux_sym_10106⟩

theorem aux_sym_4582 [IsAlgClosed Ω] (h : S.AuxStruct27 y) (halg : Algebra.IsAlgebraic (S.aux_sym_4696 y) Ω) (hc : auxDef_1495 O y D) {a : Ω}
    (ha : IsIntegral (aux_sym_5923 k (S.aux_sym_283 y)) a) (hs : IsSeparable (aux_decl_204 k (S.aux_sym_283 y)) a)
    (H : ∀ (O' : ValuationSubring Ω) (D' : Ideal S.R), S.AuxNs190 D' → D' ≤ D → auxDef_1495 O' y D' →
      ∀ τ ∈ aux_sym_10690 k O' (S.aux_sym_283 y), τ a = a) : ∀ τ ∈ aux_sym_10690 k O y, τ a = a := by
  intro τ hτ
  have h_step_54331 : ∀ i, τ (S.aux_sym_283 y i) = S.aux_sym_283 y i := fun i => hτ.1 _
  have hn := aux_lem_26131 (aux_lem_12656 h)
  have aux_sym_8854 := aux_lem_15706 (aux_sym_3443 (aux_lem_16266 h)) halg
  let τ' : Ω →ₐ[aux_decl_204 k (S.aux_sym_283 y)] Ω := { (τ : Ω →+* Ω) with commutes' := fun x => eq_of_alg_hom_lem_90 h_step_54331 x.2 }
  have hs' : IsSeparable (aux_decl_204 k (S.aux_sym_283 y)) (τ a) := hs.map τ' τ.injective
  rw [← sub_eq_zero]
  refine eq_zero_of_mvpoly_poly_lem_9 (t := S.aux_sym_283 y) hc.1 (fun i => hc.2.1 _) ((aux_sym_221 h_step_54331 ha).sub ha) fun u => ?_
  obtain ⟨T, h1, h2⟩ := aux_lem_27393 (aux_lem_12656 h) u
  refine ⟨T (τ a - a), fun j => ?_, (h2 _ (Field.isSeparable_sub hs' hs)).2⟩
  obtain ⟨χ, -, hχ⟩ := mvpoly_poly_eq_lem_51 hn ha
  have h3 : (aux_sym_2072 (S.aux_sym_283 y) χ).eval a = 0 := by rw [hχ, Polynomial.eval_map_algebraMap, minpoly.aeval]
  have h4 : (aux_sym_2072 (S.aux_sym_283 y) χ).eval (τ a) = 0 := by rw [eval_eq_of_mvpoly_poly_lem_8 h_step_54331, h3, map_zero]
  have h5 : T (τ a) = PowerSeries.map (τ : Ω →+* Ω) (T a) := by
    refine eq_of_mvpoly_poly_lem_14 (t := S.aux_sym_283 y) u ((h2 _ hs').2 χ h4) ?_ ?_ ?_
    · have aux_sym_10106 : (PowerSeries.map (τ : Ω →+* Ω)).comp (aux_sym_8814 (S.aux_sym_283 y) u) = aux_sym_8814 (S.aux_sym_283 y) u := by
        refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
        · simp [aux_sym_8814, PowerSeries.algebraMap_apply]
        · simp [aux_sym_8814, h_step_54331]
      rw [Polynomial.eval_map, ← aux_sym_10106, ← Polynomial.hom_eval₂, ← Polynomial.eval_map, (h2 _ hs).2 χ h3, map_zero]
    · rw [power_series_eq_of_ring_hom_lem_2, (h2 _ hs).1, (h2 _ hs').1]; rfl
    · rw [(h2 _ hs').1, hχ, Polynomial.derivative_map, Polynomial.eval_map_algebraMap]
      refine Polynomial.Separable.aeval_derivative_ne_zero hs ?_
      rwa [hχ, Polynomial.eval_map_algebraMap] at h4
  obtain ⟨s, aux_sym_10106, h7⟩ := aux_lem_29426 h (le_of_mvpoly_ideal_lem_9 hc).1 (halg.isAlgebraic (PowerSeries.coeff j (T a)))
    fun O' D' a1 a2 a3 => by
      obtain ⟨θ, aux_sym_8407, aux_sym_6691, aux_sym_5404, -⟩ := aux_sym_1058 aux_sym_8854 hn a3.1 (fun i => a3.2.1 _) ha hs (H O' D' a1 a2 a3)
      have aux_sym_9087 := Field.isSeparable_add aux_sym_8407 hs
      rw [← add_sub_cancel_left θ a, h1 _ _ aux_sym_9087 aux_sym_8407, map_sub]
      exact sub_mem (mem_of_mvpoly_lem_65 a3.1 (fun i => a3.2.1 _) u aux_sym_5404 (h2 _ aux_sym_9087).1 (h2 _ aux_sym_9087).2 j)
        (mem_of_mvpoly_lem_65 a3.1 (fun i => a3.2.1 _) u aux_sym_6691 (h2 _ aux_sym_8407).1 (h2 _ aux_sym_8407).2 j)
  have h_step_21241 := hτ.2 _ h7
  have h_step_256 : O.valuation (aeval y s) = 1 := le_antisymm
    ((O.valuation_le_one_iff _).2 (aux_sym_321 hc.1 hc.2.1 (aeval_of_mvpoly_lem_49 y s))) (not_lt.1 (mt (hc.2.2 s).2 aux_sym_10106))
  rw [map_mul, eq_of_alg_hom_lem_90 hτ.1 (algebra_adjoin_le_adjoin _ _ (aeval_mem_of_mvpoly_lem_56 y s)), ← mul_sub, map_mul, h_step_256, one_mul] at h_step_21241
  rw [h1 _ _ hs' hs, h5, map_sub, PowerSeries.coeff_map]
  exact h_step_21241

end sys

end
end aux_sym_10583.aux_sym_10725
