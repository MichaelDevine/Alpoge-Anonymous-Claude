import Proofs.Scheme.SchemeNumberFieldRingHom6

noncomputable section

namespace aux_sym_5167.aux_sym_6953.aux_sym_8254

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField AuxNs4886

namespace AuxNs4977

open FiniteField

variable {k : Type} [Field k]

theorem aux_eq_lem_7905 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (σ : S →ₐ[k] T) (τ : R →ₐ[k] S) :
    schemeRingHomDef_27 σ ≫ schemeRingHomDef_27 τ = schemeRingHomDef_27 (σ.comp τ) := by
  apply Over.OverMorphism.ext
  simp only [schemeRingHomDef_27, Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    AlgHom.comp_toRingHom]

theorem aux_eq_lem_3547 {R : Type} [CommRing R] [Algebra k R] : schemeRingHomDef_27 (AlgHom.id k R) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  simp only [schemeRingHomDef_27, Over.homMk_left, Over.id_left]
  exact Spec.map_id _

theorem aux_eq_lem_6857 {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    {σ τ : R →ₐ[k] S} (h : (schemeRingHomDef_27 σ).left = (schemeRingHomDef_27 τ).left) : σ = τ := by
  simp only [schemeRingHomDef_27, Over.homMk_left] at h
  have h' := Spec.map_injective h
  exact AlgHom.ext fun x => congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of S => g.hom x) h'

theorem aux_eq_lem_11257 {s : Set (AuxNs101 k)} (σ : aux_sym_4581 s) {x : AuxNs101 k}
    (hx : x ∈ insert (aux_sym_353 k) s ∪ {x | IsAlgebraic k x}) : σ.1 x = x :=
  (mem_fixingSubgroup_iff _).1 σ.2 x hx

theorem aux_mem_lem_2425 {x : AuxNs101 k} (hx : IsAlgebraic k x) : x ∈ aux_decl_438 (aux_sym_353 k) := by
  show x ∈ integralClosure _ _
  rw [mem_integralClosure_iff]
  exact hx.isIntegral.tower_top

theorem aux_eq_zero_lem_508 {O : ValuationSubring (AuxNs101 k)} (hO : ∀ y, IsAlgebraic k y → y ∈ O)
    {d : AuxNs101 k} (hd : IsAlgebraic k d) (hn : d ∈ O.nonunits) : d = 0 := by
  have hinv : d⁻¹ ∈ O :=
    hO _ (mem_algebraicClosure_iff.1 (inv_mem (mem_algebraicClosure_iff.2 hd)))
  rcases (ValuationSubring.mem_nonunits_iff_or _).1 hn with h | h
  · exact h
  · exact (h hinv).elim

theorem eq_of_alg_hom_lem_96 {O : ValuationSubring (AuxNs101 k)} (hO : ∀ y, IsAlgebraic k y → y ∈ O)
    (φ : AuxNs101 k ≃ₐ[k] AuxNs101 k) (n : ℕ) (hφ : AuxNs56 O φ (· ^ n)) {x : AuxNs101 k}
    (hx : IsAlgebraic k x) : φ x = x ^ n := by
  have h1 : φ x - x ^ n ∈ O.nonunits := (hφ x (hO x hx)).2.2
  have a1 : φ x ∈ algebraicClosure k (AuxNs101 k) :=
    mem_algebraicClosure_iff.2 (hx.algHom (φ : AuxNs101 k →ₐ[k] AuxNs101 k))
  have a2 : x ∈ algebraicClosure k (AuxNs101 k) := mem_algebraicClosure_iff.2 hx
  exact sub_eq_zero.1 (aux_eq_zero_lem_508 hO (mem_algebraicClosure_iff.1 (sub_mem a1 (pow_mem a2 n))) h1)

variable [Fintype k]

theorem card_eq_lem_174 {Ω : Type} [Field Ω] [Algebra k Ω] (m : ℕ) (x : Ω) :
    (frobeniusAlgHom k Ω ^ m) x = x ^ (Fintype.card k ^ m) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, coe_frobeniusAlgHom]
    show (x ^ _) ^ Fintype.card k = _
    rw [← pow_mul, ← pow_succ]

theorem eq_of_scheme_alg_hom_lem_3 {Ω : Type} [Field Ω] [Algebra k Ω] {X : Over (Spec (.of k))} (m : ℕ)
    (ψ : Ω →ₐ[k] Ω) (c : spec k Ω ⟶ X) :
    aux_decl_111 k Ω m ≫ schemeRingHomDef_27 ψ ≫ c = schemeRingHomDef_27 ψ ≫ aux_decl_111 k Ω m ≫ c := by
  have e : (frobeniusAlgHom k Ω ^ m).comp ψ = ψ.comp (frobeniusAlgHom k Ω ^ m) :=
    AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, card_eq_lem_174, card_eq_lem_174, map_pow]
  simp only [aux_decl_111, ← Category.assoc, aux_eq_lem_7905, e]

theorem eq_of_scheme_alg_hom_lem_4 (aux_sym_10809 : AuxNs5668) {Ω : Type} [Field Ω] [Algebra k Ω]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] {m : ℕ} (hm : 0 < m)
    (c : spec k Ω ⟶ X) (hc : aux_decl_111 k Ω m ≫ c = c) (ψ : Ω →ₐ[k] Ω)
    (hψ : ∀ x, IsAlgebraic k x → ψ x = x) : schemeRingHomDef_27 ψ ≫ c = c := by
  obtain ⟨s, -, hs⟩ := aux_sym_10809 k Ω X c inferInstance
  have h1 := (hs (frobeniusAlgHom k Ω ^ m) (AlgHom.id k Ω)).1
    (by rw [aux_eq_lem_3547, Category.id_comp]; exact hc)
  have h2 := (hs ψ (AlgHom.id k Ω)).2 fun x hx => by
    apply hψ
    have hx' : x ^ (Fintype.card k ^ m) = x := by simpa [card_eq_lem_174] using h1 x hx
    refine ⟨Polynomial.X ^ (Fintype.card k ^ m) - Polynomial.X,
      FiniteField.X_pow_card_sub_X_ne_zero k (Nat.one_lt_pow hm.ne' Fintype.one_lt_card), ?_⟩
    simp [hx']
  rwa [aux_eq_lem_3547, Category.id_comp] at h2

open MonObj in
theorem of_alg_hom_prime_lem (aux_sym_3750 : primeDef_113) (aux_sym_484 : algHomCardDef_5) (aux_sym_10809 : AuxNs5668) (lan : AuxNs5666)
    (red : AuxNs353) {p : ℕ} [Fact p.Prime] [CharP k p] (B : AuxNs6036 k) {R : Type}
    [CommRing R] [Algebra k R] (j : spec k R ⟶ B.toOver) (f : R →ₐ[k] AuxNs101 k)
    (hj : IsImmersion j.left) (h_step_3961 : j ^ p = 1) (hf : algHomDef_124 f) : False := by
  obtain ⟨hfin, hrange, hint⟩ := hf
  obtain ⟨y₀, hy₀⟩ := (AlgHom.mem_range f).1 hrange
  obtain ⟨t, ht⟩ := hfin.out
  set s : Set (AuxNs101 k) := f '' (t : Set R) with h_step_18713
  have hs : s.Finite := t.finite_toSet.image f
  have hfix : ∀ ψ : AuxNs101 k →ₐ[k] AuxNs101 k, (∀ x ∈ s, ψ x = x) → ψ.comp f = f :=
    fun ψ hψ => AlgHom.ext_of_adjoin_eq_top ht fun x hx => by
      simp only [AlgHom.comp_apply]
      exact hψ _ ⟨x, hx, rfl⟩
  set P : spec k (AuxNs101 k) ⟶ B.toOver := schemeRingHomDef_27 f ≫ j with h_step_27095
  have h_step_327 : ∀ ψ : AuxNs101 k →ₐ[k] AuxNs101 k, (∀ x ∈ s, ψ x = x) → schemeRingHomDef_27 ψ ≫ P = P :=
    fun ψ hψ => by rw [h_step_27095, ← Category.assoc, aux_eq_lem_7905, hfix ψ hψ]
  have hPp : P ^ p = 1 := by rw [h_step_27095, ← MonObj.comp_pow, h_step_3961, MonObj.comp_one]
  obtain ⟨r, hr⟩ := aux_sym_3750 k p s hs
  obtain ⟨m, a, O, φ, hm, ha, hφ⟩ := aux_sym_484 k s (r + 1) hs
  obtain ⟨Q, hQ⟩ := lan k (AuxNs101 k) B m P hm
  have h_step_37748 : ∀ c : spec k (AuxNs101 k) ⟶ B.toOver, aux_decl_111 k _ m ≫ c = c →
      ∀ σ : aux_sym_4581 s, schemeRingHomDef_27 (σ.1 : AuxNs101 k →ₐ[k] AuxNs101 k) ≫ c = c := fun c hc σ =>
    eq_of_scheme_alg_hom_lem_4 aux_sym_10809 hm c hc _ fun x hx => aux_eq_lem_11257 σ (Or.inr hx)
  have h_step_40192 : ∀ ψ : AuxNs101 k →ₐ[k] AuxNs101 k, (∀ x ∈ s, ψ x = x) →
      aux_decl_111 k _ m ≫ ((schemeRingHomDef_27 ψ ≫ Q) / Q) = (schemeRingHomDef_27 ψ ≫ Q) / Q := fun ψ hψ => by
    rw [GrpObj.comp_div, eq_of_scheme_alg_hom_lem_3, hQ, MonObj.comp_mul, h_step_327 ψ hψ, mul_div_mul_left_eq_div]
  have hQp : aux_decl_111 k _ m ≫ Q ^ p = Q ^ p := by
    rw [MonObj.comp_pow, hQ, _root_.mul_pow, hPp, _root_.one_mul]
  have hgs : ∀ σ : aux_sym_4581 s, ∀ x ∈ s, (σ.1 : AuxNs101 k →ₐ[k] AuxNs101 k) x = x :=
    fun σ x hx => aux_eq_lem_11257 σ (Or.inl (Set.mem_insert_of_mem _ hx))
  let χ : aux_sym_4581 s →* (spec k (AuxNs101 k) ⟶ B.toOver) :=
    { toFun := fun σ => (schemeRingHomDef_27 (σ.1 : AuxNs101 k →ₐ[k] AuxNs101 k) ≫ Q) / Q
      map_one' := by
        have e : ((1 : aux_sym_4581 s).1 : AuxNs101 k →ₐ[k] AuxNs101 k) = AlgHom.id k _ :=
          AlgHom.ext fun _ => rfl
        simp only [e, aux_eq_lem_3547, Category.id_comp, div_self']
      map_mul' := fun σ τ => by
        have e : ((σ * τ).1 : AuxNs101 k →ₐ[k] AuxNs101 k) =
            (σ.1 : AuxNs101 k →ₐ[k] AuxNs101 k).comp (τ.1 : AuxNs101 k →ₐ[k] AuxNs101 k) :=
          AlgHom.ext fun _ => rfl
        have hτ := h_step_37748 _ (h_step_40192 _ (hgs τ)) σ
        rw [e, ← aux_eq_lem_7905, Category.assoc]
        conv_lhs => rw [← div_mul_cancel (schemeRingHomDef_27 (τ.1 : AuxNs101 k →ₐ[k] AuxNs101 k) ≫ Q) Q]
        rw [MonObj.comp_mul, hτ, _root_.mul_div_assoc, _root_.mul_comm] }
  have hχ : ∀ σ, χ σ = (schemeRingHomDef_27 (σ.1 : AuxNs101 k →ₐ[k] AuxNs101 k) ≫ Q) / Q := fun _ => rfl
  have h_step_999 : ∀ σ, χ σ ^ p = 1 := fun σ => by
    rw [hχ, div_pow, ← MonObj.comp_pow, h_step_37748 _ hQp σ, div_self']
  have h_step_51652 : auxDef_173 χ := by
    refine ⟨?_, ?_⟩
    · obtain ⟨s', hs', hQs⟩ := aux_sym_10809 k (AuxNs101 k) B.toOver Q inferInstance
      refine ⟨s', hs', fun σ hσ => ?_⟩
      rw [hχ, (hQs _ (AlgHom.id k _)).2 (fun x hx => hσ x hx), aux_eq_lem_3547, Category.id_comp,
        div_self']
    · intro σ O' h_step_27837 hc
      obtain ⟨N, hN1, hN2⟩ := red k (AuxNs101 k) B O' h_step_27837
      have hmem : χ σ ∈ N := by
        have := hN1 (σ.1 : AuxNs101 k →ₐ[k] AuxNs101 k) (AlgHom.id k _) Q hc
        rwa [aux_eq_lem_3547, Category.id_comp] at this
      exact (hN2 m (χ σ) hm (h_step_40192 _ (hgs σ))).1 hmem
  have h_step_51580 := hr _ χ h_step_999 h_step_51652
  have h_step_7991 : ∀ i, ∀ y, IsAlgebraic k y → y ∈ O i := fun i y hy =>
    (hφ i).2.1 y (aux_mem_lem_2425 hy)
  have hφc : ∀ i, ∀ x, IsAlgebraic k x → φ i x = x ^ (Fintype.card k ^ m) := fun i x hx =>
    eq_of_alg_hom_lem_96 (h_step_7991 i) (φ i) _ (hφ i).2.2.2.2 hx
  have h_step_48853 : ∀ i, (φ 0)⁻¹ * φ i ∈ aux_sym_4581 s := fun i => by
    rw [aux_sym_4581, mem_fixingSubgroup_iff]
    intro y hy
    rw [AlgEquiv.smul_def, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    rcases hy with hy | hy
    · rw [(hφ i).2.2.2.1 y hy, (hφ 0).2.2.2.1 y hy]
    · rw [hφc i y hy, hφc 0 y hy]
  have hg : ∀ i, ∃ g : R →ₐ[k] AuxNs101 k,
      schemeRingHomDef_27 g ≫ j = (schemeRingHomDef_27 (φ i : AuxNs101 k →ₐ[k] AuxNs101 k) ≫ Q) / Q ∧
        ∀ y, IsAlgebraic k (g y) ∧ f y - g y ∈ (O i).nonunits := fun i => by
    obtain ⟨N, hN1, hN2⟩ := red k (AuxNs101 k) B (O i) fun c => h_step_7991 i _ (isAlgebraic_algebraMap c)
    have h_step_55596 : ∀ x ∈ s, (φ i : AuxNs101 k →ₐ[k] AuxNs101 k) x = x := fun x hx =>
      (hφ i).2.2.2.1 x (Set.mem_insert_of_mem _ hx)
    have e : ⇑(frobeniusAlgHom k (AuxNs101 k) ^ m) = (· ^ (Fintype.card k ^ m)) :=
      funext (card_eq_lem_174 m)
    have hcong : AuxNs56 (O i) (φ i : AuxNs101 k →ₐ[k] AuxNs101 k)
        ((frobeniusAlgHom k (AuxNs101 k) ^ m : AuxNs101 k →ₐ[k] AuxNs101 k)) := by
      rw [AlgEquiv.coe_toAlgHom, e]
      exact (hφ i).2.2.2.2
    have h1 := hN1 _ _ Q hcong
    change (schemeRingHomDef_27 _ ≫ Q) / (aux_decl_111 k _ m ≫ Q) ∈ N at h1
    rw [hQ] at h1
    have h2 : (schemeRingHomDef_27 f ≫ j) / ((schemeRingHomDef_27 (φ i : AuxNs101 k →ₐ[k] AuxNs101 k) ≫ Q) / Q) ∈ N := by
      have e2 : ∀ x : spec k (AuxNs101 k) ⟶ B.toOver, P / (x / Q) = (x / (P * Q))⁻¹ := fun x => by
        rw [_root_.inv_div, _root_.div_div_eq_mul_div]
      rw [← h_step_27095, e2]
      exact inv_mem h1
    exact (hN2 m _ hm (h_step_40192 _ h_step_55596)).2 R j f hj (fun y => (hφ i).2.1 _ (hint y)) h2
  choose g h_step_9107 h_step_13826 using hg
  have hga : ∀ i, g i y₀ = a i := fun i => by
    have h1 := (h_step_13826 i y₀).2
    rw [hy₀] at h1
    have h3 : g i y₀ - a i ∈ (O i).nonunits := by
      have := sub_mem (hφ i).2.2.1 h1
      rwa [sub_sub_sub_cancel_left] at this
    have halg : IsAlgebraic k (g i y₀ - a i) := mem_algebraicClosure_iff.1
      (sub_mem (mem_algebraicClosure_iff.2 (h_step_13826 i y₀).1) (mem_algebraicClosure_iff.2 (hφ i).1))
    exact sub_eq_zero.1 (aux_eq_zero_lem_508 (h_step_7991 i) halg h3)
  let τ : Fin (r + 1) → aux_sym_4581 s := fun i => ⟨_, h_step_48853 i⟩
  have hnot : ¬ Function.Injective (χ ∘ τ) := fun hinj => by
    have h1 := hinj.encard_range
    have h2 : (Set.range (χ ∘ τ)).encard ≤ (Set.range χ).encard :=
      Set.encard_le_encard (Set.range_comp_subset_range τ χ)
    rw [h1, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h2
    have h3 := h2.trans h_step_51580
    norm_cast at h3
    omega
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨i, i', hii, aux_sym_8036⟩ := hnot
  have hc : ∀ l, schemeRingHomDef_27 (φ l : AuxNs101 k →ₐ[k] AuxNs101 k) ≫ Q =
      schemeRingHomDef_27 (φ 0 : AuxNs101 k →ₐ[k] AuxNs101 k) ≫ (χ (τ l) * Q) := fun l => by
    have e : (φ l : AuxNs101 k →ₐ[k] AuxNs101 k) =
        (φ 0 : AuxNs101 k →ₐ[k] AuxNs101 k).comp ((τ l).1 : AuxNs101 k →ₐ[k] AuxNs101 k) :=
      AlgHom.ext fun x => by simp [τ, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    rw [hχ, _root_.div_mul_cancel, e, ← aux_eq_lem_7905, Category.assoc]
  have hcc : schemeRingHomDef_27 (g i) ≫ j = schemeRingHomDef_27 (g i') ≫ j := by
    rw [h_step_9107, h_step_9107, hc i, hc i']
    simp only [Function.comp_apply] at hii
    rw [hii]
  have := hj
  have hl := congrArg (fun h => h.left) hcc
  simp only [Over.comp_left] at hl
  have hgg := aux_eq_lem_6857 ((cancel_mono j.left).1 hl)
  exact aux_sym_8036 (ha (by rw [← hga i, ← hga i', hgg]))

end AuxNs4977

theorem aux_lem_6458 : auxDef_3879 := by
  intro aux_sym_3750 aux_sym_484 h_step_26840 aux_sym_10809 lan red k _ _ p _ _ B
  rcases h_step_26840 k (.mk B.toOver) p ⟨inferInstance, inferInstance⟩ with
    h | ⟨R, _, _, j, f, hj, h_step_3961, hf⟩
  · exact h
  · exact (AuxNs4977.of_alg_hom_prime_lem aux_sym_3750 aux_sym_484 aux_sym_10809 lan red B j f hj h_step_3961 hf).elim

end aux_sym_5167.aux_sym_6953.aux_sym_8254
