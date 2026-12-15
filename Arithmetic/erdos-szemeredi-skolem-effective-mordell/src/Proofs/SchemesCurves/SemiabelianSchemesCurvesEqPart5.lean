import Proofs.SchemesCurves.SemiabelianSpec

noncomputable section

namespace Arithmetic2.AbelianHeights.Semiabelian

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron

namespace SchemesCurvesNs704

open FiniteField

variable {k : Type} [Field k]

theorem schemes_curves_eq_lem_1962 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra k R]
    [Algebra k S] [Algebra k T] (σ : S →ₐ[k] T) (τ : R →ₐ[k] S) :
    specMap σ ≫ specMap τ = specMap (σ.comp τ) := by
  apply Over.OverMorphism.ext
  simp only [specMap, Over.comp_left, Over.homMk_left, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    AlgHom.comp_toRingHom]

theorem scheme_eq_lem_82 {R : Type} [CommRing R] [Algebra k R] : specMap (AlgHom.id k R) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  simp only [specMap, Over.homMk_left, Over.id_left]
  exact Spec.map_id _

theorem schemes_curves_eq_lem_1698 {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    {σ τ : R →ₐ[k] S} (h : (specMap σ).left = (specMap τ).left) : σ = τ := by
  simp only [specMap, Over.homMk_left] at h
  have h' := Spec.map_injective h
  exact AlgHom.ext fun x => congrArg (fun g : CommRingCat.of R ⟶ CommRingCat.of S => g.hom x) h'

theorem schemes_curves_eq_of_abs_lem_6 {s : Set (ArtinGaloisNs8 k)} (σ : schemes_curves_eq_lem_1644 s) {x : ArtinGaloisNs8 k}
    (hx : x ∈ insert (polynomialRingsDef_42 k) s ∪ {x | IsAlgebraic k x}) : σ.1 x = x :=
  (mem_fixingSubgroup_iff _).1 σ.2 x hx

theorem schemes_curves_eq_zero_lem_164 {x : ArtinGaloisNs8 k} (hx : IsAlgebraic k x) : x ∈ valPrimeDef (polynomialRingsDef_42 k) := by
  show x ∈ integralClosure _ _
  rw [mem_integralClosure_iff]
  exact hx.isIntegral.tower_top

theorem schemes_curves_eq_zero_lem_42 {O : ValuationSubring (ArtinGaloisNs8 k)} (hO : ∀ y, IsAlgebraic k y → y ∈ O)
    {d : ArtinGaloisNs8 k} (hd : IsAlgebraic k d) (hn : d ∈ O.nonunits) : d = 0 := by
  have hinv : d⁻¹ ∈ O :=
    hO _ (mem_algebraicClosure_iff.1 (inv_mem (mem_algebraicClosure_iff.2 hd)))
  rcases (ValuationSubring.mem_nonunits_iff_or _).1 hn with h | h
  · exact h
  · exact (h hinv).elim

theorem schemes_curves_eq_lem_1394 {O : ValuationSubring (ArtinGaloisNs8 k)} (hO : ∀ y, IsAlgebraic k y → y ∈ O)
    (φ : ArtinGaloisNs8 k ≃ₐ[k] ArtinGaloisNs8 k) (n : ℕ) (hφ : CoreArithmeticNs22 O φ (· ^ n)) {x : ArtinGaloisNs8 k}
    (hx : IsAlgebraic k x) : φ x = x ^ n := by
  have h1 : φ x - x ^ n ∈ O.nonunits := (hφ x (hO x hx)).2.2
  have a1 : φ x ∈ algebraicClosure k (ArtinGaloisNs8 k) :=
    mem_algebraicClosure_iff.2 (hx.algHom (φ : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k))
  have a2 : x ∈ algebraicClosure k (ArtinGaloisNs8 k) := mem_algebraicClosure_iff.2 hx
  exact sub_eq_zero.1 (schemes_curves_eq_zero_lem_42 hO (mem_algebraicClosure_iff.1 (sub_mem a1 (pow_mem a2 n))) h1)

variable [Fintype k]

theorem card_eq_lem_566 {Ω : Type} [Field Ω] [Algebra k Ω] (m : ℕ) (x : Ω) :
    (frobeniusAlgHom k Ω ^ m) x = x ^ (Fintype.card k ^ m) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgHom.mul_apply, ih, coe_frobeniusAlgHom]
    show (x ^ _) ^ Fintype.card k = _
    rw [← pow_mul, ← pow_succ]

theorem schemes_curves_eq_lem_2206 {Ω : Type} [Field Ω] [Algebra k Ω] {X : Over (Spec (.of k))} (m : ℕ)
    (ψ : Ω →ₐ[k] Ω) (c : spec k Ω ⟶ X) :
    convexMeasureDef_12 k Ω m ≫ specMap ψ ≫ c = specMap ψ ≫ convexMeasureDef_12 k Ω m ≫ c := by
  have e : (frobeniusAlgHom k Ω ^ m).comp ψ = ψ.comp (frobeniusAlgHom k Ω ^ m) :=
    AlgHom.ext fun x => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, card_eq_lem_566, card_eq_lem_566, map_pow]
  simp only [convexMeasureDef_12, ← Category.assoc, schemes_curves_eq_lem_1962, e]

theorem schemes_curves_eq_lem_2598 (schemes_curves_eq_lem_4022 : SchemesCurvesNs798) {Ω : Type} [Field Ω] [Algebra k Ω]
    {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] {m : ℕ} (hm : 0 < m)
    (c : spec k Ω ⟶ X) (hc : convexMeasureDef_12 k Ω m ≫ c = c) (ψ : Ω →ₐ[k] Ω)
    (hψ : ∀ x, IsAlgebraic k x → ψ x = x) : specMap ψ ≫ c = c := by
  obtain ⟨s, -, hs⟩ := schemes_curves_eq_lem_4022 k Ω X c inferInstance
  have h1 := (hs (frobeniusAlgHom k Ω ^ m) (AlgHom.id k Ω)).1
    (by rw [scheme_eq_lem_82, Category.id_comp]; exact hc)
  have h2 := (hs ψ (AlgHom.id k Ω)).2 fun x hx => by
    apply hψ
    have hx' : x ^ (Fintype.card k ^ m) = x := by simpa [card_eq_lem_566] using h1 x hx
    refine ⟨Polynomial.X ^ (Fintype.card k ^ m) - Polynomial.X,
      FiniteField.X_pow_card_sub_X_ne_zero k (Nat.one_lt_pow hm.ne' Fintype.one_lt_card), ?_⟩
    simp [hx']
  rwa [scheme_eq_lem_82, Category.id_comp] at h2

open MonObj in
theorem schemes_curves_not_of_prime_lem (abs_sum_le_of_matrix_det_lem : PrimeNcardStruct) (core_arithmetic_eq_lem_482 : InjCardStruct6) (schemes_curves_eq_lem_4022 : SchemesCurvesNs798) (lan : Lang)
    (red : MatrixLinearNs112) {p : ℕ} [Fact p.Prime] [CharP k p] (B : AbelianVariety k) {R : Type}
    [CommRing R] [Algebra k R] (j : spec k R ⟶ B.toOver) (f : R →ₐ[k] ArtinGaloisNs8 k)
    (hj : IsImmersion j.left) (h_le_hyp_1098 : j ^ p = 1) (hf : IsSchemesCurvesMemPred10 f) : False := by
  obtain ⟨hfin, hrange, hint⟩ := hf
  obtain ⟨y₀, hy₀⟩ := (AlgHom.mem_range f).1 hrange
  obtain ⟨t, ht⟩ := hfin.out
  set s : Set (ArtinGaloisNs8 k) := f '' (t : Set R) with h_step_hyp_21154
  have hs : s.Finite := t.finite_toSet.image f
  have hfix : ∀ ψ : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k, (∀ x ∈ s, ψ x = x) → ψ.comp f = f :=
    fun ψ hψ => AlgHom.ext_of_adjoin_eq_top ht fun x hx => by
      simp only [AlgHom.comp_apply]
      exact hψ _ ⟨x, hx, rfl⟩
  set P : spec k (ArtinGaloisNs8 k) ⟶ B.toOver := specMap f ≫ j with h_step_hyp_30688
  have h_step_hyp_420 : ∀ ψ : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k, (∀ x ∈ s, ψ x = x) → specMap ψ ≫ P = P :=
    fun ψ hψ => by rw [h_step_hyp_30688, ← Category.assoc, schemes_curves_eq_lem_1962, hfix ψ hψ]
  have hPp : P ^ p = 1 := by rw [h_step_hyp_30688, ← MonObj.comp_pow, h_le_hyp_1098, MonObj.comp_one]
  obtain ⟨r, hr⟩ := abs_sum_le_of_matrix_det_lem k p s hs
  obtain ⟨m, a, O, φ, hm, ha, hφ⟩ := core_arithmetic_eq_lem_482 k s (r + 1) hs
  obtain ⟨Q, hQ⟩ := lan k (ArtinGaloisNs8 k) B m P hm
  have h_step_hyp_42746 : ∀ c : spec k (ArtinGaloisNs8 k) ⟶ B.toOver, convexMeasureDef_12 k _ m ≫ c = c →
      ∀ σ : schemes_curves_eq_lem_1644 s, specMap (σ.1 : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) ≫ c = c := fun c hc σ =>
    schemes_curves_eq_lem_2598 schemes_curves_eq_lem_4022 hm c hc _ fun x hx => schemes_curves_eq_of_abs_lem_6 σ (Or.inr hx)
  have h_step_hyp_45528 : ∀ ψ : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k, (∀ x ∈ s, ψ x = x) →
      convexMeasureDef_12 k _ m ≫ ((specMap ψ ≫ Q) / Q) = (specMap ψ ≫ Q) / Q := fun ψ hψ => by
    rw [GrpObj.comp_div, schemes_curves_eq_lem_2206, hQ, MonObj.comp_mul, h_step_hyp_420 ψ hψ, mul_div_mul_left_eq_div]
  have hQp : convexMeasureDef_12 k _ m ≫ Q ^ p = Q ^ p := by
    rw [MonObj.comp_pow, hQ, _root_.mul_pow, hPp, _root_.one_mul]
  have hgs : ∀ σ : schemes_curves_eq_lem_1644 s, ∀ x ∈ s, (σ.1 : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) x = x :=
    fun σ x hx => schemes_curves_eq_of_abs_lem_6 σ (Or.inl (Set.mem_insert_of_mem _ hx))
  let χ : schemes_curves_eq_lem_1644 s →* (spec k (ArtinGaloisNs8 k) ⟶ B.toOver) :=
    { toFun := fun σ => (specMap (σ.1 : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) ≫ Q) / Q
      map_one' := by
        have e : ((1 : schemes_curves_eq_lem_1644 s).1 : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) = AlgHom.id k _ :=
          AlgHom.ext fun _ => rfl
        simp only [e, scheme_eq_lem_82, Category.id_comp, div_self']
      map_mul' := fun σ τ => by
        have e : ((σ * τ).1 : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) =
            (σ.1 : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k).comp (τ.1 : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) :=
          AlgHom.ext fun _ => rfl
        have hτ := h_step_hyp_42746 _ (h_step_hyp_45528 _ (hgs τ)) σ
        rw [e, ← schemes_curves_eq_lem_1962, Category.assoc]
        conv_lhs => rw [← div_mul_cancel (specMap (τ.1 : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) ≫ Q) Q]
        rw [MonObj.comp_mul, hτ, _root_.mul_div_assoc, _root_.mul_comm] }
  have hχ : ∀ σ, χ σ = (specMap (σ.1 : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) ≫ Q) / Q := fun _ => rfl
  have h_step_hyp_1176 : ∀ σ, χ σ ^ p = 1 := fun σ => by
    rw [hχ, div_pow, ← MonObj.comp_pow, h_step_hyp_42746 _ hQp σ, div_self']
  have h_nat_deg_hyp_74 : IsDerivCoeffExistsPred χ := by
    refine ⟨?_, ?_⟩
    · obtain ⟨s', hs', hQs⟩ := schemes_curves_eq_lem_4022 k (ArtinGaloisNs8 k) B.toOver Q inferInstance
      refine ⟨s', hs', fun σ hσ => ?_⟩
      rw [hχ, (hQs _ (AlgHom.id k _)).2 (fun x hx => hσ x hx), scheme_eq_lem_82, Category.id_comp,
        div_self']
    · intro σ O' h_eq_hyp_4800 hc
      obtain ⟨N, hN1, hN2⟩ := red k (ArtinGaloisNs8 k) B O' h_eq_hyp_4800
      have hmem : χ σ ∈ N := by
        have := hN1 (σ.1 : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) (AlgHom.id k _) Q hc
        rwa [scheme_eq_lem_82, Category.id_comp] at this
      exact (hN2 m (χ σ) hm (h_step_hyp_45528 _ (hgs σ))).1 hmem
  have h_eq_hyp_9010 := hr _ χ h_step_hyp_1176 h_nat_deg_hyp_74
  have h_mem_hyp_658 : ∀ i, ∀ y, IsAlgebraic k y → y ∈ O i := fun i y hy =>
    (hφ i).2.1 y (schemes_curves_eq_zero_lem_164 hy)
  have hφc : ∀ i, ∀ x, IsAlgebraic k x → φ i x = x ^ (Fintype.card k ^ m) := fun i x hx =>
    schemes_curves_eq_lem_1394 (h_mem_hyp_658 i) (φ i) _ (hφ i).2.2.2.2 hx
  have h_step_hyp_55180 : ∀ i, (φ 0)⁻¹ * φ i ∈ schemes_curves_eq_lem_1644 s := fun i => by
    rw [schemes_curves_eq_lem_1644, mem_fixingSubgroup_iff]
    intro y hy
    rw [AlgEquiv.smul_def, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    rcases hy with hy | hy
    · rw [(hφ i).2.2.2.1 y hy, (hφ 0).2.2.2.1 y hy]
    · rw [hφc i y hy, hφc 0 y hy]
  have hg : ∀ i, ∃ g : R →ₐ[k] ArtinGaloisNs8 k,
      specMap g ≫ j = (specMap (φ i : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) ≫ Q) / Q ∧
        ∀ y, IsAlgebraic k (g y) ∧ f y - g y ∈ (O i).nonunits := fun i => by
    obtain ⟨N, hN1, hN2⟩ := red k (ArtinGaloisNs8 k) B (O i) fun c => h_mem_hyp_658 i _ (isAlgebraic_algebraMap c)
    have h_mem_hyp_4332 : ∀ x ∈ s, (φ i : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) x = x := fun x hx =>
      (hφ i).2.2.2.1 x (Set.mem_insert_of_mem _ hx)
    have e : ⇑(frobeniusAlgHom k (ArtinGaloisNs8 k) ^ m) = (· ^ (Fintype.card k ^ m)) :=
      funext (card_eq_lem_566 m)
    have hcong : CoreArithmeticNs22 (O i) (φ i : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k)
        ((frobeniusAlgHom k (ArtinGaloisNs8 k) ^ m : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k)) := by
      rw [AlgEquiv.coe_toAlgHom, e]
      exact (hφ i).2.2.2.2
    have h1 := hN1 _ _ Q hcong
    change (specMap _ ≫ Q) / (convexMeasureDef_12 k _ m ≫ Q) ∈ N at h1
    rw [hQ] at h1
    have h2 : (specMap f ≫ j) / ((specMap (φ i : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) ≫ Q) / Q) ∈ N := by
      have e2 : ∀ x : spec k (ArtinGaloisNs8 k) ⟶ B.toOver, P / (x / Q) = (x / (P * Q))⁻¹ := fun x => by
        rw [_root_.inv_div, _root_.div_div_eq_mul_div]
      rw [← h_step_hyp_30688, e2]
      exact inv_mem h1
    exact (hN2 m _ hm (h_step_hyp_45528 _ h_mem_hyp_4332)).2 R j f hj (fun y => (hφ i).2.1 _ (hint y)) h2
  choose g h_ne_zero_hyp_298 h_step_hyp_15664 using hg
  have hga : ∀ i, g i y₀ = a i := fun i => by
    have h1 := (h_step_hyp_15664 i y₀).2
    rw [hy₀] at h1
    have h3 : g i y₀ - a i ∈ (O i).nonunits := by
      have := sub_mem (hφ i).2.2.1 h1
      rwa [sub_sub_sub_cancel_left] at this
    have halg : IsAlgebraic k (g i y₀ - a i) := mem_algebraicClosure_iff.1
      (sub_mem (mem_algebraicClosure_iff.2 (h_step_hyp_15664 i y₀).1) (mem_algebraicClosure_iff.2 (hφ i).1))
    exact sub_eq_zero.1 (schemes_curves_eq_zero_lem_42 (h_mem_hyp_658 i) halg h3)
  let τ : Fin (r + 1) → schemes_curves_eq_lem_1644 s := fun i => ⟨_, h_step_hyp_55180 i⟩
  have hnot : ¬ Function.Injective (χ ∘ τ) := fun hinj => by
    have h1 := hinj.encard_range
    have h2 : (Set.range (χ ∘ τ)).encard ≤ (Set.range χ).encard :=
      Set.encard_le_encard (Set.range_comp_subset_range τ χ)
    rw [h1, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h2
    have h3 := h2.trans h_eq_hyp_9010
    norm_cast at h3
    omega
  simp only [Function.Injective, not_forall] at hnot
  obtain ⟨i, i', hii, coeff_ne_zero_of_val_lem⟩ := hnot
  have hc : ∀ l, specMap (φ l : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) ≫ Q =
      specMap (φ 0 : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) ≫ (χ (τ l) * Q) := fun l => by
    have e : (φ l : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) =
        (φ 0 : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k).comp ((τ l).1 : ArtinGaloisNs8 k →ₐ[k] ArtinGaloisNs8 k) :=
      AlgHom.ext fun x => by simp [τ, AlgEquiv.mul_apply, AlgEquiv.aut_inv]
    rw [hχ, _root_.div_mul_cancel, e, ← schemes_curves_eq_lem_1962, Category.assoc]
  have hcc : specMap (g i) ≫ j = specMap (g i') ≫ j := by
    rw [h_ne_zero_hyp_298, h_ne_zero_hyp_298, hc i, hc i']
    simp only [Function.comp_apply] at hii
    rw [hii]
  have := hj
  have hl := congrArg (fun h => h.left) hcc
  simp only [Over.comp_left] at hl
  have hgg := schemes_curves_eq_lem_1698 ((cancel_mono j.left).1 hl)
  exact coeff_ne_zero_of_val_lem (ha (by rw [← hga i, ← hga i', hgg]))

end SchemesCurvesNs704

theorem abs_eq_lem_324 : IsSchemesCurvesEqPred114 := by
  intro abs_sum_le_of_matrix_det_lem core_arithmetic_eq_lem_482 h_step_hyp_30414 schemes_curves_eq_lem_4022 lan red k _ _ p _ _ B
  rcases h_step_hyp_30414 k (.mk B.toOver) p ⟨inferInstance, inferInstance⟩ with
    h | ⟨R, _, _, j, f, hj, h_le_hyp_1098, hf⟩
  · exact h
  · exact (SchemesCurvesNs704.schemes_curves_not_of_prime_lem abs_sum_le_of_matrix_det_lem core_arithmetic_eq_lem_482 schemes_curves_eq_lem_4022 lan red B j f hj h_le_hyp_1098 hf).elim

end Arithmetic2.AbelianHeights.Semiabelian
