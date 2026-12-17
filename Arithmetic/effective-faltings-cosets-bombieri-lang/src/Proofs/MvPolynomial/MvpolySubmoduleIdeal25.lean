module
public import Proofs.Derivation.DerivationMvpolySubmoduleLe3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial AuxNs4353 AuxNs5698

theorem AuxNs3590.of_mvpoly_aeval_lem_3 {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : AuxNs70 ρ) {ω : AuxNs3590 ρ} {K : Type} [Field K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (Φ : ω.AuxNs1344 o ξ) (hΛ : ∀ b, ω.Λ b = ∅) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (hσ : AuxNs70 σ) (h_step_44372 : ∃ i, aeval ξ (σ i) ≠ 0) :
    ω.derivationMvpolyAlgHomDef_4 o ξ σ := by
  classical
  obtain ⟨i₀, hi₀⟩ := h_step_44372
  intro O b hk h_step_29888 h_step_30374
  obtain ⟨h, hh⟩ := aux_lem_477 Φ (hΛ b)
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  have hδ : ∀ i y, aeval x (derivationMvpolySumDef_2 (h i) y) = Φ.D i (aeval x y) :=
    fun i y => aeval_eq_of_derivation_mvpoly_lem_3 (Φ.D i) (hh i) y
  let word : List (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k → MvPolynomial (Fin (r + 1)) k :=
    fun l y => l.foldr (fun j y => derivationMvpolySumDef_2 (h j) y) y
  have h_step_33896 : ∀ l y, aeval x (word l y) = (l.map Φ.D).foldr (fun D f => D f) (aeval x y) := by
    intro l y
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [word, List.foldr_cons, List.map_cons] at ih ⊢
      rw [hδ, ih]
  by_contra hno
  push_neg at hno
  have hlt : ∀ i l, O.valuation (aeval x (word l (σ i))) < 1 := by
    intro i l
    rw [h_step_33896]
    refine hno i (l.map Φ.D) fun D hD a => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hD
    exact ⟨Φ.e j a, (Φ.aux_sym_2154 j a).symm⟩
  have hx0 : aeval x (σ i₀) ≠ 0 := by
    obtain ⟨e, he⟩ := hσ i₀
    have hxs : x = (ξ b)⁻¹ • ξ := funext fun l => by simp [x, div_eq_inv_mul]
    rw [hxs, AuxNs6160.aeval_eq_of_mvpoly_lem_114 he]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_step_29888)) hi₀
  let φ : MvPolynomial (Fin (r + 1)) k →+* O :=
    eval₂Hom ((algebraMap k K).codRestrict O.toSubring hk) fun l => ⟨x l, h_step_30374 l⟩
  have hφ : ∀ y, (φ y : K) = aeval x y := by
    intro y
    rw [aeval_def]
    exact eval₂_comp_left O.toSubring.subtype _ _ y
  set P0 := RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) with hP0
  set I : Ideal (MvPolynomial (Fin (r + 1)) k) :=
    P0 ⊔ Ideal.span (Set.range fun q : ι' × List (Fin Φ.n) => word q.2 (σ q.1))
  have h_step_16282 : ∀ i, ∀ y ∈ P0, derivationMvpolySumDef_2 (h i) y ∈ P0 := by
    intro i y hy
    rw [hP0, RingHom.mem_ker] at hy ⊢
    rw [hδ, hy, map_zero]
  have h_step_43311 : ∀ i, ∀ y ∈ I, derivationMvpolySumDef_2 (h i) y ∈ I := by
    intro i y hy
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add]
    refine add_mem (Ideal.mem_sup_left (h_step_16282 i a ha)) (Ideal.mem_sup_right ?_)
    refine ideal_mem_of_derivation_lem_4 (derivationMvpolySumDef_2 (h i)) ?_ c hc
    rintro _ ⟨q, rfl⟩
    exact Ideal.subset_span ⟨(q.1, i :: q.2), rfl⟩
  set Q := Ideal.comap φ (IsLocalRing.maximalIdeal O) with hQ
  haveI : Q.IsPrime := Ideal.comap_isPrime _ _
  have hIQ : I ≤ Q := by
    refine sup_le (fun y hy => ?_) (Ideal.span_le.2 ?_)
    · have h0 : φ y = 0 := Subtype.ext (by rw [hφ]; exact RingHom.mem_ker.1 hy)
      rw [hQ, Ideal.mem_comap, h0]
      exact zero_mem _
    · rintro _ ⟨q, rfl⟩
      rw [SetLike.mem_coe, hQ, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff, hφ]
      exact hlt q.1 q.2
  obtain ⟨p, hp, -⟩ := Ideal.exists_minimalPrimes_le ((Ideal.IsPrime.radical_le_iff ‹Q.IsPrime›).2 hIQ)
  haveI : p.IsPrime := hp.1.1
  have h_step_1585 : ∀ i, ∀ y ∈ p, ∑ l, h i l * pderiv l y ∈ p := fun i y hy => by
    rw [← mvpoly_sum_eq_lem_18]
    exact mem_of_derivation_ideal_lem_16 (derivationMvpolySumDef_2 (h i)) (mem_of_derivation_ideal_lem_22 _ (h_step_43311 i))
      (Ideal.radical_isRadical I) hp y hy
  have h_step_25722 : P0 ≤ p := fun y hy => hp.1.2 (Ideal.le_radical (Ideal.mem_sup_left hy))
  have hle := AuxNs5171.ring_hom_alg_hom_le_of_mvpoly_lem hρ Φ (hΛ b) h_step_29888 (fun i l => (hh i l).symm) p h_step_25722 h_step_1585
  have h_step_11501 : σ i₀ ∈ p :=
    hp.1.2 (Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span ⟨(i₀, []), rfl⟩)))
  exact hx0 (RingHom.mem_ker.1 (hle h_step_11501))

end AuxNs3019.AuxNs3294
