module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs8
public import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank12

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5698
open MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {ω : AuxNs3590 ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def derivationMvpolySumDef_2 (h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) :
    Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
  ∑ l, h l • pderiv l

theorem mvpoly_sum_eq_lem_18 (h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (y : MvPolynomial (Fin (r + 1)) k) :
    derivationMvpolySumDef_2 h y = ∑ l, h l * pderiv l y := by
  rw [derivationMvpolySumDef_2, ← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  simp [Derivation.coeFn_coe, Derivation.smul_apply]

theorem aeval_eq_of_derivation_mvpoly_lem_3 (D : Derivation k K K) {x : Fin (r + 1) → K}
    {h : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k} (hh : ∀ l, aeval x (h l) = D (x l))
    (y : MvPolynomial (Fin (r + 1)) k) : aeval x (derivationMvpolySumDef_2 h y) = D (aeval x y) := by
  rw [mvpoly_sum_eq_lem_18, IntermediateFieldDerivationNs38.aeval_lem, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, hh, smul_eq_mul, mul_comm]

theorem aux_lem_477 (Φ : ω.AuxNs1344 o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) :
    ∃ h : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k, ∀ i l,
      aeval (fun j => ξ j / ξ b) (h i l) = Φ.D i (ξ l / ξ b) := by
  have := fun i l => Φ.regular b hb i l
  simp only [Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range] at this
  choose h hh using this
  exact ⟨h, hh⟩

theorem intermediate_field_eq_lem_22 (Φ : ω.AuxNs1344 o ξ) {b : Fin (r + 1)} (h_step_29888 : ξ b ≠ 0) :
    IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b) = ⊤ := by
  refine eq_top_iff.2 (Φ.adjoin ▸ IntermediateField.adjoin_le_iff.2 ?_)
  rintro _ ⟨l, rfl⟩
  have hl : ξ l = (ξ l / ξ b) / (ξ o / ξ b) := by
    rw [Φ.aux_sym_9201.2.1]
    field_simp
  rw [hl]
  exact div_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩)

theorem mem_of_ideal_lem_69 {S : Type} [CommRing S] [IsNoetherianRing S] {J p : Ideal S}
    (h_step_3470 : J.IsRadical) (hp : p ∈ J.minimalPrimes) : ∃ c, c ∉ p ∧ ∀ y ∈ p, c * y ∈ J := by
  classical
  haveI : p.IsPrime := hp.1.1
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing S J
  have hc : ∃ c, c ∉ p ∧ ∀ q ∈ J.minimalPrimes, q ≠ p → c ∈ q := by
    by_contra hno
    push_neg at hno
    have hle : (hfin.toFinset.erase p).inf id ≤ p := fun c aux_sym_7610 => by
      by_contra hcp
      obtain ⟨q, hq, hqp, h_step_9736⟩ := hno c hcp
      exact h_step_9736 ((Finset.inf_le (Finset.mem_erase.2 ⟨hqp, hfin.mem_toFinset.2 hq⟩) : _ ≤ id q) aux_sym_7610)
    obtain ⟨q, hq, hqp⟩ := (Ideal.IsPrime.inf_le' ‹p.IsPrime›).1 hle
    obtain ⟨h_step_4304, hqm⟩ := Finset.mem_erase.1 hq
    have h_step_41155 := hfin.mem_toFinset.1 hqm
    exact h_step_4304 (le_antisymm hqp (hp.2 h_step_41155.1 hqp))
  obtain ⟨c, hcp, h_step_9736⟩ := hc
  refine ⟨c, hcp, fun y hy => ?_⟩
  have e : J = sInf J.minimalPrimes := by rw [Ideal.sInf_minimalPrimes, h_step_3470.radical]
  rw [e, Submodule.mem_sInf]
  intro q hq
  by_cases hqp : q = p
  · subst hqp
    exact Ideal.mul_mem_left _ _ hy
  · exact Ideal.mul_mem_right _ _ (h_step_9736 q hq hqp)

private theorem aux_mem_lem_247 {S : Type} [CommRing S] [Algebra k S] (δ : Derivation k S S) {p : Ideal S}
    [p.IsPrime] {c y : S} (hc : c ∉ p) (hy : y ∈ p) (h : δ (c * y) ∈ p) : δ y ∈ p := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  have h3 := sub_mem h (Ideal.mul_mem_right (δ c) _ hy)
  rw [add_sub_cancel_right] at h3
  exact (‹p.IsPrime›.mem_or_mem h3).resolve_left hc

theorem mem_of_derivation_ideal_lem_16 {S : Type} [CommRing S] [IsNoetherianRing S] [Algebra k S]
    (δ : Derivation k S S) {J p : Ideal S} (aux_sym_5952 : ∀ y ∈ J, δ y ∈ J) (h_step_3470 : J.IsRadical)
    (hp : p ∈ J.minimalPrimes) : ∀ y ∈ p, δ y ∈ p := by
  haveI : p.IsPrime := hp.1.1
  obtain ⟨c, hcp, hc⟩ := mem_of_ideal_lem_69 h_step_3470 hp
  exact fun y hy => aux_mem_lem_247 δ hcp hy (hp.1.2 (aux_sym_5952 _ (hc y hy)))

theorem mem_of_derivation_ideal_lem_14 {S : Type} [CommRing S] [IsNoetherianRing S] [Algebra k S]
    (δ : Derivation k S S) {P p : Ideal S} {s : S} (hP : ∀ y ∈ P, δ y ∈ P) (h_step_3470 : (P ⊔ Ideal.span {s}).IsRadical)
    (hp : p ∈ (P ⊔ Ideal.span {s}).minimalPrimes) (hs : δ s ∈ p) : ∀ y ∈ p, δ y ∈ p := by
  haveI : p.IsPrime := hp.1.1
  have h_step_15218 : P ⊔ Ideal.span {s} ≤ p := hp.1.2
  obtain ⟨c, hcp, hc⟩ := mem_of_ideal_lem_69 h_step_3470 hp
  intro y hy
  obtain ⟨a, ha, t', ht', hat⟩ := Submodule.mem_sup.1 (hc y hy)
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 ht'
  have aux_sym_2720 : s ∈ p := h_step_15218 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  refine aux_mem_lem_247 δ hcp hy ?_
  rw [← hat, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  exact add_mem (h_step_15218 (Ideal.mem_sup_left (hP a ha)))
    (add_mem (Ideal.mul_mem_left _ _ hs) (Ideal.mul_mem_right _ _ aux_sym_2720))

theorem intermediate_field_le_of_mvpoly_aeval_lem [CharZero k] (hρ : AuxNs70 ρ) (Φ : ω.AuxNs1344 o ξ) {b : Fin (r + 1)}
    (hb : ω.Λ b = ∅) (h_step_29888 : ξ b ≠ 0) {h : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hh : ∀ i l, aeval (fun j => ξ j / ξ b) (h i l) = Φ.D i (ξ l / ξ b))
    {s : MvPolynomial (Fin (r + 1)) k} (hs : aeval (fun l => ξ l / ξ b) s ≠ 0)
    (h_step_3470 : (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical)
    (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L) (hx : AuxNs2546 k (fun l => ξ l / ξ b) x)
    (hs0 : aeval x s = 0) (aux_sym_6035 : ∀ i, aeval x (derivationMvpolySumDef_2 (h i) s) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n := by
  classical
  have hδ : ∀ i y, aeval (fun l => ξ l / ξ b) (derivationMvpolySumDef_2 (h i) y) =
      Φ.D i (aeval (fun l => ξ l / ξ b) y) := fun i y => aeval_eq_of_derivation_mvpoly_lem_3 (Φ.D i) (hh i) y
  have h_step_7019 : ∀ i, ∀ y ∈ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K),
      derivationMvpolySumDef_2 (h i) y ∈ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := by
    intro i y hy
    rw [RingHom.mem_ker] at hy ⊢
    rw [hδ, hy, map_zero]
  haveI : (RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L)).IsPrime := RingHom.ker_isPrime _
  have h_step_23533 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s} ≤
      RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) k →ₐ[k] L) :=
    sup_le (fun y hy => RingHom.mem_ker.2 (hx y (RingHom.mem_ker.1 hy)))
      ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hs0))
  obtain ⟨p, hp, hpQ⟩ := Ideal.exists_minimalPrimes_le h_step_23533
  haveI : p.IsPrime := hp.1.1
  have h_step_25722 : RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ≤ p := le_sup_left.trans hp.1.2
  have aux_sym_2720 : s ∈ p := hp.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  have h_step_23454 : s ∉ RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) := fun h' => hs (RingHom.mem_ker.1 h')
  have hnot : ¬ ∀ i, derivationMvpolySumDef_2 (h i) s ∈ p := by
    intro aux_sym_3246
    have hst : ∀ i, ∀ y ∈ p, ∑ l, h i l * pderiv l y ∈ p := fun i y hy => by
      rw [← mvpoly_sum_eq_lem_18]
      exact mem_of_derivation_ideal_lem_14 (derivationMvpolySumDef_2 (h i)) (h_step_7019 i) h_step_3470 hp (aux_sym_3246 i) y hy
    exact h_step_23454 (AuxNs5171.ring_hom_alg_hom_le_of_mvpoly_lem hρ Φ hb h_step_29888 (fun i l => (hh i l).symm) p h_step_25722 hst aux_sym_2720)
  have h1 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) <
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range (AuxNs5171.aux_sym_174 p))) := by
    by_contra hle
    push_neg at hle
    apply hnot
    intro i
    have e := AuxNs6160.aeval_eq_zero_of_intermediate_field_mvpoly_lem (AuxNs5171.aux_sym_174 p) x
      (fun q hq => RingHom.mem_ker.1 (hpQ ((AuxNs5171.aeval_iff_of_mvpoly_lem_13 p q).1 hq))) hle _ (aux_sym_6035 i)
    exact (AuxNs5171.aeval_iff_of_mvpoly_lem_13 p _).1 e
  have h2 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range (AuxNs5171.aux_sym_174 p))) <
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b)) := by
    by_contra hle
    push_neg at hle
    exact h_step_23454 (RingHom.mem_ker.2 (AuxNs6160.aeval_eq_zero_of_intermediate_field_mvpoly_lem (fun l => ξ l / ξ b)
      (AuxNs5171.aux_sym_174 p)
      (fun q hq => (AuxNs5171.aeval_iff_of_mvpoly_lem_13 p q).2 (h_step_25722 (RingHom.mem_ker.2 hq))) hle s
      ((AuxNs5171.aeval_iff_of_mvpoly_lem_13 p s).2 aux_sym_2720)))
  have h3 : Algebra.trdeg k (IntermediateField.adjoin k (Set.range fun l => ξ l / ξ b)) = Φ.n := by
    obtain ⟨t, y', hy'⟩ := IntermediateFieldDerivationNs38.exists_of_intermediate_field_lem_6 (C := K) Φ.adjoin
    obtain ⟨b', -⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (K := K) hy'
    have aux_sym_1982 : t = Φ.n := by
      have := (Module.finrank_eq_card_basis b').symm.trans (Module.finrank_eq_card_basis Φ.D)
      simpa using this
    rw [intermediate_field_eq_lem_22 Φ h_step_29888, IntermediateField.topEquiv.trdeg_eq, ← hy'.cardinalMk_eq_trdeg, Cardinal.mk_fin,
      aux_sym_1982]
  rw [h3] at h2
  obtain ⟨B, hB⟩ := Cardinal.lt_aleph0.1 (h2.trans Cardinal.natCast_lt_aleph0)
  obtain ⟨A, hA⟩ := Cardinal.lt_aleph0.1 (h1.trans (h2.trans Cardinal.natCast_lt_aleph0))
  rw [hB] at h1 h2
  rw [hA] at h1 ⊢
  have h_step_48525 : A < B := by exact_mod_cast h1
  have h2' : B < Φ.n := by exact_mod_cast h2
  exact_mod_cast (show A + 2 ≤ Φ.n by omega)

end AuxNs3019.AuxNs3294.AuxNs5698
