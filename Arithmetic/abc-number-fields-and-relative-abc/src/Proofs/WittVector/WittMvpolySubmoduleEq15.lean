import Proofs.WittVector.WittMvpolySubmodule7

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
open aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs944
  aux_sym_4249.AuxNs4096.aux_sym_9450.AuxNs3496 MvPolynomial

namespace AuxNs4639

theorem witt_eq_of_ring_hom_prime_lem {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S')
    (ξ : WittVector p S) : WittVector.map g (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map g ξ) := by
  ext n
  simp only [WittVector.map_coeff, WittVector.coeff_frobenius, MvPolynomial.aeval_eq_eval₂Hom]
  rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, RingHom.ext_int (g.comp (algebraMap ℤ S)) (algebraMap ℤ S')]
  rfl

theorem witt_eq_of_ring_hom_prime_lem_2 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (i : ℕ)
    (ξ : WittVector p S) : WittVector.map g (wittDef_14 p i ξ) = wittDef_14 p i (WittVector.map g ξ) := by
  induction i generalizing ξ with
  | zero => rfl
  | succ i ih =>
    simp only [wittDef_14, Function.iterate_succ_apply] at ih ⊢
    rw [ih, witt_eq_of_ring_hom_prime_lem]

end AuxNs4639

theorem aux_lem_22128 (h : primeDef_183) : AuxNs4639 := by
  intro p _ ι _ _ dep c K _ _ _ A E _ _ _ _ D t ht f T hc h_step_26491 hf hT hcoeff aux_sym_1515
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : aux_sym_384 dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.aux_lem_7490 hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, h_step_26491 I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun x => ?_⟩
  · refine (Submodule.span_le.2 ?_ : submoduleCoeffDef p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (iff_of_alg_hom_lem_17 ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : aux_sym_2433 p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact h_step_26491 I β hI
    rw [map_zero]
    exact hb ((iff_of_alg_hom_lem_17 ht).1 hx)
  · rw [← aux_sym_1515 x, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p (auxDef_1572 dep) c A (aux_eq_zero_lem_915 K) (aux_sym_3628.map (algebraMap K A) x) β i (n β i), AuxNs4639.witt_eq_of_ring_hom_prime_lem_2]
    rfl

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs5973
