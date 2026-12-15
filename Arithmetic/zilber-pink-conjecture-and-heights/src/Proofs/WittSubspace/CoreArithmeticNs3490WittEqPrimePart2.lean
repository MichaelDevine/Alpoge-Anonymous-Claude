import Proofs.WittSubspace.CoreArithmeticNs3490PrimeEqZero

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148
  PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586 MvPolynomial

namespace WittSubspaceNs802

theorem witt_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S')
    (ξ : WittVector p S) : WittVector.map g (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map g ξ) := by
  ext n
  simp only [WittVector.map_coeff, WittVector.coeff_frobenius, MvPolynomial.aeval_eq_eval₂Hom]
  rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, RingHom.ext_int (g.comp (algebraMap ℤ S)) (algebraMap ℤ S')]
  rfl

theorem witt_eq_of_prime_lem_14 {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (i : ℕ)
    (ξ : WittVector p S) : WittVector.map g (wittWittDef_2 p i ξ) = wittWittDef_2 p i (WittVector.map g ξ) := by
  induction i generalizing ξ with
  | zero => rfl
  | succ i ih =>
    simp only [wittWittDef_2, Function.iterate_succ_apply] at ih ⊢
    rw [ih, witt_eq_of_prime_lem_4]

end WittSubspaceNs802

theorem coeff_eq_lem_672 (h : IsPrimeEqZeroPred18) : WittSubspaceNs802 := by
  intro p _ ι _ _ dep c K _ _ _ A E _ _ _ _ D t ht f T hc h_eq_hyp_4572 hf hT hcoeff zmodDef_48
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : ConvexMeasureNs106 dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.prod_eq_zero_of_coeff_lem hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, h_eq_hyp_4572 I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun x => ?_⟩
  · refine (Submodule.span_le.2 ?_ : IsSubmoduleCoeffAbsExistsPred2 p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (witt_subspace_iff_lem_64 ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : abs_exists_lem_108 p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact h_eq_hyp_4572 I β hI
    rw [map_zero]
    exact hb ((witt_subspace_iff_lem_64 ht).1 hx)
  · rw [← zmodDef_48 x, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p (convexMeasureDef_112 dep) c A (prime_eq_zero_lem_26 K) (ArtinGaloisNs1088.map (algebraMap K A) x) β i (n β i), WittSubspaceNs802.witt_eq_of_prime_lem_14]
    rfl

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
