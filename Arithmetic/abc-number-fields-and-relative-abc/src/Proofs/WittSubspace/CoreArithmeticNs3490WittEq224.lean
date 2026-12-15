import Proofs.WittSubspace.CoreArithmeticNs3490PrimeEqZero

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586 MvPolynomial

namespace WittSubspaceNs1210

variable {p : ℕ} [Fact p.Prime]

theorem witt_eq_lem_224 {S : Type} [CommRing S] (i : ℕ) (z : ℤ) :
    wittWittDef_2 p i (z : WittVector p S) = z :=
  Function.iterate_fixed (map_intCast _ z) i

theorem prod_mem_of_witt_lem {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A E : Type} [Field K] [CommRing A]
    [Algebra K A] [Ring E] [Algebra K E] {t : CombinatoricsGraphNs4 (convexMeasureDef_112 dep) →₀ E} {f : A →ₐ[K] E} {n : ConvexMeasureNs106 dep → ℕ → A} {M : ℕ}
    (h : ∀ x : ArtinGaloisNs1088 p (ConvexMeasureNs106 dep) K, val t x =
      f (∏ β, ∏ i ∈ Finset.range M, coeffSumProdDef c (β.1.2 + 1) (WittVector.map (algebraMap K A) (wittWittDef_2 p i (x β))) (n β i)))
    (z : ConvexMeasureNs106 dep → ℤ) :
    val t (wittDef_82 p K z) = f (∏ β, ∏ i ∈ Finset.range M, coeffSumProdDef c (β.1.2 + 1) (z β : WittVector p A) (n β i)) := by
  rw [h]
  refine congrArg f (Finset.prod_congr rfl fun β _ => Finset.prod_congr rfl fun i _ => ?_)
  rw [wittDef_82, witt_eq_lem_224, map_intCast]

theorem witt_prop_of_prod_lem {ι : Type} [Fintype ι] {dep : ι → ℕ} {c : ℕ → ℕ} {K A : Type} [CommRing K] [CommRing A]
    [Algebra K A] (ν : ι → ℕ → A) (y : ArtinGaloisNs1088 p ι K) :
    aeval (fun β : ConvexMeasureNs106 dep => ν β.1.1 (dep β.1.1 - 1 - β.1.2)) (wittProdDef dep c K y) =
      ∏ β : ConvexMeasureNs106 dep, coeffSumProdDef c (dep β.1.1)
        (WittVector.map (algebraMap K A) (wittWittDef_2 p (dep β.1.1 - 1 - β.1.2) (y β.1.1)))
        (ν β.1.1 (dep β.1.1 - 1 - β.1.2)) := by
  rw [wittProdDef, map_prod]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← RingHom.coe_coe, witt_eq_lem_118, RingHom.coe_coe, aeval_X]
  congr 1
  ext k
  simp [WittVector.map_coeff]

end WittSubspaceNs1210

open WittSubspaceNs1210 in
theorem witt_subspace_prop_lem_240 (h1 : WittSubspaceNs802) (h2 : IsWittPrimeEqZeroPred) (h3 : IsWittPrimeProdLePred) (h4 : WittSubspaceNs174) (h5 : ArtinGaloisNs2558) :
    WittSubspaceNs1210 := by
  intro p _ ι _ _ dep K _ _ _ _ c hc E _ _ D t ht h_eq_hyp_4572
  obtain ⟨A, _, _, f, T, hf, hT, hcoeff, zmodDef_48⟩ := ht.matrix_linear_eq_of_inj_coeff_lem
  obtain ⟨n, M, h, hM, h_eventually_hyp_74⟩ := h1 p dep c K A E D t ht f T hc h_eq_hyp_4572 hf hT hcoeff zmodDef_48
  obtain ⟨M', ν, g⟩ := h.witt_subspace_exists_lem_112 hc
  refine ⟨_, _, witt_subspace_eq_of_witt_prod_lem hc h g hM (prod_mem_of_witt_lem h_eventually_hyp_74), fun x y hxy => ?_⟩
  have hR : MatrixLinearStruct30 fun u w : ConvexMeasureNs106 dep → ℕ => ∀ β, w β ≤ u β :=
    ⟨fun _ => le_rfl, fun _ _ _ _ h h' β => add_le_add (h β) (h' β)⟩
  refine ⟨f (∏ β, wittProdWittDef c D n β (x β)), (witt_subspace_iff_lem_64 ht).1 ?_, ?_⟩
  · have := (lin_indep_exists_lem ht f).sum_prod_mem_of_witt_lem hR Finset.univ (a := fun β => Pi.single β (2 * p ^ (D + β.1.2)))
      (x := fun β => wittProdWittDef c D n β (x β)) fun β _ => (lin_indep_exists_lem ht f).mono (fun w hw γ => by
        by_cases e : γ = β
        · simpa [e] using hw.1
        · simp [hw.2 γ e]) (h2 p dep c K A (lin_indep_exists_lem ht f) D n h hc β (x β))
    rwa [Finset.univ_sum_single fun β : ConvexMeasureNs106 dep => 2 * p ^ (D + β.1.2)] at this
  · rw [AlgHom.comp_apply, witt_prop_of_prod_lem, h_eventually_hyp_74, ← map_mul, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun β _ => h3 p dep c K A (lin_indep_exists_lem ht f) D n h hc β (x β) M (hM β),
      ← h4 p dep c K A (lin_indep_exists_lem ht f) D n h hc y x hxy, ← map_sub]
    exact (witt_subspace_iff_lem_64 ht).1 (h5 p dep c K A (lin_indep_exists_lem ht f) D n M' ν g h hc y)

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
