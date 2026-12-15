import Proofs.WittSubspace.CoreArithmeticNs3490PrimeEqZero

noncomputable section
namespace Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs148
  PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586 MvPolynomial

namespace ArtinGaloisNs2558

theorem witt_eq_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {K A : Type} [CommRing K] [CommRing A] (f : K →+* A)
    (ξ : WittVector p K) :
    WittVector.map f (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map f ξ) := by
  ext k
  have hc : (WittVector.map f ξ).coeff = f ∘ ξ.coeff := funext fun j => WittVector.map_coeff _ _ _
  rw [WittVector.map_coeff, WittVector.coeff_frobenius, WittVector.coeff_frobenius, hc,
    aeval_eq_eval₂Hom, aeval_eq_eval₂Hom, coe_eval₂Hom, coe_eval₂Hom, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem witt_eq_of_prime_lem_14 {p : ℕ} [Fact p.Prime] {K A : Type} [CommRing K] [CommRing A] (f : K →+* A)
    (ξ : WittVector p K) (i : ℕ) :
    WittVector.map f (wittWittDef_2 p i ξ) = wittWittDef_2 p i (WittVector.map f ξ) :=
  Function.Semiconj.iterate_right (fun ξ => witt_eq_of_prime_lem_4 f ξ) i ξ

variable {p : ℕ} [Fact p.Prime] {c : ℕ → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S]

theorem witt_mem_of_submodule_lem_2 (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ s ∈ N) (n : ℕ)
    (ξ : WittVector p K) : coeffSumProdDef c n (WittVector.map (algebraMap K S) ξ) ν ∈ N := by
  obtain ⟨g, -, hg⟩ := witt_poly_coeff_eq_lem_2 h0 n ξ ν
  exact hg ▸ artin_galois_mem_of_mvpoly_poly_lem_90 h g

theorem witt_mem_of_submodule_lem_4 (h0 : c 0 = 1) {N : Submodule K S} {ν : S} (h : ∀ s, ν ^ (s + 1) ∈ N) (n : ℕ)
    (ξ : WittVector p K) : coeffSumProdDef c n (WittVector.map (algebraMap K S) ξ) ν - 1 ∈ N := by
  obtain ⟨g, hg0, hg⟩ := witt_poly_coeff_eq_lem_2 h0 n ξ ν
  exact hg ▸ poly_mem_of_submodule_lem h hg0

end ArtinGaloisNs2558

open ArtinGaloisNs2558 in
theorem matrixDef_458 (h : IsPrimeEqZeroPred18) : ArtinGaloisNs2558 := by
  intro p _ ι _ _ dep c K _ _ A _ _ F D n M ν g hb hc y
  have hp0 : (p : A) = 0 := prime_eq_zero_lem_26 K
  have mvpoly_poly_ideal_exists_lem_42 : ∀ w w' : ConvexMeasureNs106 dep → ℕ, (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) →
      (p : ℝ) ≤ ∑ β, ((w + w') β : ℝ) / (p : ℝ) ^ (D + β.1.2) := fun w w' hw =>
    hw.trans (Finset.sum_le_sum fun β _ => by gcongr; exact Nat.le_add_right _ _)
  have htop : ∀ l i, ν l i ∈ F.G fun _ => True := fun l i => F.mono (fun _ _ => trivial) (g.mem l i)
  set e : ι → ℕ → A := fun l i =>
    coeffSumProdDef c (dep l) (WittVector.map (algebraMap K A) (wittWittDef_2 p i (y l))) (ν l i) with he
  have h1 : ∏ β : ConvexMeasureNs106 dep, e β.1.1 (dep β.1.1 - 1 - β.1.2) = ∏ l, ∏ i ∈ Finset.range (dep l), e l i := by
    rw [WittSubspaceNs586.prod_mem_lem_230 fun l k => e l (dep l - 1 - k)]
    exact Finset.prod_congr rfl fun l _ => Finset.prod_range_reflect _ _
  have h2 : ev A dep (ArtinGaloisNs1088.map (algebraMap K A) y) (matrix_linear_eventually_lem_106 p c D n) =
      (∏ l, ∏ i ∈ Finset.range (dep l), e l i) * ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i := by
    rw [g.eq, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Finset.prod_range_mul_prod_Ico _ (g.le l), map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p dep c A hp0 _ l i, he]
    exact congrArg (fun ξ => coeffSumProdDef c (dep l) ξ (ν l i)) (witt_eq_of_prime_lem_14 _ (y l) i).symm
  have h3 : ∏ l, ∏ i ∈ Finset.range (dep l), e l i ∈ F.G fun _ => True :=
    F.prod_mem_lem_44 _ fun l _ => F.prod_mem_lem_44 _ fun i _ =>
      witt_mem_of_submodule_lem_2 hc.zero (F.matrix_linear_mem_lem_2566 (htop l i)) _ _
  have h4 : ∏ l, ∏ i ∈ Finset.Ico (dep l) M, e l i - 1 ∈
      F.G fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2) := by
    refine F.prod_mem_lem_16 mvpoly_poly_ideal_exists_lem_42 _ fun l _ => F.prod_mem_lem_16 mvpoly_poly_ideal_exists_lem_42 _ fun i hi => ?_
    refine witt_mem_of_submodule_lem_4 hc.zero (fun s => ?_) _ _
    rw [pow_succ']
    refine F.mul ?_ (g.mem l i) (F.matrix_linear_mem_lem_2566 (htop l i) s)
    rintro _ w' ⟨s, hs, rfl⟩ -
    exact mvpoly_poly_ideal_exists_lem_42 _ _ (hs.sum_le_lem_10 (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (Finset.mem_Ico.1 hi).1) D)
  rw [h2, h1, ← neg_mem_iff, neg_sub, ← mul_sub_one, mul_comm]
  exact F.mul (fun w w' hw _ => mvpoly_poly_ideal_exists_lem_42 w w' hw) h4 h3

end Arithmetic2.AllDegreesForm.CMFieldProperties.CoreArithmeticNs3490
