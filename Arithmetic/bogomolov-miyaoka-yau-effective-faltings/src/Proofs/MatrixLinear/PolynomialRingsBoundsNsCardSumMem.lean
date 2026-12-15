import Proofs.PolynomialRings.PolynomialRingsBoundsNsPolynomialRingsEq
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsBoundsNs
open Arithmetic2.EffectiveForm MvPolynomial
open scoped Classical

def IsCardSumMemPred {α : Type} (h : Finite α) : Finset α := @Finset.univ _ (@Fintype.ofFinite _ h)

variable (MatrixLinearStruct158 : V.EffectiveForm.CombinatoricsGraphNs518) (D : ArtinGaloisStruct68) {Γ : ComplexAnalyticNs64}
include MatrixLinearStruct158 D

theorem sum_mem_of_card_lem_8 {K : Γ.P → Type} (s : ∀ π, Finset (K π)) (hs : ArtinGaloisNs2378 fun π => (s π).card)
    {φ : ∀ π, Γ.X π → K π → ℂ} (h : PolynomialRingsNs1110 Γ K φ) : PolynomialRingsNs1346 Γ fun π x => ∑ k ∈ s π, φ π x k :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_68 MatrixLinearStruct158 D (fun π => ∑ k ∈ s π, X k) (polynomial_rings_eq_of_mvpoly_poly_lem_990 (g := fun π => 1 + (s π).card) ((ArtinGaloisNs2378.const 1).add hs)
    fun π => card_sum_mem_of_mvpoly_poly_lem_8 MatrixLinearStruct158 _ _ fun k _ => mvpoly_poly_eq_lem_126 MatrixLinearStruct158 k) h).congr fun _ _ => by simp

theorem prod_mem_of_card_lem_8 {K : Γ.P → Type} (s : ∀ π, Finset (K π)) (hs : ArtinGaloisNs2378 fun π => (s π).card)
    {φ : ∀ π, Γ.X π → K π → ℂ} (h : PolynomialRingsNs1110 Γ K φ) : PolynomialRingsNs1346 Γ fun π x => ∏ k ∈ s π, φ π x k :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_68 MatrixLinearStruct158 D (fun π => ∏ k ∈ s π, X k) (polynomial_rings_eq_of_mvpoly_poly_lem_990 (g := fun π => (s π).card * 1) (hs.mul (.const 1))
    fun π => card_prod_mem_of_mvpoly_poly_lem_12 MatrixLinearStruct158 _ _ fun k _ => mvpoly_poly_eq_lem_126 MatrixLinearStruct158 k) h).congr fun _ _ => by simp

theorem sum_mem_of_card_lem_12 {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} (hs : ArtinGaloisNs2378 fun π => (s π).card)
    (h : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      PolynomialRingsNs1346 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : PolynomialRingsNs1346 Γ fun π x => ∑ j ∈ s π, φ π x j :=
  (sum_mem_of_card_lem_8 MatrixLinearStruct158 D (K := fun π => s π) (fun _ => Finset.univ) (hs.core_arithmetic_le_lem_78 fun _ => by simp)
    (φ := fun π x k => φ π x k.1) (PolynomialRingsNs1110.intro fun Γ' ρ k => h Γ' ρ (fun π => (k π).1) fun π => (k π).2)).congr
    fun π x => (Finset.sum_coe_sort (s π) (φ π x)).symm

theorem prod_mem_of_card_lem_16 {J : Γ.P → Type} {s : ∀ π, Finset (J π)} {φ : ∀ π, Γ.X π → J π → ℂ} (hs : ArtinGaloisNs2378 fun π => (s π).card)
    (h : ∀ (Γ' : ComplexAnalyticNs64) (ρ : Hom Γ' Γ) (j : ∀ π, J (ρ.par π)), (∀ π, j π ∈ s (ρ.par π)) →
      PolynomialRingsNs1346 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : PolynomialRingsNs1346 Γ fun π x => ∏ j ∈ s π, φ π x j :=
  (prod_mem_of_card_lem_8 MatrixLinearStruct158 D (K := fun π => s π) (fun _ => Finset.univ) (hs.core_arithmetic_le_lem_78 fun _ => by simp)
    (φ := fun π x k => φ π x k.1) (PolynomialRingsNs1110.intro fun Γ' ρ k => h Γ' ρ (fun π => (k π).1) fun π => (k π).2)).congr
    fun π x => (Finset.prod_coe_sort (s π) (φ π x)).symm

theorem det_eq_of_matrix_lem_188 {n : Γ.P → ℕ} {M : ∀ π, Γ.X π → Matrix (Fin (n π)) (Fin (n π)) ℂ} (hn : ArtinGaloisNs2378 n)
    (h : PolynomialRingsNs1110 Γ (fun π => Fin (n π) × Fin (n π)) fun π x j => M π x j.1 j.2) : PolynomialRingsNs1346 Γ fun π x => (M π x).det :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_68 MatrixLinearStruct158 D (fun π => (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin (n π) × Fin (n π)) ℤ)).det)
    (polynomial_rings_eq_of_mvpoly_poly_lem_990 (g := fun π => n π * (1 + n π)) (hn.mul ((ArtinGaloisNs2378.const 1).add hn)) fun π => by
      simpa using det_card_prop_of_mvpoly_poly_lem_4 MatrixLinearStruct158 (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin (n π) × Fin (n π)) ℤ))
        fun i j => by simpa using mvpoly_poly_eq_lem_126 MatrixLinearStruct158 (i, j)) h).congr fun π x => by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp

theorem sum_mem_lem_202 {K : Γ.P → Type} (hK : FewOptimal K) {φ : ∀ π, Γ.X π → K π → ℂ} (h : PolynomialRingsNs1110 Γ K φ) :
    PolynomialRingsNs1346 Γ fun π x => ∑ k ∈ IsCardSumMemPred (hK.1 π), φ π x k :=
  sum_mem_of_card_lem_8 MatrixLinearStruct158 D _ (hK.2.core_arithmetic_le_lem_78 fun π => by
    letI := hK.1 π
    letI : Fintype (K π) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact le_of_eq Finset.card_univ) h

theorem lin_indep_eq_lem_78 {I J : Γ.P → Type} {a : ∀ π, Γ.X π → I π → J π → ℂ} (hI : FewOptimal I) (matrix_eq_zero_lem_168 : FewOptimal J)
    (ha : PolynomialRingsNs1110 Γ (fun π => I π × J π) fun π x j => a π x j.1 j.2) :
    PolynomialRingsNs30 Γ fun π x => LinearIndependent ℂ (a π x) := by
  refine (D.prop_fld_1022 (W := I)
    (R := fun π x g => (∀ j, ∑ i ∈ IsCardSumMemPred (hI.1 π), g i * a π x i j = 0) → ∀ i, g i = 0)
    fun Γ' ρ c hc => D.imp (D.prop_fld_812 (matrix_eq_zero_lem_168.comp ρ.core_arithmetic_prop_of_prime_lem_8) fun Γ'' ρ' j =>
      polynomial_rings_eq_lem_3540 D (sum_mem_lem_202 MatrixLinearStruct158 D (hI.comp (ρ'.trans ρ).core_arithmetic_prop_of_prime_lem_8) (PolynomialRingsNs1110.intro fun h_step_hyp_37258 h_step_hyp_6558 i =>
        polynomial_rings_eq_lem_2626 MatrixLinearStruct158 D (hc.core_arithmetic_exists_lem_24 (h_step_hyp_6558.trans ρ') i) (ha.core_arithmetic_exists_lem_24 ((h_step_hyp_6558.trans ρ').trans ρ) fun π => (i π, j (h_step_hyp_6558.par π)))))
        (polynomial_rings_eq_lem_1756 MatrixLinearStruct158 D))
      (D.prop_fld_812 (hI.comp ρ.core_arithmetic_prop_of_prime_lem_8) fun Γ'' ρ' i => polynomial_rings_eq_lem_3540 D (hc.core_arithmetic_exists_lem_24 ρ' i) (polynomial_rings_eq_lem_1756 MatrixLinearStruct158 D))).congr fun π x => ?_
  letI := hI.1 π
  letI : Fintype (I π) := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  refine forall_congr' fun g => imp_congr ?_ Iff.rfl
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rfl

end Arithmetic2.EffectiveForm.PolynomialRingsBoundsNs
