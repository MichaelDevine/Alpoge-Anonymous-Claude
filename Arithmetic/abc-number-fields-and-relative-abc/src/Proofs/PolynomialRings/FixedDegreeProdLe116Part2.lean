import Proofs.PolynomialRings.PolynomialRingsValuesNs4ValuesWittSubspaceNs120Part2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 PolynomialRingsValuesNs4

namespace PolynomialRingsNs950

variable {s r : ℕ} {φ R : Type} [Fintype φ] [DecidableEq φ] [CommRing R]

omit [Fintype φ] in
theorem prod_le_lem_116 (i i' : PolynomialRingsStruct460 s r φ) (n : ℕ) : matrix_linear_eq_lem_138 i n i' ≤ n := by
  unfold matrix_linear_eq_lem_138; split_ifs <;> omega

theorem prod_eq_lem_286 (F : PolynomialRingsStruct460 s r φ → R) (i : PolynomialRingsStruct460 s r φ) (n : ℕ) :
    ∏ i', F i' ^ matrix_linear_eq_lem_138 i n i' = F i ^ n := by
  simp only [matrix_linear_eq_lem_138, pow_ite, pow_zero]
  rw [Finset.prod_ite_eq']
  simp

omit [DecidableEq φ] in
theorem prod_eq_lem_32 (hfe : ProdStruct16) (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R) (E : R) (hE : abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) * E = 1)
    (k : PolynomialRingsStruct460 s r φ → ℕ) (hk : ∀ i, k i ≤ combinatoricsGraphDef_18 g) (a : Poly 𝓛.γ s r φ) :
    E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g k a) * ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ k i =
      abelianHeightsDef_36 c x a := by
  have hD : E * ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ combinatoricsGraphDef_18 g = 1 := by
    rw [mul_comm, ← hE, mvpolyPolyDerivDef_4, map_prod]
    simp only [map_pow]
  have h := hfe R (PolynomialRingsStruct460 s r φ) (fun i => abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i)) (combinatoricsGraphDef_18 g) k E
    (abelianHeightsDef_36 c x a) hk hD
  rw [polynomialRingsDef, map_mul, map_prod]
  simp only [map_pow]
  exact h

omit [DecidableEq φ] in
theorem polynomial_rings_prop_lem_420 (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R) (E : R) (hE : abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) * E = 1)
    (i : PolynomialRingsStruct460 s r φ) : IsUnit (abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i)) := by
  have hu : IsUnit (abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g)) := ⟨⟨_, E, hE, by rw [mul_comm]; exact hE⟩, rfl⟩
  simp only [mvpolyPolyDerivDef_4, map_prod, map_pow] at hu
  exact (isUnit_pow_iff (by unfold combinatoricsGraphDef_18; positivity)).1
      (IsUnit.prod_iff.1 hu i (Finset.mem_univ i))

omit [Fintype φ] [DecidableEq φ] in
theorem polynomial_rings_eq_lem_3758 (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (a : Bool) :
    IsAbsLtPred12 P 𝓛 (polynomialRingsDef_966 a) = deriv_norm_eventually_lem a := rfl

omit [Fintype φ] [DecidableEq φ] in
theorem polynomial_rings_eq_lem_4036 (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (l : Fin s ⊕ Fin r) :
    IsAbsLtPred12 P 𝓛 (polynomialRingsDef_72 l) = artinGaloisDef_50 l := rfl

end PolynomialRingsNs950

open PolynomialRingsNs950 in
theorem polynomial_rings_le_lem_1524 : PolynomialRingsNs950 := by
  intro hfe s r D W T θ e t g φ _ _ P 𝓛 hP R _ c x E hE
  have hW : W ≤ g := by have := hP.2.2; omega
  have hN : g + 1 ≤ combinatoricsGraphDef_18 g := by
    have : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    unfold combinatoricsGraphDef_18; omega
  have key := prod_eq_lem_32 hfe P 𝓛 g c x E hE
  refine ⟨by simp [polynomialRingsDef_670, size], fun f => ⟨fun l => ?_, ?_⟩⟩
  · have hl := (hP.1.2.2.2.1 f).1 l
    have linear_recurrence_eq_lem_486 := key (matrix_linear_eq_lem_138 (polynomialRingsDef_966 (P.shape f).real) ((P.shape f).e l).toNat)
      (fun i => (prod_le_lem_116 _ i _).trans (by omega)) (polynomialRingsDef_626 P 𝓛 f l)
    have linear_recurrence_eq_lem_500 := key (matrix_linear_eq_lem_138 (polynomialRingsDef_72 l) 1 + matrix_linear_eq_lem_138 (polynomialRingsDef_966 (P.shape f).real)
        (-(P.shape f).e l).toNat)
      (fun i => (Nat.add_le_add (prod_le_lem_116 _ i _) (prod_le_lem_116 _ i _)).trans (by omega))
      (matrixDef_754 P 𝓛 f l)
    have e1 : abelianHeightsDef_36 c x (polynomialRingsDef_626 P 𝓛 f l) = abelianHeightsDef_36 c x (artinGaloisDef_50 l) *
        abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) ^ (-(P.shape f).e l).toNat := by
      simp only [polynomialRingsDef_626, map_mul, map_pow]
    have e2 : abelianHeightsDef_36 c x (matrixDef_754 P 𝓛 f l) =
        abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) ^ (if (P.shape f).kind = 2 then 1 else 0) *
          abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) ^ ((P.shape f).e l).toNat := by
      rw [matrixDef_754, pow_add, map_mul, map_pow, map_pow]
    rw [e1] at linear_recurrence_eq_lem_486
    rw [e2] at linear_recurrence_eq_lem_500
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_eq_lem_286, polynomial_rings_eq_lem_3758,
      polynomial_rings_eq_lem_4036, pow_one] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    have hu := (polynomial_rings_prop_lem_420 P 𝓛 g c x E hE (polynomialRingsDef_966 (P.shape f).real)).pow
      ((P.shape f).e l).toNat
    rw [polynomial_rings_eq_lem_3758] at hu
    have norm_sum_le_lem_4 : abelianHeightsDef_36 c x (polynomialRingsDef_1046 P 𝓛 g 0 f (.inl (.inl (.inl (some l))))) =
      abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g (matrix_linear_eq_lem_138 (polynomialRingsDef_966 (P.shape f).real) ((P.shape f).e l).toNat)
        (polynomialRingsDef_626 P 𝓛 f l)) := rfl
    have measurableDef_2 : abelianHeightsDef_36 c x (polynomialRingsDef_1046 P 𝓛 g 0 f (.inl (.inl (.inr l)))) =
      abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g (matrix_linear_eq_lem_138 (polynomialRingsDef_72 l) 1 +
        matrix_linear_eq_lem_138 (polynomialRingsDef_966 (P.shape f).real) (-(P.shape f).e l).toNat) (matrixDef_754 P 𝓛 f l)) := rfl
    dsimp only [polynomialRingsDef_670]
    rw [norm_sum_le_lem_4, measurableDef_2]
    refine ⟨by rw [← linear_recurrence_eq_lem_486]; ring, hu.mul_right_cancel ?_⟩
    rw [mul_assoc, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500]
  · have linear_recurrence_eq_lem_320 := key 0 (fun i => Nat.zero_le _) (IsPolynomialRingsLePred48 P 𝓛 e t f)
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one] at linear_recurrence_eq_lem_320
    have artin_galois_le_lem_2990 : abelianHeightsDef_36 c x (polynomialRingsDef_578 P 𝓛 D W T e t g none f) =
      abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g 0 (IsPolynomialRingsLePred48 P 𝓛 e t f)) := rfl
    dsimp only [polynomialRingsDef_670]
    rw [artin_galois_le_lem_2990, linear_recurrence_eq_lem_320, IsPolynomialRingsLePred48, map_pow]
