import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 PolynomialRingsValuesNs4

namespace PolynomialRingsNs1622

variable {s r : ℕ} {φ : Type}

theorem prod_eq_lem_286 [Fintype φ] [DecidableEq φ] {R : Type} [CommMonoid R]
    (F : PolynomialRingsStruct460 s r φ → R) (i₀ : PolynomialRingsStruct460 s r φ) (n : ℕ) :
    ∏ i, F i ^ PolynomialRingsValuesNs4.matrix_linear_eq_lem_138 i₀ n i = F i₀ ^ n := by
  simp [PolynomialRingsValuesNs4.matrix_linear_eq_lem_138, pow_ite]

theorem sum_le_lem_1416 {ι : Type} [Fintype ι] (κ : WittSubspaceNs8 ι) (D W : ℕ) :
    κ.artin_galois_exists_lem_16 D W ≤ D + W + 2 * ∑ l, (κ.e l).natAbs + 1 := by
  unfold WittSubspaceNs8.artin_galois_exists_lem_16
  generalize κ.kind = k
  fin_cases k <;> simp
  omega

theorem sum_le_lem_1376 {κ : WittSubspaceNs8 (Fin s ⊕ Fin r)} {W : ℕ} (h : κ.IsLinearRecurrenceEqZeroPred W) :
    ∑ l, (κ.e l).natAbs ≤ (s + r) * W := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h.1 l
    _ = (s + r) * W := by simp

theorem polynomial_rings_le_lem_1208 [Fintype φ] [DecidableEq φ] {P : WittSubspaceNs422 s r φ} {D W T θ g : ℕ}
    (hP : P.CoreArithmeticNs2644 W T θ g) (hg : s + r + D + W ≤ g) (j : Fin (s + 1)) (f : φ)
    (i : PolynomialRingsStruct460 s r φ) : polynomialRingsDef_108 P D W j f i ≤ combinatoricsGraphDef_18 g := by
  obtain ⟨-, -, -, h_step_hyp_4362, hG, -⟩ := hP
  have h1 := sum_le_lem_1416 (P.shape f) D W
  have h2 := sum_le_lem_1376 (h_step_hyp_4362 f)
  have h3 := (hG (j : ℕ)).1
  have h4 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have hs : ∀ (i₀ : PolynomialRingsStruct460 s r φ) n, PolynomialRingsValuesNs4.matrix_linear_eq_lem_138 i₀ n i ≤ n := fun i₀ n => by
    unfold PolynomialRingsValuesNs4.matrix_linear_eq_lem_138
    split_ifs <;> omega
  have hk : polynomialRingsDef_108 P D W j f i ≤ (P.shape f).artin_galois_exists_lem_16 D W + P.G j := by
    have h5 := hs (polynomialRingsDef_966 (P.shape f).real) ((P.shape f).artin_galois_exists_lem_16 D W)
    have core_arithmetic_eq_lem_23628 := hs polynomialRingsDef_1112 (P.G j)
    simp only [polynomialRingsDef_108, Pi.add_apply]
    split_ifs
    · omega
    · simp only [Pi.zero_apply]
      omega
  unfold combinatoricsGraphDef_18
  nlinarith

theorem prod_eq_lem_470 [Fintype φ] [DecidableEq φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r)
    (D W : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R) (x : WittSubspaceNs120 s r φ → R) (j : Fin (s + 1))
    (f : φ) : ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ polynomialRingsDef_108 P D W j f i =
      abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) ^ (P.shape f).artin_galois_exists_lem_16 D W *
        abelianHeightsDef_36 c x (size (P.shape f).real) ^ P.G j := by
  simp only [polynomialRingsDef_108, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_eq_lem_286]
  cases (P.shape f).real
  · simp [IsAbsLtPred12, polynomialRingsDef_966, size]
  · simp only [↓reduceIte, prod_eq_lem_286]
    simp [IsAbsLtPred12, polynomialRingsDef_966, polynomialRingsDef_1112, size]

end PolynomialRingsNs1622

open PolynomialRingsNs1622 in
theorem polynomial_rings_eq_lem_4562 : PolynomialRingsNs1622 := by
  intro hFE s r D W T θ e t g φ _ _ P 𝓛 h_closed_hyp_32 R _ c x E hE z f j κ u v
  obtain ⟨hP, -, hg⟩ := h_closed_hyp_32
  have hden : E * ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ combinatoricsGraphDef_18 g = 1 := by
    rw [mul_comm, ← hE]
    simp [mvpolyPolyDerivDef_4, map_prod, map_pow]
  have key := hFE R (PolynomialRingsStruct460 s r φ) (fun i => abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i)) (combinatoricsGraphDef_18 g)
    (polynomialRingsDef_108 P D W j f) E (abelianHeightsDef_36 c x (IsProdLePred16 P 𝓛 D T j f))
    (fun i => polynomial_rings_le_lem_1208 hP (by omega) j f i) hden
  rw [prod_eq_lem_470] at key
  calc z.β (some j) f * u ^ κ.artin_galois_exists_lem_16 D W * v ^ P.G j
      = E * (abelianHeightsDef_36 c x (IsProdLePred16 P 𝓛 D T j f) * ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^
          (combinatoricsGraphDef_18 g - polynomialRingsDef_108 P D W j f i)) * (abelianHeightsDef_36 c x (deriv_norm_eventually_lem (P.shape f).real) ^
          (P.shape f).artin_galois_exists_lem_16 D W * abelianHeightsDef_36 c x (size (P.shape f).real) ^ P.G j) := by
        simp only [z, κ, u, v, polynomialRingsDef_670, polynomialRingsDef_578, polynomialRingsDef, Option.elim, map_mul,
          map_prod, map_pow]
        ring
    _ = abelianHeightsDef_36 c x (IsProdLePred16 P 𝓛 D T j f) := key
    _ = _ := by simp [z, polynomialRingsDef_670, IsProdLePred16, map_prod, map_pow]

end Arithmetic2.FixedDegree
