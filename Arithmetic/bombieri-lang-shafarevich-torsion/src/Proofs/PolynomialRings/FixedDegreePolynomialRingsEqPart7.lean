import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

namespace PolynomialRingsNs390

variable {s r : ℕ} {φ γ F : Type} [Field F]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_672 (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (l : Fin s ⊕ Fin r) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (artinGaloisDef_50 (γ := γ) (φ := φ) l) = z.x l := by
  simp [artinGaloisDef_50, abelianHeightsDef_36, wittCoeffDef_12]

theorem matrix_linear_eq_lem_8032 (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (a : Bool) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (deriv_norm_eventually_lem (γ := γ) (φ := φ) (s := s) (r := r) a) = z.u a := by
  simp [deriv_norm_eventually_lem, abelianHeightsDef_36, wittCoeffDef_12]

theorem matrix_linear_eq_lem_9652 (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (core_arithmetic_eq_lem_15176 : z.v false = 1) (a : Bool) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (size (γ := γ) (φ := φ) (s := s) (r := r) a) = z.v a := by
  cases a <;> simp [size, abelianHeightsDef_36, wittCoeffDef_12, core_arithmetic_eq_lem_15176]

theorem matrix_linear_le_lem_1712 (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (j : Fin (s + 1)) (f : φ)
    (hb : ∀ q, q.2 < q.1 → z.b j f q = 0) (q : Fin (s + r) × Fin (s + r)) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (IsPolynomialRingsLePred192 (γ := γ) j f q) = z.b j f q := by
  by_cases h : q.1 ≤ q.2
  · simp [IsPolynomialRingsLePred192, abelianHeightsDef_36, wittCoeffDef_12, h]
  · simp [IsPolynomialRingsLePred192, h, hb q (lt_of_not_ge h)]

theorem matrix_linear_eq_lem_6602 (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (P : WittSubspaceNs422 s r φ) (j : Fin (s + 1)) (f : φ)
    (hy : (P.shape f).kind ≠ 1 → ∀ i, z.y j f (none, i) = 0) (i : Fin (s + r)) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef_106 (γ := γ) P j f i) = z.y j f (none, i) := by
  by_cases h : (P.shape f).kind = 1
  · simp [polynomialRingsDef_106, abelianHeightsDef_36, wittCoeffDef_12, h]
  · simp [polynomialRingsDef_106, h, hy h i]

theorem prod_eq_lem_286 [Fintype φ] [DecidableEq φ] (U : PolynomialRingsStruct460 s r φ → F) (i : PolynomialRingsStruct460 s r φ) (n : ℕ) :
    ∏ i', U i' ^ matrix_linear_eq_lem_138 i n i' = U i ^ n := by
  simp [matrix_linear_eq_lem_138, pow_ite]

theorem prod_le_lem_116 [DecidableEq φ] (i i' : PolynomialRingsStruct460 s r φ) (n : ℕ) : matrix_linear_eq_lem_138 i n i' ≤ n := by
  unfold matrix_linear_eq_lem_138; split <;> omega

theorem prod_eq_lem_492 [Fintype φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : WittSubspaceNs120 s r φ → F) (k : PolynomialRingsStruct460 s r φ → ℕ) (a : Poly 𝓛.γ s r φ)
    (hk : ∀ i, k i ≤ combinatoricsGraphDef_18 g) (hδ : abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) ≠ 0) :
    abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g k a) / abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) =
      abelianHeightsDef_36 c x a / ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ k i := by
  have hsplit : abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) =
      (∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ (combinatoricsGraphDef_18 g - k i)) *
        ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ k i := by
    rw [mvpolyPolyDerivDef_4, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, ← pow_add, Nat.sub_add_cancel (hk i)]
  rw [hsplit] at hδ ⊢
  rw [polynomialRingsDef, map_mul, map_prod, mul_comm (abelianHeightsDef_36 c x a)]
  simp only [map_pow]
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hδ)

theorem polynomial_rings_eq_lem_4858 [Fintype φ] (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (g : ℕ)
    (c : 𝓛.γ → F) (x : WittSubspaceNs120 s r φ → F) (a : Poly 𝓛.γ s r φ)
    (hδ : abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) ≠ 0) :
    abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g 0 a) / abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) = abelianHeightsDef_36 c x a := by
  rw [prod_eq_lem_492 P 𝓛 g c x 0 a (fun _ => Nat.zero_le _) hδ]
  simp

theorem sum_le_lem_1376 (κ : WittSubspaceNs8 (Fin s ⊕ Fin r)) (W g : ℕ) (hκ : κ.IsLinearRecurrenceEqZeroPred W) (hW : W ≤ g)
    (hsr : s + r ≤ g) : ∑ l, (κ.e l).natAbs ≤ g * g := by
  calc ∑ l, (κ.e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => hκ.1 l
    _ = (s + r) * W := by simp
    _ ≤ g * g := Nat.mul_le_mul hsr hW

theorem sum_le_lem_1416 (κ : WittSubspaceNs8 (Fin s ⊕ Fin r)) (D W g : ℕ) (hκ : κ.IsLinearRecurrenceEqZeroPred W) (hD : D ≤ g)
    (hW : W ≤ g) (hsr : s + r ≤ g) : κ.artin_galois_exists_lem_16 D W ≤ 3 * (g * g) + 2 * g + 1 := by
  have hS := sum_le_lem_1376 κ W g hκ hW hsr
  unfold WittSubspaceNs8.artin_galois_exists_lem_16
  generalize ∑ l, (κ.e l).natAbs = S at hS ⊢
  generalize κ.kind = k
  fin_cases k <;> simp <;> omega

end PolynomialRingsNs390

open PolynomialRingsNs390 in
theorem polynomial_rings_eq_lem_6564 : PolynomialRingsNs390 := by
  intro _ h_step_hyp_48474 h_exists_hyp_344 h_eq_hyp_1110 s r D W T θ e t g φ _ _ P 𝓛 h_closed_hyp_32 F _ c z h_eq_hyp_5914 hU h_step_hyp_5298
  have hδ := h_eq_hyp_1110 h_step_hyp_48474 h_exists_hyp_344 s r D W T θ e t g φ P 𝓛 h_closed_hyp_32 F c z hU h_step_hyp_5298
  dsimp only
  intro j f
  obtain ⟨⟨-, -, -, h_step_hyp_4362, h_step_hyp_51644, -⟩, -, hsum⟩ := h_closed_hyp_32
  obtain ⟨core_arithmetic_eq_lem_15176, h_step_hyp_20162⟩ := h_eq_hyp_5914
  obtain ⟨hloc, IsTensorLiouvillePropPred10, hj⟩ := h_step_hyp_20162 f
  have hu : ∀ a, z.u a ≠ 0 := fun a => (hU.2.1 a).1
  have hW : ∀ l, ((P.shape f).e l).natAbs ≤ g := fun l => ((h_step_hyp_4362 f).1 l).trans (by omega)
  have matrix_linear_eq_lem_5150 : 3 * (g * g) + 3 * g + 1 ≤ combinatoricsGraphDef_18 g := by unfold combinatoricsGraphDef_18; nlinarith
  have hfr := fun k a hk => prod_eq_lem_492 P 𝓛 g c (wittCoeffDef_12 z) k a hk hδ
  have h_eq_hyp_9836 := fun a => polynomial_rings_eq_lem_4858 P 𝓛 g c (wittCoeffDef_12 z) a hδ
  have h_step_hyp_5134 : ∀ a, abelianHeightsDef_36 c (wittCoeffDef_12 z) (IsAbsLtPred12 P 𝓛 (polynomialRingsDef_966 a)) = z.u a := fun a => matrix_linear_eq_lem_8032 c z a
  have h_step_hyp_14448 : ∀ l, abelianHeightsDef_36 c (wittCoeffDef_12 z) (IsAbsLtPred12 P 𝓛 (polynomialRingsDef_72 l)) = z.x l := fun l => polynomial_rings_eq_of_mvpoly_poly_lem_672 c z l
  have h_step_hyp_54128 : abelianHeightsDef_36 c (wittCoeffDef_12 z) (IsAbsLtPred12 P 𝓛 polynomialRingsDef_1112) = z.v true := matrix_linear_eq_lem_9652 c z core_arithmetic_eq_lem_15176 true
  refine ⟨fun o => ?_, fun l => ?_, fun i => ?_, fun o => ?_, fun o => ?_⟩
  · cases o with
    | none =>
      show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g 0 (deriv_norm_eventually_lem (P.shape f).real)) / abelianHeightsDef_36 c (wittCoeffDef_12 z) (mvpolyPolyDerivDef_4 P 𝓛 g) = z.u (P.shape f).real
      rw [h_eq_hyp_9836, matrix_linear_eq_lem_8032]
    | some l =>
      show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g (matrix_linear_eq_lem_138 (polynomialRingsDef_966 (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat)
        (polynomialRingsDef_626 P 𝓛 f l)) / abelianHeightsDef_36 c (wittCoeffDef_12 z) (mvpolyPolyDerivDef_4 P 𝓛 g) = z.u' f l
      have hk : ∀ i : PolynomialRingsStruct460 s r φ, matrix_linear_eq_lem_138 (polynomialRingsDef_966 (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat i ≤ combinatoricsGraphDef_18 g :=
        fun i => (prod_le_lem_116 _ _ _).trans (by have := hW l; omega)
      rw [hfr _ _ hk, prod_eq_lem_286, h_step_hyp_5134, polynomialRingsDef_626, map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_672, matrix_linear_eq_lem_8032,
        (hloc l).1, mul_div_cancel_left₀ _ (pow_ne_zero _ (hu _))]
  · show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g (matrix_linear_eq_lem_138 (polynomialRingsDef_72 (φ := φ) l) 1 + matrix_linear_eq_lem_138 (polynomialRingsDef_966 (φ := φ) (P.shape f).real)
      (-(P.shape f).e l).toNat) (matrixDef_754 P 𝓛 f l)) / abelianHeightsDef_36 c (wittCoeffDef_12 z) (mvpolyPolyDerivDef_4 P 𝓛 g) = z.t f l
    have hk : ∀ i : PolynomialRingsStruct460 s r φ, ((matrix_linear_eq_lem_138 (polynomialRingsDef_72 l) 1 + matrix_linear_eq_lem_138 (polynomialRingsDef_966 (P.shape f).real)
        (-(P.shape f).e l).toNat : PolynomialRingsStruct460 s r φ → ℕ)) i ≤ combinatoricsGraphDef_18 g := fun i => by
      have h1 := prod_le_lem_116 (polynomialRingsDef_72 l) i 1
      have h2 := prod_le_lem_116 (polynomialRingsDef_966 (φ := φ) (P.shape f).real) i (-(P.shape f).e l).toNat
      have := hW l
      simp only [Pi.add_apply]
      omega
    rw [hfr _ _ hk]
    simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_eq_lem_286, h_step_hyp_5134, h_step_hyp_14448,
      matrixDef_754, map_mul, map_pow, matrix_linear_eq_lem_8032, pow_one]
    rw [div_eq_iff (mul_ne_zero (hU.1 l) (pow_ne_zero _ (hu _)))]
    linear_combination (-z.t f l) * (hloc l).1 - z.u (P.shape f).real ^ ((P.shape f).e l).toNat * (hloc l).2
  · show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g 0 (polynomialRingsDef_106 P j f i)) / abelianHeightsDef_36 c (wittCoeffDef_12 z) (mvpolyPolyDerivDef_4 P 𝓛 g) = z.y j f (none, i)
    rw [h_eq_hyp_9836, matrix_linear_eq_lem_6602 c z P j f (hj j).1 i]
  · cases o with
    | none =>
      show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g 0 (size (P.shape f).real)) / abelianHeightsDef_36 c (wittCoeffDef_12 z) (mvpolyPolyDerivDef_4 P 𝓛 g) = z.v (P.shape f).real
      rw [h_eq_hyp_9836, matrix_linear_eq_lem_9652 c z core_arithmetic_eq_lem_15176]
    | some q =>
      show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g 0 (IsPolynomialRingsLePred192 j f q)) / abelianHeightsDef_36 c (wittCoeffDef_12 z) (mvpolyPolyDerivDef_4 P 𝓛 g) = z.b j f q
      rw [h_eq_hyp_9836, matrix_linear_le_lem_1712 c z j f (hj j).2.1]
  · cases o with
    | none =>
      show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g 0 (IsPolynomialRingsLePred48 P 𝓛 e t f)) / abelianHeightsDef_36 c (wittCoeffDef_12 z) (mvpolyPolyDerivDef_4 P 𝓛 g) = z.β none f
      rw [h_eq_hyp_9836, IsPolynomialRingsLePred48, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_672, IsTensorLiouvillePropPred10]
    | some j' =>
      show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g (polynomialRingsDef_108 P D W j' f) (IsProdLePred16 P 𝓛 D T j' f)) / abelianHeightsDef_36 c (wittCoeffDef_12 z) (mvpolyPolyDerivDef_4 P 𝓛 g) =
        z.β (some j') f
      obtain ⟨-, hb', -, h_eq_hyp_1620⟩ := hj j'
      have h_step_hyp_59630 := sum_le_lem_1416 (P.shape f) D W g (h_step_hyp_4362 f) (by omega) (by omega) (by omega)
      have hG := (h_step_hyp_51644 j').1
      have hk : ∀ i, polynomialRingsDef_108 P D W j' f i ≤ combinatoricsGraphDef_18 g := fun i => by
        have h1 := prod_le_lem_116 (polynomialRingsDef_966 (φ := φ) (P.shape f).real) i ((P.shape f).artin_galois_exists_lem_16 D W)
        have h2 : (if (P.shape f).real then matrix_linear_eq_lem_138 polynomialRingsDef_1112 (P.G j') else 0) i ≤ P.G j' := by
          split
          · exact prod_le_lem_116 _ _ _
          · exact Nat.zero_le _
        simp only [polynomialRingsDef_108, Pi.add_apply]
        omega
      have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, abelianHeightsDef_36 c (wittCoeffDef_12 z) (IsAbsLtPred12 P 𝓛 i) ^ polynomialRingsDef_108 P D W j' f i =
          z.u (P.shape f).real ^ (P.shape f).artin_galois_exists_lem_16 D W * z.v (P.shape f).real ^ P.G j' := by
        unfold polynomialRingsDef_108
        cases hr : (P.shape f).real
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, prod_eq_lem_286, h_step_hyp_5134, core_arithmetic_eq_lem_15176, one_pow,
            mul_one]
        · simp only [↓reduceIte, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_eq_lem_286, h_step_hyp_5134,
            h_step_hyp_54128]
      have hnum : abelianHeightsDef_36 c (wittCoeffDef_12 z) (IsProdLePred16 P 𝓛 D T j' f) = (∏ l, z.x l) ^ D *
          (∏ i : Fin (s + r) with j'.val ≤ i.val, z.b j' f (i, i)) ^ (T - 2 * P.y j' - 1) := by
        rw [IsProdLePred16, map_mul, map_pow, map_pow, map_prod, map_prod]
        simp only [polynomial_rings_eq_of_mvpoly_poly_lem_672, matrix_linear_le_lem_1712 c z j' f hb']
      rw [hfr _ _ hk, mvpoly_poly_tot_deg_le_lem_206, hnum, ← h_eq_hyp_1620, mul_assoc,
        mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (hU.2.1 _).2))]

end Arithmetic2.FixedDegree
