import Proofs.PolynomialRings.PolynomialRingsValuesNs4ValuesWittSubspaceNs120Part2
import Proofs.PolynomialRings.FixedDegreeCoreArithmeticEq
import Proofs.MatrixLinear.FixedDegreeWittSubspaceMvpoly
import Proofs.PolynomialRings.FixedDegreeMonoPart3
import Proofs.PolynomialRings.FixedDegreeProdLe116Part2
import Proofs.PolynomialRings.FixedDegreeProdEq286Part2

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

theorem prod_eq_lem_286 [Fintype φ] [DecidableEq φ] (U : PolynomialRingsStruct460 s r φ → F) (i : PolynomialRingsStruct460 s r φ)
    (n : ℕ) :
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
  have h_step_hyp_5134 : ∀ a, abelianHeightsDef_36 c (wittCoeffDef_12 z) (IsAbsLtPred12 P 𝓛 (polynomialRingsDef_966 a)) = z.u a :=
      fun a => matrix_linear_eq_lem_8032 c z a
  have h_step_hyp_14448 : ∀ l, abelianHeightsDef_36 c (wittCoeffDef_12 z) (IsAbsLtPred12 P 𝓛 (polynomialRingsDef_72 l)) = z.x l :=
      fun l => polynomial_rings_eq_of_mvpoly_poly_lem_672 c z l
  have h_step_hyp_54128 : abelianHeightsDef_36 c (wittCoeffDef_12 z) (IsAbsLtPred12 P 𝓛 polynomialRingsDef_1112) = z.v true := matrix_linear_eq_lem_9652 c z core_arithmetic_eq_lem_15176 true
  refine ⟨fun o => ?_, fun l => ?_, fun i => ?_, fun o => ?_, fun o => ?_⟩
  · cases o with
    | none =>
      show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g 0 (deriv_norm_eventually_lem (P.shape f).real)) / abelianHeightsDef_36 c (wittCoeffDef_12 z)
          (mvpolyPolyDerivDef_4 P 𝓛 g) = z.u (P.shape f).real
      rw [h_eq_hyp_9836, matrix_linear_eq_lem_8032]
    | some l =>
      show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g
          (matrix_linear_eq_lem_138 (polynomialRingsDef_966 (φ := φ) (P.shape f).real) ((P.shape f).e l).toNat)
        (polynomialRingsDef_626 P 𝓛 f l)) / abelianHeightsDef_36 c (wittCoeffDef_12 z) (mvpolyPolyDerivDef_4 P 𝓛 g) = z.u' f l
      have hk : ∀ i : PolynomialRingsStruct460 s r φ, matrix_linear_eq_lem_138 (polynomialRingsDef_966 (φ := φ) (P.shape f).real)
          ((P.shape f).e l).toNat i ≤ combinatoricsGraphDef_18 g :=
        fun i => (prod_le_lem_116 _ _ _).trans (by have := hW l; omega)
      rw [hfr _ _ hk, prod_eq_lem_286, h_step_hyp_5134, polynomialRingsDef_626, map_mul, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_672, matrix_linear_eq_lem_8032,
        (hloc l).1, mul_div_cancel_left₀ _ (pow_ne_zero _ (hu _))]
  · show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g
        (matrix_linear_eq_lem_138 (polynomialRingsDef_72 (φ := φ) l) 1 + matrix_linear_eq_lem_138 (polynomialRingsDef_966 (φ := φ) (P.shape f).real)
      (-(P.shape f).e l).toNat) (matrixDef_754 P 𝓛 f l)) / abelianHeightsDef_36 c (wittCoeffDef_12 z)
          (mvpolyPolyDerivDef_4 P 𝓛 g) = z.t f l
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
    linear_combination (-z.t f l) * (hloc l).1 - z.u (P.shape f).real ^ ((P.shape f).e l).toNat *
        (hloc l).2
  · show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g 0 (polynomialRingsDef_106 P j f i)) / abelianHeightsDef_36 c (wittCoeffDef_12 z)
        (mvpolyPolyDerivDef_4 P 𝓛 g) = z.y j f (none, i)
    rw [h_eq_hyp_9836, matrix_linear_eq_lem_6602 c z P j f (hj j).1 i]
  · cases o with
    | none =>
      show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g 0 (size (P.shape f).real)) / abelianHeightsDef_36 c (wittCoeffDef_12 z)
          (mvpolyPolyDerivDef_4 P 𝓛 g) = z.v (P.shape f).real
      rw [h_eq_hyp_9836, matrix_linear_eq_lem_9652 c z core_arithmetic_eq_lem_15176]
    | some q =>
      show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g 0 (IsPolynomialRingsLePred192 j f q)) / abelianHeightsDef_36 c (wittCoeffDef_12 z)
          (mvpolyPolyDerivDef_4 P 𝓛 g) = z.b j f q
      rw [h_eq_hyp_9836, matrix_linear_le_lem_1712 c z j f (hj j).2.1]
  · cases o with
    | none =>
      show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g 0 (IsPolynomialRingsLePred48 P 𝓛 e t f)) / abelianHeightsDef_36 c (wittCoeffDef_12 z)
          (mvpolyPolyDerivDef_4 P 𝓛 g) = z.β none f
      rw [h_eq_hyp_9836, IsPolynomialRingsLePred48, map_pow, polynomial_rings_eq_of_mvpoly_poly_lem_672, IsTensorLiouvillePropPred10]
    | some j' =>
      show abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef P 𝓛 g (polynomialRingsDef_108 P D W j' f) (IsProdLePred16 P 𝓛 D T j' f)) /
          abelianHeightsDef_36 c (wittCoeffDef_12 z) (mvpolyPolyDerivDef_4 P 𝓛 g) =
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
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, prod_eq_lem_286, h_step_hyp_5134, core_arithmetic_eq_lem_15176,
              one_pow,
            mul_one]
        · simp only [↓reduceIte, Pi.add_apply, pow_add, Finset.prod_mul_distrib, prod_eq_lem_286,
              h_step_hyp_5134,
            h_step_hyp_54128]
      have hnum : abelianHeightsDef_36 c (wittCoeffDef_12 z) (IsProdLePred16 P 𝓛 D T j' f) = (∏ l, z.x l) ^ D *
          (∏ i : Fin (s + r) with j'.val ≤ i.val, z.b j' f (i, i)) ^ (T - 2 * P.y j' - 1) := by
        rw [IsProdLePred16, map_mul, map_pow, map_pow, map_prod, map_prod]
        simp only [polynomial_rings_eq_of_mvpoly_poly_lem_672, matrix_linear_le_lem_1712 c z j' f hb']
      rw [hfr _ _ hk, mvpoly_poly_tot_deg_le_lem_206, hnum, ← h_eq_hyp_1620, mul_assoc,
        mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero _ (hu _)) (pow_ne_zero _ (hU.2.1 _).2))]

end Arithmetic2.FixedDegree

end

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace MatrixLinearNs1550
variable {s r : ℕ} {φ γ F : Type}

theorem matrix_linear_le_lem_1712 [CommRing F] (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (j : Fin (s + 1)) (f : φ)
    (i k : Fin (s + r)) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (IsPolynomialRingsLePred192 j f (i, k)) = if i ≤ k then z.b j f (i, k) else 0 := by
  unfold IsPolynomialRingsLePred192
  split_ifs <;> simp [abelianHeightsDef_36, wittCoeffDef_12]

theorem matrix_linear_eq_lem_8032 [CommRing F] (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (a : Bool) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (deriv_norm_eventually_lem a) = z.u a := by
  simp [deriv_norm_eventually_lem, abelianHeightsDef_36, wittCoeffDef_12]

theorem matrix_linear_eq_lem_9652 [CommRing F] (c : γ → F) (z : CoreArithmeticNs64 s r φ F) (core_arithmetic_eq_lem_15176 : z.v false = 1) (a : Bool) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (size a) = z.v a := by
  cases a <;> simp [size, abelianHeightsDef_36, wittCoeffDef_12, core_arithmetic_eq_lem_15176]

theorem matrix_linear_eq_lem_6602 [CommRing F] (c : γ → F) (P : WittSubspaceNs422 s r φ) (z : CoreArithmeticNs64 s r φ F)
    (j : Fin (s + 1)) (f : φ) (i : Fin (s + r))
    (h : (P.shape f).kind ≠ 1 → z.y j f (none, i) = 0) :
    abelianHeightsDef_36 c (wittCoeffDef_12 z) (polynomialRingsDef_106 P j f i) = z.y j f (none, i) := by
  unfold polynomialRingsDef_106
  split_ifs with hk
  · simp [abelianHeightsDef_36, wittCoeffDef_12]
  · simp [h hk]

variable [DecidableEq φ]

theorem prod_eq_lem_286 [Fintype φ] {R : Type} [CommMonoid R] (E : PolynomialRingsStruct460 s r φ → R)
    (a : PolynomialRingsStruct460 s r φ) : ∏ i, E i ^ matrix_linear_eq_lem_138 a 1 i = E a := by
  simp [matrix_linear_eq_lem_138, pow_ite]

theorem prod_eq_lem_346 [Fintype φ] {R : Type} [CommMonoid R] (P : WittSubspaceNs422 s r φ)
    (E : PolynomialRingsStruct460 s r φ → R) (j : Fin (s + 1)) (f : φ) :
    ∏ i, E i ^ sumDef_512 P j f i = E (polynomialRingsDef_966 (P.shape f).real) * ∏ k, E (polynomialRingsDef_1048 j f k) := by
  simp only [sumDef_512, Pi.add_apply, Finset.sum_apply, pow_add, Finset.prod_mul_distrib,
    ← Finset.prod_pow_eq_pow_sum]
  rw [prod_eq_lem_286, Finset.prod_comm]
  simp only [prod_eq_lem_286]

theorem matrix_linear_le_lem_106 [Fintype φ] (P : WittSubspaceNs422 s r φ) (j : Fin (s + 1)) (f : φ) (i : PolynomialRingsStruct460 s r φ) :
    sumDef_512 P j f i ≤ 1 + (s + r) := by
  have h1 : ∀ a b : PolynomialRingsStruct460 s r φ, matrix_linear_eq_lem_138 a 1 b ≤ 1 := fun a b => by
    unfold matrix_linear_eq_lem_138; split_ifs <;> omega
  calc sumDef_512 P j f i
      = matrix_linear_eq_lem_138 (polynomialRingsDef_966 (P.shape f).real) 1 i + ∑ k, matrix_linear_eq_lem_138 (polynomialRingsDef_1048 j f k) 1 i := by
        simp [sumDef_512, Finset.sum_apply]
    _ ≤ 1 + ∑ _k : Fin (s + r), 1 := add_le_add (h1 _ _) (Finset.sum_le_sum fun k _ => h1 _ _)
    _ = 1 + (s + r) := by simp

end MatrixLinearNs1550

open MatrixLinearNs1550 in
theorem matrix_linear_ne_zero_lem_110 : MatrixLinearNs1550 := by
  intro hF h_step_hyp_39358 matrix_eq_zero_lem_168 hD s r D W T θ e t g φ _ _ P 𝓛 hS F _ c z h_eq_hyp_5914 hU h_step_hyp_5298 ev δ j f l i
  have hδ : δ ≠ 0 := hD h_step_hyp_39358 matrix_eq_zero_lem_168 s r D W T θ e t g φ P 𝓛 hS F c z hU h_step_hyp_5298
  obtain ⟨core_arithmetic_eq_lem_15176, h_step_hyp_20162⟩ := h_eq_hyp_5914
  obtain ⟨-, -, hj⟩ := h_step_hyp_20162 f
  obtain ⟨h_integral_hyp_2, h_eq_hyp_6180, hfr, -⟩ := hj j
  obtain ⟨-, h_eq_hyp_734, h_eq_hyp_1366⟩ := hU
  set κ := P.shape f
  set u := z.u κ.real
  let MatrixLinearNs540 : Matrix (Fin (s + r)) (Fin (s + r)) F := Matrix.of fun i k => z.b j f (i, k)
  let MatrixLinearNs298 : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
    Matrix.of fun l i => u * z.y j f (some l, i) + κ.e l * z.y j f (none, i)
  have hframe := (h_step_hyp_39358 s r φ 𝓛.γ F P c (wittCoeffDef_12 z) z fun l k => by
    simp [coreArithmeticDef_2130, abelianHeightsDef_36, wittCoeffDef_12]).1 j
  have hM : (matrixDef_350 P 𝓛 j f).map ev = MatrixLinearNs298 * MatrixLinearNs540 := by
    ext l k
    simp only [Matrix.map_apply, matrixDef_350, map_mul, map_pow, matrix_linear_eq_lem_8032, matrix_linear_eq_lem_9652 c z core_arithmetic_eq_lem_15176,
      hframe, Matrix.mul_apply, Matrix.of_apply, MatrixLinearNs298, MatrixLinearNs540, ev]
    exact hfr l k
  have hB : (matrixDef_558 𝓛 j f).map ev = MatrixLinearNs540 := by
    ext i k
    simp only [Matrix.map_apply, matrixDef_558, Matrix.of_apply, ev, matrix_linear_le_lem_1712, MatrixLinearNs540]
    split_ifs with hik
    · rfl
    · exact (h_eq_hyp_6180 (i, k) (lt_of_not_ge hik)).symm
  have diff_det_eq_of_matrix_lem_6 : MatrixLinearNs540.det = ∏ i, z.b j f (i, i) :=
    Matrix.det_of_isUpperTriangular fun i k hki => h_eq_hyp_6180 (i, k) hki
  have hadj := RingHom.map_adjugate ev (matrixDef_558 𝓛 j f)
  simp only [RingHom.mapMatrix_apply] at hadj
  have key : (matrixDef_350 P 𝓛 j f * (matrixDef_558 𝓛 j f).adjugate).map ev = MatrixLinearNs540.det • MatrixLinearNs298 := by
    rw [Matrix.map_mul, hadj, hB, hM, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul,
      Matrix.mul_one]
  have hnum : ev (prodDef_72 P 𝓛 j f l i) = u * (∏ k, z.b j f (k, k)) * z.y j f (some l, i) := by
    have hli := congrFun (congrFun key l) i
    simp only [Matrix.map_apply] at hli
    simp only [prodDef_72, map_sub, map_mul, map_intCast, map_prod, hli, ev,
      matrix_linear_eq_lem_6602 c P z j f i (h_integral_hyp_2 · i), matrix_linear_le_lem_1712, le_refl, ite_true]
    simp only [Matrix.smul_apply, MatrixLinearNs298, Matrix.of_apply, diff_det_eq_of_matrix_lem_6, smul_eq_mul]
    ring
  have hN : ∀ k, sumDef_512 P j f k ≤ combinatoricsGraphDef_18 g := fun k => by
    have h2 : g + 2 ≤ (g + 2) ^ 2 := Nat.le_self_pow two_ne_zero _
    have := matrix_linear_le_lem_106 P j f k
    unfold combinatoricsGraphDef_18
    obtain ⟨-, -, hg⟩ := hS
    omega
  have hinv : δ⁻¹ * ∏ k, ev (IsAbsLtPred12 P 𝓛 k) ^ combinatoricsGraphDef_18 g = 1 := by
    have h_step_hyp_19730 : δ = ∏ k, ev (IsAbsLtPred12 P 𝓛 k) ^ combinatoricsGraphDef_18 g := by
      simp only [δ, ev, mvpolyPolyDerivDef_4, map_prod, map_pow]
    rw [← h_step_hyp_19730]
    exact inv_mul_cancel₀ hδ
  have h_eq_hyp_7502 := hF F _ (fun k => ev (IsAbsLtPred12 P 𝓛 k)) (combinatoricsGraphDef_18 g) (sumDef_512 P j f) δ⁻¹
    (ev (prodDef_72 P 𝓛 j f l i)) hN hinv
  rw [prod_eq_lem_346, hnum] at h_eq_hyp_7502
  have hdiag : ∀ k, ev (IsAbsLtPred12 P 𝓛 (polynomialRingsDef_1048 j f k)) = z.b j f (k, k) := fun k => by
    simp [IsAbsLtPred12, polynomialRingsDef_1048, ev, matrix_linear_le_lem_1712]
  have hunif : ev (IsAbsLtPred12 P 𝓛 (polynomialRingsDef_966 (P.shape f).real)) = u := by
    simp [IsAbsLtPred12, polynomialRingsDef_966, ev, matrix_linear_eq_lem_8032, u, κ]
  simp only [hdiag, hunif] at h_eq_hyp_7502
  have coeff_ne_zero_of_val_lem : u * ∏ k, z.b j f (k, k) ≠ 0 :=
    mul_ne_zero (h_eq_hyp_734 _).1 (Finset.prod_ne_zero_iff.2 fun k _ => (h_eq_hyp_1366 j).2 f k)
  show ev (polynomialRingsDef P 𝓛 g (sumDef_512 P j f) (prodDef_72 P 𝓛 j f l i)) / δ = _
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ev (polynomialRingsDef P 𝓛 g (sumDef_512 P j f) (prodDef_72 P 𝓛 j f l i)) =
      ev (prodDef_72 P 𝓛 j f l i) * ∏ k, ev
          (IsAbsLtPred12 P 𝓛 k) ^ (combinatoricsGraphDef_18 g - sumDef_512 P j f k) := by
    simp [polynomialRingsDef, ev]
  rw [div_eq_inv_mul, matrix_linear_eq_of_mvpoly_poly_lem_12, hnum]
  apply mul_right_cancel₀ coeff_ne_zero_of_val_lem
  linear_combination h_eq_hyp_7502

end Arithmetic2.FixedDegree

end

namespace Arithmetic2.FixedDegree

theorem core_arithmetic_eq_lem_5380 : IsWittSubspaceEqPred472 :=
  polynomial_rings_prop_lem_358 core_arithmetic_le_lem_3480 polynomial_rings_eq_lem_1264 polynomial_rings_eq_lem_506 polynomial_rings_le_lem_1262
      polynomial_rings_eq_lem_4006 polynomial_rings_eq_lem_3120 polynomial_rings_eq_lem_5674 polynomial_rings_eq_lem_6192 abs_eq_lem_1040 prod_eq_lem_440
          det_eq_lem_64 det_eq_lem_200 abs_eq_lem_304 polynomial_rings_le_lem_1524 matrix_linear_ne_lem_102
              polynomial_rings_eq_lem_4562 polynomial_rings_eq_lem_3694 polynomial_rings_le_lem_528 abs_lt_lem_150 abs_eq_lem_280
                  abs_eq_lem_1026 polynomial_rings_eq_lem_6564 matrix_linear_ne_zero_lem_110

end Arithmetic2.FixedDegree
