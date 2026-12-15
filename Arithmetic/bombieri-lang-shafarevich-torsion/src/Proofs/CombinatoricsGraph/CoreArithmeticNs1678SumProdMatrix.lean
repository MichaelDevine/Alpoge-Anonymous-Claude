import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.PolynomialRings.PolynomialRingsNs410SumProdEq
import Proofs.SchemesCurves.ArtinGaloisNs790SchemesCurvesNs602
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId

namespace CoreArithmeticNs3620.CoreArithmeticNs1678

open PolynomialRingsNs410 Matrix CoreArithmeticNs1168.K in
theorem sum_prod_prop_of_matrix_card_lem_2 {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} (h : MatrixLinearNs1282 Ω) {r : ℕ}
    (hr : r ≠ 0) (a : Fin (2 * r) → PolynomialRingsStruct384 n) :
    r ^ Fintype.card n * ∏ i, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (a i - (r : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : MatrixLinearNs1568 n r, ex ((0 : MatrixLinearNs1568 n r → ℚ) b + IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (∑ j, a j) : ℚ) *
        ∏ i, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (a i + polynomialRingsDef_1072 b)) := by
  have := NeZero.mk hr
  have abelianHeightsDef_526 : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hr
  let x : Fin (2 * r) → n → ℂ := fun i j => (a i).1 j
  let y : Fin (2 * r) → n → ℂ := fun i j => (a i).2 j
  let G : (Fin (2 * r) → n → ℂ) → ℂ := fun d => ex (∑ i, PolynomialRingsNs2286.polynomial_rings_eq_lem_48 Ω (d i + x i) (y i) (x i))
  let c : (n → ℤ) → n → ℂ := fun l j => l j
  have cs : ∀ L : Fin (2 * r) → n → ℤ, c (∑ i, L i) = ∑ i, c (L i) := fun L => by
    funext j
    simp [c]
  have lhs : HasSum (fun L : Fin (2 * r) → n → ℤ => G fun i => c (L i) - (r : ℂ)⁻¹ • ∑ j, c (L j))
      (∏ i, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (a i - (r : ℚ)⁻¹ • ∑ j, a j))) := by
    convert PolynomialRingsNs2286.has_sum_sum_prod_eq_lem h fun i => a i - (r : ℚ)⁻¹ • ∑ j, a j using 2 with L
    refine congrArg ex ((PolynomialRingsNs2286.sum_eq_lem_688 hr _ _ _).symm.trans (Finset.sum_congr rfl fun i _ => ?_))
    congr 1 <;> funext j <;> simp [x, y, c, Finset.sum_add_distrib, Prod.fst_sum, Prod.snd_sum]
    field_simp
    ring
  have rhs : ∀ b : MatrixLinearNs1568 n r, HasSum (fun K : Fin (2 * r) → n → ℤ =>
      ex (∑ j, 2 * ((∑ i, K i j + b.1 j : ℤ) : ℂ) / r * (b.2 j : ℕ)) *
        G fun i j => K i j + (b.1 j : ℕ) / r)
      (ex ((0 : MatrixLinearNs1568 n r → ℚ) b + IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (∑ j, a j) : ℚ) * ∏ i, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (a i + polynomialRingsDef_1072 b))) := fun b => by
    refine ((PolynomialRingsNs2286.has_sum_sum_prod_eq_lem h fun i => a i + polynomialRingsDef_1072 b).mul_left _).congr_fun fun K => ?_
    rw [← matrix_linear_eq_lem_4958, ← matrix_linear_eq_lem_4958]
    congr 1
    simp only [PolynomialRingsNs2286.polynomial_rings_eq_lem_48, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have : ∀ i, ((fun j => (K i j : ℂ) + (b.1 j : ℕ) / r) + x i) =
        (fun j => (K i j : ℂ)) + fun j => (((a i + polynomialRingsDef_1072 b).1 j : ℚ) : ℂ) := fun i => by
      funext j
      simp [x, polynomialRingsDef_1072]
      ring
    simp only [this]
    rw [← sub_eq_zero]
    generalize (∑ i : Fin (2 * r), (_ : n → ℂ) ⬝ᵥ Ω *ᵥ _) = q
    simp only [dotProduct, Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Fin (2 * r))))]
    simp only [IsMatrixSumEqPred2, polynomialRingsDef_1072, x, y, dotProduct, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.add_apply,
      Pi.zero_apply, zero_add, Prod.fst_add, Prod.snd_add]
    push_cast
    suffices e : ∀ A B C D E S T : n → ℂ, (∀ j, A j + B j - C j = S j - T j + D j - E j) →
      ∑ j, A j + (q + ∑ j, B j - ∑ j, C j) - (∑ j, S j - ∑ j, T j + (q + ∑ j, D j - ∑ j, E j)) = 0 from
      e _ _ _ _ _ _ _ fun j => by
        simp only [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring
    intro A B C D E S T e
    have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => e j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
    linear_combination this
  let w : (Fin (2 * r) → n → ℤ) → n → Fin r := fun L j =>
    ⟨((-∑ i, L i j) % r).toNat, by
      have := Int.emod_lt_of_pos (-∑ i, L i j) (Int.natCast_pos.2 (Nat.pos_of_ne_zero hr))
      omega⟩
  have hw : ∀ L j, ((w L j : ℕ) : ℤ) = (-∑ i, L i j) % r := fun L j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 hr))
  let J : (Fin (2 * r) → n → ℤ) → (n → Fin r) × (Fin (2 * r) → n → ℤ) := fun L =>
    (w L, fun i j => L i j + (-∑ i, L i j) / r)
  have h_sum_hyp_170 : ∀ L j, ∑ i, (J L).2 i j + (J L).1 j = r * ((-∑ i, L i j) / r) := fun L j => by
    simp only [J, hw, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    linear_combination Int.emod_add_mul_ediv (-∑ i, L i j) r
  have inj : Function.Injective J := fun L L' e => funext₂ fun i j => by
    have a := h_sum_hyp_170 L j
    rw [e, h_sum_hyp_170, mul_right_inj' (Int.natCast_ne_zero.2 hr)] at a
    have := congrFun₂ (congrArg Prod.snd e) i j
    simp only [J] at this
    omega
  let F : (n → Fin r) × (Fin (2 * r) → n → ℤ) → ℂ := fun t => ∑ b : n → Fin r,
    ex (∑ j, 2 * ((∑ i, t.2 i j + t.1 j : ℤ) : ℂ) / r * (b j : ℕ)) *
      G fun i j => t.2 i j + (t.1 j : ℕ) / r
  have tot : HasSum F (r ^ Fintype.card n * ∏ i, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (a i - (r : ℚ)⁻¹ • ∑ j, a j))) := by
    refine (inj.hasSum_iff fun t ht => ?_).1 ?_
    · simp only [F, ← Finset.sum_mul, PolynomialRingsNs2286.card_sum_dvd_lem hr]
      rw [if_neg fun H => ht ?_, zero_mul]
      choose u hu using H
      have s : ∀ j, -∑ i, (t.2 i j - u j) = t.1 j + r * u j := fun j => by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        linear_combination -hu j
      have lt : ∀ j, ((t.1 j : ℕ) : ℤ) < r := fun j => Int.ofNat_lt.2 (t.1 j).2
      refine ⟨fun i j => t.2 i j - u j, Prod.ext (funext fun j => Fin.ext (Nat.cast_injective (R := ℤ) ?_))
        (funext₂ fun i j => ?_)⟩
      · refine (hw (fun i j => t.2 i j - u j) j).trans ?_
        rw [s, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (lt j)]
      · simp only [J]
        rw [s, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.2 hr),
          Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (lt j), zero_add, sub_add_cancel]
    · refine (lhs.mul_left _).congr_fun fun L => ?_
      simp only [Function.comp_apply, F, ← Finset.sum_mul, PolynomialRingsNs2286.card_sum_dvd_lem hr]
      rw [if_pos fun j => ⟨_, h_sum_hyp_170 L j⟩]
      congr 2
      funext i j
      have := congrArg (Int.cast (R := ℂ)) (Int.emod_add_mul_ediv (-∑ i, L i j) r)
      rw [← hw] at this
      simp only [J, c, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      push_cast at this ⊢
      field_simp
      linear_combination this
  rw [Fintype.sum_prod_type]
  exact (tot.prod_fiberwise fun b₁ => hasSum_sum fun b₂ _ => rhs (b₁, b₂)).unique
    (hasSum_fintype _)

end CoreArithmeticNs3620.CoreArithmeticNs1678
