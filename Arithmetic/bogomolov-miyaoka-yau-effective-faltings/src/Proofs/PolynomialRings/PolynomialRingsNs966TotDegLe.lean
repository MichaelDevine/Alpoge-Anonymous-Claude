import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.PolynomialRingsNs966ConvexMeasureNs2086

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs872

theorem tot_deg_val_le_of_mvpoly_poly_lem {K : Type} [Field K] (O : ValuationSubring K) {ι : Type} (y : ι → K)
    (Δ : MvPolynomial ι ℤ) (c : O.ValueGroup) (hc : 1 ≤ c) (hy : ∀ i, O.valuation (y i) ≤ c)
    (L : ℕ) (hΔ : Δ.totalDegree ≤ L) : O.valuation (aeval y Δ) ≤ c ^ L := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  apply Valuation.map_sum_le
  intro s hs
  rw [map_mul, map_prod]
  have h1 : O.valuation ((algebraMap ℤ K) (Δ.coeff s)) ≤ 1 := by
    rw [eq_intCast, O.valuation_le_one_iff]
    exact intCast_mem O _
  have h2 : ∏ i ∈ s.support, O.valuation (y i ^ s i) ≤ c ^ L := by
    calc ∏ i ∈ s.support, O.valuation (y i ^ s i) ≤ ∏ i ∈ s.support, c ^ s i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          exact pow_le_pow_left' (hy i) _
      _ = c ^ (∑ i ∈ s.support, s i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ c ^ L := by
          apply pow_le_pow_right' hc
          have := MvPolynomial.le_totalDegree hs
          exact le_trans this hΔ
  calc O.valuation ((algebraMap ℤ K) (Δ.coeff s)) * ∏ i ∈ s.support, O.valuation (y i ^ s i)
      ≤ 1 * c ^ L := mul_le_mul' h1 h2
    _ = c ^ L := one_mul _

theorem matrix_linear_mem_lem_760 {K : Type} [Field K] [CharZero K] (O : ValuationSubring K) {ι : Type} (y : ι → K)
    (hO : SchemesCurvesSchemeNs O y) (x : K) (hx : x ∈ Algebra.adjoin ℚ (Set.range y)) : x ∈ O := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hO.2 i
  | algebraMap r =>
      rw [eq_ratCast]
      exact hO.1 r
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end PolynomialRingsNs872

theorem PolynomialRingsNs872 : IsPolynomialRingsEqPred1312 := by
  intro hSP d L m j X b Δ hb hΔ hden a O hO
  by_cases hG : X.CoreArithmeticNs3170 O
  · have h_mem_hyp_2612 : ∀ i, O.valuation (X.y i) ≤ 1 := fun i => (O.valuation_le_one_iff _).2 (hG.1.2 i)
    have h_abs_le_hyp_96 : O.valuation (aeval X.y Δ) ≤ 1 := by
      have := PolynomialRingsNs872.tot_deg_val_le_of_mvpoly_poly_lem O X.y Δ 1 le_rfl h_mem_hyp_2612 L hΔ
      rwa [one_pow] at this
    obtain ⟨u, hu, hle | ⟨π, nat_deg_lt_fld_2, h_step_hyp_15080, h_le_hyp_13234⟩⟩ := hb.2 O hG
    · refine ⟨u, fun _ => hu, ?_⟩
      unfold ConvexMeasureNs2086.Le at hle ⊢
      rw [map_mul, map_mul, map_pow, map_pow]
      calc O.valuation (X.y a) ^ (j * L) * (O.valuation b ^ L * O.valuation (aeval X.y Δ))
          ≤ 1 * ((O.valuation (matrixLinearDef_1496 X.D u) ^ m) ^ L * 1) :=
            mul_le_mul' (pow_le_one' (h_mem_hyp_2612 a) _) (mul_le_mul' (pow_le_pow_left' hle L) h_abs_le_hyp_96)
        _ = (O.valuation (matrixLinearDef_1496 X.D u) ^ m) ^ L := by rw [one_mul, mul_one]
        _ = O.valuation (matrixLinearDef_1496 X.D u) ^ (m * L) := (pow_mul _ _ _).symm
    · cases L with
      | zero =>
        refine ⟨u, fun _ => hu, ?_⟩
        unfold ConvexMeasureNs2086.Le
        simpa using h_abs_le_hyp_96
      | succ L' =>
        obtain ⟨u₀, h_ne_zero_hyp_810, h_step_hyp_49978⟩ := hSP d X O π hO nat_deg_lt_fld_2 h_step_hyp_15080
        obtain ⟨u', hu'⟩ := hb.1 1 O hO
        refine ⟨u₀, fun _ => h_ne_zero_hyp_810, ?_⟩
        unfold ConvexMeasureNs2086.Le at hu' h_step_hyp_49978 ⊢
        rw [X.one, one_pow, one_mul] at hu'
        have h2 := h_step_hyp_49978 u
        have h3 := h_step_hyp_49978 u'
        rw [pow_one, map_mul] at h2 h3
        have h5 : O.valuation (aeval X.y Δ * b) ≤ 1 :=
          (O.valuation_le_one_iff _).2 (PolynomialRingsNs872.matrix_linear_mem_lem_760 O X.y hG.1 _ hden)
        rw [map_mul] at h5 h_le_hyp_13234
        rw [map_pow] at h_le_hyp_13234
        have hA : 1 ≤ O.valuation π ^ L' * O.valuation (matrixLinearDef_1496 X.D u₀) :=
          calc (1 : O.ValueGroup)
              ≤ O.valuation π ^ (L' + 1) * O.valuation (matrixLinearDef_1496 X.D u) := h_le_hyp_13234
            _ = O.valuation π ^ L' * (O.valuation π * O.valuation (matrixLinearDef_1496 X.D u)) := by
                rw [pow_succ, mul_assoc]
            _ ≤ O.valuation π ^ L' * O.valuation (matrixLinearDef_1496 X.D u₀) := mul_le_mul_right h2 _
        have hB := pow_le_pow_left' h3 L'
        have hW : O.valuation (matrixLinearDef_1496 X.D u') ^ L' ≤ O.valuation (matrixLinearDef_1496 X.D u₀) ^ (L' + 1) :=
          calc O.valuation (matrixLinearDef_1496 X.D u') ^ L'
              = O.valuation (matrixLinearDef_1496 X.D u') ^ L' * 1 := (mul_one _).symm
            _ ≤ O.valuation (matrixLinearDef_1496 X.D u') ^ L' *
                (O.valuation π ^ L' * O.valuation (matrixLinearDef_1496 X.D u₀)) := mul_le_mul_right hA _
            _ = (O.valuation π * O.valuation (matrixLinearDef_1496 X.D u')) ^ L' *
                O.valuation (matrixLinearDef_1496 X.D u₀) := by
                rw [mul_pow]; ac_rfl
            _ ≤ O.valuation (matrixLinearDef_1496 X.D u₀) ^ L' * O.valuation (matrixLinearDef_1496 X.D u₀) :=
                mul_le_mul_left hB _
            _ = O.valuation (matrixLinearDef_1496 X.D u₀) ^ (L' + 1) := (pow_succ _ _).symm
        rw [map_mul, map_mul, map_pow, map_pow]
        calc O.valuation (X.y a) ^ (j * (L' + 1)) *
              (O.valuation b ^ (L' + 1) * O.valuation (aeval X.y Δ))
            = O.valuation (X.y a) ^ (j * (L' + 1)) *
              (O.valuation b ^ L' * (O.valuation (aeval X.y Δ) * O.valuation b)) := by
              rw [pow_succ, mul_assoc (O.valuation b ^ L'), mul_comm (O.valuation b)]
          _ ≤ 1 * (O.valuation b ^ L' * 1) :=
              mul_le_mul' (pow_le_one' (h_mem_hyp_2612 a) _) (mul_le_mul_right h5 _)
          _ = O.valuation b ^ L' := by rw [one_mul, mul_one]
          _ ≤ (O.valuation (matrixLinearDef_1496 X.D u') ^ m) ^ L' := pow_le_pow_left' hu' L'
          _ = (O.valuation (matrixLinearDef_1496 X.D u') ^ L') ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (O.valuation (matrixLinearDef_1496 X.D u₀) ^ (L' + 1)) ^ m := pow_le_pow_left' hW m
          _ = O.valuation (matrixLinearDef_1496 X.D u₀) ^ (m * (L' + 1)) := by rw [← pow_mul, mul_comm]
  · obtain ⟨a', ha'⟩ := Finite.exists_max (fun i => O.valuation (X.y i))
    have hc : 1 ≤ O.valuation (X.y a') := by
      have := ha' 1
      rwa [X.one, map_one] at this
    obtain ⟨u, hu⟩ := hb.1 a' O hO
    refine ⟨u, fun h => absurd h hG, ?_⟩
    unfold ConvexMeasureNs2086.Le at hu ⊢
    have h_eq_hyp_666 := PolynomialRingsNs872.tot_deg_val_le_of_mvpoly_poly_lem O X.y Δ _ hc ha' L hΔ
    rw [map_mul, map_pow] at hu
    rw [map_mul, map_mul, map_pow, map_pow]
    calc O.valuation (X.y a) ^ (j * L) * (O.valuation b ^ L * O.valuation (aeval X.y Δ))
        ≤ O.valuation (X.y a') ^ (j * L) * (O.valuation b ^ L * O.valuation (X.y a') ^ L) :=
          mul_le_mul' (pow_le_pow_left' (ha' a) _) (mul_le_mul_right h_eq_hyp_666 _)
      _ = (O.valuation (X.y a') ^ (j + 1) * O.valuation b) ^ L := by
          rw [mul_pow, ← pow_mul, add_one_mul, pow_add, mul_comm (O.valuation b ^ L), ← mul_assoc]
      _ ≤ (O.valuation (matrixLinearDef_1496 X.D u) ^ m) ^ L := pow_le_pow_left' hu L
      _ = O.valuation (matrixLinearDef_1496 X.D u) ^ (m * L) := (pow_mul _ _ _).symm

end Arithmetic2.MilnorWood.PolynomialRingsNs966
