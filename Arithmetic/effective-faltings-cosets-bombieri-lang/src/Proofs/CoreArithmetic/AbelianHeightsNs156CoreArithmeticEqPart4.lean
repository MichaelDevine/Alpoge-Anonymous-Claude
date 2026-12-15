module
public import Proofs.AbelianHeights.AbelianHeightsNs156CoeffNatDeg
public import Proofs.CoreArithmetic.MatrixLinearNs1572NatDegLe

@[expose] public section

namespace Corollaries.AbelianHeightsNs156

open NumberField Polynomial AbcStatement Arithmetic2.V.EffectiveForm

variable {F : Type} [Field F] [NumberField F]

private theorem core_arithmetic_eq_lem_9976 (g : ℕ) : MatrixLinearNs1500 g (0 : F[X]) :=
  ⟨by simp, fun _ => by simp⟩

private theorem mvpoly_poly_coeff_lt_lem_14 (g : ℕ) : MatrixLinearNs1500 g (1 : F[X]) :=
  ⟨by simp, fun k => by rw [coeff_one]; split_ifs <;> simp⟩

private theorem nat_deg_le_of_coprime_lem_2 {K : Type} [Field K] {A B : K[X]} {g : ℕ}
    (hA : A.natDegree ≤ g) (hB : B.natDegree ≤ g) (h : IsCoprime A B) :
    ∃ u v : K[X], u.natDegree ≤ g ∧ v.natDegree ≤ g ∧ u * A + v * B = 1 := by
  have hmax := max_le hA hB
  rcases Nat.eq_zero_or_pos (max A.natDegree B.natDegree) with h0 | hn
  · have h_ne_zero_hyp_1368 : A.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_left _ _)
    have hB0 : B.natDegree = 0 := Nat.eq_zero_of_le_zero (h0 ▸ le_max_right _ _)
    obtain ⟨u₀, v₀, huv⟩ := h
    rw [eq_C_of_natDegree_eq_zero h_ne_zero_hyp_1368, eq_C_of_natDegree_eq_zero hB0] at huv ⊢
    refine ⟨C (u₀.coeff 0), C (v₀.coeff 0), by simp, by simp, ?_⟩
    have h₀ := congr_arg (coeff · 0) huv
    simp only [coeff_add, coeff_mul_C, coeff_one_zero] at h₀
    rw [← C_mul, ← C_mul, ← C_add, h₀, C_1]
  · obtain ⟨u, v, huv, hu, core_arithmetic_eq_lem_15176⟩ := Corollaries.MatrixLinearNs1572.nat_deg_le_lem_6 K A B _ h hn rfl
    exact ⟨u, v, hu.trans (by omega), core_arithmetic_eq_lem_15176.trans (by omega), huv⟩

theorem core_arithmetic_le_lem_3418 : IsAbelianHeightsEqPred1132 := by
  intro G G' hL hC
  have hG (g : ℕ) : G g ≤ G' g := hL.le (i := 1) le_rfl (by norm_num)
  refine ⟨fun g F _ _ A B hA hB hAB => ?_, fun g F _ _ A q h_ne_zero_hyp_1368 hA h_le_hyp_10526 => ?_⟩
  · obtain ⟨u₀, v₀, h_ne_zero_hyp_810, hv₀, h₀⟩ := nat_deg_le_of_coprime_lem_2 hA.1 hB.1 hAB
    obtain ⟨u, v, -, -, hu, core_arithmetic_eq_lem_15176, h⟩ :=
      hC g g F A B 1 le_rfl hA hB (mvpoly_poly_coeff_lt_lem_14 g) ⟨u₀, v₀, h_ne_zero_hyp_810, hv₀, h₀⟩
    exact ⟨u, v, hu.mono (hG g), core_arithmetic_eq_lem_15176.mono (hG g), h⟩
  · have hq : q.natDegree ≤ g := by
      rcases eq_or_ne q 0 with rfl | polynomial_rings_eq_lem_1442
      · simp
      · have := h_le_hyp_10526.1
        rw [natDegree_mul h_ne_zero_hyp_1368 polynomial_rings_eq_lem_1442] at this
        omega
    obtain ⟨u, v, -, -, hu, -, h⟩ := hC g q.natDegree F A 0 (A * q) hq hA (core_arithmetic_eq_lem_9976 g) h_le_hyp_10526
      ⟨q, 0, le_rfl, by simp, by ring⟩
    rw [mul_zero, add_zero, mul_comm] at h
    obtain rfl := mul_left_cancel₀ h_ne_zero_hyp_1368 h
    exact hu.mono (hG g)

end Corollaries.AbelianHeightsNs156
