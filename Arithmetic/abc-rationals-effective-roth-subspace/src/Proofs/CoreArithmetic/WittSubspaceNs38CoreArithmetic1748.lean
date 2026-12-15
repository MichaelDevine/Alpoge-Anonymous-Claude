import Proofs.CoreArithmetic.CountingFieldsDiscrFinrankPrime
import Proofs.MatrixLinear.MatrixLinearNs1614ZmodPrime26Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3700ProdMem228
import Proofs.CoreArithmetic.CoreArithmeticNs3778DiscrFinrankAbs
import Proofs.ArtinGalois.ArtinGaloisNs48ArtinGalois812
import Proofs.CoreArithmetic.PolynomialRingsNs2116DiscrSumLe

section

namespace ExplicitBounds.CountingFieldsBounds.WittSubspaceNs38
open CountingFields
open _root_.NumberField Module

theorem core_arithmetic_prop_lem_1748 {S T : Set Subfields} {x y : ℝ} (hT : AtMost T x) (hsub : S ⊆ T)
    (hxy : x ≤ y) : AtMost S y :=
  ⟨hT.1.subset hsub, ((Nat.cast_le.2 (Set.ncard_le_ncard hsub hT.1)).trans hT.2).trans hxy⟩

theorem core_arithmetic_prop_lem_3052 {S : Set Subfields} {T : ℕ → Set Subfields} {C ε X Y : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hT : ∀ m : ℕ, 0 < m → AtMost (T m) (C * (m : ℝ) ^ ε)) (hY : 0 ≤ Y) (hYX : Y ≤ X)
    (hsub : S ⊆ ⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m) : AtMost S (Y * (C * X ^ ε)) := by
  have hX : 0 ≤ X := hY.trans hYX
  have hfin : (⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).Finite :=
    (Finset.Icc 1 ⌊Y⌋₊).finite_toSet.biUnion fun m hm => (hT m (Finset.mem_Icc.1 hm).1).1
  have h_abs_hyp_36 : ∀ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) ≤ C * X ^ ε := fun m hm => by
    have h_eq_hyp_2828 : (m : ℝ) ≤ X := ((Nat.cast_le.2 (Finset.mem_Icc.1 hm).2).trans
        (Nat.floor_le hY)).trans hYX
    exact (hT m (Finset.mem_Icc.1 hm).1).2.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) h_eq_hyp_2828 hε) hC)
  refine core_arithmetic_prop_lem_1748 ⟨hfin, le_rfl⟩ hsub ?_
  calc ((⋃ m ∈ Finset.Icc 1 ⌊Y⌋₊, T m).ncard : ℝ) ≤ ∑ m ∈ Finset.Icc 1 ⌊Y⌋₊, ((T m).ncard : ℝ) := by
        exact_mod_cast Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 ⌊Y⌋₊, C * X ^ ε := Finset.sum_le_sum h_abs_hyp_36
    _ = (⌊Y⌋₊ : ℝ) * (C * X ^ ε) := by simp
    _ ≤ Y * (C * X ^ ε) := mul_le_mul_of_nonneg_right (Nat.floor_le hY)
        (mul_nonneg hC (by positivity))

theorem core_arithmetic_prop_lem_3418 {C : ℕ → ℕ} (core : IsDiscrFinrankPrimeLePred C) : UnramifiedOutsideWith
    (coreArithmeticDef_922 C) := by
  intro g d hd m hm
  have hg : g ≤ (g + 1) ^ 3 := (Nat.le_succ g).trans (Nat.le_self_pow (by norm_num) _)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine core_arithmetic_prop_lem_1748 (core ((g + 1) ^ 3) d (hd.trans hg) m (m ^ (g ^ 2 + 1)) hm
    (Nat.le_self_pow (Nat.succ_ne_zero _) m)) ?_ ?_
  · rintro K ⟨hK, hp⟩
    refine ⟨hK, (ArtinGaloisNs1054.ArtinGaloisNs48.PolynomialRingsNs2116.discr_sum_le_lem
        ArtinGaloisNs1054.ArtinGaloisNs48.matrix_linear_eq_lem_6118 K.1 m hm hp).trans ?_, hp⟩
    exact Nat.pow_le_pow_right hm (Nat.succ_le_succ (Nat.pow_le_pow_left (hK.le.trans hd) 2))
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Nat.cast_pow m, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
    refine Real.rpow_le_rpow_of_exponent_le hm1 ?_
    have h0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [sq_nonneg (g : ℝ)]

theorem core_arithmetic_prop_lem_1984 {C : ℕ → ℕ} (h : UnramifiedOutsideWith C) :
    DiscriminantMultiplicityWith C :=
  fun g d hd D hD => core_arithmetic_prop_lem_1748 (h g d hd D hD)
      (ArtinGaloisNs1054.ArtinGaloisNs48.CoreArithmeticNs3778.discr_finrank_abs_le_lem d D) le_rfl

theorem core_arithmetic_lt_lem_148 {C : ℕ → ℕ} (h : UnramifiedOutsideWith C) : NearlyLinearWith C := by
  intro g d hd X hX
  have h_step_hyp_61424 : 0 < X := by linarith
  refine core_arithmetic_prop_lem_1748 (core_arithmetic_prop_lem_3052 (T := ArtinGaloisNs1054.ArtinGaloisNs48.CoreArithmeticNs3778.discrFinrankAbsDef_2 d)
      (Nat.cast_nonneg (C g))
      (by positivity)
    (core_arithmetic_prop_lem_1984 h g d hd) h_step_hyp_61424.le le_rfl
        (ArtinGaloisNs1054.ArtinGaloisNs48.CoreArithmeticNs3778.discr_finrank_abs_le_lem_2 d X))
        subset_rfl (le_of_eq ?_)
  rw [Real.rpow_add h_step_hyp_61424, Real.rpow_one]
  ring

theorem core_arithmetic_prop_lem_94 {C : ℕ → ℕ} (index : ArtinGaloisNs1054.ArtinGaloisNs48.IsDiscrPrimeExistsPred) (h :
    UnramifiedOutsideWith C) :
    MalleUpperWith C := by
  intro g d a hd ha X hX
  have h_step_hyp_61424 : 0 < X := by linarith
  have hY : X ^ (1 / (a : ℝ)) ≤ X := by
    calc X ^ (1 / (a : ℝ)) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by
          rw [div_le_one (by exact_mod_cast ha)]; exact_mod_cast ha)
      _ = X := Real.rpow_one X
  refine core_arithmetic_prop_lem_1748 (core_arithmetic_prop_lem_3052 (T :=
      ArtinGaloisNs1054.ArtinGaloisNs48.CoreArithmeticNs3778.core_arithmetic_prop_lem_3418 d)
      (Nat.cast_nonneg (C g))
    (by positivity) (h g d hd) (by positivity) hY subset_rfl) ?_ (le_of_eq ?_)
  · rintro K ⟨hK, core_arithmetic_eq_lem_712, hidx⟩
    obtain ⟨hm0, h_le_hyp_6494, hprimes⟩ := ArtinGaloisNs1054.ArtinGaloisNs48.CoreArithmeticNs3700.discr_prime_prod_mem_lem index
        K hidx
    refine Set.mem_iUnion₂.mpr ⟨_, Finset.mem_Icc.mpr ⟨hm0, Nat.le_floor ?_⟩, hK, hprimes⟩
    refine ArtinGaloisNs1054.ArtinGaloisNs48.CoreArithmeticNs3700.polynomial_rings_le_lem_976 ha (le_trans ?_ core_arithmetic_eq_lem_712)
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
    exact_mod_cast h_le_hyp_6494
  · rw [Real.rpow_add h_step_hyp_61424]
    ring

end ExplicitBounds.CountingFieldsBounds.WittSubspaceNs38
