import Mathlib
import Proofs.ArtinGalois.ArtinGaloisCoreNs6CoreArtinGaloisFrames
import Proofs.CoreArithmetic.ArtinGaloisCoreNs6CoreArithmeticEq
import Proofs.WittSubspace.WittSubspaceNs556LogHeightLog
import Proofs.ArtinGalois.ArtinGaloisNs3124ConvexMeasureLe
import Proofs.CoreArithmetic.CoreArithmeticNs3272DiscrDiffOn
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180
import Proofs.CoreArithmetic.CoreArithmeticNs3310CoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G.ArtinGaloisCoreNs6

open WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U

noncomputable section

theorem core_arithmetic_eq_lem_13426 (τ : ℂ) (hτ : τ ∈ MatrixLinearNs4) (l : ℂ) (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1)
    (hjl : (AbelianHeightsNs446.CoreArithmeticNs2748 l).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 l).Δ = artinGaloisDef_834 τ) :
    ∃ (s : ℂ) (hs : s ≠ 0), AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 (matrixLinearDef_614 (ArtinGaloisFramesNs τ hτ) s hs) (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l := by
  obtain ⟨h_eq_hyp_7516, -, h_step_hyp_23454⟩ := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_10148 l h_ne_zero_hyp_608 val_fld_1682
  obtain ⟨hJ1, hJ2, val_fld_5744⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_11888.2.1
  have h_step_hyp_12792 : PolynomialRingsNs360.P.combinatoricsGraphDef_230 (ArtinGaloisFramesNs τ hτ) = PolynomialRingsNs360.P.combinatoricsGraphDef_230 h_eq_hyp_7516 := by
    rw [hJ2 h_eq_hyp_7516 l h_step_hyp_23454, hjl, hJ1 (ArtinGaloisFramesNs τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show artinGaloisDef_834 (τ / 1) = artinGaloisDef_834 τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := val_fld_5744 _ _ h_step_hyp_12792
  refine ⟨s, hs, ?_⟩
  have h_step_hyp_55854 : (matrixLinearDef_614 (ArtinGaloisFramesNs τ hτ) s hs).lattice = h_eq_hyp_7516.lattice := by
    ext z
    rw [matrix_linear_iff_lem_1146]
    constructor
    · intro h
      have : z ∈ (h_eq_hyp_7516.lattice : Set ℂ) := by
        rw [hsL]
        exact ⟨s⁻¹ * z, h, mul_inv_cancel_left₀ hs z⟩
      exact this
    · intro h
      have h' : z ∈ (h_eq_hyp_7516.lattice : Set ℂ) := h
      rw [hsL] at h'
      obtain ⟨y, hy, rfl⟩ := h'
      show s⁻¹ * (s * y) ∈ (ArtinGaloisFramesNs τ hτ).lattice
      rwa [inv_mul_cancel_left₀ hs]
  obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := tensor_liouville_eq_lem_158 _ h_eq_hyp_7516 h_step_hyp_55854
  unfold AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8
  rw [e2, matrix_linear_eq_lem_9940]
  exact h_step_hyp_23454

theorem finrank_abs_le_lem_12 (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : AbelianHeightsNs446.FinrankStruct54 A B)
    (artinGaloisDef_144 : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ artinGaloisDef_144) (h_lt_hyp_930 : ℂ) (b c : ℤ) (h_le_hyp_8702 : h_lt_hyp_930 ∈ MatrixLinearNs4)
    (hq : h_lt_hyp_930 ^ 2 + (b : ℂ) * h_lt_hyp_930 + (c : ℂ) = 0) (hj0 : artinGaloisDef_834 h_lt_hyp_930 ∈ artinGaloisDef_144) (r : ℂ) (h_mem_hyp_2328 : r ∈ artinGaloisDef_144)
    (norm_le_lem_480 : r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ∃ d1 N : ℕ, d1 ≤ 6 * Module.finrank ℚ artinGaloisDef_144 ∧ 1 ≤ N ∧ (N : ℤ) ≤ |b ^ 2 - 4 * c| ∧
      |b ^ 2 - 4 * c| ≤ 4 * (N : ℤ) ∧
      (N ≤ AbelianHeightsNs446.MatrixLinearNs650 A B d1 ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 ∨
        Real.log ‖artinGaloisDef_834 h_lt_hyp_930‖ ≤ (d1 : ℝ) * ((AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 * Real.log (6 * N))) := by
  have h_mem_hyp_2080 : h_lt_hyp_930 ∈ artinGaloisDef_144 := by
    have h_step_hyp_12644 : r ^ 2 = (b : ℂ) ^ 2 - 4 * c := by rw [norm_le_lem_480]; push_cast; ring
    have e : (2 * h_lt_hyp_930 + b - r) * (2 * h_lt_hyp_930 + b + r) = 0 := by linear_combination 4 * hq - h_step_hyp_12644
    have h2 : ((2 : ℤ) : ℂ)⁻¹ ∈ artinGaloisDef_144 := inv_mem (intCast_mem artinGaloisDef_144 2)
    rcases mul_eq_zero.mp e with e | e
    · have e' : h_lt_hyp_930 = (r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem h_mem_hyp_2328 (intCast_mem artinGaloisDef_144 b)) h2
    · have e' : h_lt_hyp_930 = (-r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem (neg_mem h_mem_hyp_2328) (intCast_mem artinGaloisDef_144 b)) h2
  obtain ⟨l, h_ne_zero_hyp_608, val_fld_1682, hjl, PolynomialRingsNs1186, h_step_hyp_49740, h_ne_hyp_6, val_fld_1424, h_nat_deg_hyp_56⟩ := artin_galois_eq_lem_3212 artinGaloisDef_144 hF0 (artinGaloisDef_834 h_lt_hyp_930) hj0
  obtain ⟨s, hs, h_step_hyp_7434⟩ := core_arithmetic_eq_lem_13426 h_lt_hyp_930 h_le_hyp_8702 l h_ne_zero_hyp_608 val_fld_1682 hjl
  set L := matrixLinearDef_614 (ArtinGaloisFramesNs h_lt_hyp_930 h_le_hyp_8702) s hs with hL
  set κ : ℤ := (3 - b) / 2 with h_step_hyp_31482
  have hκ : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  have polynomial_rings_eq_lem_774 : ((1 : ℤ) : ℂ) * h_lt_hyp_930 ^ 2 + (b : ℂ) * h_lt_hyp_930 + (c : ℂ) = 0 := by
    push_cast
    linear_combination hq
  have hp1 : ∀ e : ℤ, e ∣ 1 → e ∣ b → e ∣ c → IsUnit e := fun e h _ _ => isUnit_of_dvd_one h
  obtain ⟨-, -, hlo, hhi⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_7202.2.2.2.1 h_lt_hyp_930 1 b c κ h_le_hyp_8702 one_ne_zero polynomial_rings_eq_lem_774 hp1 hκ
  rw [PolynomialRingsNs360.J.matrix_det_eq_lem_234] at hlo hhi
  set β : ℂ := h_lt_hyp_930 + ((κ + b : ℤ) : ℂ) with hβ
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![κ + b, 1; -c, κ] with hg
  have h_det_lt_hyp_8 : g.det = κ * (κ + b) + 1 * c := by
    rw [hg, Matrix.det_fin_two_of]
    ring
  have h_le_hyp_13042 : (2 : ℝ) ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := le_trans (le_max_left _ _) hlo
  have h_lt_hyp_1018 : 0 < g.det := by
    rw [h_det_lt_hyp_8]
    have : (0 : ℝ) < ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have h_step_hyp_13988 : PolynomialRingsNs360.J.MatrixLinearNs120 g := fun d hd => isUnit_of_dvd_one (by simpa [hg] using hd 0 1)
  have hb1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ := by
    show (h_lt_hyp_930 + ((κ + b : ℤ) : ℂ)) * (s * 1) = ((κ + b : ℤ) : ℂ) * (s * 1) + ((1 : ℤ) : ℂ) * (s * h_lt_hyp_930)
    push_cast
    ring
  have hb2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ := by
    show (h_lt_hyp_930 + ((κ + b : ℤ) : ℂ)) * (s * h_lt_hyp_930) = ((-c : ℤ) : ℂ) * (s * 1) + (κ : ℂ) * (s * h_lt_hyp_930)
    push_cast
    linear_combination s * hq
  obtain ⟨w, hw⟩ := matrix_linear_eq_lem_2538 L β g h_step_hyp_13988 h_lt_hyp_1018 hb1 hb2
  have h_mem_hyp_1102 : β ∈ PolynomialRingsNs1186 := add_mem (h_step_hyp_49740 h_mem_hyp_2080) (intCast_mem PolynomialRingsNs1186 _)
  have h_mem_hyp_2206 : l ∈ PolynomialRingsNs1186 := h_ne_hyp_6
  have h_ne_zero_hyp_1696 : β ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [hβ] at this
    simp only [Complex.add_im, Complex.intCast_im, add_zero, Complex.zero_im] at this
    exact absurd this (ne_of_gt (show 0 < h_lt_hyp_930.im from h_le_hyp_8702))
  have h_step_hyp_54732 : ∀ z ∈ L.lattice, β * z ∈ L.lattice := fun z hz => (hw z).2 ⟨0, by simpa using hz⟩
  have h_mem_hyp_2432 : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  have hcyc := matrix_linear_eq_lem_7256 matrix_linear_eq_lem_2762 PolynomialRingsNs1186 l β h_mem_hyp_2206 h_mem_hyp_1102 h_ne_zero_hyp_1696 L h_step_hyp_7434 h_step_hyp_54732 w hw
  set L' := matrixLinearDef_614 L β⁻¹ (inv_ne_zero h_ne_zero_hyp_1696) with hL'
  have h_iff_hyp_22 : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L.lattice := fun z => by rw [matrix_linear_iff_lem_1146, inv_inv]
  have h_step_hyp_6472 : AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_624 L L' (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) (AbelianHeightsNs446.CoreArithmeticNs2748 l) = AddSubgroup.zmultiples (artinGaloisDef_824 L l w) := by
    obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, -⟩ := surj_iff_lem_12 l L h_step_hyp_7434
    apply le_antisymm
    · rw [AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_624, AddSubgroup.closure_le]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hw z).1 ((h_iff_hyp_22 z).1 hz)
      have e : z = (k : ℂ) * w + (z - (k : ℂ) * w) := by ring
      show artinGaloisDef_824 L l z ∈ AddSubgroup.zmultiples (artinGaloisDef_824 L l w)
      rw [e, matrix_linear_le_lem_250, matrix_linear_eq_lem_304 l L h_step_hyp_7434, (det_exists_lem_30 _).2 hk, add_zero]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩
    · rw [AddSubgroup.zmultiples_le]
      apply AddSubgroup.subset_closure
      exact ⟨w, (h_iff_hyp_22 w).2 h_mem_hyp_2432, rfl⟩
  have h_eq_hyp_6882 : L.ω₁ = (g 0 0 : ℂ) * L'.ω₁ + (g 0 1 : ℂ) * L'.ω₂ := by
    show L.ω₁ = (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₁) by
      rw [hb1]; ring, inv_mul_cancel_left₀ h_ne_zero_hyp_1696]
  have h_step_hyp_19594 : L.ω₂ = (g 1 0 : ℂ) * L'.ω₁ + (g 1 1 : ℂ) * L'.ω₂ := by
    show L.ω₂ = (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₂) by
      rw [hb2]; ring, inv_mul_cancel_left₀ h_ne_zero_hyp_1696]
  have h_step_hyp_30152 := AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_eq_lem_326 l L L' g h_step_hyp_7434 h_eq_hyp_6882 h_step_hyp_19594
  rw [h_step_hyp_6472] at h_step_hyp_30152
  have hao : addOrderOf (artinGaloisDef_824 L l w) = g.det.natAbs := by
    rw [← h_step_hyp_30152]
    unfold AbelianHeightsNs446.nat_deg_exists_lem
    rw [Nat.card_zmultiples]
  set N := g.det.natAbs with hN
  have hN1 : 1 ≤ N := Int.natAbs_pos.mpr h_lt_hyp_1018.ne'
  have h_det_hyp_86 : (N : ℤ) = g.det := Int.natAbs_of_nonneg h_lt_hyp_1018.le
  set lF : PolynomialRingsNs1186 := ⟨l, h_ne_hyp_6⟩ with h_eq_hyp_8118
  have hst : AbelianHeightsNs446.IsAbelianHeightsExistsPred120 (AbelianHeightsNs446.CoreArithmeticNs2748 lF) N :=
    PolynomialRingsNs360.G.artin_galois_eq_lem_416 PolynomialRingsNs1186 val_fld_1424 lF h_ne_zero_hyp_608 val_fld_1682 (artinGaloisDef_824 L l w) N hN1 hao (fun σ hσ => hcyc σ hσ)
  have : NumberField PolynomialRingsNs1186 := {}
  have hΔ : (AbelianHeightsNs446.CoreArithmeticNs2748 lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap PolynomialRingsNs1186 ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, PolynomialRingsNs360.G.AbelianHeightsNs202.artin_galois_eq_lem_554, (PolynomialRingsNs360.G.AbelianHeightsNs202.artin_galois_eq_lem_4986 _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 val_fld_1682
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h_ne_zero_hyp_608)) (pow_ne_zero _ this) e
  have : (AbelianHeightsNs446.CoreArithmeticNs2748 lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := AbelianHeightsNs446.CoreArithmeticNs3310.core_arithmetic_eq_lem_21326 A B hA hU PolynomialRingsNs1186 (AbelianHeightsNs446.CoreArithmeticNs2748 lF) N hst
  have h_le_hyp_3528 : b ^ 2 - 4 * 1 * c = b ^ 2 - 4 * c := by ring
  rw [h_le_hyp_3528] at hlo hhi
  refine ⟨Module.finrank ℚ PolynomialRingsNs1186, N, h_nat_deg_hyp_56, hN1, ?_, ?_, ?_⟩
  · rw [h_det_hyp_86, h_det_lt_hyp_8]
    exact hhi
  · rw [h_det_hyp_86, h_det_lt_hyp_8]
    have h1 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) / 4 ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) :=
      le_trans (le_max_right _ _) hlo
    have h2 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤ 4 * ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast h2
  · rcases htop with h | h
    · exact Or.inl h
    · right
      have h_eq_hyp_2492 : (AbelianHeightsNs446.CoreArithmeticNs2748 lF).j = (AbelianHeightsNs446.CoreArithmeticNs2748 lF).c₄ ^ 3 / (AbelianHeightsNs446.CoreArithmeticNs2748 lF).Δ := by
        rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', inv_mul_eq_div]
      have h_step_hyp_38906 : (((AbelianHeightsNs446.CoreArithmeticNs2748 lF).j : PolynomialRingsNs1186) : ℂ) = artinGaloisDef_834 h_lt_hyp_930 := by
        rw [h_eq_hyp_2492, ← hjl]
        exact (PolynomialRingsNs360.G.AbelianHeightsNs202.artin_galois_eq_lem_9532 (algebraMap PolynomialRingsNs1186 ℂ) lF).symm
      have hli := witt_subspace_eq_lem_1586 PolynomialRingsNs1186 val_fld_1424 (AbelianHeightsNs446.CoreArithmeticNs2748 lF).j
      rw [h_step_hyp_38906] at hli
      refine le_trans hli ?_
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem artin_galois_le_lem_1252 (X y C1 P Z C : ℝ) (hy : 0 < y) (h_step_hyp_11366 : X = 4 * y ^ 2) (hX1 : 1 ≤ X)
    (hP : 0 ≤ P) (h_le_hyp_2190 : 8 * P + C ≤ Z) (hC : C1 + 1 ≤ C) (val_fld_5610 : 1 ≤ C)
    (diff_on_diff_exists_lem_8 : 2 * Real.pi * y - C1 ≤ 8 * P * X ^ ((1 : ℝ) / 4)) : X ≤ Z ^ 4 := by
  set t : ℝ := X ^ ((1 : ℝ) / 4) with ht
  have matrix_linear_exists_lem_1318 : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have matrix_linear_prop_lem_1010 : t ^ 4 = X := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have polynomial_rings_eq_lem_2624 : t ^ 2 = 2 * y := by
    have e : (t ^ 2 - 2 * y) * (t ^ 2 + 2 * y) = 0 := by
      linear_combination matrix_linear_prop_lem_1010 + h_step_hyp_11366
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · nlinarith [sq_nonneg t]
  have h_eq_hyp_1326 : Real.pi * t ^ 2 - C1 ≤ 8 * P * t := by
    rw [polynomial_rings_eq_lem_2624]
    linarith
  have h_le_hyp_6272 : t ≤ Z := by
    by_contra h
    push Not at h
    have core_arithmetic_eq_lem_1284 : 1 ≤ t := by linarith
    have hpi := Real.pi_gt_three
    have e1 : t * Z < t * t := mul_lt_mul_of_pos_left h (by linarith)
    have e2 : (8 * P + C) * t ≤ Z * t := mul_le_mul_of_nonneg_right h_le_hyp_2190 matrix_linear_exists_lem_1318
    have matrix_linear_eq_lem_9940 : C ≤ C * t := le_mul_of_one_le_right (by linarith) core_arithmetic_eq_lem_1284
    have matrix_linear_eq_lem_662 : t * t ≤ Real.pi * t ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.pi - 1) (sq_nonneg t)]
    linarith
  rw [← matrix_linear_prop_lem_1010]
  exact pow_le_pow_left₀ matrix_linear_exists_lem_1318 h_le_hyp_6272 4

theorem artin_galois_eq_lem_7256 : IsFinrankAbsExistsPred4 := by
  obtain ⟨-, -, -, -, -, IsPolynomialRingsExistsPred146, C1, matrix_eq_zero_lem_168⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_2860
  refine ⟨1 + 2 * |IsPolynomialRingsExistsPred146| + |C1|, by positivity, ?_⟩
  intro A B hA hU artinGaloisDef_144 hF0 h_lt_hyp_930 b c h_le_hyp_8702 hq hj0 hsq
  obtain ⟨r, h_mem_hyp_2328, norm_le_lem_480⟩ := hsq
  have core_arithmetic_exists_lem_828 : 1 ≤ Module.finrank ℚ artinGaloisDef_144 := Module.finrank_pos
  have hKc : 1024 ≤ AbelianHeightsNs446.MatrixLinearNs650 A B (6 * Module.finrank ℚ artinGaloisDef_144) := AbelianHeightsNs446.abelian_heights_le_lem_1120 hA B (by omega)
  have h_le_hyp_13040 : (1 : ℝ) ≤ (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * Module.finrank ℚ artinGaloisDef_144) : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ AbelianHeightsNs446.MatrixLinearNs650 A B (6 * Module.finrank ℚ artinGaloisDef_144) by omega))
  set K' : ℝ := (AbelianHeightsNs446.MatrixLinearNs650 A B (6 * Module.finrank ℚ artinGaloisDef_144) : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 with hK'
  set d0 : ℝ := (Module.finrank ℚ artinGaloisDef_144 : ℝ) with h_le_hyp_10834
  have h_le_hyp_5720 : (1 : ℝ) ≤ d0 := by rw [h_le_hyp_10834]; exact_mod_cast core_arithmetic_exists_lem_828
  set C := 1 + 2 * |IsPolynomialRingsExistsPred146| + |C1| with hC
  have val_fld_5610 : 1 + |C1| ≤ C := by linarith [abs_nonneg IsPolynomialRingsExistsPred146]
  have h_step_hyp_33500 : 1 + 2 * |IsPolynomialRingsExistsPred146| ≤ C := by linarith [abs_nonneg C1]
  set Z : ℝ := 8 * (6 * d0) * K' + C with IsConvexMeasureExistsPred82
  have hZC : C ≤ Z := by nlinarith
  have hy : 0 < h_lt_hyp_930.im := h_le_hyp_8702
  have h_step_hyp_11366 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * h_lt_hyp_930.im ^ 2 := by
    have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re hq
    have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at core_arithmetic_eq_of_has_deriv_lem_2 core_arithmetic_eq_of_has_deriv_lem
    have hb : (b : ℝ) = -2 * h_lt_hyp_930.re := by
      have e : ((b : ℝ) + 2 * h_lt_hyp_930.re) * h_lt_hyp_930.im = 0 := by linear_combination core_arithmetic_eq_of_has_deriv_lem
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * h_lt_hyp_930.im ^ 2 := by
      push_cast
      rw [hb] at core_arithmetic_eq_of_has_deriv_lem_2 ⊢
      linear_combination (-4) * core_arithmetic_eq_of_has_deriv_lem_2
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : IsPolynomialRingsExistsPred146 ≤ h_lt_hyp_930.im
  · have diff_on_diff_exists_lem_8 := (matrix_eq_zero_lem_168 h_lt_hyp_930 hY).2
    obtain ⟨d1, N, core_arithmetic_eq_lem_3242, hN1, hNX, h_step_hyp_39138, h_mem_hyp_3830⟩ :=
      finrank_abs_le_lem_12 A B hA hU artinGaloisDef_144 hF0 h_lt_hyp_930 b c h_le_hyp_8702 hq hj0 r h_mem_hyp_2328 norm_le_lem_480
    have h_le_hyp_10206 : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have h_le_hyp_4216 : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast h_step_hyp_39138
    have h_le_hyp_9868 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans h_le_hyp_9868 h_le_hyp_10206
    have h_subset_hyp_216 : (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast core_arithmetic_le_lem_4996 (by linarith) B core_arithmetic_eq_lem_3242) _
    have hK0 : (0 : ℝ) ≤ (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 := pow_nonneg (Nat.cast_nonneg _) _
    rcases h_mem_hyp_3830 with hc1 | norm_le_lem_26
    · have h1 : (N : ℝ) ≤ (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 := by exact_mod_cast hc1
      have val_fld_588 : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ val_fld_588 (by norm_num)
    · have h_log_le_hyp_632 : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := witt_subspace_lt_lem_74 X hX1
      have h_le_hyp_7452 : 0 ≤ (d1 : ℝ) * (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 := mul_nonneg (Nat.cast_nonneg _) hK0
      have h_diff_on_diff_hyp_6 : (d1 : ℝ) * (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [h_le_hyp_10834]; exact_mod_cast core_arithmetic_eq_lem_3242) h_subset_hyp_216 hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 * Real.log (6 * N)) ≤
          (d1 : ℝ) * (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486 * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans h_log_le_hyp_632 hq4) h_le_hyp_7452
      have h_log_hyp_218 : 2 * Real.pi * h_lt_hyp_930.im - C1 ≤
          8 * ((d1 : ℝ) * (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans diff_on_diff_exists_lem_8 norm_le_lem_26) h2
        linarith
      have h_le_hyp_2190 : 8 * ((d1 : ℝ) * (AbelianHeightsNs446.MatrixLinearNs650 A B d1 : ℝ) ^ AbelianHeightsNs446.linear_recurrence_eq_lem_486) + C ≤ Z := by
        rw [IsConvexMeasureExistsPred82]
        linarith
      exact artin_galois_le_lem_1252 X h_lt_hyp_930.im C1 _ Z C hy h_step_hyp_11366 hX1 h_le_hyp_7452 h_le_hyp_2190 (by linarith [le_abs_self C1])
        (by linarith [abs_nonneg C1]) h_log_hyp_218
  · push Not at hY
    have h1 : X ≤ C ^ 4 := by
      rw [h_step_hyp_11366]
      have : h_lt_hyp_930.im ≤ |IsPolynomialRingsExistsPred146| := le_trans hY.le (le_abs_self _)
      have h2 : 2 * h_lt_hyp_930.im ≤ C := by linarith
      have h3 : 4 * h_lt_hyp_930.im ^ 2 ≤ C ^ 2 := by nlinarith
      have h4 : C ^ 2 ≤ C ^ 4 := by
        have h_le_hyp_14062 : 1 ≤ C := by linarith [abs_nonneg C1, abs_nonneg IsPolynomialRingsExistsPred146]
        have h5 : C ^ 2 ≤ (C ^ 2) ^ 2 := le_self_pow₀ (one_le_pow₀ h_le_hyp_14062) (by norm_num)
        have e : (C ^ 2) ^ 2 = C ^ 4 := by ring
        linarith
      linarith
    calc X ≤ C ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by linarith) hZC 4

end

end PolynomialRingsNs360.G.ArtinGaloisCoreNs6

namespace PolynomialRingsNs360.G

theorem artin_galois_eq_lem_9482 : IsFinrankAbsExistsPred4 := ArtinGaloisCoreNs6.artin_galois_eq_lem_7256

theorem complex_analytic_eq_lem_264 : ArtinGaloisNs678 := core_arithmetic_eq_lem_10748 artin_galois_eq_lem_8230 artin_galois_eq_lem_9482

end PolynomialRingsNs360.G

