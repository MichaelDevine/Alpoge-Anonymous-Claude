import Mathlib
import Proofs.ArtinGalois.GArtinGalois778
import Proofs.AbelianHeights.AbelianHeightsNs220AbelianHeightsEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G.ArtinGaloisCoreNs6

open WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U

noncomputable section

theorem surj_iff_lem_12 (l : ℂ) (L : PeriodPair) (h : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l) :
    (∀ a b : ℂ, artinGaloisDef_824 L l (a + b) = artinGaloisDef_824 L l a + artinGaloisDef_824 L l b) ∧
      (∀ z : ℂ, artinGaloisDef_824 L l z = 0 ↔ z ∈ L.lattice) ∧ Function.Surjective (artinGaloisDef_824 L l) :=
  AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.surj_iff_lem_10 l L h

theorem matrix_linear_eq_lem_304 (l : ℂ) (L : PeriodPair) (h : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l) (k : ℤ)
    (z : ℂ) : artinGaloisDef_824 L l ((k : ℂ) * z) = k • artinGaloisDef_824 L l z := by
  have := map_zsmul (AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468.abelianHeightsDef_426 l L (surj_iff_lem_12 l L h).1) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem matrix_linear_eq_lem_5508 (l : ℂ) (L : PeriodPair) (h : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l) (n : ℕ)
    (z : ℂ) : artinGaloisDef_824 L l ((n : ℂ) * z) = n • artinGaloisDef_824 L l z := by
  have := matrix_linear_eq_lem_304 l L h n z
  rwa [Int.cast_natCast, natCast_zsmul] at this

theorem matrix_linear_eq_lem_628 {l m : ℂ} (h : m = l) (L : PeriodPair) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (AbelianHeightsNs446.CoreArithmeticNs2748 m).toAffine.Point) h) (artinGaloisDef_824 L m z) = artinGaloisDef_824 L l z := by
  subst h
  rfl

theorem matrix_linear_eq_lem_6624 (σ : ℂ →+* ℂ) (l : ℂ) (h : σ l = l) (L : PeriodPair)
    (P : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point) (w'' : ℂ) (hP : artinGaloisDef_778 σ l P = artinGaloisDef_824 L (σ l) w'') :
    artinGaloisDef_396 σ l h P = artinGaloisDef_824 L l w'' := by
  unfold artinGaloisDef_396
  rw [hP]
  exact matrix_linear_eq_lem_628 h L w''

theorem matrix_linear_lt_lem_146 (L : PeriodPair) (w : ℂ) (m : ℤ) (hm : m ≠ 0)
    (hmw : (m : ℂ) * w ∈ L.lattice) : ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, ?_⟩
  rcases Int.natAbs_eq m with h | h
  · rw [h] at hmw
    simpa using hmw
  · rw [h] at hmw
    have := neg_mem hmw
    simpa using this

theorem matrix_linear_lt_lem_56 (L : PeriodPair) (β : ℂ) (h_ne_zero_hyp_1696 : β ≠ 0)
    (h_step_hyp_54732 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (w : ℂ) (hw : β * w ∈ L.lattice) :
    ∃ N : ℕ, 0 < N ∧ (N : ℂ) * w ∈ L.lattice := by
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (h_step_hyp_54732 _ L.ω₁_mem_lattice)
  obtain ⟨c, d, hcd⟩ := PeriodPair.mem_lattice.mp (h_step_hyp_54732 _ L.ω₂_mem_lattice)
  have h1 : L.ω₁ ≠ 0 := AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrix_linear_ne_zero_lem_506 L
  have h2 : L.ω₂ ≠ 0 := by
    have := L.indep.ne_zero 1
    simpa using this
  have hq : β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ) = 0 := by
    have e : (β ^ 2 - ((a + d : ℤ) : ℂ) * β + ((a * d - b * c : ℤ) : ℂ)) * (L.ω₁ * L.ω₂) = 0 := by
      push_cast
      linear_combination (-(c : ℂ) * L.ω₁) * hab + (-(β - (a : ℂ)) * L.ω₁) * hcd
    rcases mul_eq_zero.mp e with e | e
    · exact e
    · exact absurd e (mul_ne_zero h1 h2)
  have hn : ((a * d - b * c : ℤ) : ℂ) * w ∈ L.lattice := by
    have hm1 : ((a + d : ℤ) : ℂ) * (β * w) ∈ L.lattice := by
      have := Submodule.smul_mem L.lattice (a + d) hw
      rwa [zsmul_eq_mul] at this
    have matrix_linear_eq_zero_lem_508 : β * (β * w) ∈ L.lattice := h_step_hyp_54732 _ hw
    have := sub_mem hm1 matrix_linear_eq_zero_lem_508
    have e : ((a * d - b * c : ℤ) : ℂ) * w = ((a + d : ℤ) : ℂ) * (β * w) - β * (β * w) := by
      linear_combination w * hq
    rw [e]
    exact this
  by_cases core_arithmetic_le_lem_1142 : a * d - b * c = 0
  · have hb : β = ((a + d : ℤ) : ℂ) := by
      have : β * (β - ((a + d : ℤ) : ℂ)) = 0 := by
        rw [core_arithmetic_le_lem_1142] at hq
        push_cast at hq ⊢
        linear_combination hq
      rcases mul_eq_zero.mp this with e | e
      · exact absurd e h_ne_zero_hyp_1696
      · exact sub_eq_zero.mp e
    refine matrix_linear_lt_lem_146 L w (a + d) ?_ (by rw [← hb]; exact hw)
    intro h0
    apply h_ne_zero_hyp_1696
    rw [hb, h0]
    simp
  · exact matrix_linear_lt_lem_146 L w _ core_arithmetic_le_lem_1142 hn

def matrixLinearDef_614 (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) : PeriodPair where
  ω₁ := s * L.ω₁
  ω₂ := s * L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.mpr fun a b hab => ?_
    refine LinearIndependent.pair_iff.mp L.indep a b ?_
    rw [Complex.real_smul, Complex.real_smul] at hab ⊢
    have e : s * ((a : ℂ) * L.ω₁ + (b : ℂ) * L.ω₂) = 0 := by
      rw [← hab]
      ring
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hs
    · exact e

theorem matrix_linear_iff_lem_1146 (L : PeriodPair) (s : ℂ) (hs : s ≠ 0) (z : ℂ) :
    z ∈ (matrixLinearDef_614 L s hs).lattice ↔ s⁻¹ * z ∈ L.lattice := by
  rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    rw [← e]
    simp only [matrixLinearDef_614]
    field_simp
  · rintro ⟨m, n, e⟩
    refine ⟨m, n, ?_⟩
    simp only [matrixLinearDef_614]
    have : z = s * (s⁻¹ * z) := by field_simp
    rw [this, ← e]
    ring

theorem matrix_linear_eq_lem_4464 (l : ℂ) (L : PeriodPair) (h : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l) :
    L.g₂ = 4 * (AbelianHeightsNs446.polynomial_rings_le_lem_2 l ^ 2 / 3 - l) ∧
      L.g₃ = 4 * (AbelianHeightsNs446.polynomial_rings_le_lem_2 l ^ 3 / 27 - L.g₂ * AbelianHeightsNs446.polynomial_rings_le_lem_2 l / 12) := by
  have e := AbelianHeightsNs446.MatrixLinearNs1640.U.abelian_heights_eq_lem_2520 L l h
  have matrix_linear_eq_lem_662 := congrArg WeierstrassCurve.a₄ e
  have core_arithmetic_eq_lem_18972 := congrArg WeierstrassCurve.a₆ e
  simp only [AbelianHeightsNs446.MatrixLinearNs1640.U.abelianHeightsDef_652, AbelianHeightsNs446.CoreArithmeticNs2748] at matrix_linear_eq_lem_662 core_arithmetic_eq_lem_18972
  constructor
  · linear_combination (-4) * matrix_linear_eq_lem_662
  · linear_combination (-4) * core_arithmetic_eq_lem_18972

theorem matrix_linear_eq_lem_5606 (σ : ℂ →+* ℂ) (l : ℂ) (hσ : σ l = l) (L : PeriodPair)
    (h : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l) : σ L.g₂ = L.g₂ ∧ σ L.g₃ = L.g₃ := by
  obtain ⟨h2, h3⟩ := matrix_linear_eq_lem_4464 l L h
  have ha : σ (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.polynomial_rings_le_lem_2 l := by
    simp [AbelianHeightsNs446.polynomial_rings_le_lem_2, hσ]
  have e2 : σ L.g₂ = L.g₂ := by
    rw [h2]
    simp [map_div₀, ha, hσ, map_ofNat]
  refine ⟨e2, ?_⟩
  rw [h3]
  simp [map_div₀, ha, e2, map_ofNat]

theorem tensor_liouville_eq_lem_158 (L L' : PeriodPair) (h : L.lattice = L'.lattice) : L.g₂ = L'.g₂ ∧ L.g₃ = L'.g₃ := by
  unfold PeriodPair.g₂ PeriodPair.g₃
  rw [AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrix_linear_eq_lem_11366 L L' h 4, AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrix_linear_eq_lem_11366 L L' h 6]
  exact ⟨rfl, rfl⟩

theorem matrix_linear_eq_lem_4986 (hG : IsArtinGaloisLtPred92) : IsArtinGaloisIffPred46 := by
  intro F l β hl h_step_hyp_19736 h_ne_zero_hyp_1696 L h_step_hyp_7434 h_step_hyp_54732 w hw σ hF
  have h_step_hyp_41104 : σ l = l := hF l hl
  have h_step_hyp_20204 : σ β = β := hF β h_step_hyp_19736
  have hbw : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  obtain ⟨N, hN, h_deg_tot_deg_le_hyp⟩ := matrix_linear_lt_lem_56 L β h_ne_zero_hyp_1696 h_step_hyp_54732 w hbw
  obtain ⟨L', hL'⟩ := AbelianHeightsNs446.MatrixLinearNs1640.ArtinGaloisMainNs2.matrix_linear_mem_lem_2420 L w N hN h_deg_tot_deg_le_hyp
  have h_step_hyp_19130 : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 (σ l)) = AbelianHeightsNs446.f (σ l) := by rw [h_step_hyp_41104]; exact h_step_hyp_7434
  obtain ⟨-, det_exists_lem_30, -⟩ := surj_iff_lem_12 l L h_step_hyp_7434
  obtain ⟨-, h_step_hyp_48420, h_surj_hyp_60⟩ := surj_iff_lem_12 (σ l) L h_step_hyp_19130
  obtain ⟨w'', hw''⟩ := h_surj_hyp_60 (artinGaloisDef_778 σ l (artinGaloisDef_824 L l w))
  have h_mem_hyp_1974 : (N : ℂ) * w'' ∈ L.lattice := by
    rw [← h_step_hyp_48420, matrix_linear_eq_lem_5508 (σ l) L h_step_hyp_19130 N w'', hw'', ← map_nsmul, ← matrix_linear_eq_lem_5508 l L h_step_hyp_7434 N w,
      (det_exists_lem_30 _).2 h_deg_tot_deg_le_hyp, map_zero]
  obtain ⟨L'', h_step_hyp_24320⟩ := AbelianHeightsNs446.MatrixLinearNs1640.ArtinGaloisMainNs2.matrix_linear_mem_lem_2420 L w'' N hN h_mem_hyp_1974
  obtain ⟨e2, matrix_linear_eq_lem_9940⟩ := hG σ l L L h_step_hyp_7434 h_step_hyp_19130 w N hN h_deg_tot_deg_le_hyp L' hL' w'' hw'' L'' h_step_hyp_24320
  have hb' : β⁻¹ ≠ 0 := inv_ne_zero h_ne_zero_hyp_1696
  have h_ne_zero_hyp_1758 : L'.lattice = (matrixLinearDef_614 L β⁻¹ hb').lattice := by
    ext z
    rw [hL' z, matrix_linear_iff_lem_1146, inv_inv, ← hw z]
  obtain ⟨f2, linear_recurrence_eq_lem_228⟩ := tensor_liouville_eq_lem_158 L' _ h_ne_zero_hyp_1758
  obtain ⟨s2, witt_subspace_eq_lem_2272⟩ := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_2602 L (matrixLinearDef_614 L β⁻¹ hb') β⁻¹ hb' rfl rfl
  obtain ⟨t2, matrix_linear_le_lem_2088⟩ := matrix_linear_eq_lem_5606 σ l h_step_hyp_41104 L h_step_hyp_7434
  have h_step_hyp_7594 : L''.lattice = L'.lattice := by
    refine PolynomialRingsNs360.J.abelian_heights_eq_lem_216 L'' L' ?_ ?_
    · rw [e2, f2, s2, map_mul, map_pow, map_inv₀, map_inv₀, h_step_hyp_20204, t2]
    · rw [matrix_linear_eq_lem_9940, linear_recurrence_eq_lem_228, witt_subspace_eq_lem_2272, map_mul, map_pow, map_inv₀, map_inv₀, h_step_hyp_20204, matrix_linear_le_lem_2088]
  have h_mem_hyp_1126 : w'' ∈ L'.lattice := by
    rw [← h_step_hyp_7594]
    exact (h_step_hyp_24320 w'').2 ⟨1, by simp⟩
  obtain ⟨k, hk⟩ := (hL' w'').1 h_mem_hyp_1126
  rw [matrix_linear_eq_lem_6624 σ l (hF l hl) L (artinGaloisDef_824 L l w) w'' hw''.symm]
  obtain ⟨matrix_linear_le_lem_250, -, -⟩ := surj_iff_lem_12 l L h_step_hyp_7434
  have e : w'' = (k : ℂ) * w + (w'' - (k : ℂ) * w) := by ring
  rw [e, matrix_linear_le_lem_250, matrix_linear_eq_lem_304 l L h_step_hyp_7434, (det_exists_lem_30 _).2 hk, add_zero]
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩

end

end PolynomialRingsNs360.G.ArtinGaloisCoreNs6

namespace PolynomialRingsNs360.G

theorem matrix_linear_eq_lem_7256 (hG : IsArtinGaloisLtPred92) : IsArtinGaloisIffPred46 := ArtinGaloisCoreNs6.matrix_linear_eq_lem_4986 hG

end PolynomialRingsNs360.G
