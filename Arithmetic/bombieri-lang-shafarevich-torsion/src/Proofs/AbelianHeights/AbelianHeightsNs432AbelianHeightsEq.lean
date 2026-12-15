import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs432FinrankEq244
import Proofs.AbelianHeights.CInjExistsPred34
import Proofs.AbelianHeights.LRingAbelianHeights726
import Proofs.AbelianHeights.CAbelianHeightsEqPart2
import Proofs.CoreArithmetic.CCoreArithmeticEqPart6
import Proofs.AbelianHeights.AbelianHeightsValNs4ValSumMem1506
import Proofs.ArtinGalois.ArtinGaloisNs1436ArtinGaloisEq
import Proofs.AbelianHeights.ArtinGaloisNs1436AbAbelianHeightsNe
import Proofs.ArtinGalois.ArtinGaloisNs1436IdealNormIdeal

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.F.AbelianHeightsNs432

open NumberField IsDedekindDomain WeierstrassCurve.Affine

noncomputable section

theorem abelian_heights_eq_of_prime_spectrum_ideal_lem_2 {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (p : ℕ)
    (hp : p.Prime) (h_eq_hyp_6708 : (p : 𝓞 F) ∈ w.asIdeal) (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    Core.primeSpectrumPrimeSpectrumDef_4 w (m : F) = 1 := by
  obtain ⟨_, _, _, val_fld_5760, val_fld_918, _⟩ := AbelianHeightsNs446.G.abelian_heights_eq_lem_2968 F w
  refine le_antisymm (val_fld_5760 m).1 (not_lt.mp fun hlt => hm ?_)
  exact ((val_fld_918 p hp h_eq_hyp_6708).2 m).mp ((val_fld_5760 m).2.mpr hlt)

theorem ideal_mem_of_prime_spectrum_lem_6 {E F : Type} [Field E] [Field F] [NumberField E] [NumberField F] (φ : E →+* F)
    (w : HeightOneSpectrum (𝓞 F)) (polynomial_rings_lt_lem_158 : HeightOneSpectrum (𝓞 E)) (c : ℕ) (_hc : 0 < c)
    (hwc : ∀ x : E, Core.primeSpectrumPrimeSpectrumDef_4 w (φ x) = Core.primeSpectrumPrimeSpectrumDef_4 polynomial_rings_lt_lem_158 x ^ c) (p : ℕ) (h_eq_hyp_6708 : (p : 𝓞 F) ∈ w.asIdeal) :
    (p : 𝓞 E) ∈ polynomial_rings_lt_lem_158.asIdeal := by
  obtain ⟨_, _, _, val_fld_5760, _, _⟩ := AbelianHeightsNs446.G.abelian_heights_eq_lem_2968 F w
  obtain ⟨_, _, _, val_fld_3474, _, _⟩ := AbelianHeightsNs446.G.abelian_heights_eq_lem_2968 E polynomial_rings_lt_lem_158
  have h1 : Core.primeSpectrumPrimeSpectrumDef_4 w (p : F) < 1 := by
    have := ((val_fld_5760 (p : ℤ)).2).mp (by simpa using h_eq_hyp_6708)
    simpa using this
  have h2 : Core.primeSpectrumPrimeSpectrumDef_4 polynomial_rings_lt_lem_158 (p : E) < 1 := by
    have h3 := hwc (p : E)
    rw [map_natCast] at h3
    rw [h3] at h1
    by_contra IsSumExistsPred28
    exact absurd h1 (not_lt.mpr (one_le_pow₀ (not_lt.mp IsSumExistsPred28)))
  have := ((val_fld_3474 (p : ℤ)).2).mpr (by simpa using h2)
  simpa using this

theorem abelian_heights_prop_of_prime_lem_48 (h_step_hyp_56208 : G.ArtinGaloisNs170)
    {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L] [DecidableEq L]
    (ι : E →+* L) (sumDef_200 : Fin 5 → E) (lL x1 core_arithmetic_le_lem_1694 : L) (h : (CoreArithmeticNs2748 lL).toAffine.Nonsingular x1 core_arithmetic_le_lem_1694)
    (N : ℕ) (hN : 5 ≤ N) (h_step_hyp_30152 : addOrderOf (Point.some x1 core_arithmetic_le_lem_1694 h) = N)
    (hy : ∀ i, ι (sumDef_200 i) = derivCoeffSumDef lL (AddSubgroup.zmultiples (Point.some x1 core_arithmetic_le_lem_1694 h)) i)
    (p : ℕ) (hp : p.Prime) (h_le_hyp_4154 : ¬ p ∣ 6 * N) (MatrixLinearNs2044 : ℕ) (hMp : MatrixLinearNs2044 < p)
    (s : L ≃+* L) (hs : s lL ≠ lL) (w : HeightOneSpectrum (𝓞 L)) (h_eq_hyp_6708 : (p : 𝓞 L) ∈ w.asIdeal)
    (hcong : TensorLiouvilleNs68 w lL (s lL)) (core_arithmetic_prop_lem_2620 : ∀ a : L, Core.primeSpectrumPrimeSpectrumDef_4 w a ≤ 1 → Core.primeSpectrumPrimeSpectrumDef_4 w (s a - a) < 1) :
    ∃ polynomial_rings_lt_lem_158 : HeightOneSpectrum (𝓞 (ArtinGaloisFramesNs ι ((s : L →+* L).comp ι))),
      (p : 𝓞 (ArtinGaloisFramesNs ι ((s : L →+* L).comp ι))) ∈ polynomial_rings_lt_lem_158.asIdeal ∧
      Real.log p ≤ Real.log (Core.primeSpectrumPrimeSpectrumDef_4 polynomial_rings_lt_lem_158 (ArtinGaloisFramesNs.right ι ((s : L →+* L).comp ι) (sumDef_200 0) -
        ArtinGaloisFramesNs.left ι ((s : L →+* L).comp ι) (sumDef_200 0)))⁻¹ ∧
      ∀ k ≤ MatrixLinearNs2044, Core.WittSubspaceNs48 polynomial_rings_lt_lem_158 (fun i => ArtinGaloisFramesNs.left ι ((s : L →+* L).comp ι) (sumDef_200 i))
        (fun i => ArtinGaloisFramesNs.right ι ((s : L →+* L).comp ι) (sumDef_200 i)) k := by
  set φ : L →+* L := (s : L →+* L) with hφ
  have hs' : φ lL ≠ lL := hs
  set τ : E →+* L := φ.comp ι with hτ
  obtain ⟨m, hm, hms⟩ := AbelianHeightsNs446.C.abelian_heights_eq_lem_282 L L φ lL
  obtain ⟨h', hm'⟩ := hms x1 core_arithmetic_le_lem_1694 h
  have h_step_hyp_45976 : addOrderOf (Point.some (φ x1) (φ core_arithmetic_le_lem_1694) h') = N := by
    rw [← hm', addOrderOf_injective m hm, h_step_hyp_30152]
  have : Finite (AddSubgroup.zmultiples (Point.some x1 core_arithmetic_le_lem_1694 h)) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zmultiples, h_step_hyp_30152]; omega)
  have hvs : ∀ i, derivCoeffSumDef (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ core_arithmetic_le_lem_1694) h')) i =
      φ (derivCoeffSumDef lL (AddSubgroup.zmultiples (Point.some x1 core_arithmetic_le_lem_1694 h)) i) := by
    intro i
    have := (AbelianHeightsNs446.F.artin_galois_eq_lem_700 L L φ lL m hms
      (AddSubgroup.zmultiples (Point.some x1 core_arithmetic_le_lem_1694 h))).2.1 i
    rw [AddMonoidHom.map_zmultiples, hm'] at this
    exact this
  have h_step_hyp_60646 : ∀ m : ℤ, (p : ℤ) ∣ m → (p : ℤ) ∣ 6 * N → False := fun _ _ core_arithmetic_eq_lem_23628 =>
    h_le_hyp_4154 (by exact_mod_cast core_arithmetic_eq_lem_23628)
  have h_step_hyp_18246 : Core.primeSpectrumPrimeSpectrumDef_4 w (2 * (N : L)) = 1 := by
    have := abelian_heights_eq_of_prime_spectrum_ideal_lem_2 w p hp h_eq_hyp_6708 (2 * N) (fun hd => h_le_hyp_4154 (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨3, by ring⟩
      exact_mod_cast this))
    simpa using this
  have h3 : Core.primeSpectrumPrimeSpectrumDef_4 w 3 = 1 := by
    have := abelian_heights_eq_of_prime_spectrum_ideal_lem_2 w p hp h_eq_hyp_6708 3 (fun hd => h_le_hyp_4154 (by
      have : (p : ℤ) ∣ 6 * N := dvd_trans hd ⟨2 * N, by ring⟩
      exact_mod_cast this))
    simpa using this
  have hfac : ∀ k ≤ MatrixLinearNs2044, Core.primeSpectrumPrimeSpectrumDef_4 w (k.factorial : L) = 1 := by
    intro k hk
    have := abelian_heights_eq_of_prime_spectrum_ideal_lem_2 w p hp h_eq_hyp_6708 (k.factorial : ℤ) (fun hd => by
      have : p ∣ k.factorial := by exact_mod_cast hd
      have := (hp.dvd_factorial).mp this
      omega)
    simpa using this
  have hl : Core.primeSpectrumPrimeSpectrumDef_4 w lL = 1 := hcong.2.1
  have h1l : Core.primeSpectrumPrimeSpectrumDef_4 w (1 - lL) = 1 := hcong.2.2.1
  have polynomial_rings_eq_lem_5442 : Core.primeSpectrumPrimeSpectrumDef_4 w (φ lL) = 1 := abelian_heights_eq_of_prime_spectrum_lem_20 w hl (hcong.2.2.2 : Core.primeSpectrumPrimeSpectrumDef_4 w (φ lL - lL) < 1)
  have h_step_hyp_59084 : Core.primeSpectrumPrimeSpectrumDef_4 w (1 - s lL) = 1 := by
    refine abelian_heights_eq_of_prime_spectrum_lem_20 w h1l ?_
    rw [show 1 - s lL - (1 - lL) = -(s lL - lL) by ring, prime_spectrum_lt_lem]
    exact hcong.2.2.2
  obtain ⟨_, _, _, _, _, O, hO⟩ := AbelianHeightsNs446.G.abelian_heights_eq_lem_2968 L w
  have hint := AbelianHeightsNs446.C.core_arithmetic_eq_lem_13020 L O lL N (by omega) ((hO _).2.mpr h_step_hyp_18246) ((hO _).2.mpr hl)
    ((hO _).2.mpr h1l) (Point.some x1 core_arithmetic_le_lem_1694 h) (by rw [← h_step_hyp_30152]; exact addOrderOf_nsmul_eq_zero _)
    (Point.some_ne_zero h)
  have hx1 : Core.primeSpectrumPrimeSpectrumDef_4 w x1 ≤ 1 := (hO x1).1.mp hint.1
  have hy1 : Core.primeSpectrumPrimeSpectrumDef_4 w core_arithmetic_le_lem_1694 ≤ 1 := (hO core_arithmetic_le_lem_1694).1.mp hint.2
  have h_le_hyp_942 : ∀ k ≤ MatrixLinearNs2044, Core.WittSubspaceNs48 w (derivCoeffSumDef lL (AddSubgroup.zmultiples (Point.some x1 core_arithmetic_le_lem_1694 h)))
      (derivCoeffSumDef (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ core_arithmetic_le_lem_1694) h'))) k := fun k hk =>
    AbelianHeightsNs446.L.abelian_heights_eq_lem_1568 L w N k lL x1 core_arithmetic_le_lem_1694 (φ lL) (φ x1) (φ core_arithmetic_le_lem_1694) h h' hN h_step_hyp_30152 h_step_hyp_45976 h_step_hyp_18246 h3 (hfac k hk)
      hl h1l polynomial_rings_eq_lem_5442 h_step_hyp_59084 (core_arithmetic_prop_lem_2620 x1 hx1) (core_arithmetic_prop_lem_2620 core_arithmetic_le_lem_1694 hy1) hs'
  obtain ⟨polynomial_rings_lt_lem_158, c, hc, hwc⟩ := h_step_hyp_56208 (ArtinGaloisFramesNs ι τ) L (algebraMap (ArtinGaloisFramesNs ι τ) L) w
  have polynomial_rings_eq_lem_5492 : (fun i => algebraMap (ArtinGaloisFramesNs ι τ) L (ArtinGaloisFramesNs.left ι τ (sumDef_200 i))) =
      derivCoeffSumDef lL (AddSubgroup.zmultiples (Point.some x1 core_arithmetic_le_lem_1694 h)) := funext hy
  have h_eq_hyp_6618 : (fun i => algebraMap (ArtinGaloisFramesNs ι τ) L (ArtinGaloisFramesNs.right ι τ (sumDef_200 i))) =
      derivCoeffSumDef (φ lL) (AddSubgroup.zmultiples (Point.some (φ x1) (φ core_arithmetic_le_lem_1694) h')) := by
    funext i
    rw [hvs i, ← hy i]
    rfl
  have val_fld_2864 : ∀ k ≤ MatrixLinearNs2044, Core.WittSubspaceNs48 polynomial_rings_lt_lem_158 (fun i => ArtinGaloisFramesNs.left ι τ (sumDef_200 i)) (fun i => ArtinGaloisFramesNs.right ι τ (sumDef_200 i)) k :=
    fun k hk => AbelianHeightsNs446.G.artin_galois_eq_lem_4018 (ArtinGaloisFramesNs ι τ) L (algebraMap (ArtinGaloisFramesNs ι τ) L) w polynomial_rings_lt_lem_158 c hc hwc _ _ k
      (by rw [polynomial_rings_eq_lem_5492, h_eq_hyp_6618]; exact h_le_hyp_942 k hk)
  have hmem := ideal_mem_of_prime_spectrum_lem_6 (algebraMap (ArtinGaloisFramesNs ι τ) L) w polynomial_rings_lt_lem_158 c hc hwc p h_eq_hyp_6708
  refine ⟨polynomial_rings_lt_lem_158, hmem, ?_, val_fld_2864⟩
  set t := ArtinGaloisFramesNs.right ι τ (sumDef_200 0) - ArtinGaloisFramesNs.left ι τ (sumDef_200 0) with ht
  have hlt : Core.primeSpectrumPrimeSpectrumDef_4 polynomial_rings_lt_lem_158 t < 1 := (val_fld_2864 0 (Nat.zero_le _)).2.2.1
  have h_step_hyp_44328 : ι (sumDef_200 0) = lL := by rw [hy 0]; rfl
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    intro h0
    apply hs'
    have := congrArg (algebraMap (ArtinGaloisFramesNs ι τ) L) h0
    rw [map_sub, map_zero, sub_eq_zero] at this
    have e1 : algebraMap (ArtinGaloisFramesNs ι τ) L (ArtinGaloisFramesNs.right ι τ (sumDef_200 0)) = s lL := by
      rw [← h_step_hyp_44328]; rfl
    have e2 : algebraMap (ArtinGaloisFramesNs ι τ) L (ArtinGaloisFramesNs.left ι τ (sumDef_200 0)) = lL := h_step_hyp_44328
    rw [e1, e2] at this
    exact this
  obtain ⟨_, _, val_fld_5392, _, val_fld_2448, _⟩ := AbelianHeightsNs446.G.abelian_heights_eq_lem_2968 (ArtinGaloisFramesNs ι τ) polynomial_rings_lt_lem_158
  have h_dvd_hyp_62 := (val_fld_2448 p hp hmem).1
  have h_eq_hyp_1834 := val_fld_5392 t hlt
  have hpos : 0 < Core.primeSpectrumPrimeSpectrumDef_4 polynomial_rings_lt_lem_158 t := AbsoluteValue.pos _ matrix_linear_exists_lem_1318
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h_step_hyp_47464 : (Ideal.absNorm polynomial_rings_lt_lem_158.asIdeal : ℝ) ≤ (Core.primeSpectrumPrimeSpectrumDef_4 polynomial_rings_lt_lem_158 t)⁻¹ := by
    rw [le_inv_comm₀ (by linarith) hpos]
    exact h_eq_hyp_1834
  exact Real.log_le_log hp0 (h_dvd_hyp_62.trans h_step_hyp_47464)

end

end AbelianHeightsNs446.F.AbelianHeightsNs432
