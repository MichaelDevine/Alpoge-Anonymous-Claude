import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2572ArtinGaloisEq
import Proofs.CoreArithmetic.CoreArithmeticNs1868CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs1560CoreArithmetic3404
import Proofs.CoreArithmetic.CoreArithmeticNs3756CoreArithmeticEq

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
open Genus CoreArithmeticNs2572 CoreArithmeticNs1868 CoreArithmeticNs1560 CoreArithmeticNs3756

private theorem artin_galois_eq_lem_9782 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : SchemesCurvesNs12 R g n) (ρ : R →+* R')
    (p : WittSubspaceNs16 n) : (M.map ρ).wittSubspaceDef_20 p = ρ (M.wittSubspaceDef_20 p) := by
  rcases p with p | p <;> rfl

private theorem witt_subspace_le_of_prime_lem_18 {g n : ℕ} (hg : 0 < g) {p : WittSubspaceNs16 n} (hp : p ∈ matrixLinearDef_1268 g n) : 1 ≤ p.mvpolyPolyIdealDef := by
  rcases p with p | p
  · rw [matrixLinearDef_1268, Finset.inl_mem_disjSum, Genus.matrixLinearDef_1268, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    exact hp.2.1
  · rw [matrixLinearDef_1268, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc] at hp
    change (1 : ℤ) ≤ (p.2 : ℤ)
    have := hp.2.1
    omega

private theorem core_arithmetic_eq_of_inj_lem_96 {O K O' : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CommRing O'] [IsDomain O'] (ρ : O →+* O') (hρ : Function.Injective ρ) :
    ∃ h_step_hyp_55150 : K →+* FractionRing O', ∀ o, h_step_hyp_55150 (algebraMap O K o) = algebraMap O' (FractionRing O') (ρ o) := by
  exact ⟨IsLocalization.map (M := nonZeroDivisors O) (T := nonZeroDivisors O') (FractionRing O') ρ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ρ hρ), fun o => IsLocalization.map_eq _ _⟩

private theorem ideal_mem_lem_250 {O K O' K' : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Field K'] [Algebra O' K'] [IsFractionRing O' K'] (ρ : O →+* O')
    (h_step_hyp_55150 : K →+* K') (hcomm : ∀ o, h_step_hyp_55150 (algebraMap O K o) = algebraMap O' K' (ρ o)) {x : K}
    (hx : h_step_hyp_55150 x ∈ algebraMap O' K' '' (maximalIdeal O' : Set O')) : x ∈ algebraMap O K '' (maximalIdeal O : Set O) := by
  by_cases hx0 : x = 0
  · exact ⟨0, Ideal.zero_mem _, by rw [hx0, map_zero]⟩
  obtain ⟨p, hp, hpx⟩ := hx
  rcases ValuationRing.isInteger_or_isInteger O x with ⟨o, ho⟩ | ⟨o, ho⟩
  · refine ⟨o, ?_, ho⟩
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    rw [← ho, hcomm] at hpx
    rw [IsFractionRing.injective O' K' hpx] at hp
    exact (IsLocalRing.mem_maximalIdeal _).1 hp (hu.map ρ)
  · exfalso
    have h1 : algebraMap O' K' (p * ρ o) = algebraMap O' K' 1 := by
      rw [map_mul, hpx, ← hcomm, ho, ← map_mul, mul_inv_cancel₀ hx0, map_one, map_one]
    have h2 := IsFractionRing.injective O' K' h1
    have hu : IsUnit p := ⟨⟨p, ρ o, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).1 hp hu


theorem core_arithmetic_eq_lem_19900 : IsCoreArithmeticEqPred770 := by
  intro core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 val_fld_2944 val_fld_2018 val_fld_3792
  refine ⟨fun R ι _ g n M C' hg h_step_hyp_47216 hM polynomial_rings_eq_lem_5442 => core_arithmetic_eq_lem_13232 core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 M C' hg h_step_hyp_47216 hM polynomial_rings_eq_lem_5442,
    ?_⟩
  intro O K ι _ _ _ _ _ _ g n M M' μ hg h_step_hyp_47216 hM polynomial_rings_eq_lem_5442 hint h_eq_hyp_6070
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨a, D, Φ, hD, hDs, h_step_hyp_36908⟩ :=
    core_arithmetic_exists_lem_1160 core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 val_fld_2944 val_fld_2018 val_fld_3792 hg h_step_hyp_47216 hM polynomial_rings_eq_lem_5442 a₀ ha₀
  by_contra hno
  have h_step_hyp_23802 : (D.map (residue O)).ArtinGaloisNs2700 := by
    by_contra hnb
    exact hno ⟨a, D, hD, hDs, hnb⟩
  obtain ⟨Ψ, y, L, hΨ, hy, h_step_hyp_56996, hL, h_step_hyp_60178, h_log_supp_eq_hyp⟩ := ideal_exists_lem_14 core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 hg h_step_hyp_47216 hD h_step_hyp_23802
  obtain ⟨O', _, _, _, ρ, hρ, hle⟩ := (core_arithmetic_eq_lem_11594.cells.extensions O).2 ((4 * g + 2) ^ 2)
  obtain ⟨h_step_hyp_55150, hcomm⟩ := core_arithmetic_eq_of_inj_lem_96 (K := K) ρ hρ
  obtain ⟨π, ν, E, Θ, hπ, h_step_hyp_18752, hE, hDE, ⟨z, hz, hzw⟩, zmodDef_48⟩ :=
    core_arithmetic_prop_of_ideal_lem_6 core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 hD ρ hle hΨ hy h_step_hyp_56996 hL h_step_hyp_60178 h_log_supp_eq_hyp
  have h_le_hyp_6196 : IsUnit (small g : O') := by simpa using h_step_hyp_47216.map ρ
  have h_step_hyp_43102 : (D.map (algebraMap O K)).CoreArithmeticModelNs := ((val_fld_2018 O g n D hg hD).2.2.2.2.2.2 K (algebraMap O K)).1
  have h_step_hyp_19976 := (val_fld_2018 K g n M hg hM).2.2.2.2.2.2 _ h_step_hyp_55150
  obtain ⟨Φ', h_step_hyp_48670⟩ := h_step_hyp_19976.2.2 _ μ Φ h_step_hyp_43102 h_step_hyp_36908
  have mvpoly_poly_coeff_eq_lem_106 : (D.map (algebraMap O K)).map h_step_hyp_55150 = D.map ((algebraMap O' (FractionRing O')).comp ρ) := by
    have h : h_step_hyp_55150.comp (algebraMap O K) = (algebraMap O' (FractionRing O')).comp ρ := RingHom.ext hcomm
    rw [← h]
    rfl
  rw [mvpoly_poly_coeff_eq_lem_106] at h_step_hyp_48670
  have h_witt_eq_hyp : (D.map ((algebraMap O' (FractionRing O')).comp ρ)).CoreArithmeticModelNs :=
    ((val_fld_2018 O g n D hg hD).2.2.2.2.2.2 _ _).1
  have hCE := ((val_fld_2018 _ g n (M.map h_step_hyp_55150) hg h_step_hyp_19976.1).2.2.2.1 _ _ _ h_witt_eq_hyp h_step_hyp_48670).2.2.2 E ν Θ hE hDE
  obtain ⟨a', D₃, -, h_step_hyp_448⟩ := core_arithmetic_prop_lem_2382 core_arithmetic_eq_lem_11594 core_arithmetic_eq_lem_4442 val_fld_2944 val_fld_2018 val_fld_3792 hg
    h_le_hyp_6196 h_step_hyp_19976.1 (core_arithmetic_eq_lem_18302 val_fld_2018 h_step_hyp_55150 hg hM polynomial_rings_eq_lem_5442) hE hCE hz hzw zmodDef_48
  obtain ⟨p, hp, hpn⟩ := h_eq_hyp_6070 a'
  apply hpn
  apply ideal_mem_lem_250 ρ h_step_hyp_55150 hcomm
  have hw := witt_subspace_le_of_prime_lem_18 hg hp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p.mvpolyPolyIdealDef = m := ⟨p.mvpolyPolyIdealDef.toNat, by omega⟩
  have h3 := h_step_hyp_448.2 p
  rw [artin_galois_eq_lem_9782, artin_galois_eq_lem_9782, hm] at h3
  refine ⟨π ^ m * D₃.wittSubspaceDef_20 p, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by omega)), ?_⟩
  rw [hm, map_mul, map_pow, h3, map_mul, map_zpow₀, zpow_natCast, zpow_natCast]
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, mul_pow]
  calc algebraMap O' (FractionRing O') π ^ m * ((h_step_hyp_55150 μ) ^ m * (ν : FractionRing O') ^ m * h_step_hyp_55150 ((M' a').wittSubspaceDef_20 p))
      = (algebraMap O' (FractionRing O') π * ν) ^ m * ((h_step_hyp_55150 μ) ^ m * h_step_hyp_55150 ((M' a').wittSubspaceDef_20 p)) := by ring
    _ = (h_step_hyp_55150 μ) ^ m * h_step_hyp_55150 ((M' a').wittSubspaceDef_20 p) := by rw [h_step_hyp_18752, one_pow, one_mul]

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120
