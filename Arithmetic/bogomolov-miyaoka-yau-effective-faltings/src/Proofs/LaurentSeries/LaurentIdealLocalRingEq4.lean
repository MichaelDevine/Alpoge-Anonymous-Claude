import Proofs.General.AuxLemmas744
import Proofs.LaurentSeries.LaurentRingHomAlgHomEq2
import Proofs.LaurentSeries.LaurentLocalRingLocalizationNe
import Proofs.LaurentSeries.LaurentLocalRingRingHom2
import Proofs.LaurentSeries.LaurentIdealLocalRingEq3

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
open AuxNs3968 LaurentRingHomNs LaurentLocalRingNs2 LaurentLocalRingNs LaurentIdealNs2

private theorem eq_of_ring_hom_lem_424 {R R' : Type} [CommRing R] [CommRing R'] {g n : ℕ} (M : aux_sym_126 R g n) (ρ : R →+* R')
    (p : AuxNs73 n) : (M.map ρ).aux_sym_201 p = ρ (M.aux_sym_201 p) := by
  rcases p with p | p <;> rfl

private theorem aux_le_lem_4536 {g n : ℕ} (hg : 0 < g) {p : AuxNs73 n} (hp : p ∈ finsetDef_352 g n) : 1 ≤ p.aux_sym_257 := by
  rcases p with p | p
  · rw [finsetDef_352, Finset.inl_mem_disjSum, AuxNs3968.finsetDef_352, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    exact hp.2.1
  · rw [finsetDef_352, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc] at hp
    change (1 : ℤ) ≤ (p.2 : ℤ)
    have := hp.2.1
    omega

private theorem localization_ring_hom_eq_lem_3 {O K O' : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] [CommRing O'] [IsDomain O'] (ρ : O →+* O') (hρ : Function.Injective ρ) :
    ∃ h_step_48819 : K →+* FractionRing O', ∀ o, h_step_48819 (algebraMap O K o) = algebraMap O' (FractionRing O') (ρ o) := by
  exact ⟨IsLocalization.map (M := nonZeroDivisors O) (T := nonZeroDivisors O') (FractionRing O') ρ
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective ρ hρ), fun o => IsLocalization.map_eq _ _⟩

private theorem alg_hom_mem_of_ring_hom_lem_3 {O K O' K' : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Field K] [Algebra O K] [IsFractionRing O K] [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Field K'] [Algebra O' K'] [IsFractionRing O' K'] (ρ : O →+* O')
    (h_step_48819 : K →+* K') (hcomm : ∀ o, h_step_48819 (algebraMap O K o) = algebraMap O' K' (ρ o)) {x : K}
    (hx : h_step_48819 x ∈ algebraMap O' K' '' (maximalIdeal O' : Set O')) : x ∈ algebraMap O K '' (maximalIdeal O : Set O) := by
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


theorem aux_lem_25783 : auxDef_3744 := by
  intro aux_sym_5141 aux_sym_2087 aux_sym_4944 aux_sym_3477 aux_sym_6319
  refine ⟨fun R ι _ g n M C' hg h_step_41736 hM aux_sym_8119 => aux_exists_lem_295 aux_sym_5141 aux_sym_2087 M C' hg h_step_41736 hM aux_sym_8119,
    ?_⟩
  intro O K ι _ _ _ _ _ _ g n M M' μ hg h_step_41736 hM aux_sym_8119 hint h_step_34892
  obtain ⟨a₀, ha₀⟩ := hint
  obtain ⟨a, D, Φ, hD, hDs, h_step_32580⟩ :=
    laurent_alg_hom_exists_lem_2 aux_sym_5141 aux_sym_2087 aux_sym_4944 aux_sym_3477 aux_sym_6319 hg h_step_41736 hM aux_sym_8119 a₀ ha₀
  by_contra hno
  have h_step_21078 : (D.map (residue O)).aux_sym_9380 := by
    by_contra hnb
    exact hno ⟨a, D, hD, hDs, hnb⟩
  obtain ⟨Ψ, y, L, hΨ, hy, h_step_50446, hL, h_step_53271, h_step_9496⟩ := laurent_alg_hom_eq_of_local_ring_lem aux_sym_5141 aux_sym_2087 hg h_step_41736 hD h_step_21078
  obtain ⟨O', _, _, _, ρ, hρ, hle⟩ := (aux_sym_5141.cells.extensions O).2 ((4 * g + 2) ^ 2)
  obtain ⟨h_step_48819, hcomm⟩ := localization_ring_hom_eq_lem_3 (K := K) ρ hρ
  obtain ⟨π, ν, E, Θ, hπ, h_step_16563, hE, hDE, ⟨z, hz, hzw⟩, aux_sym_1515⟩ :=
    localization_alg_hom_eq_of_laurent_lem aux_sym_5141 aux_sym_2087 hD ρ hle hΨ hy h_step_50446 hL h_step_53271 h_step_9496
  have h_step_22265 : IsUnit (small g : O') := by simpa using h_step_41736.map ρ
  have h_step_38058 : (D.map (algebraMap O K)).AuxNs91 := ((aux_sym_3477 O g n D hg hD).2.2.2.2.2.2 K (algebraMap O K)).1
  have h_step_17673 := (aux_sym_3477 K g n M hg hM).2.2.2.2.2.2 _ h_step_48819
  obtain ⟨Φ', h_step_43071⟩ := h_step_17673.2.2 _ μ Φ h_step_38058 h_step_32580
  have aux_sym_5060 : (D.map (algebraMap O K)).map h_step_48819 = D.map ((algebraMap O' (FractionRing O')).comp ρ) := by
    have h : h_step_48819.comp (algebraMap O K) = (algebraMap O' (FractionRing O')).comp ρ := RingHom.ext hcomm
    rw [← h]
    rfl
  rw [aux_sym_5060] at h_step_43071
  have h_step_16664 : (D.map ((algebraMap O' (FractionRing O')).comp ρ)).AuxNs91 :=
    ((aux_sym_3477 O g n D hg hD).2.2.2.2.2.2 _ _).1
  have hCE := ((aux_sym_3477 _ g n (M.map h_step_48819) hg h_step_17673.1).2.2.2.1 _ _ _ h_step_16664 h_step_43071).2.2.2 E ν Θ hE hDE
  obtain ⟨a', D₃, -, h_step_351⟩ := alg_hom_exists_of_laurent_lem aux_sym_5141 aux_sym_2087 aux_sym_4944 aux_sym_3477 aux_sym_6319 hg
    h_step_22265 h_step_17673.1 (of_ring_hom_lem_157 aux_sym_3477 h_step_48819 hg hM aux_sym_8119) hE hCE hz hzw aux_sym_1515
  obtain ⟨p, hp, hpn⟩ := h_step_34892 a'
  apply hpn
  apply alg_hom_mem_of_ring_hom_lem_3 ρ h_step_48819 hcomm
  have hw := aux_le_lem_4536 hg hp
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p.aux_sym_257 = m := ⟨p.aux_sym_257.toNat, by omega⟩
  have h3 := h_step_351.2 p
  rw [eq_of_ring_hom_lem_424, eq_of_ring_hom_lem_424, hm] at h3
  refine ⟨π ^ m * D₃.aux_sym_201 p, Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hπ _ (by omega)), ?_⟩
  rw [hm, map_mul, map_pow, h3, map_mul, map_zpow₀, zpow_natCast, zpow_natCast]
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.coe_map, MonoidHom.coe_coe, mul_pow]
  calc algebraMap O' (FractionRing O') π ^ m * ((h_step_48819 μ) ^ m * (ν : FractionRing O') ^ m * h_step_48819 ((M' a').aux_sym_201 p))
      = (algebraMap O' (FractionRing O') π * ν) ^ m * ((h_step_48819 μ) ^ m * h_step_48819 ((M' a').aux_sym_201 p)) := by ring
    _ = (h_step_48819 μ) ^ m * h_step_48819 ((M' a').aux_sym_201 p) := by rw [h_step_16563, one_pow, one_mul]

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109
