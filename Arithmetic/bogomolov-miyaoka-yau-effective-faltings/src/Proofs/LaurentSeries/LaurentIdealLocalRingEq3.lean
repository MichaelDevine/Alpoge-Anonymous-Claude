import Proofs.General.AuxLemmas744

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109.LaurentIdealNs2
open AuxNs3968
open HahnSeries (single)

theorem aux_eq_lem_13411 {R : Type} [CommRing R] (p : ℕ → R) (k : ℕ) (c : R) :
    aux_sym_42 p (single (-(k : ℤ)) c) = c * p k := by
  unfold aux_sym_42
  rw [finsum_eq_single _ k]
  · rw [HahnSeries.coeff_single_same]
  · intro l hl
    rw [HahnSeries.coeff_single_of_ne (by omega), zero_mul]

theorem localization_alg_hom_eq_of_laurent_lem (aux_sym_5141 : AuxStruct306) (aux_sym_2087 : aux_decl_999) {O O' : Type} [CommRing O]
    [IsLocalRing O] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {g n : ℕ} {D : aux_sym_126 O g n}
    (hD : D.AuxNs91) (ρ : O →+* O') (hle : (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ ((4 * g + 2) ^ 2 + 1))
    {Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩} {y : ℕ → O⸨X⸩} {L : O⸨X⸩} (hΨ : auxDef_8378 1 Ψ)
    (hy : AuxNs232 g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y)
    (h_step_50446 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), AuxNs381 (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1))
    (hL : L ∈ D.ring) (h_step_53271 : Ψ L = y (2 * g)) (h_step_9496 : ∀ i, aux_sym_42 (D.val i) L ∈ maximalIdeal O) :
    ∃ (π : O') (ν : (FractionRing O')ˣ) (E : aux_sym_126 (FractionRing O') g n)
      (Θ : (FractionRing O')⸨X⸩ ≃ₐ[FractionRing O'] (FractionRing O')⸨X⸩),
      π ∈ maximalIdeal O' ∧ algebraMap O' (FractionRing O') π * ν = 1 ∧ E.AuxNs91 ∧
      (D.map ((algebraMap O' (FractionRing O')).comp ρ)).AuxNs199 E ν Θ ∧ (∃ z, AuxNs232 g E.ring z ∧
        ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
          laurentCoeffDef_5 ((algebraMap O' (FractionRing O')).range : Set (FractionRing O')) j ((4 * g + 2) ^ 2) (z j)) ∧
      ∀ i, E.val i (2 * g) ∈ (algebraMap O' (FractionRing O')).range := by
  classical
  have hS := aux_sym_5141.cells.aux_sym_10313
  have h_step_29923 := aux_sym_5141.cells.aux_sym_8896
  set K' := FractionRing O'
  set σ : O →+* K' := (algebraMap O' K').comp ρ
  set M := (4 * g + 2) ^ 2
  obtain ⟨π, h_step_40188⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have h_step_23770 : maximalIdeal O' = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 h_step_40188
  have aux_sym_5293 : algebraMap O' K' π ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact h_step_40188.ne_zero
  set ν : K'ˣ := (Units.mk0 _ aux_sym_5293)⁻¹ with hν
  have h_step_16563 : algebraMap O' K' π * ν = 1 := by simp [hν, aux_sym_5293]
  have hL' := hS.aux_sym_7914
  obtain ⟨h_step_17131, h_step_44832, h_step_39535⟩ := (((hL' O).2 1).2 Ψ hΨ).2.2.1 K' σ
  rw [map_one] at h_step_44832
  obtain ⟨Θ, hΘ, h_step_41210⟩ := ((hL' K').2 ν).1
  have hT : auxDef_8378 ν (h_step_17131.trans Θ) := by
    simpa using (((hL' K').2 1).2 h_step_17131 h_step_44832).2.1 ν Θ hΘ
  have hX := (hS.aux_sym_9134 O g D.toAuxStruct209 hD.1).2.2.2.2.2.1 K' σ
  obtain ⟨E, hE, -, hXE⟩ := (h_step_29923 K' g (D.toAuxStruct209.map σ) ν hX.1).2.1 _ hT
  have hcoeff : ∀ (j : ℕ) (n : ℤ), (((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ)).coeff n =
      (ν : K') ^ (n + j) * σ ((y j).coeff n) := by
    intro j n
    have hm : ((y j).map σ).coeff n = σ ((y j).coeff n) := rfl
    rw [HahnSeries.coeff_smul, h_step_41210, smul_eq_mul, hm, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      zpow_add₀ ν.ne_zero, zpow_natCast]
    ring
  have aux_sym_2202 : ∀ i, aux_decl_954 (D.toAuxStruct209.map σ) (σ ∘ D.val i) ∧
      ∀ x, aux_sym_42 (σ ∘ D.val i) (x.map σ) = σ (aux_sym_42 (D.val i) x) :=
    fun i => (aux_sym_2087 O g D.toAuxStruct209 hD.1).2 (D.val i) (hD.2 i) |>.2.2.2.2.1 K' σ
  have hiso := fun i => ((aux_sym_2087 K' g (D.toAuxStruct209.map σ) hX.1).2 _ (aux_sym_2202 i).1).2.2.2.2.2 E ν (h_step_17131.trans Θ) hE hXE
  choose q hq using fun i => (hiso i).1.exists
  have h_step_960 : ∀ i, aux_sym_42 (q i) ((h_step_17131.trans Θ) (L.map σ)) = σ (aux_sym_42 (D.val i) L) := by
    intro i
    rw [← (aux_sym_2202 i).2]
    exact ((hiso i).2 (q i) (hq i).1 (hq i).2 _ (hX.2.2.2.1 L hL)).symm
  have h_step_17309 : (h_step_17131.trans Θ) (L.map σ) = single (-((2 * g : ℕ) : ℤ)) (((ν : K') ^ (-((2 * g : ℕ) : ℤ)))) := by
    rw [AlgEquiv.trans_apply, h_step_39535, h_step_53271, hy.1]
    ext m
    have hm : ((single (-((2 * g : ℕ) : ℤ)) (1 : O)).map σ).coeff m = σ ((single (-((2 * g : ℕ) : ℤ)) (1 : O)).coeff m) :=
      rfl
    rw [h_step_41210, hm, Units.val_zpow_eq_zpow_val]
    by_cases aux_sym_6613 : m = -((2 * g : ℕ) : ℤ)
    · subst aux_sym_6613
      simp
    · rw [HahnSeries.coeff_single_of_ne aux_sym_6613, HahnSeries.coeff_single_of_ne aux_sym_6613, map_zero, mul_zero]
  refine ⟨π, ν, ⟨E, q⟩, h_step_17131.trans Θ, (IsLocalRing.mem_maximalIdeal _).2 h_step_40188.not_isUnit, h_step_16563,
    ⟨hE, fun i => (hq i).1⟩, ⟨hXE, fun i j => (hq i).2 j⟩,
    ⟨fun j => ((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ), ⟨?_, fun j hj => ⟨?_, ?_⟩⟩, ?_⟩, fun i => ?_⟩
  · ext n
    rw [hcoeff, hy.1]
    by_cases hn : n = -((2 * g : ℕ) : ℤ)
    · subst hn
      simp
    · rw [HahnSeries.coeff_single_of_ne hn, map_zero, mul_zero, HahnSeries.coeff_single_of_ne hn]
  · obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.1 (hy.2 j hj).1
    rw [← hXE.2]
    refine mem_of_laurent_subalgebra_lem_7 _ _ (Subalgebra.mem_map.2 ⟨x.map σ, hX.2.2.2.1 x hx, ?_⟩)
    rw [← hxy]
    simp [h_step_39535]
  · have hm := (hy.2 j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hm.1]
      simp
    · rw [hcoeff, hm.2 n hn]
      simp
  · intro j hj w hw
    rw [hcoeff, show (w : ℤ) - j + j = w by ring]
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have h1 : (y j).coeff (((0 : ℕ) : ℤ) - j) = 1 := by simpa using (hy.2 j hj).2.1
      rw [h1]
      simp
    · have hmem : (y j).coeff ((w : ℤ) - j) ∈ maximalIdeal O := by
        have := h_step_50446 j hj ((w : ℤ) - j)
        rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero] at this
      have h2 : ρ ((y j).coeff ((w : ℤ) - j)) ∈ Ideal.span {π ^ (M + 1)} := by
        rw [← Ideal.span_singleton_pow, ← h_step_23770]
        exact hle (Ideal.mem_map_of_mem ρ hmem)
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
      refine ⟨t * π ^ (M + 1 - w), ?_⟩
      rw [show σ ((y j).coeff ((w : ℤ) - j)) = algebraMap O' K' (ρ ((y j).coeff ((w : ℤ) - j))) from rfl, ← ht]
      have aux_sym_5406 : π ^ (M + 1) = π ^ (M + 1 - w) * π ^ w := by
        rw [← pow_add]
        congr 1
        omega
      rw [aux_sym_5406, zpow_natCast]
      simp only [map_mul, map_pow]
      calc algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w)
          = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w) * (algebraMap O' K' π * ν) ^ w := by
            rw [h_step_16563, one_pow, mul_one]
        _ = _ := by ring
  ·
    have aux_sym_6589 := h_step_960 i
    rw [h_step_17309, aux_eq_lem_13411] at aux_sym_6589
    have h2 : ρ (aux_sym_42 (D.val i) L) ∈ Ideal.span {π ^ (M + 1)} := by
      rw [← Ideal.span_singleton_pow, ← h_step_23770]
      exact hle (Ideal.mem_map_of_mem ρ (h_step_9496 i))
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
    have h_step_56129 : 2 * g ≤ M + 1 := by
      have : 2 * g ≤ 4 * g + 2 := by omega
      calc 2 * g ≤ 4 * g + 2 := this
        _ ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
        _ ≤ M + 1 := Nat.le_succ _
    refine ⟨t * π ^ (M + 1 - 2 * g), ?_⟩
    change _ = q i (2 * g)
    have hσ : σ (aux_sym_42 (D.val i) L) = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1) := by
      rw [show σ (aux_sym_42 (D.val i) L) = algebraMap O' K' (ρ (aux_sym_42 (D.val i) L)) from rfl, ← ht, map_mul, map_pow]
    rw [hσ] at aux_sym_6589
    have h_step_30558 : (ν : K') ^ (-((2 * g : ℕ) : ℤ)) = algebraMap O' K' π ^ (2 * g) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      congr 1
      rw [inv_eq_of_mul_eq_one_left h_step_16563]
    rw [h_step_30558] at aux_sym_6589
    have aux_sym_5406 : algebraMap O' K' π ^ (M + 1) = algebraMap O' K' π ^ (M + 1 - 2 * g) * algebraMap O' K' π ^ (2 * g) := by
      rw [← pow_add]
      congr 1
      omega
    rw [aux_sym_5406] at aux_sym_6589
    have aux_sym_8036 : algebraMap O' K' π ^ (2 * g) ≠ 0 := pow_ne_zero _ aux_sym_5293
    simp only [map_mul, map_pow]
    apply mul_right_cancel₀ aux_sym_8036
    rw [mul_comm (q i (2 * g)), aux_sym_6589]
    ring

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_10109.LaurentIdealNs2
