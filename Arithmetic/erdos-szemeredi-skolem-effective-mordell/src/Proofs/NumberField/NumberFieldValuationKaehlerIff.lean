module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace3

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain Module

section Valuation

variable {L' L'' : Type} [Field L'] [NumberField L'] [Field L''] [NumberField L''] [Algebra L' L'']
  {w' : HeightOneSpectrum (𝓞 L')} {w'' : HeightOneSpectrum (𝓞 L'')}

private theorem alg_hom_iff_lem_13 (h : IsAbovePlaceInternal w' w'') (c : L') :
    w''.valuation L'' (algebraMap L' L'' c) ≤ 1 ↔ w'.valuation L' c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have aux_sym_1661 : algebraMap L' L'' c ≠ 0 := (map_ne_zero _).2 hc
  rw [← not_lt, ← not_lt, Valuation.one_lt_val_iff _ hc, Valuation.one_lt_val_iff _ aux_sym_1661,
    ← map_inv₀ (algebraMap L' L'') c, h]

private theorem alg_hom_eq_lem_271 (h : IsAbovePlaceInternal w' w'') {u : L'}
    (hu : w'.valuation L' u = 1) : w''.valuation L'' (algebraMap L' L'' u) = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have aux_sym_10642 : w''.valuation L'' (algebraMap L' L'' u) ≠ 0 := by simpa using hu0
  refine le_antisymm ((alg_hom_iff_lem_13 h u).2 hu.le) ?_
  have hinv := (alg_hom_iff_lem_13 h u⁻¹).2 (by rw [map_inv₀, hu, inv_one])
  rw [map_inv₀, map_inv₀] at hinv
  exact (inv_le_one₀ (zero_lt_iff.2 aux_sym_10642)).1 hinv

private theorem alg_hom_lem_209 (h : IsAbovePlaceInternal w' w'') {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1)) (x : L') :
    aux_sym_3788 w'' (algebraMap L' L'' x) =
      aux_sym_3788 w' x * aux_sym_3788 w'' (algebraMap L' L'' π) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_3788]
  have aux_sym_5293 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  set k := aux_sym_3788 w' x with hk
  have hvx : w'.valuation L' x = WithZero.exp (-k) := by
    rw [hk, aux_sym_3788, neg_neg, WithZero.exp_log (by simpa using hx)]
  have hu : w'.valuation L' (x * (π ^ k)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, hπ, hvx, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      mul_inv_cancel₀ WithZero.exp_ne_zero]
  have hx' : x = x * (π ^ k)⁻¹ * π ^ k := (inv_mul_cancel_right₀ (zpow_ne_zero k aux_sym_5293) x).symm
  have aux_sym_6589 : w''.valuation L'' (algebraMap L' L'' x) =
      w''.valuation L'' (algebraMap L' L'' π) ^ k := by
    conv_lhs => rw [hx']
    rw [map_mul, map_mul, alg_hom_eq_lem_271 h hu, one_mul, map_zpow₀, map_zpow₀]
  rw [aux_sym_3788, aux_sym_6589, WithZero.log_zpow, smul_eq_mul, aux_sym_3788, mul_neg]

private theorem alg_hom_ne_zero_of_exp_lem (h : IsAbovePlaceInternal w' w'') {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1)) :
    aux_sym_3788 w'' (algebraMap L' L'' π) ≠ 0 := by
  have aux_sym_5293 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have aux_sym_10642 : w''.valuation L'' (algebraMap L' L'' π) ≠ 0 := by simpa using aux_sym_5293
  have hlt : w''.valuation L'' (algebraMap L' L'' π) < 1 :=
    (h π).2 (by rw [hπ, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num))
  intro h0
  have aux_sym_5417 : WithZero.log (w''.valuation L'' (algebraMap L' L'' π)) = 0 := by
    simpa [aux_sym_3788] using h0
  rw [← WithZero.exp_log aux_sym_10642, aux_sym_5417, WithZero.exp_zero] at hlt
  exact lt_irrefl _ hlt

private theorem alg_hom_lem_185 {L : Type} [Field L] [NumberField L] [Algebra L L']
    [Algebra L L''] [IsScalarTower L L' L''] (w : HeightOneSpectrum (𝓞 L))
    (h : IsAbovePlaceInternal w' w'') (c : L') :
    normalizedLogAbs_2 w w'' (algebraMap L' L'' c) = normalizedLogAbs_2 w w' c := by
  obtain ⟨π, hπ⟩ := w'.valuation_exists_uniformizer L'
  have he : (aux_sym_3788 w'' (algebraMap L' L'' π) : ℝ) ≠ 0 := by
    exact_mod_cast alg_hom_ne_zero_of_exp_lem h hπ
  unfold normalizedLogAbs_2
  rw [IsScalarTower.algebraMap_apply L L' L'', alg_hom_lem_209 h hπ c,
    alg_hom_lem_209 h hπ (algebraMap L L' (Ideal.absNorm w.asIdeal : L))]
  push_cast
  rw [mul_right_comm (aux_sym_3788 w' c : ℝ), mul_div_mul_right _ _ he]

end Valuation

section AuxNs5246

variable {g : ℕ} (L' L'' K' K'' : Type) [Field L'] [Field L''] [Algebra L' L''] [Field K']
  [Field K''] [Algebra L' K'] [Algebra L'' K''] [Algebra K' K''] [Algebra L' K'']
  [IsScalarTower L' L'' K''] [IsScalarTower L' K' K'']

private def linearMapDef_107 : Ω[K''⁄L''] [⋀^Fin g]→ₗ[K'] ⋀[K'']^g Ω[K''⁄L''] :=
  { (exteriorPower.ιMulti K'' g).toMultilinearMap.restrictScalars K' with
    map_eq_zero_of_eq' := fun v _ _ h hij =>
      (exteriorPower.ιMulti K'' g).map_eq_zero_of_eq v h hij }

private def kaehlerLinearMapDef_3 : ⋀[K']^g Ω[K'⁄L'] →ₗ[K'] ⋀[K'']^g Ω[K''⁄L''] :=
  exteriorPower.alternatingMapLinearEquiv
    ((linearMapDef_107 (g := g) L'' K' K'').compLinearMap
      (KaehlerDifferential.map L' L'' K' K''))

private theorem kaehler_lem_7 (v : Fin g → Ω[K'⁄L']) :
    kaehlerLinearMapDef_3 L' L'' K' K'' (exteriorPower.ιMulti K' g v) =
      exteriorPower.ιMulti K'' g (fun i => KaehlerDifferential.map L' L'' K' K'' (v i)) := by
  rw [kaehlerLinearMapDef_3, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private theorem alg_hom_eq_lem_155 (a : K') (x : ⋀[K']^g Ω[K'⁄L']) :
    kaehlerLinearMapDef_3 L' L'' K' K'' (a • x) = algebraMap K' K'' a • kaehlerLinearMapDef_3 L' L'' K' K'' x := by
  rw [map_smul, algebraMap_smul]

private theorem kaehler_alg_hom_lem_2 (u : K'ˣ) :
    KaehlerDifferential.map L' L'' K' K'' ((u : K')⁻¹ • KaehlerDifferential.D L' K' u) =
      ((Units.map (algebraMap K' K'').toMonoidHom u : K''ˣ) : K'')⁻¹ •
        KaehlerDifferential.D L'' K'' (Units.map (algebraMap K' K'').toMonoidHom u : K''ˣ) := by
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul K'', map_inv₀]
  rfl

private theorem alg_hom_of_comap_lem_2 (h_step_13931 : ValuationSubring K'') (c : K')
    (ω : ⋀[K']^g Ω[K'⁄L']) (h : InLogLatticeInternal (h_step_13931.comap (algebraMap K' K'')) c ω) :
    InLogLatticeInternal h_step_13931 (algebraMap K' K'' c) (kaehlerLinearMapDef_3 L' L'' K' K'' ω) := by
  obtain ⟨n, a, u, ha, rfl⟩ := h
  refine ⟨n, fun j => algebraMap K' K'' (a j),
    fun j i => Units.map (algebraMap K' K'').toMonoidHom (u j i), fun j => ha j, ?_⟩
  rw [alg_hom_eq_lem_155, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [alg_hom_eq_lem_155, kaehler_lem_7]
  congr 2
  funext i
  exact kaehler_alg_hom_lem_2 L' L'' K' K'' (u j i)

private theorem aux_eq_lem_7013 {L K : Type} [Field L] [Field K] [Algebra L K] [Algebra K K']
    [Algebra K K''] [IsScalarTower K K' K''] (m : AuxNs1953 L K g) :
    kaehlerLinearMapDef_3 L' L'' K' K'' (m.kaehlerAlgHomCoeffDef L' K') = m.kaehlerAlgHomCoeffDef L'' K'' := by
  simp only [AuxNs1953.kaehlerAlgHomCoeffDef, alg_hom_eq_lem_155, kaehler_lem_7, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply]

end AuxNs5246

theorem aux_lem_23569 : numberFieldAlgHomComapDef := by
  intro g L K _ _ _ _ m w ℓ L' L'' _ _ _ _ _ _ _ _ K' K'' _ _ _ _ _ _ _ _ _ _ _ w' w'' h_step_13931 hw hO hℓ
  have hmem : ∀ c : L', algebraMap L' K' c ∈ h_step_13931.comap (algebraMap K' K'') ↔
      w'.valuation L' c ≤ 1 := by
    intro c
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply L' L'' K'', hO, alg_hom_iff_lem_13 hw]
  refine ⟨hmem, ?_⟩
  rintro t ⟨c, hc, h_step_6662, rfl⟩
  rw [← alg_hom_lem_185 w hw c]
  apply hℓ
  refine ⟨algebraMap L' L'' c, (map_ne_zero _).2 hc, ?_, rfl⟩
  have aux_sym_5060 := alg_hom_of_comap_lem_2 L' L'' K' K'' h_step_13931 _ _ h_step_6662
  rwa [aux_eq_lem_7013, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply L' L'' K''] at aux_sym_5060

end aux_sym_5167.aux_sym_6953
