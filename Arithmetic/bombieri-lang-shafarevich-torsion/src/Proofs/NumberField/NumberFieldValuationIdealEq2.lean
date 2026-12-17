module
public import Proofs.Measure.MeasureIntermediateFieldNumberField3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain Module

section AuxNs6470

variable {L : Type} [Field L] [NumberField L]

private theorem aux_eq_lem_4844 (w : HeightOneSpectrum (𝓞 L)) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    aux_sym_3788 w (x * y) = aux_sym_3788 w x + aux_sym_3788 w y := by
  unfold aux_sym_3788
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem aux_eq_lem_10276 (w : HeightOneSpectrum (𝓞 L)) (x : L) (n : ℤ) :
    aux_sym_3788 w (x ^ n) = n * aux_sym_3788 w x := by
  unfold aux_sym_3788
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem aux_eq_lem_13783 (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    aux_sym_3788 w x⁻¹ = -aux_sym_3788 w x := by
  unfold aux_sym_3788
  rw [map_inv₀, WithZero.log_inv]

private theorem aux_iff_lem_2070 (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 < aux_sym_3788 w x ↔ w.valuation L x < 1 := by
  unfold aux_sym_3788
  rw [neg_pos, WithZero.log_lt_iff_lt_exp ((Valuation.ne_zero_iff _).2 hx), WithZero.exp_zero]

private theorem ideal_ne_zero_lem_5 (w : HeightOneSpectrum (𝓞 L)) :
    (Ideal.absNorm w.asIdeal : L) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

private theorem ideal_lt_lem_7 (w : HeightOneSpectrum (𝓞 L)) :
    0 < aux_sym_3788 w (Ideal.absNorm w.asIdeal : L) := by
  rw [aux_iff_lem_2070 w (ideal_ne_zero_lem_5 w), ← map_natCast (algebraMap (𝓞 L) L)]
  exact (w.valuation_lt_one_iff_mem (K := L) _).2 (Ideal.absNorm_mem w.asIdeal)

variable {L' : Type} [Field L'] [NumberField L'] [Algebra L L']
  {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}

private theorem alg_hom_iff_lem_15 (h : IsAbovePlaceInternal w w') {x : L} (hx : x ≠ 0) :
    0 < aux_sym_3788 w' (algebraMap L L' x) ↔ 0 < aux_sym_3788 w x := by
  rw [aux_iff_lem_2070 _ ((map_ne_zero _).2 hx), aux_iff_lem_2070 _ hx, h]

private theorem alg_hom_eq_zero_lem_19 (h : IsAbovePlaceInternal w w') {x : L} (hx : x ≠ 0)
    (h0 : aux_sym_3788 w x = 0) : aux_sym_3788 w' (algebraMap L L' x) = 0 := by
  rcases lt_trichotomy (aux_sym_3788 w' (algebraMap L L' x)) 0 with hlt | heq | hgt
  · have hinv : 0 < aux_sym_3788 w' (algebraMap L L' x⁻¹) := by
      rw [map_inv₀, aux_eq_lem_13783]
      omega
    rw [alg_hom_iff_lem_15 h (inv_ne_zero hx), aux_eq_lem_13783] at hinv
    omega
  · exact heq
  · rw [alg_hom_iff_lem_15 h hx] at hgt
    omega

private theorem alg_hom_lem_83 (h : IsAbovePlaceInternal w w') {x N : L} (hx : x ≠ 0)
    (hN : N ≠ 0) :
    aux_sym_3788 w' (algebraMap L L' x) * aux_sym_3788 w N =
      aux_sym_3788 w x * aux_sym_3788 w' (algebraMap L L' N) := by
  have hx' : algebraMap L L' x ≠ 0 := (map_ne_zero _).2 hx
  have hN' : algebraMap L L' N ≠ 0 := (map_ne_zero _).2 hN
  have hy : x ^ aux_sym_3788 w N * N ^ (-aux_sym_3788 w x) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hN)
  have h0 : aux_sym_3788 w (x ^ aux_sym_3788 w N * N ^ (-aux_sym_3788 w x)) = 0 := by
    rw [aux_eq_lem_4844 w (zpow_ne_zero _ hx) (zpow_ne_zero _ hN), aux_eq_lem_10276, aux_eq_lem_10276]
    ring
  have h1 := alg_hom_eq_zero_lem_19 (L' := L') h hy h0
  rw [map_mul, map_zpow₀, map_zpow₀, aux_eq_lem_4844 w' (zpow_ne_zero _ hx') (zpow_ne_zero _ hN'),
    aux_eq_lem_10276, aux_eq_lem_10276] at h1
  linear_combination h1

private theorem aux_eq_lem_8731 {x y : L'} (hx : x ≠ 0) (hy : y ≠ 0) :
    normalizedLogAbs_2 w w' (x * y) = normalizedLogAbs_2 w w' x + normalizedLogAbs_2 w w' y := by
  unfold normalizedLogAbs_2
  rw [aux_eq_lem_4844 w' hx hy]
  push_cast
  ring

private theorem alg_hom_lem_185 (h : IsAbovePlaceInternal w w') {c : L} (hc : c ≠ 0) :
    normalizedLogAbs_2 w w' (algebraMap L L' c) =
      -((aux_sym_3788 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) := by
  have hN := ideal_ne_zero_lem_5 w
  have h_step_47541 : 0 < aux_sym_3788 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) :=
    (alg_hom_iff_lem_15 h hN).2 (ideal_lt_lem_7 w)
  have key : (aux_sym_3788 w' (algebraMap L L' c) : ℝ) * aux_sym_3788 w (Ideal.absNorm w.asIdeal : L) =
      aux_sym_3788 w c * aux_sym_3788 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) := by
    exact_mod_cast alg_hom_lem_83 h hc hN
  have aux_sym_8036 : (aux_sym_3788 w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) : ℝ) ≠ 0 := by
    exact_mod_cast h_step_47541.ne'
  unfold normalizedLogAbs_2
  rw [key, mul_div_assoc, div_self aux_sym_8036, mul_one, neg_mul]

end AuxNs6470

private theorem aux_iff_lem_535 {g : ℕ} {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') {b : K'} (hb : b ≠ 0) (x : K') (ω : ⋀[K']^g Ω[K'⁄L']) :
    InLogLatticeInternal O x (b • ω) ↔ InLogLatticeInternal O (x * b⁻¹) ω := by
  constructor
  · rintro ⟨n, a, u, ha, hω⟩
    refine ⟨n, a, u, ha, ?_⟩
    calc ω = b⁻¹ • (b • ω) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
      _ = _ := by rw [hω, smul_smul, mul_comm]
  · rintro ⟨n, a, u, ha, hω⟩
    refine ⟨n, a, u, ha, ?_⟩
    rw [hω, smul_smul, mul_comm x, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]

private theorem alg_hom_of_number_field_lem_2 (hF : numberFieldAlgHomDef_14) {g : ℕ} {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (m : AuxNs1953 L K g) {c : L} (hc : c ≠ 0)
    (w : HeightOneSpectrum (𝓞 L)) {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L']
    [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K') :
    (m.smul c hc).numberFieldAlgHomDef_16 w w' O =
      (fun t => t + normalizedLogAbs_2 w w' (algebraMap L L' c)) '' m.numberFieldAlgHomDef_16 w w' O := by
  have aux_sym_4336 := hF g L K m c hc L' K'
  have ha : algebraMap L L' c ≠ 0 := (map_ne_zero _).2 hc
  have hb : algebraMap L K' c = algebraMap L' K' (algebraMap L L' c) :=
    IsScalarTower.algebraMap_apply L L' K' c
  have aux_sym_989 : algebraMap L' K' (algebraMap L L' c) ≠ 0 := (map_ne_zero _).2 ha
  ext t
  simp only [AuxNs1953.numberFieldAlgHomDef_16, Set.mem_ofPred_eq, Set.mem_image]
  rw [aux_sym_4336, hb]
  constructor
  · rintro ⟨c', hc', h_step_6662, rfl⟩
    have aux_sym_1661 : c' * (algebraMap L L' c)⁻¹ ≠ 0 := mul_ne_zero hc' (inv_ne_zero ha)
    refine ⟨normalizedLogAbs_2 w w' (c' * (algebraMap L L' c)⁻¹), ⟨_, aux_sym_1661, ?_, rfl⟩, ?_⟩
    · rw [aux_iff_lem_535 O aux_sym_989] at h_step_6662
      rwa [map_mul, map_inv₀]
    · rw [← aux_eq_lem_8731 aux_sym_1661 ha, inv_mul_cancel_right₀ ha]
  · rintro ⟨s, ⟨c'', aux_sym_1661, h_step_6662, rfl⟩, rfl⟩
    refine ⟨c'' * algebraMap L L' c, mul_ne_zero aux_sym_1661 ha, ?_, (aux_eq_lem_8731 aux_sym_1661 ha).symm⟩
    rw [aux_iff_lem_535 O aux_sym_989, map_mul, mul_inv_cancel_right₀ aux_sym_989]
    exact h_step_6662

private def auxDef_13571 (r : ℝ) : EReal ≃o EReal where
  toFun x := x + r
  invFun x := x - r
  left_inv _ := EReal.add_sub_cancel_right
  right_inv _ := EReal.sub_add_cancel
  map_rel_iff' := (EReal.addLECancellable_coe r).add_le_add_iff_right

private theorem aux_eq_lem_14712 (r : ℝ) (x : EReal) : auxDef_13571 r x = x + r := rfl

theorem aux_lem_2479 : auxDef_7702 := by
  intro hF g L K _ _ _ _ m c hc w
  rw [← aux_eq_lem_14712]
  unfold AuxNs1953.intermediateFieldNumberFieldIdealDef
  simp only [OrderIso.map_iInf, OrderIso.map_iSup]
  refine iInf_congr fun L' => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun K' => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun w' =>
    iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun hw => iSup_congr fun O =>
    iSup_congr fun _ => iSup_congr fun _ => ?_
  rw [alg_hom_of_number_field_lem_2 hF m hc w w' O, alg_hom_lem_185 hw hc, OrderIso.map_sInf,
    ← sInf_image, Set.image_image, Set.image_image]
  congr 1

end aux_sym_5167.aux_sym_6953
