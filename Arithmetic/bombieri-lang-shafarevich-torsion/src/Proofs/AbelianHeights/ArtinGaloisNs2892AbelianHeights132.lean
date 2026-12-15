module
public import Proofs.ArtinGalois.ArtinGaloisNs2892PrimeSpectrumStruct16

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs2892
open NumberField IsDedekindDomain Module

def abelianHeightsDef_132 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] (O : Subalgebra (𝓞 L) K)
    (h : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) : ValuationSubring K where
  toSubring := O.toSubring
  mem_or_inv_mem' := h

section WittSubspaceNs1140
variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem val_eq_lem_60 {c : L} (hc : c ≠ 0) : w.valuation L c = WithZero.exp (-placeOrder w c) := by
  unfold placeOrder
  rw [neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hc)]

theorem val_iff_lem_10 {c : L} (hc : c ≠ 0) : w.valuation L c ≤ 1 ↔ 0 ≤ placeOrder w c := by
  rw [val_eq_lem_60 w hc, WithZero.exp_le_one_iff, neg_nonpos]

theorem val_iff_lem_4 {c : L} (hc : c ≠ 0) : w.valuation L c < 1 ↔ 0 < placeOrder w c := by
  rw [val_eq_lem_60 w hc, WithZero.exp_lt_one_iff, neg_lt_zero]

theorem abelian_heights_eq_lem_956 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    placeOrder w (x * y) = placeOrder w x + placeOrder w y := by
  unfold placeOrder
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

theorem abelian_heights_eq_lem_2658 (x : L) : placeOrder w x⁻¹ = -placeOrder w x := by
  unfold placeOrder
  rw [map_inv₀, WithZero.log_inv]

theorem ideal_norm_ideal_ne_zero_lem_6 (x : L) (k : ℤ) : placeOrder w (x ^ k) = k * placeOrder w x := by
  unfold placeOrder
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

theorem ideal_norm_ideal_ne_zero_lem : (Ideal.absNorm w.asIdeal : L) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

theorem ideal_norm_ideal_lt_lem : 0 < placeOrder w (Ideal.absNorm w.asIdeal : L) := by
  have h := (w.valuation_lt_one_iff_mem (K := L) _).2 (Ideal.absNorm_mem w.asIdeal)
  have h' : w.valuation L (Ideal.absNorm w.asIdeal : L) < 1 := by simpa using h
  exact (val_iff_lem_4 w (ideal_norm_ideal_ne_zero_lem w)).1 h'

end WittSubspaceNs1140

section WittSubspaceWeightNs2
variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
  {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}

theorem val_iff_lem_188 (h : IsAbovePlace w w') (c : L) :
    w'.valuation L' (algebraMap L L' c) ≤ 1 ↔ w.valuation L c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : algebraMap L L' c ≠ 0 := (map_ne_zero _).2 hc
  have key := h c⁻¹
  rw [map_inv₀, val_iff_lem_4 _ (inv_ne_zero hc'), val_iff_lem_4 _ (inv_ne_zero hc),
    abelian_heights_eq_lem_2658, abelian_heights_eq_lem_2658] at key
  rw [val_iff_lem_10 _ hc', val_iff_lem_10 _ hc]
  constructor
  · intro h1; by_contra h2; push_neg at h2; have := key.2 (by omega); omega
  · intro h1; by_contra h2; push_neg at h2; have := key.1 (by omega); omega

theorem abelian_heights_ne_zero_lem_72 (h : IsAbovePlace w w') :
    ∃ e : ℤ, 0 < e ∧ ∀ y : L, y ≠ 0 → placeOrder w' (algebraMap L L' y) = e * placeOrder w y := by
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have nat_deg_lt_fld_2 : π ≠ 0 := by
    rintro rfl
    simp only [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  have hpo : placeOrder w π = 1 := by
    unfold placeOrder
    rw [hπ]
    rfl
  have hπ' : algebraMap L L' π ≠ 0 := (map_ne_zero _).2 nat_deg_lt_fld_2
  refine ⟨placeOrder w' (algebraMap L L' π), ?_, fun y hy => ?_⟩
  · rw [← val_iff_lem_4 _ hπ', h π, val_iff_lem_4 _ nat_deg_lt_fld_2, hpo]
    exact one_pos
  set k := placeOrder w y
  set u := y * π ^ (-k) with hu
  have hu0 : u ≠ 0 := mul_ne_zero hy (zpow_ne_zero _ nat_deg_lt_fld_2)
  have hpu : placeOrder w u = 0 := by
    rw [hu, abelian_heights_eq_lem_956 _ hy (zpow_ne_zero _ nat_deg_lt_fld_2), ideal_norm_ideal_ne_zero_lem_6, hpo]
    ring
  have hu' : algebraMap L L' u ≠ 0 := (map_ne_zero _).2 hu0
  have h1 := (val_iff_lem_188 h u).2 ((val_iff_lem_10 _ hu0).2 hpu.ge)
  have h2 := (val_iff_lem_188 h u⁻¹).2 ((val_iff_lem_10 _ (inv_ne_zero hu0)).2
    (by rw [abelian_heights_eq_lem_2658, hpu]; rfl))
  rw [val_iff_lem_10 _ hu'] at h1
  rw [map_inv₀, val_iff_lem_10 _ (inv_ne_zero hu'), abelian_heights_eq_lem_2658] at h2
  have h_step_hyp_306 : y = u * π ^ k := by
    rw [hu, mul_assoc, ← zpow_add₀ nat_deg_lt_fld_2, neg_add_cancel, zpow_zero, mul_one]
  rw [h_step_hyp_306, map_mul, map_zpow₀, abelian_heights_eq_lem_956 _ hu' (zpow_ne_zero _ hπ'), ideal_norm_ideal_ne_zero_lem_6,
    mul_comm (placeOrder w' (algebraMap L L' π)) k]
  omega

end WittSubspaceWeightNs2

theorem matrix_det_sum_eq_lem_38 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    (a : Fin n → Fin n → R) (v : Fin n → M) :
    exteriorPower.ιMulti R n (fun j => ∑ k, a j k • v k) = (Matrix.of a).det • exteriorPower.ιMulti R n v := by
  let e := Pi.basisFun R (Fin n)
  let F := (exteriorPower.ιMulti R n (M := M)).compLinearMap (Fintype.linearCombination R v)
  have hF : F = e.det.smulRight (F e) := by
    refine e.ext_alternating fun u hu => ?_
    let σ := Equiv.ofBijective u (Finite.injective_iff_bijective.1 hu)
    have hσ : (fun i => e (u i)) = e ∘ σ := rfl
    rw [hσ, AlternatingMap.smulRight_apply, F.map_perm, e.det.map_perm, e.det_self]
    simp
  have h_eq_hyp_8116 : F e = exteriorPower.ιMulti R n v := by
    simp [F, e, Fintype.linearCombination_apply, Pi.single_apply]
  have := congrArg (fun G => G a) hF
  simp only [AlternatingMap.smulRight_apply, Pi.basisFun_det_apply, h_eq_hyp_8116, e] at this
  rw [← this]
  simp [F, Fintype.linearCombination_apply]

theorem sum_mem_lem_916 {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (O : Set K)
    (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (T : Fin g → K)
    (h_mem_hyp_2074 : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧
      KaehlerDifferential.D L K f = ∑ i, a i • KaehlerDifferential.D L K (T i)) (y : K) :
    ∃ a : Fin g → K, KaehlerDifferential.D L K y = ∑ i, a i • KaehlerDifferential.D L K (T i) := by
  rcases hO y with h | h
  · obtain ⟨a, -, ha⟩ := h_mem_hyp_2074 y h
    exact ⟨a, ha⟩
  · obtain ⟨a, -, ha⟩ := h_mem_hyp_2074 _ h
    refine ⟨fun i => -y ^ 2 * a i, ?_⟩
    have hinv := (KaehlerDifferential.D L K).leibniz_inv y⁻¹
    rw [inv_inv] at hinv
    rw [hinv, ha, Finset.smul_sum]
    simp only [smul_smul]

theorem sum_eq_lem_360 {L₁ K₁ L₄ val_fld_1698 : Type} [Field L₁] [Field K₁] [Field L₄] [Field val_fld_1698]
    [Algebra L₁ K₁] [Algebra L₁ L₄] [Algebra L₄ val_fld_1698] [Algebra K₁ val_fld_1698] [Algebra L₁ val_fld_1698]
    [IsScalarTower L₁ K₁ val_fld_1698] [IsScalarTower L₁ L₄ val_fld_1698] {g : ℕ} (T : Fin g → K₁) (y : K₁) (a : Fin g → K₁)
    (h : KaehlerDifferential.D L₁ K₁ y = ∑ i, a i • KaehlerDifferential.D L₁ K₁ (T i)) :
    KaehlerDifferential.D L₄ val_fld_1698 (algebraMap K₁ val_fld_1698 y) =
      ∑ i, algebraMap K₁ val_fld_1698 (a i) • KaehlerDifferential.D L₄ val_fld_1698 (algebraMap K₁ val_fld_1698 (T i)) := by
  have := congrArg (KaehlerDifferential.map L₁ L₄ K₁ val_fld_1698) h
  rw [KaehlerDifferential.map_D, map_sum] at this
  simp only [map_smul, KaehlerDifferential.map_D] at this
  rw [this]
  exact Finset.sum_congr rfl fun i _ => (algebraMap_smul val_fld_1698 (a i) _).symm

theorem abelian_heights_eq_lem_926 : IsPrimeSpectrumIdealSuppLePred := by
  intro g L K _ _ _ _ m ℓ hfin hle
  classical
  set s := hfin.toFinset
  have hs : ∀ w ∉ s, ℓ w = 0 := fun w hw => by simpa [s] using hw
  rw [finsum_eq_sum ℓ hfin]
  have e₁ : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max x 0) := fun x => by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  set P := ∑ w ∈ s, max (ℓ w) 0
  set Q := ∑ w ∈ s, max (-ℓ w) 0
  have hP0 : 0 ≤ P := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have h_ne_zero_hyp_604 : 0 ≤ Q := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hpos : ENNReal.ofReal P ≤ ∑' w, (m.PrimeSpectrumInjPrimeSpectrumStruct w).toENNReal := by
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => le_max_right _ _]
    refine le_trans (Finset.sum_le_sum fun w _ => ?_) (ENNReal.sum_le_tsum s)
    rw [← e₁, ← EReal.real_coe_toENNReal]
    exact EReal.toENNReal_le_toENNReal (hle w)
  have hneg : ∑' w, (-m.PrimeSpectrumInjPrimeSpectrumStruct w).toENNReal ≤ ENNReal.ofReal Q := by
    rw [ENNReal.ofReal_sum_of_nonneg fun w _ => le_max_right _ _]
    calc ∑' w, (-m.PrimeSpectrumInjPrimeSpectrumStruct w).toENNReal ≤ ∑' w, ENNReal.ofReal (-ℓ w) := ENNReal.tsum_le_tsum fun w => by
          rw [← EReal.real_coe_toENNReal, EReal.coe_neg]
          exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (hle w))
      _ = ∑ w ∈ s, ENNReal.ofReal (-ℓ w) := tsum_eq_sum fun w hw => by
          rw [hs w hw, neg_zero, ENNReal.ofReal_zero]
      _ = _ := Finset.sum_congr rfl fun w _ => e₁ _
  unfold AbelianHeightsNs168.primeSpectrumSumDef
  calc ((∑ w ∈ s, ℓ w : ℝ) : EReal) = (ENNReal.ofReal P : EReal) - (ENNReal.ofReal Q : EReal) := by
        rw [EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hP0, max_eq_left h_ne_zero_hyp_604,
          ← EReal.coe_sub, ← Finset.sum_sub_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun w _ => (max_zero_sub_max_neg_zero_eq_self (ℓ w)).symm)
    _ ≤ _ := EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 hpos)
        (EReal.coe_ennreal_le_coe_ennreal_iff.2 hneg)

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs2892
