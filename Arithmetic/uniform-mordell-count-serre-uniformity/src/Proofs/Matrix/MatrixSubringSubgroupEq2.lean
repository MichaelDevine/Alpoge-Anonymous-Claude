module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix39
public import Proofs.PowerSeries.PowerSeriesMatrixSubringEq

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 UpperHalfPlane Matrix CongruenceSubgroup Function Filter
open scoped MatrixGroups ModularForm Manifold

private theorem sum_eq_of_matrix_zmod_lem_10 {p : ℕ} [Fact p.Prime]
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    matrixZmodPrimeDef_4 ρ S φ x = ∑ g ∈ S, aux_sym_9481 ρ g φ x := by
  simp [matrixZmodPrimeDef_4, Finset.sum_apply]

open AuxNs1577 in
theorem aux_lem_15001 : auxDef_14282 := by
  intro h_step_9608 h_step_14757 p n s k _ κ ρ S x h_step_44895 hT hS hW
  obtain ⟨h_step_14951, aux_sym_4200⟩ := h_step_9608 p n s k κ ρ h_step_44895 hT hS hW
  choose f hf _ _ _ using h_step_14757 p n s k κ ρ h_step_44895 hT hS hW
  choose a b hab _ using aux_sym_4200
  obtain ⟨c, hc⟩ : ∃ c : SL(2, ℤ) → (Fin 3 → ZMod p) → ℂ, ∀ γ z, c γ z =
      ∑ h ∈ S,
        ∏ i, ρ (h * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (z i) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin 3 → ZMod p) → ℍ → ℂ, ∀ z τ,
      B z τ = aux_sym_5297 κ τ z / Periodic.qParam (24 * p) τ ^ n := ⟨_, fun _ _ => rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℍ → ℂ, ∀ τ,
      g₀ τ = (p : ℂ) ^ 144 * matrixZmodPrimeDef_4 ρ S (aux_sym_5297 κ τ) x ^ 24 := ⟨_, fun _ => rfl⟩
  have hη : ∀ τ : ℍ, ModularForm.eta τ ≠ 0 := fun τ => ModularForm.eta_ne_zero τ.2
  have h_step_2286 : ∀ (γ : SL(2, ℤ)) (τ : ℍ), (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) τ =
      (p : ℂ) ^ 144 * (∑ z, c γ z * aux_sym_5297 κ τ z) ^ 24 := by
    intro γ τ
    rw [ModularForm.SL_slash_apply, hg₀]
    have hd : denom γ τ ≠ 0 := denom_ne_zero γ τ
    have aux_sym_7047 : aux_sym_4133 κ s (γ • τ) = fun y => aux_sym_9481 ρ
        (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
        (fun y => aux_sym_5297 κ τ y * ModularForm.eta τ ^ s) y * denom γ τ ^ k := by
      funext y
      have h := h_step_14951 γ τ y
      rw [ModularForm.SL_slash_apply] at h
      rw [show (fun y => aux_sym_5297 κ τ y * ModularForm.eta τ ^ s) = aux_sym_4133 κ s τ from rfl, ← h,
        _root_.zpow_neg, zpow_natCast]
      field_simp
    have hC : matrixZmodPrimeDef_4 ρ S (aux_sym_5297 κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
        (∑ z, c γ z * aux_sym_5297 κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k := by
      have L : matrixZmodPrimeDef_4 ρ S (aux_sym_5297 κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
          matrixZmodPrimeDef_4 ρ S (aux_sym_4133 κ s (γ • τ)) x := by
        rw [sum_eq_of_matrix_zmod_lem_10, sum_eq_of_matrix_zmod_lem_10, Finset.sum_mul]
        exact Finset.sum_congr rfl fun h _ => (eq_of_zmod_complex_lem_10 ρ h _ _ x).symm
      rw [L, aux_sym_7047, sum_eq_of_matrix_zmod_lem_10]
      simp_rw [eq_of_zmod_complex_lem_10, eq_of_matrix_zmod_lem_83]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      simp only [aux_sym_9481, hc, Finset.sum_mul]
      exact Finset.sum_comm
    have hΔ := aux_eq_lem_1401 γ τ
    have hw := aux_lem_11979 hT
    have key : matrixZmodPrimeDef_4 ρ S (aux_sym_5297 κ (γ • τ)) x ^ 24 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) =
        (∑ z, c γ z * aux_sym_5297 κ τ z) ^ 24 * denom γ τ ^ 36 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) := by
      calc matrixZmodPrimeDef_4 ρ S (aux_sym_5297 κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s))
          = matrixZmodPrimeDef_4 ρ S (aux_sym_5297 κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ 12 * ModularForm.eta τ ^ 24) ^ s := by ring
        _ = matrixZmodPrimeDef_4 ρ S (aux_sym_5297 κ (γ • τ)) x ^ 24 * (ModularForm.eta ↑(γ • τ) ^ 24) ^ s := by
          rw [hΔ]
        _ = (matrixZmodPrimeDef_4 ρ S (aux_sym_5297 κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s) ^ 24 := by ring
        _ = ((∑ z, c γ z * aux_sym_5297 κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k) ^ 24 := by
          rw [hC]
        _ = (∑ z, c γ z * aux_sym_5297 κ τ z) ^ 24 * ModularForm.eta τ ^ (24 * s) *
            denom γ τ ^ (24 * k) := by ring
        _ = _ := by rw [hw]; ring
    have h_step_43846 := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ (hη τ))) key
    rw [h_step_43846, _root_.zpow_neg, zpow_natCast]
    field_simp
  have h_step_39646 : ∀ τ, matrixZmodPrimeDef_4 ρ S (aux_sym_5297 κ τ) x = ∑ z, c 1 z * aux_sym_5297 κ τ z := by
    intro τ
    rw [sum_eq_of_matrix_zmod_lem_10]
    simp only [hc, map_one, mul_one, aux_sym_9481, Finset.sum_mul]
    exact Finset.sum_comm
  have h_step_47227 : ∀ (γ : SL(2, ℤ)) (τ : ℍ), (p : ℂ) ^ 144 * (∑ z, c γ z * aux_sym_5297 κ τ z) ^ 24 =
      Periodic.qParam p τ ^ n * (∑ z, ((p : ℂ) ^ 6 * c γ z) * B z τ) ^ 24 := by
    intro γ τ
    have hq : Periodic.qParam (24 * p) τ ≠ 0 := Periodic.qParam_ne_zero _
    have h2 : ∑ z, c γ z * aux_sym_5297 κ τ z =
        Periodic.qParam (24 * p) τ ^ n * ∑ z, c γ z * B z τ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [hB]
      field_simp
    have h3 : ∑ z, ((p : ℂ) ^ 6 * c γ z) * B z τ = (p : ℂ) ^ 6 * ∑ z, c γ z * B z τ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [h2, h3, ← eq_of_complex_lem_542]
    ring
  have h_step_55675 : ∀ γ : SL(2, ℤ), (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) =
      (fun τ : ℍ => Periodic.qParam p τ ^ n) * (∑ z, ((p : ℂ) ^ 6 * c γ z) • B z) ^ 24 := by
    intro γ
    funext τ
    rw [h_step_2286, h_step_47227]
    simp only [Pi.mul_apply, Pi.pow_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hcR : ∀ γ z, (p : ℂ) ^ 6 * c γ z ∈ aux_sym_540 p := by
    intro γ z
    rw [hc, Finset.mul_sum]
    refine Subring.sum_mem _ fun h _ => ?_
    rw [show (p : ℂ) ^ 6 = ∏ _i : Fin 3, (p : ℂ) ^ 2 by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul],
      ← Finset.prod_mul_distrib]
    exact Subring.prod_mem _ fun i _ => hW.2.1 _ _ _
  have h_step_38344 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => Periodic.qParam p τ ^ n) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (((Periodic.differentiable_qParam (h := (p : ℝ))).pow n).differentiableOn).congr
      fun w hw => by
      simp [ofComplex_apply_of_im_pos hw]
  have h_step_42145 : ∀ z, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (B z) := by
    intro z
    rw [UpperHalfPlane.mdifferentiable_iff]
    have h1 := UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo (f z))
    have h2 : DifferentiableOn ℂ (fun w => ModularForm.eta w ^ s * Periodic.qParam (24 * p) w ^ n)
        {w : ℂ | 0 < w.im} := fun w hw =>
      (((ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hw).pow s).mul
        ((Periodic.differentiable_qParam w).pow n)).differentiableWithinAt
    refine (h1.div h2 fun w hw => mul_ne_zero (pow_ne_zero _ (ModularForm.eta_ne_zero hw))
      (pow_ne_zero _ (Periodic.qParam_ne_zero _))).congr fun w hw => ?_
    have e1 := ModularForm.eta_ne_zero hw
    have e2 : Periodic.qParam (24 * p) w ≠ 0 := Periodic.qParam_ne_zero _
    simp only [Pi.div_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw, hB, hf, aux_sym_4133]
    field_simp
  have hint : ∀ γ : SL(2, ℤ), AuxNs4975 p (g₀ ∣[((12 * 3 : ℕ) : ℤ)] γ) := by
    intro γ
    rw [h_step_55675 γ]
    have hq : AuxNs4975 p (fun τ : ℍ => Periodic.qParam p τ ^ n) :=
      of_complex_lem_443 (fun m => if m = n then 1 else 0)
        (fun m => by split_ifs; exacts [Subring.one_mem _, Subring.zero_mem _]) h_step_38344 fun τ => by
          convert hasSum_ite_eq n (Periodic.qParam p τ ^ n) using 1
          funext m
          split_ifs with h <;> simp [h]
    have hBint : ∀ z, AuxNs4975 p (B z) := fun z =>
      of_complex_lem_443 (fun m => (b z m : ℂ)) (fun m => intCast_mem _ _) (h_step_42145 z)
        fun τ => by rw [hB]; exact (hab z τ).2
    exact hq.mul ((sum_mem_of_complex_finset_lem_19 _ _ fun z _ => (hBint z).smul (hcR γ z)).pow 23)
  have h_step_23904 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g₀ := by
    have e : g₀ = (fun τ : ℍ => Periodic.qParam p τ ^ n) *
        (∑ z, ((p : ℂ) ^ 6 * c 1 z) • B z) ^ 24 := by
      rw [← h_step_55675 1]
      funext τ
      rw [h_step_2286, hg₀, h_step_39646]
    rw [e]
    exact complex_lem_378 h_step_38344 (complex_lem_95 (complex_sum_mem_of_finset_lem_3 _ _ _ h_step_42145) 24)
  refine ⟨{ toFun := g₀
            slash_action_eq' := ?_
            holo' := h_step_23904
            bdd_at_cusps' := fun hc' => ?_ }, hg₀, fun γ i => (hint γ).2.2 i⟩
  · intro A hA
    obtain ⟨γ, hγ, rfl⟩ := hA
    have hγ' : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ = 1 := Gamma_mem'.mp hγ
    funext τ
    have e := h_step_2286 γ τ
    rw [ModularForm.SL_slash] at e
    refine e.trans ?_
    rw [hg₀, h_step_39646]
    simp only [hc, hγ', map_one]
  · rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc'
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc']
    exact fun γ _ => (hint γ).2.1

end aux_sym_5167.AuxNs105.aux_sym_66
