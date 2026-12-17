module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix35

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 UpperHalfPlane Matrix CongruenceSubgroup Function Filter
open scoped MatrixGroups ModularForm Manifold

namespace AuxNs1577

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_matrix_zmod_lem_83 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (h g : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : aux_sym_9481 ρ h (aux_sym_9481 ρ g φ) = aux_sym_9481 ρ (h * g) φ := by
  funext x
  simp only [aux_sym_9481, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [map_mul, Matrix.mul_apply, Fintype.prod_sum, ← Finset.prod_mul_distrib]

theorem eq_of_zmod_complex_lem_10 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    aux_sym_9481 ρ g (fun y => φ y * c) x = aux_sym_9481 ρ g φ x * c := by
  simp only [aux_sym_9481, Finset.sum_mul, mul_assoc]

theorem sum_eq_of_matrix_zmod_lem_3 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    matrixZmodComplexDef_8 ρ J φ x = ∑ g ∈ matrixZmodFinsetDef_7 J, aux_sym_9481 ρ g φ x := by
  simp [matrixZmodComplexDef_8, Finset.sum_apply]

def AuxNs4975 (p : ℕ) [Fact p.Prime] (f : ℍ → ℂ) : Prop :=
  AnalyticAt ℂ (cuspFunction p f) 0 ∧ IsBoundedAtImInfty f ∧
    ∀ m, (qExpansion p f).coeff m ∈ aux_sym_540 p

theorem of_complex_lem_443 {f : ℍ → ℂ} (c : ℕ → ℂ) (hc : ∀ m, c m ∈ aux_sym_540 p)
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hs : ∀ τ : ℍ, HasSum (fun m => c m * Periodic.qParam p τ ^ m) (f τ)) :
    AuxNs4975 p f := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hs' : ∀ τ : ℍ, HasSum (fun m => c m • Periodic.qParam p τ ^ m) (f τ) := by
    simpa [smul_eq_mul] using hs
  have hper : Periodic (f ∘ ofComplex) p := periodic_comp_ofComplex fun τ => by
    have hq : Periodic.qParam p ↑((p : ℝ) +ᵥ τ) = Periodic.qParam p τ := by
      have hp' : ((p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      rw [coe_vadd]
      simp only [Periodic.qParam]
      rw [mul_add, add_div, Complex.exp_add, mul_div_assoc (2 * ↑Real.pi * Complex.I) ((p : ℝ) : ℂ),
        div_self hp', mul_one, Complex.exp_two_pi_mul_I, one_mul]
    exact (hs ((p : ℝ) +ᵥ τ)).unique (by rw [hq]; exact hs τ)
  have hbdd := isBoundedAtImInfty_of_hasSum_qExpansion hp hs'
  have han := analyticAt_cuspFunction_zero hp hper hf hbdd
  refine ⟨han, hbdd, fun m => ?_⟩
  have h1 := (hasFPowerSeriesOnBall_cuspFunction hp han hs').hasFPowerSeriesAt
  have h2 : HasFPowerSeriesAt (cuspFunction p f)
      (FormalMultilinearSeries.ofScalars ℂ fun m => (qExpansion p f).coeff m) 0 := by
    simpa [qExpansion_coeff, div_eq_mul_inv, mul_comm] using han.hasFPowerSeriesAt
  have h3 := congr_arg (FormalMultilinearSeries.coeff · m) (h1.eq_formalMultilinearSeries h2)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h3
  rw [← h3]
  exact hc m

theorem AuxNs4975.mul {f g : ℍ → ℂ} (hf : AuxNs4975 p f) (hg : AuxNs4975 p g) :
    AuxNs4975 p (f * g) := by
  refine ⟨?_, Filter.BoundedAtFilter.mul hf.2.1 hg.2.1, fun m => ?_⟩
  · rw [cuspFunction_mul hf.1.continuousAt hg.1.continuousAt]
    exact hf.1.mul hg.1
  · rw [qExpansion_mul hf.1 hg.1, PowerSeries.coeff_mul]
    exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hf.2.2 _) (hg.2.2 _)

theorem AuxNs4975.add {f g : ℍ → ℂ} (hf : AuxNs4975 p f) (hg : AuxNs4975 p g) :
    AuxNs4975 p (f + g) := by
  refine ⟨?_, Filter.BoundedAtFilter.add hf.2.1 hg.2.1, fun m => ?_⟩
  · rw [cuspFunction_add hf.1.continuousAt hg.1.continuousAt]
    exact hf.1.add hg.1
  · rw [qExpansion_add hf.1 hg.1, map_add]
    exact Subring.add_mem _ (hf.2.2 _) (hg.2.2 _)

theorem AuxNs4975.smul {f : ℍ → ℂ} (hf : AuxNs4975 p f) {c : ℂ}
    (hc : c ∈ aux_sym_540 p) : AuxNs4975 p (c • f) := by
  refine ⟨?_, Filter.BoundedAtFilter.smul c hf.2.1, fun m => ?_⟩
  · rw [cuspFunction_smul hf.1.continuousAt]
    exact hf.1.const_smul
  · rw [qExpansion_smul hf.1, PowerSeries.coeff_smul, smul_eq_mul]
    exact Subring.mul_mem _ hc (hf.2.2 _)

theorem aux_lem_22111 : AuxNs4975 p 0 :=
  of_complex_lem_443 0 (fun _ => Subring.zero_mem _)
    (mdifferentiable_const : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun _ : ℍ => (0 : ℂ)) fun _ => by simp [hasSum_zero]

theorem AuxNs4975.pow {f : ℍ → ℂ} (hf : AuxNs4975 p f) (m : ℕ) :
    AuxNs4975 p (f ^ (m + 1)) := by
  induction m with
  | zero => simpa using hf
  | succ m ih => rw [_root_.pow_succ]; exact ih.mul hf

theorem sum_mem_of_complex_finset_lem_19 {ι : Type} (s : Finset ι) (f : ι → ℍ → ℂ)
    (hf : ∀ i ∈ s, AuxNs4975 p (f i)) : AuxNs4975 p (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) aux_lem_22111 hf

theorem complex_lem_378 {f g : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g) : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f * g) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at *
  exact hf.mul hg

theorem complex_sum_mem_of_finset_lem_3 {ι : Type} (s : Finset ι) (c : ι → ℂ) (f : ι → ℍ → ℂ)
    (hf : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f i)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (∑ i ∈ s, c i • f i) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have h := fun i => (UpperHalfPlane.mdifferentiable_iff.mp (hf i)).const_smul (c i)
  convert DifferentiableOn.sum (u := s) fun i _ => h i using 1
  funext w
  simp [Finset.sum_apply]

theorem complex_lem_95 {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (m : ℕ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f ^ m) := by
  rw [UpperHalfPlane.mdifferentiable_iff] at *
  exact hf.pow m

omit [Fact p.Prime] in
theorem aux_lem_11979 {n s k : ℕ} (hT : auxDef_9115 p n s k) : 24 * k = 36 + 12 * s := by
  rcases hT.2.2 with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> norm_num

theorem eq_of_complex_lem_542 (τ : ℂ) : Periodic.qParam (24 * p) τ ^ 24 = Periodic.qParam p τ := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Periodic.qParam]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem aux_eq_lem_1401 (γ : SL(2, ℤ)) (τ : ℍ) :
    ModularForm.eta ↑(γ • τ) ^ 24 = denom γ τ ^ 12 * ModularForm.eta ↑τ ^ 24 := by
  have h := congrFun (CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩) τ
  have h' : ModularForm.discriminant (γ • τ) * denom γ τ ^ (-12 : ℤ) = ModularForm.discriminant τ := by
    rw [← ModularForm.SL_slash_apply]
    exact h
  simp only [ModularForm.discriminant] at h'
  have hd : denom γ τ ≠ 0 := denom_ne_zero γ τ
  rw [_root_.zpow_neg, show ((12 : ℤ)) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast] at h'
  field_simp at h'
  linear_combination h'

end AuxNs1577

open AuxNs1577 in
theorem aux_lem_25036 : AuxNs1577 := by
  intro h_step_9608 h_step_14757 p n s k _ κ ρ J x h_step_44895 hT hS hW
  obtain ⟨h_step_14951, aux_sym_4200⟩ := h_step_9608 p n s k κ ρ h_step_44895 hT hS hW
  choose f hf _ _ _ using h_step_14757 p n s k κ ρ h_step_44895 hT hS hW
  choose a b hab _ using aux_sym_4200
  obtain ⟨c, hc⟩ : ∃ c : SL(2, ℤ) → (Fin 3 → ZMod p) → ℂ, ∀ γ z, c γ z =
      ∑ h ∈ matrixZmodFinsetDef_7 J,
        ∏ i, ρ (h * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (x i) (z i) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : (Fin 3 → ZMod p) → ℍ → ℂ, ∀ z τ,
      B z τ = aux_sym_5297 κ τ z / Periodic.qParam (24 * p) τ ^ n := ⟨_, fun _ _ => rfl⟩
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ℍ → ℂ, ∀ τ,
      g₀ τ = (p : ℂ) ^ 144 * matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ τ) x ^ 24 := ⟨_, fun _ => rfl⟩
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
    have hC : matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
        (∑ z, c γ z * aux_sym_5297 κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k := by
      have L : matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s =
          matrixZmodComplexDef_8 ρ J (aux_sym_4133 κ s (γ • τ)) x := by
        rw [sum_eq_of_matrix_zmod_lem_3, sum_eq_of_matrix_zmod_lem_3, Finset.sum_mul]
        exact Finset.sum_congr rfl fun h _ => (eq_of_zmod_complex_lem_10 ρ h _ _ x).symm
      rw [L, aux_sym_7047, sum_eq_of_matrix_zmod_lem_3]
      simp_rw [eq_of_zmod_complex_lem_10, eq_of_matrix_zmod_lem_83]
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      congr 2
      simp only [aux_sym_9481, hc, Finset.sum_mul]
      exact Finset.sum_comm
    have hΔ := aux_eq_lem_1401 γ τ
    have hw := aux_lem_11979 hT
    have key : matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ (γ • τ)) x ^ 24 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) =
        (∑ z, c γ z * aux_sym_5297 κ τ z) ^ 24 * denom γ τ ^ 36 *
        (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s)) := by
      calc matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ (12 * s) * ModularForm.eta τ ^ (24 * s))
          = matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ (γ • τ)) x ^ 24 *
            (denom γ τ ^ 12 * ModularForm.eta τ ^ 24) ^ s := by ring
        _ = matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ (γ • τ)) x ^ 24 * (ModularForm.eta ↑(γ • τ) ^ 24) ^ s := by
          rw [hΔ]
        _ = (matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ (γ • τ)) x * ModularForm.eta ↑(γ • τ) ^ s) ^ 24 := by ring
        _ = ((∑ z, c γ z * aux_sym_5297 κ τ z) * ModularForm.eta τ ^ s * denom γ τ ^ k) ^ 24 := by
          rw [hC]
        _ = (∑ z, c γ z * aux_sym_5297 κ τ z) ^ 24 * ModularForm.eta τ ^ (24 * s) *
            denom γ τ ^ (24 * k) := by ring
        _ = _ := by rw [hw]; ring
    have h_step_43846 := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ (hη τ))) key
    rw [h_step_43846, _root_.zpow_neg, zpow_natCast]
    field_simp
  have h_step_39646 : ∀ τ, matrixZmodComplexDef_8 ρ J (aux_sym_5297 κ τ) x = ∑ z, c 1 z * aux_sym_5297 κ τ z := by
    intro τ
    rw [sum_eq_of_matrix_zmod_lem_3]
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
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul], ← Finset.prod_mul_distrib]
    exact Subring.prod_mem _ fun i _ => hW.2.1 _ _ _
  have h_step_38344 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ : ℍ => Periodic.qParam p τ ^ n) := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    exact (((Periodic.differentiable_qParam (h := (p : ℝ))).pow n).differentiableOn).congr fun w hw => by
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
