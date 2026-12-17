module

public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq23
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldLt4
public import Proofs.Galois.GaloisNumberFieldPlaceNeZero4
public import Proofs.Galois.GaloisIntermediateFieldNumberField47
public import Proofs.Galois.GaloisNumberFieldIdealLe6
public import Proofs.NumberField.NumberFieldIdealComplexLe

@[expose] public section

namespace aux_sym_10207.AuxNs6470.GaloisNumberFieldNs110

open NumberField Complex

theorem complex_norm_eq_lem_53 {H : Type*} [Group H] [Finite H] (ψ : H →* ℂˣ) (h : H) :
    ‖(ψ h : ℂ)‖ = 1 := by
  have h1 : (ψ h : ℂ) ^ orderOf h = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have h2 : ‖(ψ h : ℂ)‖ ^ orderOf h = 1 := by rw [← norm_pow, h1, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (orderOf_pos h).ne').1 h2

theorem aux_lem_27889 (H : Type*) [Group H] [Finite H] : Finite (H →* ℂˣ) := by
  have : NeZero (Nat.card H) := ⟨Nat.card_pos.ne'⟩
  let S := rootsOfUnity (Nat.card H) ℂ
  have : Finite (H →* S) := .of_injective _ DFunLike.coe_injective
  refine .of_surjective S.subtype.comp fun f => ?_
  have hS (a : H) : f a ∈ S := by
    rw [_root_.mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]
  exact ⟨.codRestrict f S hS, MonoidHom.ext fun _ => by simp⟩

@[instance_reducible]
noncomputable def subgroupDef_15 (G : Type*) [Group G] [Finite G] : Fintype (Subgroup G) :=
  haveI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  Fintype.ofFinite _

@[instance_reducible]
noncomputable def complexDef_446 (H : Type*) [Group H] [Finite H] : Fintype (H →* ℂˣ) :=
  haveI := aux_lem_27889 H
  Fintype.ofFinite _

attribute [local instance] subgroupDef_15 complexDef_446

section auxDef_10506

variable {G : Type*} [Group G] [Fintype G]

open scoped Classical in
noncomputable def subgroupComplexCardDef_2 (σ : G) (k : Σ H : Subgroup G, (H →* ℂˣ)) : ℂ :=
  if h : σ ∈ k.1 ∧ k.1 = Subgroup.zpowers σ then
    starRingEnd ℂ (k.2 ⟨σ, h.1⟩ : ℂ) / (Fintype.card G : ℂ) else 0

theorem complex_eq_of_subgroup_lem_3 (σ : G) (k : Σ H : Subgroup G, (H →* ℂˣ)) :
    subgroupComplexCardDef_2 σ⁻¹ k = starRingEnd ℂ (subgroupComplexCardDef_2 σ k) := by
  obtain ⟨H, ψ⟩ := k
  by_cases h : σ ∈ H ∧ H = Subgroup.zpowers σ
  · have h' : σ⁻¹ ∈ H ∧ H = Subgroup.zpowers σ⁻¹ :=
      ⟨H.inv_mem h.1, h.2.trans Subgroup.zpowers_inv.symm⟩
    have he : (⟨σ⁻¹, h'.1⟩ : H) = (⟨σ, h.1⟩ : H)⁻¹ := rfl
    dsimp only [subgroupComplexCardDef_2]
    rw [dite_eq_left h, dite_eq_left h', he, map_inv, Units.val_inv_eq_inv_val,
      inv_eq_conj (complex_norm_eq_lem_53 ψ _), map_div₀, map_natCast]
  · have h' : ¬ (σ⁻¹ ∈ H ∧ H = Subgroup.zpowers σ⁻¹) := fun h' =>
      h ⟨by simpa using H.inv_mem h'.1, h'.2.trans Subgroup.zpowers_inv⟩
    dsimp only [subgroupComplexCardDef_2]
    rw [dite_eq_right h, dite_eq_right h', map_zero]

theorem subgroup_complex_eq_lem (σ : G) (g : (Σ H : Subgroup G, (H →* ℂˣ)) → ℂ) :
    ∑ k, subgroupComplexCardDef_2 σ k * g k = ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) / (Fintype.card G : ℂ) * g ⟨_, ψ⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (Subgroup.zpowers σ)]
  · refine Finset.sum_congr rfl fun ψ _ => ?_
    dsimp only [subgroupComplexCardDef_2]
    rw [dite_eq_left ⟨Subgroup.mem_zpowers σ, rfl⟩]
  · intro H _ hH
    refine Finset.sum_eq_zero fun ψ _ => ?_
    dsimp only [subgroupComplexCardDef_2]
    rw [dite_eq_right fun h => hH h.2, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem subgroup_complex_eq_lem_5 (σ : G) :
    ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * (complexDef_449 ψ : ℂ) = 1 := by
  rw [Finset.sum_eq_single 1]
  · simp [complexDef_449]
  · intro ψ _ h
    simp [complexDef_449, h]
  · intro h
    exact absurd (Finset.mem_univ _) h

end auxDef_10506

theorem subgroup_complex_eq_lem_2 {G : Type} [Group G] [Fintype G] (aux_sym_8237 : subgroupComplexCardDef) (hMI : subgroupComplexCardDef_3)
    (σ : G) (D : G → ℂ) (hD : ∀ x, D (x * σ * x⁻¹) = D σ) :
    ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      ∑ g, subgroupComplexDef_12 (Subgroup.zpowers σ) ψ g * D g = (Fintype.card G : ℂ) * D σ := by
  have hN : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have h1 : ∀ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * subgroupComplexDef_12 (Subgroup.zpowers σ) ψ g) * D g =
      (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
      starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * subgroupComplexDef_12 (Subgroup.zpowers σ) ψ g) * D σ := by
    intro g
    have hW := aux_sym_8237 G σ g
    rw [finsum_eq_sum_of_fintype] at hW
    rw [hW]
    split_ifs with h
    · obtain ⟨x, hx⟩ := isConj_iff.1 h
      rw [← hx, hD]
    · rw [zero_mul, zero_mul]
  have hsplit : ∀ ψ : Subgroup.zpowers σ →* ℂˣ, ∑ g, subgroupComplexDef_12 (Subgroup.zpowers σ) ψ g =
      (Nat.card G : ℂ) * ((Nat.card G : ℂ)⁻¹ * ∑ g, subgroupComplexDef_12 (Subgroup.zpowers σ) ψ g) := fun ψ => by
    rw [← mul_assoc, mul_inv_cancel₀ hN, one_mul]
  have hsum : ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
      ∑ g, subgroupComplexDef_12 (Subgroup.zpowers σ) ψ g = (Fintype.card G : ℂ) := by
    rw [Finset.sum_eq_single 1]
    · rw [hsplit 1, hMI G, ite_eq_left rfl]
      simp [Nat.card_eq_fintype_card]
    · intro ψ _ h
      rw [hsplit ψ, hMI G, ite_eq_right h, mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc ∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
        ∑ g, subgroupComplexDef_12 (Subgroup.zpowers σ) ψ g * D g
      = ∑ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          subgroupComplexDef_12 (Subgroup.zpowers σ) ψ g) * D g := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc]
    _ = ∑ g, (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          subgroupComplexDef_12 (Subgroup.zpowers σ) ψ g) * D σ := Finset.sum_congr rfl fun g _ => h1 g
    _ = (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
          ∑ g, subgroupComplexDef_12 (Subgroup.zpowers σ) ψ g) * D σ := by
        rw [← Finset.sum_mul, Finset.sum_comm]
        simp only [Finset.mul_sum]
    _ = (Fintype.card G : ℂ) * D σ := by rw [hsum]

theorem eq_zero_of_complex_lem_34 {H : Type*} [Group H] (ψ : H →* ℂˣ) : complexDef_449 ψ = 0 ∨ complexDef_449 ψ = 1 := by
  unfold complexDef_449
  split_ifs <;> simp

theorem complex_of_deriv_lem_5 {F E L : ℂ → ℂ} {L' s : ℂ} {t : ℕ} (ht : t = 0 ∨ t = 1) (hs : 1 < s.re)
    (hL : HasDerivAt L L' s) (hE : DifferentiableAt ℂ E s) (h_step_4308 : E s ≠ 0)
    (hF : ∀ z : ℂ, 1 < z.re → F z = (z - 1) ^ t * Complex.exp (L z)) :
    deriv (fun z => F z * E z) s / (F s * E s) = (t : ℂ) / (s - 1) + L' + deriv E s / E s := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hX : Complex.exp (L s) ≠ 0 := Complex.exp_ne_zero _
  have hU : (fun z => F z * E z) =ᶠ[nhds s]
      fun z => (z - 1) ^ t * Complex.exp (L z) * E z := by
    have : ∀ᶠ z in nhds s, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs
    filter_upwards [this] with z hz
    rw [hF z hz]
  have hd := ((((hasDerivAt_id s).sub_const 1).pow t).mul hL.cexp).mul hE.hasDerivAt
  rw [(hd.congr_of_eventuallyEq hU).deriv, hF s hs]
  simp only [Pi.pow_apply, Pi.mul_apply, id]
  rcases ht with rfl | rfl
  · simp only [pow_zero, Nat.cast_zero, zero_mul, zero_add, one_mul, zero_div]
    field_simp
  · simp only [pow_one, Nat.cast_one, one_mul, mul_one, Nat.sub_self, pow_zero]
    field_simp

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem aux_lem_26097 (φ : M →+* ℂ) : ∃ τ : Gal(M/ℚ), ComplexEmbedding.IsConj φ τ := by
  by_cases h : ComplexEmbedding.IsReal φ
  · exact ⟨1, ComplexEmbedding.isConj_one_iff.2 h⟩
  · refine InfinitePlace.exists_isConj_of_isRamified (k := ℚ) ?_
    rw [InfinitePlace.isRamified_iff]
    exact ⟨InfinitePlace.isComplex_mk_iff.2 h,
      InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (Subsingleton.elim _ _))⟩

end aux_sym_10207.AuxNs6470.GaloisNumberFieldNs110

namespace aux_sym_10207.AuxNs6470

open NumberField Complex GaloisNumberFieldNs110

attribute [local instance] GaloisNumberFieldNs110.subgroupDef_15 GaloisNumberFieldNs110.complexDef_446

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem aux_nonempty_lem_9 (hH : numberFieldComplexDerivDef_4) (hR : galoisNumberFieldPlaceDef) (aux_sym_5944 : numberFieldComplexDerivDef)
    (h_step_2868 : aux_sym_9833.numberFieldDef_166) (h_step_32314 : auxDef_14089) (aux_sym_8237 : subgroupComplexCardDef) (hMI : subgroupComplexCardDef_3) :
    Nonempty (AuxNs208 (aux_sym_9833.idealAlgHomPrimeDef M)) := by
  choose F h_step_55963 h_step_46593 aux_sym_10302 aux_sym_1728 h_step_9688 using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    complex_deriv_le_of_subgroup_lem hH hR k.1 k.2
  choose E hE using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    AuxNs135.complex_deriv_ne_zero_of_subgroup_lem hR k.1 k.2
  choose h_step_24047 h_step_4308 h_step_46348 h_step_16979 h_step_47734 using hE
  choose aux_sym_1549 h_step_8288 using h_step_46348
  choose aux_sym_9789 h_step_34580 h_step_17258 using h_step_16979
  choose aux_sym_5538 aux_sym_7773 using fun k : Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ) =>
    AuxNs135.complex_norm_le_lem_67 (subgroupComplexDef_12 k.1 k.2)
  obtain ⟨φ⟩ := (inferInstance : Nonempty (M →+* ℂ))
  obtain ⟨τ, hτ⟩ := aux_lem_26097 φ
  have aux_sym_8976 : ∀ k (t : ℝ), Real.exp (-aux_sym_5538 k) * aux_sym_9789 k ≤ ‖F k (2 + t * I) * E k (2 + t * I)‖ := by
    intro k t
    have aux_sym_8919 : (2 + t * I : ℂ).re = 2 := by simp
    rw [norm_mul, h_step_46593 k _ (by rw [aux_sym_8919]; norm_num), norm_mul, Complex.norm_exp]
    have h1 : 1 ≤ ‖(2 + t * I - 1 : ℂ) ^ complexDef_449 k.2‖ := by
      rw [norm_pow]
      apply one_le_pow₀
      have h := Complex.abs_re_le_norm (2 + t * I - 1 : ℂ)
      have h' : (2 + t * I - 1 : ℂ).re = 1 := by simp; norm_num
      rw [h', abs_one] at h
      exact h
    have h2 : Real.exp (-aux_sym_5538 k) ≤ Real.exp (complexSumDef_24 (subgroupComplexDef_12 k.1 k.2) (2 + t * I)).re := by
      apply Real.exp_le_exp.2
      have := aux_sym_7773 k (2 + t * I) (by rw [aux_sym_8919])
      have := Complex.abs_re_le_norm (complexSumDef_24 (subgroupComplexDef_12 k.1 k.2) (2 + t * I))
      have := neg_abs_le (complexSumDef_24 (subgroupComplexDef_12 k.1 k.2) (2 + t * I)).re
      linarith
    have h3 := h_step_17258 k (2 + t * I) (by rw [aux_sym_8919])
    calc Real.exp (-aux_sym_5538 k) * aux_sym_9789 k
        ≤ (1 * Real.exp (complexSumDef_24 (subgroupComplexDef_12 k.1 k.2) (2 + t * I)).re) * ‖E k (2 + t * I)‖ := by
          rw [one_mul]; exact mul_le_mul h2 h3 (h_step_34580 k).le (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le)
          (norm_nonneg _)
  have h_step_6812 : ∀ k, 0 < Real.exp (-aux_sym_5538 k) * aux_sym_9789 k := fun k => mul_pos (Real.exp_pos _) (h_step_34580 k)
  obtain ⟨C, aux_sym_9176, hCF, h_step_36658⟩ : ∃ C : ℝ, 0 < C ∧ (∀ k, |aux_sym_10302 k| * |aux_sym_1549 k| ≤ C) ∧
      ∀ k, (Real.exp (-aux_sym_5538 k) * aux_sym_9789 k)⁻¹ ≤ C := by
    have hnn : ∀ k, 0 ≤ |aux_sym_10302 k| * |aux_sym_1549 k| + (Real.exp (-aux_sym_5538 k) * aux_sym_9789 k)⁻¹ := fun k =>
      add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.2 (h_step_6812 k).le)
    have h_step_12338 : ∀ k, |aux_sym_10302 k| * |aux_sym_1549 k| + (Real.exp (-aux_sym_5538 k) * aux_sym_9789 k)⁻¹ ≤
        ∑ k, (|aux_sym_10302 k| * |aux_sym_1549 k| + (Real.exp (-aux_sym_5538 k) * aux_sym_9789 k)⁻¹) := fun k =>
      Finset.single_le_sum (f := fun k => |aux_sym_10302 k| * |aux_sym_1549 k| + (Real.exp (-aux_sym_5538 k) * aux_sym_9789 k)⁻¹)
        (fun k _ => hnn k) (Finset.mem_univ k)
    have hS : 0 ≤ ∑ k, (|aux_sym_10302 k| * |aux_sym_1549 k| + (Real.exp (-aux_sym_5538 k) * aux_sym_9789 k)⁻¹) :=
      Finset.sum_nonneg fun k _ => hnn k
    refine ⟨1 + ∑ k, (|aux_sym_10302 k| * |aux_sym_1549 k| + (Real.exp (-aux_sym_5538 k) * aux_sym_9789 k)⁻¹), by linarith,
      fun k => ?_, fun k => ?_⟩
    · have := h_step_12338 k
      have := inv_nonneg.2 (h_step_6812 k).le
      linarith
    · have := h_step_12338 k
      have := mul_nonneg (abs_nonneg (aux_sym_10302 k)) (abs_nonneg (aux_sym_1549 k))
      linarith
  obtain ⟨B, h_step_23733⟩ : ∃ B : ℝ, ∀ k, aux_sym_1728 k ≤ B :=
    ⟨∑ k, |aux_sym_1728 k|, fun k => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |aux_sym_1728 k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k))⟩
  have aux_sym_5417 : ∀ k {s : ℂ}, 1 < s.re → deriv (fun z => F k z * E k z) s / (F k s * E k s) =
      (complexDef_449 k.2 : ℂ) / (s - 1) + deriv (complexSumDef_24 (subgroupComplexDef_12 k.1 k.2)) s + deriv (E k) s / E k s :=
    fun k s hs => complex_of_deriv_lem_5 (eq_zero_of_complex_lem_34 k.2) hs
      (AuxNs135.ideal_complex_lem_8 (subgroupComplexDef_12 k.1 k.2) hs).differentiableAt.hasDerivAt
      ((h_step_24047 k) s) (h_step_4308 k s (by linarith)) (h_step_46593 k)
  exact ⟨{
    idx := Σ H : Subgroup Gal(M/ℚ), (H →* ℂˣ)
    fn := fun k s => F k s * E k s
    coef := subgroupComplexCardDef_2
    C := C
    B := B
    aux_sym_1562 := fun k => (h_step_55963 k).mul (h_step_24047 k)
    fld_1716 := fun k s hs => by
      obtain ⟨a, b, ha, hb, Ξ, h_step_53136, h_step_41710⟩ := complex_deriv_lt_of_ring_hom_lem hH hR k.1 k.2 (F k) (h_step_55963 k) (h_step_46593 k) φ τ hτ
      have aux_sym_8036 := complex_ne_zero_of_ring_hom_subgroup_lem hH hR aux_sym_5944 h_step_2868 h_step_32314 k.1 k.2 (F k) (h_step_55963 k) (h_step_46593 k) φ τ hτ a b ha hb Ξ h_step_53136
        h_step_41710 s hs.ne'
      rw [h_step_41710 s (by linarith)] at aux_sym_8036
      exact mul_ne_zero (right_ne_zero_of_mul aux_sym_8036) (h_step_4308 k s (by linarith))
    aux_sym_1741 := fun k s hs => by
      have hX : (1 : ℝ) ≤ 1 + ‖s‖ := by have := norm_nonneg s; linarith
      have hF := h_step_9688 k s (by linarith)
      have hE := h_step_8288 k s hs
      have hp : (1 + ‖s‖) ^ aux_sym_1728 k ≤ (1 + ‖s‖) ^ B := Real.rpow_le_rpow_of_exponent_le hX (h_step_23733 k)
      have hp0 : 0 ≤ (1 + ‖s‖) ^ aux_sym_1728 k := Real.rpow_nonneg (by linarith) _
      have aux_sym_2439 : 0 ≤ (1 + ‖s‖) ^ B := Real.rpow_nonneg (by linarith) _
      show ‖F k s * E k s‖ ≤ C * (1 + ‖s‖) ^ B
      rw [norm_mul]
      calc ‖F k s‖ * ‖E k s‖ ≤ (|aux_sym_10302 k| * (1 + ‖s‖) ^ B) * |aux_sym_1549 k| := by
            refine mul_le_mul ?_ (hE.trans (le_abs_self _)) (norm_nonneg _)
              (mul_nonneg (abs_nonneg _) aux_sym_2439)
            calc ‖F k s‖ ≤ aux_sym_10302 k * (1 + ‖s‖) ^ aux_sym_1728 k := hF
              _ ≤ |aux_sym_10302 k| * (1 + ‖s‖) ^ aux_sym_1728 k := mul_le_mul_of_nonneg_right (le_abs_self _) hp0
              _ ≤ |aux_sym_10302 k| * (1 + ‖s‖) ^ B := mul_le_mul_of_nonneg_left hp (abs_nonneg _)
        _ = (|aux_sym_10302 k| * |aux_sym_1549 k|) * (1 + ‖s‖) ^ B := by ring
        _ ≤ C * (1 + ‖s‖) ^ B := mul_le_mul_of_nonneg_right (hCF k) aux_sym_2439
    lower := fun k t => by
      show 1 / C ≤ ‖F k (2 + t * I) * E k (2 + t * I)‖
      refine le_trans ?_ (aux_sym_8976 k t)
      exact (one_div_le aux_sym_9176 (h_step_6812 k)).2 (by rw [one_div]; exact h_step_36658 k)
    complex_fld_9 := complex_eq_of_subgroup_lem_3
    aux_sym_10313 := fun σ s hs => by
      show HasSum _ (1 / ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
        ∑ k, subgroupComplexCardDef_2 σ k * (deriv (fun z => F k z * E k z) s / (F k s * E k s)))
      convert (AuxNs135.AuxNs2701.of_complex_lem_480 σ hs).hasSum using 1
      change _ = galoisComplexSumDef σ s
      have hs1 : s - 1 ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        simp at this
        linarith
      have hN : (Fintype.card Gal(M/ℚ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
      have hk : ∀ ψ : Subgroup.zpowers σ →* ℂˣ,
          deriv (fun z => F ⟨_, ψ⟩ z * E ⟨_, ψ⟩ z) s / (F ⟨_, ψ⟩ s * E ⟨_, ψ⟩ s) =
            (complexDef_449 ψ : ℂ) / (s - 1) -
              ∑ g, subgroupComplexDef_12 (Subgroup.zpowers σ) ψ g * galoisComplexSumDef g s := by
        intro ψ
        have h := h_step_47734 ⟨_, ψ⟩ s hs
        rw [aux_sym_5417 ⟨_, ψ⟩ hs]
        dsimp only at h ⊢
        linear_combination h
      rw [subgroup_complex_eq_lem σ]
      simp only [hk]
      have e1 : ∑ ψ : Subgroup.zpowers σ →* ℂˣ,
          starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) / (Fintype.card Gal(M/ℚ) : ℂ) *
            ((complexDef_449 ψ : ℂ) / (s - 1) -
              ∑ g, subgroupComplexDef_12 (Subgroup.zpowers σ) ψ g * galoisComplexSumDef g s) =
          (∑ ψ : Subgroup.zpowers σ →* ℂˣ,
            starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) * (complexDef_449 ψ : ℂ)) /
              ((Fintype.card Gal(M/ℚ) : ℂ) * (s - 1)) -
          (∑ ψ : Subgroup.zpowers σ →* ℂˣ, starRingEnd ℂ (ψ ⟨σ, Subgroup.mem_zpowers σ⟩ : ℂ) *
            ∑ g, subgroupComplexDef_12 (Subgroup.zpowers σ) ψ g * galoisComplexSumDef g s) /
              (Fintype.card Gal(M/ℚ) : ℂ) := by
        rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun ψ _ => ?_
        field_simp
      have h2 := subgroup_complex_eq_lem_2 aux_sym_8237 hMI σ (fun g => galoisComplexSumDef g s)
        (fun x => AuxNs135.eq_of_complex_lem_1009 σ x s)
      beta_reduce at h2
      rw [e1, subgroup_complex_eq_lem_5, h2]
      field_simp
      ring }⟩

end aux_sym_10207.AuxNs6470
