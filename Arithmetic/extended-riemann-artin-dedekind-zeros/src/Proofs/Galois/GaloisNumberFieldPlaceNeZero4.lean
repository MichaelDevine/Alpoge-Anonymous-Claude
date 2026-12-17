module

public import Proofs.NumberField.NumberFieldComplexSum
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldLt4
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq23
public import Proofs.NumberField.NumberFieldPlaceComplexNeZero
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq27
public import Proofs.NumberField.NumberFieldIdealComplexLe

@[expose] public section

namespace aux_sym_10207.AuxNs6470

open NumberField Complex

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem complex_ne_zero_of_ring_hom_subgroup_lem (hH : numberFieldComplexDerivDef_4) (hR : galoisNumberFieldPlaceDef) (aux_sym_5944 : numberFieldComplexDerivDef)
    (h_step_2868 : aux_sym_9833.numberFieldDef_166) (h_step_32314 : auxDef_14089) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (h_step_46593 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ complexDef_449 ψ * Complex.exp (complexSumDef_24 (subgroupComplexDef_12 H ψ) s))
    (φ : M →+* ℂ) (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) (a b : ℕ)
    (ha : (a : ℂ) = (subgroupComplexDef_12 H ψ 1 + subgroupComplexDef_12 H ψ τ) / 2)
    (hb : (b : ℂ) = (subgroupComplexDef_12 H ψ 1 - subgroupComplexDef_12 H ψ τ) / 2) (Ξ : ℂ → ℂ) (h_step_53136 : Differentiable ℂ Ξ)
    (h_step_41710 : ∀ s : ℂ, 0 < s.re → Ξ s = s ^ complexDef_449 ψ * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s) :
    ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ s ≠ 0 := by
  intro s hs
  classical
  have hfin : ψ ^ Nat.card H = 1 := by
    refine MonoidHom.ext fun h => ?_
    rw [MonoidHom.pow_apply, ← map_pow, pow_card_eq_one', map_one, MonoidHom.one_apply]
  have hn : 0 < orderOf ψ :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.card_pos, hfin⟩)
  have hcont := fun j : ℕ => complex_deriv_le_of_subgroup_lem hH hR H (ψ ^ j)
  choose aux_sym_5196 h_step_28428 h_step_32767 _ using hcont
  have hxi := fun j : ℕ => complex_deriv_lt_of_ring_hom_lem hH hR H (ψ ^ j) (aux_sym_5196 j) (h_step_28428 j) (h_step_32767 j) φ τ hτ
  choose aux_sym_10368 aux_sym_8152 haj hbj h_step_33186 h_step_51904 h_step_1072 using hxi
  obtain ⟨M', h_step_43354, iN, aux_sym_4200, hA', hB'⟩ :=
    AuxNs2100.number_field_complex_lt_of_ring_hom_lem hR (ψ.ker.map H.subtype) φ τ hτ
  obtain ⟨aux_sym_444, h_step_26704, h_step_33385, aux_sym_7719⟩ := aux_sym_5944 M'
  have hnz := AuxNs2100.complex_ne_zero_of_number_field_deriv_lem M' (h_step_2868 M') aux_sym_444 h_step_26704 h_step_33385 aux_sym_7719
  have hP1 : ∀ g, ∑ j ∈ Finset.range (orderOf ψ), subgroupComplexDef_12 H (ψ ^ j) g =
      subgroupComplexDef_12 (ψ.ker.map H.subtype) (1 : (ψ.ker.map H.subtype) →* ℂˣ) g :=
    fun g => h_step_32314 _ H ψ g
  have h_step_46680 : ∑ j ∈ Finset.range (orderOf ψ), complexDef_449 (ψ ^ j) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [complexDef_449]
    · intro j hj hj0
      simp only [complexDef_449, if_neg (pow_ne_one_of_lt_orderOf hj0 (Finset.mem_range.mp hj))]
    · intro h; exact absurd (Finset.mem_range.mpr hn) h
  have h_step_54013 : ∑ j ∈ Finset.range (orderOf ψ), aux_sym_10368 j = InfinitePlace.nrRealPlaces M' + InfinitePlace.nrComplexPlaces M' := by
    have h : ((∑ j ∈ Finset.range (orderOf ψ), aux_sym_10368 j : ℕ) : ℂ) =
        ((InfinitePlace.nrRealPlaces M' + InfinitePlace.nrComplexPlaces M' : ℕ) : ℂ) := by
      rw [hA', Nat.cast_sum]
      simp only [haj, ← Finset.sum_div, Finset.sum_add_distrib, hP1]
    exact_mod_cast h
  have h_step_37358 : ∑ j ∈ Finset.range (orderOf ψ), aux_sym_8152 j = InfinitePlace.nrComplexPlaces M' := by
    have h : ((∑ j ∈ Finset.range (orderOf ψ), aux_sym_8152 j : ℕ) : ℂ) = ((InfinitePlace.nrComplexPlaces M' : ℕ) : ℂ) := by
      rw [hB', Nat.cast_sum]
      simp only [hbj, ← Finset.sum_div, Finset.sum_sub_distrib, hP1]
    exact_mod_cast h
  have aux_sym_8200 : ∀ z : ℂ, 1 < z.re → ∏ j ∈ Finset.range (orderOf ψ), h_step_33186 j z =
      z * (z - 1) * Gammaℝ z ^ InfinitePlace.nrRealPlaces M' * Gammaℂ z ^ InfinitePlace.nrComplexPlaces M' *
        dedekindZeta M' z := by
    intro z hz
    have h_step_18726 : 0 < z.re := by linarith
    rw [Finset.prod_congr rfl (fun j _ => h_step_1072 j z h_step_18726)]
    simp only [h_step_32767 _ z hz, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [← Complex.exp_sum]
    have aux_sym_5417 : ∑ j ∈ Finset.range (orderOf ψ), complexSumDef_24 (subgroupComplexDef_12 H (ψ ^ j)) z =
        complexSumDef_24 (subgroupComplexDef_12 (ψ.ker.map H.subtype) (1 : (ψ.ker.map H.subtype) →* ℂˣ)) z := by
      have := AuxNs135.sum_eq_of_complex_finset_lem_6 (Finset.range (orderOf ψ)) (fun _ => (1 : ℂ))
        (fun j => subgroupComplexDef_12 H (ψ ^ j)) hz
      simp only [one_mul] at this
      rw [← this]
      congr 1
      funext g
      exact hP1 g
    rw [h_step_46680, h_step_54013, h_step_37358, aux_sym_5417, aux_sym_4200 z hz, ← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_pow,
      pow_add]
    ring
  have aux_sym_6653 : ((|(discr M' : ℝ)| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (discr_ne_zero M')))
  have h_step_28935 : Differentiable ℂ (fun z => ∏ j ∈ Finset.range (orderOf ψ), h_step_33186 j z) :=
    by
      have h := Differentiable.finset_prod (u := Finset.range (orderOf ψ)) (fun j _ => h_step_51904 j)
      convert h using 1
      funext z
      exact (Finset.prod_apply z _ _).symm
  have h_step_43943 : Differentiable ℂ (fun z => (∏ j ∈ Finset.range (orderOf ψ), h_step_33186 j z) *
      Complex.exp (Complex.log ((|(discr M' : ℝ)| : ℝ) : ℂ) * (z / 2))) :=
    h_step_28935.mul ((differentiable_const _).mul (differentiable_id.div_const 2)).cexp
  have hopen : IsOpen {z : ℂ | (1 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} := by
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  have h_step_25590 : (fun z => (∏ j ∈ Finset.range (orderOf ψ), h_step_33186 j z) *
      Complex.exp (Complex.log ((|(discr M' : ℝ)| : ℝ) : ℂ) * (z / 2))) = aux_sym_444 := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => h_step_43943.analyticAt z)
      (fun z _ => h_step_26704.analyticAt z) (Filter.eventually_of_mem (hopen.mem_nhds h2) ?_)
    intro z hz
    have hz' : 1 < z.re := hz
    beta_reduce
    rw [aux_sym_7719 z hz', aux_sym_8200 z hz', Complex.cpow_def_of_ne_zero aux_sym_6653]
    ring
  have hPs : ∏ j ∈ Finset.range (orderOf ψ), h_step_33186 j s ≠ 0 := by
    intro h0
    apply hnz s hs
    rw [← congrFun h_step_25590 s]
    simp only [h0, zero_mul]
  obtain ⟨aux_sym_3336, hj0⟩ : ∃ aux_sym_3336, aux_sym_3336 = 1 % orderOf ψ := ⟨_, rfl⟩
  have h_step_16992 : aux_sym_3336 ∈ Finset.range (orderOf ψ) := by
    rw [hj0]; exact Finset.mem_range.mpr (Nat.mod_lt _ hn)
  have h_step_13552 : ψ ^ aux_sym_3336 = ψ := by rw [hj0, pow_mod_orderOf, pow_one]
  have h_step_55859 : h_step_33186 aux_sym_3336 s ≠ 0 := Finset.prod_ne_zero_iff.mp hPs aux_sym_3336 h_step_16992
  have h_step_31754 : aux_sym_10368 aux_sym_3336 = a := by
    have h := haj aux_sym_3336
    rw [h_step_13552, ← ha] at h
    exact_mod_cast h
  have h_step_8698 : aux_sym_8152 aux_sym_3336 = b := by
    have h := hbj aux_sym_3336
    rw [h_step_13552, ← hb] at h
    exact_mod_cast h
  have h_step_12015 : Ξ = h_step_33186 aux_sym_3336 := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => h_step_53136.analyticAt z)
      (fun z _ => (h_step_51904 aux_sym_3336).analyticAt z) (Filter.eventually_of_mem (hopen.mem_nhds h2) ?_)
    intro z hz
    have hz' : 1 < z.re := hz
    rw [h_step_41710 z (by linarith), h_step_1072 aux_sym_3336 z (by linarith), h_step_46593 z hz', h_step_32767 aux_sym_3336 z hz', h_step_13552, h_step_31754, h_step_8698]
  rw [h_step_12015]
  exact h_step_55859

end aux_sym_10207.AuxNs6470
