module

public import Proofs.Galois.GaloisNumberFieldRingHomEq3
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq23
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldLt4
public import Proofs.Galois.GaloisNumberFieldPlaceNeZero4
public import Proofs.Galois.GaloisNumberFieldPlaceEq38
public import Proofs.Galois.GaloisNumberFieldSubgroupEq
public import Proofs.Galois.GaloisNumberFieldFinrankEq7
public import Proofs.Analytic.ComplexAnalyticDerivEq3
public import Proofs.NumberField.NumberFieldComplexNormEq2
public import Proofs.Analytic.ComplexAnalyticDerivNeZero
public import Proofs.NumberField.NumberFieldSubgroupComplexEq
public import Proofs.NumberField.NumberFieldIdealComplexLe

@[expose] public section

namespace aux_sym_10207.AuxNs6470

open NumberField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem le_of_complex_lem_15 (k : ℤ) (z : ℂ) (h : (k : ℂ) = z) (hz : 0 ≤ z.re) : 0 ≤ k := by
  have h1 : ((k : ℂ)).re = z.re := by rw [h]
  have h2 : (0 : ℝ) ≤ k := by
    rw [← Complex.intCast_re k, h1]
    exact hz
  exact_mod_cast h2

theorem complex_card_eq_of_subgroup_lem_2 (hMI : subgroupComplexCardDef_3) {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ))
    (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ)
    (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * subgroupComplexDef_12 (H i) (ψ i) g) :
    (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = ((∑ i, n i * (complexDef_449 (ψ i) : ℤ) : ℤ) : ℂ) := by
  classical
  simp_rw [hχ]
  rw [Finset.sum_comm, Finset.mul_sum]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, mul_left_comm, hMI Gal(M/ℚ) (H i) (ψ i)]
  unfold complexDef_449
  split_ifs <;> simp

theorem complex_sum_eq_of_subgroup_lem_3 {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ)
    (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * subgroupComplexDef_12 (H i) (ψ i) g)
    (τ : Gal(M/ℚ)) (ε : ℂ) (a : ι → ℕ)
    (ha : ∀ i, (a i : ℂ) = (subgroupComplexDef_12 (H i) (ψ i) 1 + ε * subgroupComplexDef_12 (H i) (ψ i) τ) / 2) :
    ((∑ i, n i * (a i : ℤ) : ℤ) : ℂ) = (χ 1 + ε * χ τ) / 2 := by
  push_cast
  rw [hχ 1, hχ τ, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha i]
  ring

theorem ne_zero_of_subgroup_complex_lem {H : Subgroup Gal(M/ℚ)} {ψ : H →* ℂˣ} {F : ℂ → ℂ}
    (h_step_46593 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ complexDef_449 ψ * Complex.exp (complexSumDef_24 (subgroupComplexDef_12 H ψ) s))
    (s : ℂ) (hs : 1 < s.re) : F s ≠ 0 := by
  rw [h_step_46593 s hs]
  refine mul_ne_zero (pow_ne_zero _ ?_) (Complex.exp_ne_zero _)
  intro h
  have h1 : s = 1 := by linear_combination h
  rw [h1] at hs
  simp at hs

theorem complex_exp_eq_of_subgroup_lem {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ)
    (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * subgroupComplexDef_12 (H i) (ψ i) g)
    (m : ℕ) (hm : ∑ i, n i * (complexDef_449 (ψ i) : ℤ) = m) (F : ι → ℂ → ℂ)
    (h_step_46593 : ∀ i, ∀ s : ℂ, 1 < s.re →
      F i s = (s - 1) ^ complexDef_449 (ψ i) * Complex.exp (complexSumDef_24 (subgroupComplexDef_12 (H i) (ψ i)) s))
    (s : ℂ) (hs : 1 < s.re) :
    ∏ i, F i s ^ n i = (s - 1) ^ m * Complex.exp (complexSumDef_24 χ s) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have h1 : s = 1 := by linear_combination h
    rw [h1] at hs
    simp at hs
  rw [Finset.prod_congr rfl fun i _ => by rw [h_step_46593 i s hs],
    complex_exp_lem_31 (s - 1) hs1 (fun i => complexDef_449 (ψ i)) (fun i => complexSumDef_24 (subgroupComplexDef_12 (H i) (ψ i)) s) n]
  have aux_sym_8385 : complexSumDef_24 χ s = ∑ i, (n i : ℂ) * complexSumDef_24 (subgroupComplexDef_12 (H i) (ψ i)) s := by
    rw [show χ = fun g => ∑ i ∈ Finset.univ, (n i : ℂ) * subgroupComplexDef_12 (H i) (ψ i) g from funext hχ]
    exact AuxNs135.sum_eq_of_complex_finset_lem_6 Finset.univ (fun i => (n i : ℂ)) (fun i => subgroupComplexDef_12 (H i) (ψ i)) hs
  have hm' : ∑ i, (complexDef_449 (ψ i) : ℤ) * n i = m := by
    rw [← hm]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [aux_sym_8385, hm', zpow_natCast]

theorem aux_decl_1019 (hH : numberFieldComplexDerivDef_4) (hR : galoisNumberFieldPlaceDef) (aux_sym_5944 : numberFieldComplexDerivDef) (h_step_2868 : aux_sym_9833.numberFieldDef_166)
    (h_step_32314 : auxDef_14089) (aux_sym_8237 : subgroupComplexCardDef) (hMI : subgroupComplexCardDef_3)
    (hE : ∀ D : AuxNs208 (aux_sym_9833.idealAlgHomPrimeDef M), ∑ σ, D.aux_sym_153 0 σ = 0 →
      (∀ γ : ℝ, 0 ≤ (∑ σ, D.aux_sym_153 γ σ).re) → ∀ γ : ℝ, complexSumDef_73 (D.aux_sym_153 γ))
    {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ)) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ)
    (χ : Gal(M/ℚ) → ℂ) (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * subgroupComplexDef_12 (H i) (ψ i) g)
    (hpos : complexSumDef_23 χ) (m : ℕ) (hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = m) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, 1 < s.re → Complex.exp (complexSumDef_24 χ s) = f s / (s - 1) ^ m := by
  classical
  obtain ⟨φ, τ, hτ, h_step_35642⟩ := aux_lem_26097 (M := M)
  choose F hF h_step_46593 _ using fun i => complex_deriv_le_of_subgroup_lem hH hR (H i) (ψ i)
  choose a b ha hb Ξ h_step_53136 h_step_41710 using fun i =>
    complex_deriv_lt_of_ring_hom_lem hH hR (H i) (ψ i) (F i) (hF i) (h_step_46593 i) φ τ hτ
  have h_step_55859 : ∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ i s ≠ 0 := fun i =>
    complex_ne_zero_of_ring_hom_subgroup_lem hH hR aux_sym_5944 h_step_2868 h_step_32314 (H i) (ψ i) (F i) (hF i) (h_step_46593 i) φ τ hτ (a i) (b i) (ha i)
      (hb i) (Ξ i) (h_step_53136 i) (h_step_41710 i)
  obtain ⟨D⟩ := aux_nonempty_lem_9 (M := M) hH hR aux_sym_5944 h_step_2868 h_step_32314 aux_sym_8237 hMI
  obtain ⟨aux_sym_5369, aux_sym_2568, h_step_31007, -⟩ := complex_deriv_le_of_subgroup_lem hH hR (⊤ : Subgroup Gal(M/ℚ)) 1
  have hθ : ∀ γ : ℝ, ∑ σ, D.aux_sym_153 γ σ = (analyticOrderNatAt aux_sym_5369 (1 / 2 + γ * Complex.I) : ℂ) := by
    intro γ
    rw [aux_lem_301 hR hMI D ⊤ 1 aux_sym_5369 aux_sym_2568 h_step_31007 γ]
    simp [subgroup_eq_lem]
  have h0 : ∑ σ, D.aux_sym_153 0 σ = 0 := by
    rw [hθ 0]
    have aux_sym_8036 : aux_sym_5369 (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      simpa using ne_zero_of_subgroup_complex_lem_2 aux_sym_5369 aux_sym_2568 h_step_31007
    have h_step_44196 : analyticOrderNatAt aux_sym_5369 (1 / 2 + ((0 : ℝ) : ℂ) * Complex.I) = 0 := by
      by_contra h
      exact aux_sym_8036 (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
    rw [h_step_44196]
    simp
  have hnn : ∀ γ : ℝ, 0 ≤ (∑ σ, D.aux_sym_153 γ σ).re := fun γ => by
    rw [hθ γ]
    simp
  have h_step_49761 := hE D h0 hnn
  have h_step_16127 : ∀ i, ∀ s : ℂ, 1 < s.re → F i s ≠ 0 := fun i => ne_zero_of_subgroup_complex_lem (h_step_46593 i)
  have h_step_47938 := complex_card_eq_of_subgroup_lem_2 hMI H ψ n χ hχ
  rw [hm] at h_step_47938
  have h_step_38147 : ∑ i, n i * (complexDef_449 (ψ i) : ℤ) = m := by exact_mod_cast h_step_47938.symm
  have hA := complex_sum_eq_of_subgroup_lem_3 H ψ n χ hχ τ 1 a (fun i => by rw [ha i, one_mul])
  have hB := complex_sum_eq_of_subgroup_lem_3 H ψ n χ hχ τ (-1) b (fun i => by rw [hb i]; ring)
  obtain ⟨hg1, hg2⟩ := complex_card_le_lem_3 χ hpos τ h_step_35642
  have h_step_6099 : 0 ≤ ∑ i, n i * (b i : ℤ) :=
    le_of_complex_lem_15 _ _ (by rw [hB]; ring) hg1
  have h_step_5902 : 0 ≤ ∑ i, n i * (a i : ℤ) - m :=
    le_of_complex_lem_15 _ _ (by rw [Int.cast_sub, hA, Int.cast_natCast, ← hm]; ring) hg2
  have h_step_26621 : ∀ z : ℂ, 0 ≤ ∑ i, n i * (analyticOrderNatAt (F i) z : ℤ) := by
    intro z
    by_cases hz : z.re = 1 / 2
    · obtain ⟨γ, rfl⟩ : ∃ γ : ℝ, z = 1 / 2 + γ * Complex.I :=
        ⟨z.im, Complex.ext (by simp [hz]) (by simp)⟩
      have hsum : ((∑ i, n i * (analyticOrderNatAt (F i) (1 / 2 + γ * Complex.I) : ℤ) : ℤ) : ℂ) =
          ∑ g, D.aux_sym_153 γ g * χ g := by
        push_cast
        simp_rw [hχ, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [aux_lem_301 hR hMI D (H i) (ψ i) (F i) (hF i) (h_step_46593 i) γ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun g _ => by ring
      exact le_of_complex_lem_15 _ _ hsum (hpos _ (h_step_49761 γ))
    · have key := fun i => complex_eq_zero_of_deriv_lem (F i) (Ξ i) (complexDef_449 (ψ i)) (a i) (b i) (hF i) (h_step_53136 i)
        (h_step_16127 i) (h_step_41710 i) z (h_step_55859 i z hz)
      have hCA : z = 0 → ∃ k : ℕ, z = -(2 * k : ℂ) := fun h => ⟨0, by simp [h]⟩
      have hk : ∀ i, (analyticOrderNatAt (F i) z : ℤ) =
          (if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0) * (a i : ℤ) +
            (if ∃ k : ℕ, z = -(2 * k + 1 : ℂ) then (1 : ℤ) else 0) * (b i : ℤ) -
            (if z = 0 then (1 : ℤ) else 0) * (complexDef_449 (ψ i) : ℤ) := by
        intro i
        rw [key i]
        split_ifs <;> ring
      simp_rw [hk]
      have hsum : ∀ aux_sym_6792 aux_sym_5078 aux_sym_2847 : ℤ, ∑ i, n i * (aux_sym_6792 * (a i : ℤ) + aux_sym_5078 * (b i : ℤ) - aux_sym_2847 * (complexDef_449 (ψ i) : ℤ)) =
          aux_sym_6792 * ∑ i, n i * (a i : ℤ) + aux_sym_5078 * ∑ i, n i * (b i : ℤ) -
            aux_sym_2847 * ∑ i, n i * (complexDef_449 (ψ i) : ℤ) := by
        intro aux_sym_6792 aux_sym_5078 aux_sym_2847
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, h_step_38147]
      have hm0 : (0 : ℤ) ≤ m := by positivity
      have h_step_4974 : (0 : ℤ) ≤ if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0 := by
        split_ifs <;> norm_num
      have h_step_4200 : (0 : ℤ) ≤ if ∃ k : ℕ, z = -(2 * k + 1 : ℂ) then (1 : ℤ) else 0 := by
        split_ifs <;> norm_num
      have h_step_22437 : (if z = 0 then (1 : ℤ) else 0) ≤ if ∃ k : ℕ, z = -(2 * k : ℂ) then (1 : ℤ) else 0 := by
        by_cases h_step_18726 : z = 0
        · rw [if_pos h_step_18726, if_pos (hCA h_step_18726)]
        · rw [if_neg h_step_18726]
          split_ifs <;> norm_num
      nlinarith [mul_nonneg h_step_4974 h_step_5902, mul_nonneg h_step_4200 h_step_6099, mul_nonneg (sub_nonneg.mpr h_step_22437) hm0]
  obtain ⟨f, hf, hfe⟩ := complex_deriv_ne_zero_of_sum_lem F n hF h_step_16127 h_step_26621
  refine ⟨f, hf, ?_, ?_⟩
  · intro s hs aux_sym_6822
    by_contra h_step_39849
    have hFs : ∀ i, F i s ≠ 0 := by
      intro i h_step_51736
      apply h_step_55859 i s h_step_39849
      rw [h_step_41710 i s hs, h_step_51736, mul_zero]
    rw [hfe s hFs] at aux_sym_6822
    exact (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hFs i)) aux_sym_6822
  · intro s hs
    have hs1 : (s - 1) ^ m ≠ 0 := by
      refine pow_ne_zero _ fun h => ?_
      have h1 : s = 1 := by linear_combination h
      rw [h1] at hs
      simp at hs
    rw [hfe s fun i => h_step_16127 i s hs, complex_exp_eq_of_subgroup_lem H ψ n χ hχ m h_step_38147 F h_step_46593 s hs]
    field_simp

theorem aux_decl_992 (hH : numberFieldComplexDerivDef_4) (hR : galoisNumberFieldPlaceDef) (aux_sym_5944 : numberFieldComplexDerivDef) (h_step_2868 : aux_sym_9833.numberFieldDef_166)
    (h_step_32314 : auxDef_14089) (hMI : subgroupComplexCardDef_3) {ι : Type} [Fintype ι] (H : ι → Subgroup Gal(M/ℚ))
    (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ) (χ : Gal(M/ℚ) → ℂ)
    (hχ : ∀ g, χ g = ∑ i, (n i : ℂ) * subgroupComplexDef_12 (H i) (ψ i) g) (m : ℕ)
    (hm : (Nat.card Gal(M/ℚ) : ℂ)⁻¹ * ∑ g, χ g = m)
    (hN : ∀ τ : Gal(M/ℚ), τ * τ = 1 → ∃ aux_sym_4689 AuxStruct196 : ℕ, (χ 1 + χ τ) / 2 = aux_sym_4689 ∧
      (χ 1 - χ τ) / 2 = AuxStruct196 ∧ m ≤ aux_sym_4689) :
    ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ (∃ s, g s ≠ 0) ∧
      (∀ s : ℂ, g s = 0 → s.re = 1 / 2) ∧ (∀ s : ℂ, 0 < s.re → f s = 0 → s.re = 1 / 2) ∧
      (∀ s : ℂ, 1 < s.re → Complex.exp (complexSumDef_24 χ s) = f s / (g s * (s - 1) ^ m)) ∧
      ((∀ i, 0 ≤ n i) → ∀ s, g s = 1) := by
  classical
  obtain ⟨φ, τ, hτ, h_step_35642⟩ := aux_lem_26097 (M := M)
  obtain ⟨aux_sym_4689, AuxStruct196, h_step_16365, h_step_10881, hmN⟩ := hN τ h_step_35642
  choose F hF h_step_46593 _ using fun i => complex_deriv_le_of_subgroup_lem hH hR (H i) (ψ i)
  choose a b ha hb Ξ h_step_53136 h_step_41710 using fun i =>
    complex_deriv_lt_of_ring_hom_lem hH hR (H i) (ψ i) (F i) (hF i) (h_step_46593 i) φ τ hτ
  have h_step_55859 : ∀ i, ∀ s : ℂ, s.re ≠ 1 / 2 → Ξ i s ≠ 0 := fun i =>
    complex_ne_zero_of_ring_hom_subgroup_lem hH hR aux_sym_5944 h_step_2868 h_step_32314 (H i) (ψ i) (F i) (hF i) (h_step_46593 i) φ τ hτ (a i) (b i) (ha i)
      (hb i) (Ξ i) (h_step_53136 i) (h_step_41710 i)
  have h_step_47938 := complex_card_eq_of_subgroup_lem_2 hMI H ψ n χ hχ
  rw [hm] at h_step_47938
  have h_step_38147 : ∑ i, n i * (complexDef_449 (ψ i) : ℤ) = m := by exact_mod_cast h_step_47938.symm
  have hA := complex_sum_eq_of_subgroup_lem_3 H ψ n χ hχ τ 1 a (fun i => by rw [ha i, one_mul])
  have hB := complex_sum_eq_of_subgroup_lem_3 H ψ n χ hχ τ (-1) b (fun i => by rw [hb i]; ring)
  have h_step_7981 : ∑ i, n i * (a i : ℤ) = aux_sym_4689 := by
    have h1 : ((∑ i, n i * (a i : ℤ) : ℤ) : ℂ) = ((aux_sym_4689 : ℤ) : ℂ) := by
      rw [hA, Int.cast_natCast, ← h_step_16365]
      ring
    exact_mod_cast h1
  have h_step_10233 : ∑ i, n i * (b i : ℤ) = AuxStruct196 := by
    have h1 : ((∑ i, n i * (b i : ℤ) : ℤ) : ℂ) = ((AuxStruct196 : ℤ) : ℂ) := by
      rw [hB, Int.cast_natCast, ← h_step_10881]
      ring
    exact_mod_cast h1
  obtain ⟨W, hW, h_step_10076⟩ := complex_deriv_ne_zero_lem_11 m aux_sym_4689 AuxStruct196 hmN
  have hdiff : ∀ k : ι → ℕ, Differentiable ℂ fun s => ∏ i, Ξ i s ^ k i := fun k =>
    by
      convert Differentiable.finset_prod (u := Finset.univ) (fun i _ => (h_step_53136 i).pow (k i)) using 1
      ext s
      simp [Finset.prod_apply]
  refine ⟨fun s => (∏ i, Ξ i s ^ (n i).toNat) * W s, fun s => ∏ i, Ξ i s ^ (-n i).toNat,
    (hdiff _).mul hW, hdiff _, ⟨2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      pow_ne_zero _ (h_step_55859 i 2 (by norm_num))
  · intro s hs
    by_contra h_step_39849
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (h_step_55859 i s h_step_39849)) hs
  · intro s hs aux_sym_6822
    by_contra h_step_39849
    rcases mul_eq_zero.mp aux_sym_6822 with h | h
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (h_step_55859 i s h_step_39849)) h
    · exact (h_step_10076 s hs).2 h
  · intro s hs
    have hs0 : (0 : ℝ) < s.re := by linarith
    have h_step_39849 : s.re ≠ 1 / 2 := by intro h; linarith
    have h_step_16896 : ∀ i, Ξ i s ≠ 0 := fun i => h_step_55859 i s h_step_39849
    have hs1 : s - 1 ≠ 0 := by
      intro h
      have h1 : s = 1 := by linear_combination h
      rw [h1] at hs
      simp at hs
    have aux_sym_2965 : s ≠ 0 := fun h => by
      rw [h, Complex.zero_re] at hs
      linarith
    have aux_sym_4939 : Complex.Gammaℝ s ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hs0
    have aux_sym_7803 : Complex.Gammaℝ (s + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hPQ := prod_eq_of_complex_lem_19 (fun i => Ξ i s) h_step_16896 n
    have hfac : ∏ i, Ξ i s ^ n i = s ^ (m : ℤ) * Complex.Gammaℝ s ^ (aux_sym_4689 : ℤ) * Complex.Gammaℝ (s + 1) ^ (AuxStruct196 : ℤ) *
        ((s - 1) ^ m * Complex.exp (complexSumDef_24 χ s)) := by
      rw [Finset.prod_congr rfl fun i _ => by rw [h_step_41710 i s hs0],
        sum_prod_of_complex_lem_9 s (Complex.Gammaℝ s) (Complex.Gammaℝ (s + 1)) aux_sym_2965 aux_sym_4939 aux_sym_7803 (fun i => complexDef_449 (ψ i)) a b
          (fun i => F i s) n, complex_exp_eq_of_subgroup_lem H ψ n χ hχ m h_step_38147 F h_step_46593 s hs]
      have e1 : ∑ i, (complexDef_449 (ψ i) : ℤ) * n i = m := by
        rw [← h_step_38147]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have e2 : ∑ i, (a i : ℤ) * n i = aux_sym_4689 := by
        rw [← h_step_7981]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      have aux_sym_7858 : ∑ i, (b i : ℤ) * n i = AuxStruct196 := by
        rw [← h_step_10233]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [e1, e2, aux_sym_7858]
    have hWs := (h_step_10076 s hs0).1
    have hQ : ∏ i, Ξ i s ^ (-n i).toNat ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h_step_16896 i)
    simp only [zpow_natCast] at hfac
    dsimp only
    have hu : (s - 1) ^ m ≠ 0 := pow_ne_zero _ hs1
    have hC : s ^ m * Complex.Gammaℝ s ^ aux_sym_4689 * Complex.Gammaℝ (s + 1) ^ AuxStruct196 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ aux_sym_2965) (pow_ne_zero _ aux_sym_4939)) (pow_ne_zero _ aux_sym_7803)
    rw [show (∏ i, Ξ i s ^ (n i).toNat) * W s / ((∏ i, Ξ i s ^ (-n i).toNat) * (s - 1) ^ m) =
        ((∏ i, Ξ i s ^ (n i).toNat) / ∏ i, Ξ i s ^ (-n i).toNat) * W s / (s - 1) ^ m by
      field_simp, hPQ, hfac, hWs]
    field_simp
  · intro hn s
    refine Finset.prod_eq_one fun i _ => ?_
    rw [show (-n i).toNat = 0 by have := hn i; omega, pow_zero]

end aux_sym_10207.AuxNs6470
