module
public import Proofs.Galois.GaloisIntermediateFieldNumberField7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField IsDedekindDomain Module Height

theorem aux_lem_634 (h₁ : intermediateFieldFinrankDef_3) (h₂ : galoisIntermediateFieldDef_3)
    (h₃ : intermediateFieldNumberFieldDef_6) (h₄ : numberFieldFinrankIdealDef_41) (h₅ : numberFieldFinrankLogDef_34)
    (h₆ : galoisNumberFieldFinrankDef_18) : intermediateFieldNumberFieldFinrankDef_40 := by
  intro D d
  choose C₆ h_step_37439 using fun k : ℕ => h₆ D.factorial k
  refine ⟨∑ k ∈ Finset.range (d + 1), |C₆ k| + Real.log D.factorial, ?_⟩
  intro K L _ _ hKL hK hL S hS
  obtain ⟨L', h_step_41376, hfin, h_step_13311, hstab, hfix⟩ := h₁ K L hKL
  have : NumberField L' := { }
  have h_step_44465 : K ≤ L' := hKL.trans h_step_41376
  obtain ⟨T, hT, h_step_31346⟩ := h₄ K D.factorial D.factorial_ne_zero
  let : Algebra K L' := (IntermediateField.inclusion h_step_44465).toRingHom.toAlgebra
  have : IsGalois K L' := h₂ K L' h_step_44465 hstab
  have : IsScalarTower ℚ K L' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have h_step_30515 : 0 < finrank ℚ K := Module.finrank_pos
  have h_step_42348 : finrank K L' ≤ D.factorial := by
    have h := Module.finrank_mul_finrank ℚ K L'
    have h1 : finrank K L' ≤ finrank ℚ L' := by
      rw [← h]
      exact Nat.le_mul_of_pos_left _ h_step_30515
    exact h1.trans (h_step_13311.trans (Nat.factorial_le hL))
  classical
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ (S ∪ T).image (·.asIdeal) →
      Algebra.IsUnramifiedIn (𝓞 L') w := by
    intro w hw aux_sym_8036 hnot
    let v : HeightOneSpectrum (𝓞 K) := ⟨w, hw, aux_sym_8036⟩
    have h_step_36671 : v ∉ S := fun aux_sym_6589 => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_left _ aux_sym_6589, rfl⟩)
    have h_step_37996 : v ∉ T := fun aux_sym_6589 => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_right _ aux_sym_6589, rfl⟩)
    have h_step_50115 : ((D.factorial : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => h_step_37996 (hT v h)
    exact h₃ K L' h_step_44465 hstab v (hfix v (hS v h_step_36671 h_step_50115))
  have key := h_step_37439 (finrank ℚ K) K L' rfl h_step_42348 ((S ∪ T).image (·.asIdeal)) hunr
  have h_step_12448 : ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _
  have h_step_11829 : ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ v ∈ S ∩ T, Real.log (Ideal.absNorm v.asIdeal) :=
      Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    linarith
  have hmono : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ Real.log |(discr L' : ℝ)| / finrank ℚ L' := by
    let : Algebra L L' := (IntermediateField.inclusion h_step_41376).toRingHom.toAlgebra
    exact h₅ L L'
  have hC : C₆ (finrank ℚ K) ≤ ∑ k ∈ Finset.range (d + 1), |C₆ k| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun k => |C₆ k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hK)))
  have hKr : (0 : ℝ) < finrank ℚ K := by exact_mod_cast h_step_30515
  have hT' : (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      Real.log D.factorial := by
    rw [one_div_mul_eq_div, div_le_iff₀ hKr]
    linarith
  have hsplit : (1 / (finrank ℚ K : ℝ)) * ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h_step_12448.trans h_step_11829) (by positivity)
  have h_step_38512 : auxDef_3661 K S = Real.log |(discr K : ℝ)| / finrank ℚ K +
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [auxDef_3661]
    field_simp
    ring
  linarith

theorem aux_lem_2927 (hT : numberFieldMatrixFinrankDef_14) (hA : intermediateFieldNumberFieldMatrixDef_3)
    (hB : intermediateFieldNumberFieldFinrankDef_40) : intermediateFieldNumberFieldMatrixDef_4 := by
  intro g ε hε
  obtain ⟨M₁, hM₁, h_step_7668⟩ := hT (8 * g) ε hε
  refine ⟨8 * M₁, by positivity, dvd_mul_right 8 M₁, fun M hM hdvd d => ?_⟩
  have h_step_21241 : 8 ∣ M := (dvd_mul_right 8 M₁).trans hdvd
  have h1 : M₁ ∣ M := (dvd_mul_left M₁ 8).trans hdvd
  obtain ⟨D, hD⟩ := hA g M hM h_step_21241 d
  obtain ⟨aux_sym_5273, hCB⟩ := hB D d
  choose aux_sym_9258 h_step_20556 using h_step_7668 M hM h1
  refine ⟨D, (8 * g + ε) * aux_sym_5273 + ∑ k ∈ Finset.range (D + 1), |aux_sym_9258 k|, ?_⟩
  intro K _ X S σ U t u hK hX h_step_52168 aux_sym_4200
  obtain ⟨L, _, i, τ, y, N, R, hKL, hτ, hy, h_step_6363, hfac, aux_sym_7472⟩ := hD K X S σ U t u hK hX h_step_52168 aux_sym_4200
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, h_step_6363, hfac, ?_⟩
  have hθ := h_step_20556 (finrank ℚ L) τ hτ L i y rfl hy
  have hdisc := hCB K L hKL hK h_step_6363 S aux_sym_7472
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have aux_sym_3753 : (1 : ℝ) ≤ finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_step_47369 : aux_sym_9258 (finrank ℚ L) / finrank ℚ L ≤ ∑ k ∈ Finset.range (D + 1), |aux_sym_9258 k| := by
    have a : aux_sym_9258 (finrank ℚ L) / finrank ℚ L ≤ |aux_sym_9258 (finrank ℚ L)| / finrank ℚ L :=
      div_le_div_of_nonneg_right (le_abs_self _) hpos.le
    have b : |aux_sym_9258 (finrank ℚ L)| / finrank ℚ L ≤ |aux_sym_9258 (finrank ℚ L)| := div_le_self (abs_nonneg _) aux_sym_3753
    have c : |aux_sym_9258 (finrank ℚ L)| ≤ ∑ k ∈ Finset.range (D + 1), |aux_sym_9258 k| :=
      Finset.single_le_sum (f := fun k => |aux_sym_9258 k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le h_step_6363))
    linarith
  have aux_sym_1561 : (0 : ℝ) ≤ 8 * g + ε := by positivity
  have h_step_23956 : 2 * logHeight y / finrank ℚ L ≤
      (8 * g + ε) * (Real.log |(discr L : ℝ)| / finrank ℚ L) + aux_sym_9258 (finrank ℚ L) / finrank ℚ L := by
    rw [mul_div_assoc', ← add_div]
    apply div_le_div_of_nonneg_right _ hpos.le
    push_cast at hθ
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdisc aux_sym_1561
  nlinarith

theorem aux_lem_14997 (hT : numberFieldMatrixFinrankDef_14) (hA : intermediateFieldNumberFieldMatrixDef_3)
    (h₁ : intermediateFieldFinrankDef_3) (h₂ : galoisIntermediateFieldDef_3) (h₃ : intermediateFieldNumberFieldDef_6)
    (h₄ : numberFieldFinrankIdealDef_41) (h₅ : numberFieldFinrankLogDef_34) (h₆ : galoisNumberFieldFinrankDef_18) :
    intermediateFieldNumberFieldMatrixDef_4 :=
  aux_lem_2927 hT hA (aux_lem_634 h₁ h₂ h₃ h₄ h₅ h₆)

end aux_sym_5167.aux_sym_6953
