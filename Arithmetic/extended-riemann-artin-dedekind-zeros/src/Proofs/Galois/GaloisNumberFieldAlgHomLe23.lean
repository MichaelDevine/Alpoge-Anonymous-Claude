module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasureGaloisNumberField201
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero2
public import Proofs.Galois.GaloisNumberFieldAlgHomLe29
public import Proofs.Measure.MeasureIntegralGaloisLt
public import Proofs.Galois.GaloisNumberFieldZmodLe7
public import Proofs.Galois.GaloisNumberFieldSqrtLe
public import Proofs.Galois.GaloisNumberFieldLogLe10
public import Proofs.Galois.GaloisNumberFieldExpLe2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs601

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem alg_hom_le_lem_44 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (k' : ℕ) (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ (p : R.supp) (b : Fin AuxStruct101.I) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ), (∀ V j, 0 ≤ σ V j) →
      (∀ V j, σ V j ≤ ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * (2 * AuxStruct101.a₀) / (R.L' p).P) →
    haveI := AuxStruct101.fld_337
    ∀ X : aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q, AuxNs2909 X →
      (Real.sqrt (R.L' p).N₁)⁻¹ * ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}, ∑ τ, ∑ j ∈ Finset.range (R.L' p).aux_sym_7328,
          aux_sym_2804 ((R.L' p).ℛ.aux_sym_3555 ((R.L' p).aux_sym_205 (AuxNs3964.aux_sym_7240 τ j ((R.L' p).flat AuxStruct101.a₀ (R.S k.1) τ j))) AuxStruct101.q X) *
            aux_sym_2804 ((R.L' p).finsetDef_11 (σ ((R.L' p).auxDef_12773 (τ, j))) (AuxStruct101.aux_sym_3042 / 2) X) +
        (R.L' p).g.β * ((R.L' p).Z ^ k')⁻¹ ≤ AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) / 2 := by
  classical
  intro k' β₀ A a K₀ Q cH
  obtain ⟨aux_sym_2847, hR⟩ := MeasureIntegralNs35.alg_hom_le_lem_37 (L := L)
  obtain ⟨c₁, h₁⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := alg_hom_ne_zero_lem_41 (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max aux_sym_2847 3) (max c₁ c₂), fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := h₁ h_step_22687 (le_trans (by omega) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨x₂, hx₂⟩ := h₂ h_step_22687 (le_trans (by omega) hc) aux_sym_10075 aux_sym_1105 c B
  by_cases ha : 0 ≤ a
  swap
  · exact ⟨0, fun AuxStruct101 R => absurd R.fld_404 ha⟩
  obtain ⟨x₃, h_step_46515, hx₃⟩ := GaloisNumberFieldNs119.log_sqrt_le_lem_55 a ((a + 12) * cH + 10 * (a + 8))
    (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ha
    (by positivity) (by positivity) (by positivity)
  refine ⟨max (max x₁ x₂) x₃, fun AuxStruct101 R hx p b σ h_step_41279 hσ X hX => ?_⟩
  have hx1 : x₁ ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : x₃ ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  have h_step_35057 : (2 : ℝ) ≤ AuxStruct101.x := le_trans h_step_46515 hx3
  obtain ⟨h_step_18674, h_step_27016, -, -, h_step_12497, -, -, -, -, -, h_step_41452, -⟩ := hx₁ AuxStruct101 R hx1
  obtain ⟨hm1, h_step_38147, -, -, hpc⟩ := hx₂ AuxStruct101 R hx2 p
  obtain ⟨hA1, hA2, aux_sym_5044⟩ := hx₃ AuxStruct101.x hx3
  haveI := AuxStruct101.fld_337
  set E := R.L' p with hE
  have h_step_1921 : E.AuxNs149 aux_sym_2847 := AuxNs3964.AuxNs149.mono (le_trans (by omega) hc) (R.fld_1504 p.1 p.2)
  have h_step_9194 : E.AuxNs149 3 := AuxNs3964.AuxNs149.mono (le_trans (by omega) hc) (R.fld_1504 p.1 p.2)
  have hmn : AuxStruct101.aux_sym_3042 ≤ E.sc.n := by exact_mod_cast h_step_38147.trans E.aux_sym_10437
  have h_step_16459 : 1 ≤ AuxStruct101.aux_sym_3042 := le_trans hm1 (Nat.div_le_self _ _)
  have hM : ∀ (τ : L ≃ₐ[ℚ] L) (u : ℝ), ∑ i ∈ Finset.range (E.aux_sym_7328 + 1),
      ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}, R.S k.1 (E.aux_sym_2504 ^ i * τ) (u + i * Real.log E.P) ≤
        (AuxStruct101.aux_sym_3042 : ℝ) / 2 := by
    intro τ u
    calc _ = ∑ i ∈ Finset.range (E.aux_sym_7328 + 1), ∑ k ∈ Finset.univ.filter (fun k => R.auxDef_8728 k = b),
          R.S k (E.aux_sym_2504 ^ i * τ) (u + i * Real.log E.P) :=
          Finset.sum_congr rfl fun i _ => (GaloisNumberFieldNs48.finset_sum_eq_lem_28 R.auxDef_8728 b
            (fun k => R.S k (E.aux_sym_2504 ^ i * τ) (u + i * Real.log E.P))).symm
      _ ≤ _ := h_step_27016 p b τ u
  have aux_sym_7333 : (0 : ℝ) ≤ (AuxStruct101.aux_sym_3042 : ℝ) / 2 := by positivity
  have h_step_48416 : ∀ (k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}) (τ : L ≃ₐ[ℚ] L) (j : ℕ),
      E.flat AuxStruct101.a₀ (R.S k.1) τ j ≤ AuxStruct101.aux_sym_3042 / 2 := by
    intro k τ j
    have h : (E.flat AuxStruct101.a₀ (R.S k.1) τ j : ℝ) ≤ (AuxStruct101.aux_sym_3042 : ℝ) / 2 :=
      GaloisNumberFieldNs48.le_of_alg_hom_log_lem (h_step_18674 p b) aux_sym_7333 hM k τ j
    refine (Nat.le_div_iff_mul_le (by norm_num)).2 ?_
    exact_mod_cast (by linarith : (E.flat AuxStruct101.a₀ (R.S k.1) τ j : ℝ) * 2 ≤ AuxStruct101.aux_sym_3042)
  have hdisj : ∀ k k' : {k : R.AuxStruct203 // R.auxDef_8728 k = b}, k ≠ k' → ∀ τ j,
      E.flat AuxStruct101.a₀ (R.S k.1) τ j = 0 ∨ E.flat AuxStruct101.a₀ (R.S k'.1) τ j = 0 := by
    intro k k' h_step_3248 τ j
    by_cases h : E.flat AuxStruct101.a₀ (R.S k.1) τ j = 0
    · exact Or.inl h
    · exact Or.inr (GaloisNumberFieldNs48.eq_zero_of_alg_hom_lem_13 (h_step_18674 p b) h_step_3248 τ j h)
  have hx0 : (0 : ℝ) < AuxStruct101.x := by linarith
  have h_step_7377 : (1 : ℝ) ≤ AuxStruct101.x := by linarith
  have hh : 0 < AuxStruct101.h := lt_of_lt_of_le (pow_pos (by linarith [R.aux_sym_5516]) _) R.fld_2191
  have ha₀ : 0 < AuxStruct101.a₀ := by
    show 0 < AuxStruct101.h * AuxStruct101.x
    positivity
  have h_step_25930 : 5 ≤ E.P := E.aux_sym_10850
  have h_step_5230 : (0 : ℝ) < E.P := by exact_mod_cast (by omega : 0 < E.P)
  have h_step_660 : 1 ≤ Real.log E.P := by
    rw [Real.le_log_iff_exp_le h_step_5230]
    have h5 : (5 : ℝ) ≤ E.P := by exact_mod_cast h_step_25930
    linarith [Real.exp_one_lt_d9]
  have h_step_30075 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.one_lt.le
  have hβ : E.g.β = AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 3 := by
    rw [show E.g.β = R.β from R.fld_551 p.1 p.2, R.β_eq]
    rfl
  have h_step_8840 : (E.P : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by
    have hmem := (R.mem_supp p.1).1 p.2
    have hP : (E.P : ℕ) ≤ R.q₀ ^ 2 := by
      rcases hmem with h | h
      · exact h.2
      · have h1 := R.fld_1327
        have h2 := R.fld_321
        have h3 : R.q₀ ≤ R.q₀ ^ 2 := Nat.le_self_pow (by norm_num) _
        show (p.1.1.P : ℕ) ≤ R.q₀ ^ 2
        omega
    exact_mod_cast hP
  have hη : 0 < E.g.η := E.g.fld_2681
  have hN2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.fld_1473
  have h_step_30653 : 0 < (E.N₁ : ℝ) * E.g.η := by positivity
  have h_step_41006 : AuxStruct101.x ^ (2 * (a + 30)) ≤ E.N₁ := by
    rw [show E.N₁ = ⌈AuxStruct101.x ^ (2 * (a + 30))⌉₊ from R.fld_2924 p.1 p.2]
    exact Nat.le_ceil _
  have hm₁ : (E.m₁ : ℝ) ≤ Real.log E.P * AuxStruct101.x ^ (a + 30) + 1 := by
    rw [show E.m₁ = ⌈Real.log (p.1.1.P : ℕ) * AuxStruct101.x ^ (a + 30)⌉₊ from R.log_fld_3 p.1 p.2]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨h_step_8187, h_step_52249⟩ := GaloisNumberFieldNs21.aux_le_lem_4121 h_step_7377 ha h_step_41006 hm₁ h_step_660 E.aux_sym_5647
  have h_step_39855 : Real.log (2 * (R.q₀ : ℝ) ^ 3) ≤ 3 + 3 * ((a + 12) * cH + 10 * (a + 8)) * Real.log AuxStruct101.x :=
    GaloisNumberFieldNs21.aux_sym_1894 h_step_7377 h_step_30075 R.fld_2985
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_13827 : (0 : ℝ) < E.Z := by linarith
  have h_step_7783 : AuxStruct101.x ^ (120 : ℝ) ≤ E.Z := by
    have h1 : AuxStruct101.x ^ (120 : ℝ) ≤ AuxStruct101.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le h_step_7377 (by linarith)
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_step_30075
    have h3 := R.alg_hom_card_fld
    have h4 : 0 ≤ AuxStruct101.x ^ (4 * (a + 30)) := by positivity
    show AuxStruct101.x ^ (120 : ℝ) ≤ R.Z
    nlinarith
  have h_step_55398 : Real.log E.Z ≤
      40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log AuxStruct101.x := by
    have h := Real.log_le_log h_step_13827 R.aux_sym_3820
    rwa [Real.log_rpow hx0] at h
  have h_step_51966 : 0 ≤ Real.log AuxStruct101.x := Real.log_nonneg h_step_7377
  have h_step_12366 : (Fintype.card E.w.D : ℝ) * Real.log AuxStruct101.q ≤
      2 * (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) * AuxStruct101.x ^ 2 *
        Real.log AuxStruct101.x := by
    have hD : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ Real.log E.Z := by
      have h := Real.log_le_log (by positivity) E.pow_le
      rwa [Real.log_pow] at h
    have hD1 : (Fintype.card E.w.D : ℝ) ≤ Real.log E.Z := by
      have h0 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
      exact le_trans (le_mul_of_one_le_right h0 h_step_660) hD
    have aux_sym_1386 := AuxStruct101.aux_sym_1894
    have aux_sym_2439 : 0 ≤ Real.log AuxStruct101.q := le_trans (by positivity) AuxStruct101.log_fld_26
    have h0 : (0 : ℝ) ≤ Fintype.card E.w.D := by positivity
    calc (Fintype.card E.w.D : ℝ) * Real.log AuxStruct101.q ≤ Fintype.card E.w.D * (2 * AuxStruct101.x ^ 2) :=
          mul_le_mul_of_nonneg_left aux_sym_1386 h0
      _ ≤ (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log AuxStruct101.x) *
            (2 * AuxStruct101.x ^ 2) := mul_le_mul_of_nonneg_right (hD1.trans h_step_55398) (by positivity)
      _ = _ := by ring
  have aux_sym_2568 : (1 : ℝ) ≤ ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) := by exact_mod_cast hm1
  have h_step_25088 : ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 + 1 := by
    have h1 : ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) ≤ AuxStruct101.aux_sym_3042 := by exact_mod_cast Nat.div_le_self _ _
    have h2 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    linarith
  have hs : ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * (2 * AuxStruct101.a₀) / E.P ≤ AuxStruct101.aux_sym_2818 p.1 := by
    have h2 : ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * 2 ≤ AuxStruct101.aux_sym_3042 := by exact_mod_cast Nat.div_mul_le_self AuxStruct101.aux_sym_3042 2
    show _ ≤ (AuxStruct101.aux_sym_3042 : ℝ) * AuxStruct101.a₀ / E.P
    rw [div_le_div_iff_of_pos_right h_step_5230, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 ha₀.le
  have h_step_14106 : 0 ≤ AuxStruct101.aux_sym_2818 p.1 := by
    show 0 ≤ (AuxStruct101.aux_sym_3042 : ℝ) * AuxStruct101.a₀ / E.P
    positivity
  have aux_sym_9278 : E.Z ^ 3 ≤ E.sc.T := h_step_9194.2.1
  have h_step_41466 : 0 < E.sc.T := lt_of_lt_of_le (by positivity) aux_sym_9278
  obtain ⟨Pm, h_step_1237⟩ : ∃ Pm : ℝ, Pm = ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * (((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * (2 * AuxStruct101.a₀) / E.P) *
      Real.sqrt (Fintype.card E.w.D * Real.log AuxStruct101.q) := ⟨_, rfl⟩
  have hπ : ∀ (τ : L ≃ₐ[ℚ] L) (j : ℕ), aux_sym_2804 (E.finsetDef_11 (σ (E.auxDef_12773 (τ, j))) (AuxStruct101.aux_sym_3042 / 2) X) ≤ Pm := fun τ j =>
    h_step_1237 ▸ GaloisNumberFieldNs11.sqrt_le_lem_31 E _ (h_step_41279 _) (hσ _) X hX
  have hP0 : 0 ≤ Pm := le_trans (aux_sym_6881 _) (hπ 1 0)
  have hy : ∀ (k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}) (τ : L ≃ₐ[ℚ] L) (j : ℕ),
      aux_sym_2804 (E.ℛ.aux_sym_3555 (E.aux_sym_205 (AuxNs3964.aux_sym_7240 τ j (E.flat AuxStruct101.a₀ (R.S k.1) τ j))) AuxStruct101.q X) ≤
        Real.sqrt (E.flat AuxStruct101.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) + (E.sc.T)⁻¹ := by
    intro k τ j
    have h_step_34073 : E.AuxNs2627 AuxStruct101.aux_sym_3042 (E.aux_sym_205 (AuxNs3964.aux_sym_7240 τ j (E.flat AuxStruct101.a₀ (R.S k.1) τ j))) AuxStruct101.q := by
      refine ⟨h_step_16459, hmn, h_step_38147, AuxNs3964.AuxNs3630.aux_sym_7704 E (fun τ' j' => ?_), h_step_12497⟩
      unfold AuxNs3964.aux_sym_7240
      split_ifs
      · exact (h_step_48416 k τ j).trans (Nat.div_le_self _ _)
      · exact Nat.zero_le _
    have h := hR E h_step_1921 AuxStruct101.aux_sym_3042 AuxStruct101.q τ j _ X h_step_34073 hX
    have hu : (Real.sqrt (E.flat AuxStruct101.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η)) ^ 2 =
        (E.flat AuxStruct101.a₀ (R.S k.1) τ j : ℝ) * (E.N₁ * E.g.η) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h_step_30653.le]
    have aux_sym_6589 : ((E.sc.T)⁻¹) ^ 2 = (E.sc.T ^ 2)⁻¹ := inv_pow _ _
    have hu0 : 0 ≤ Real.sqrt (E.flat AuxStruct101.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) := by positivity
    have aux_sym_10642 : 0 ≤ (E.sc.T)⁻¹ := inv_nonneg.2 h_step_41466.le
    have hy0 := aux_sym_6881 (E.ℛ.aux_sym_3555 (E.aux_sym_205 (AuxNs3964.aux_sym_7240 τ j (E.flat AuxStruct101.a₀ (R.S k.1) τ j))) AuxStruct101.q X)
    calc _ = Real.sqrt (aux_sym_2804 (E.ℛ.aux_sym_3555 (E.aux_sym_205 (AuxNs3964.aux_sym_7240 τ j (E.flat AuxStruct101.a₀ (R.S k.1) τ j))) AuxStruct101.q X) ^ 2) :=
          (Real.sqrt_sq hy0).symm
      _ ≤ Real.sqrt ((Real.sqrt (E.flat AuxStruct101.a₀ (R.S k.1) τ j) * Real.sqrt (E.N₁ * E.g.η) + (E.sc.T)⁻¹) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [add_sq, hu, aux_sym_6589]
          linarith [mul_nonneg hu0 aux_sym_10642]
      _ = _ := Real.sqrt_sq (add_nonneg hu0 aux_sym_10642)
  have hsum : ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}, ∑ τ, ∑ j ∈ Finset.range E.aux_sym_7328,
      aux_sym_2804 (E.ℛ.aux_sym_3555 (E.aux_sym_205 (AuxNs3964.aux_sym_7240 τ j (E.flat AuxStruct101.a₀ (R.S k.1) τ j))) AuxStruct101.q X) *
        aux_sym_2804 (E.finsetDef_11 (σ (E.auxDef_12773 (τ, j))) (AuxStruct101.aux_sym_3042 / 2) X) ≤
      (∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.aux_sym_7328,
          Real.sqrt (E.flat AuxStruct101.a₀ (R.S k.1) τ j)) * (Real.sqrt (E.N₁ * E.g.η) * Pm) +
        (Fintype.card {k : R.AuxStruct203 // R.auxDef_8728 k = b} : ℝ) * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
          ((E.aux_sym_7328 : ℝ) * ((E.sc.T)⁻¹ * Pm))) := by
    calc _ ≤ ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.aux_sym_7328,
          (Real.sqrt (E.flat AuxStruct101.a₀ (R.S k.1) τ j) * (Real.sqrt (E.N₁ * E.g.η) * Pm) + (E.sc.T)⁻¹ * Pm) := by
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => ?_
          have h := mul_le_mul (hy k τ j) (hπ τ j) (aux_sym_6881 _)
            (add_nonneg (by positivity) (inv_nonneg.2 h_step_41466.le))
          exact h.trans (le_of_eq (by ring))
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_range,
          Finset.card_univ, nsmul_eq_mul]
  have hq3 : (1 : ℝ) ≤ 2 * (R.q₀ : ℝ) ^ 3 := by
    have := one_le_pow₀ (n := 3) h_step_30075
    linarith
  have h_step_35628 : 0 ≤ Real.log (2 * (R.q₀ : ℝ) ^ 3) / (E.N₁ * E.g.η) :=
    div_nonneg (Real.log_nonneg hq3) h_step_30653.le
  have h_step_40890 := GaloisNumberFieldNs29.sqrt_finset_le_lem (G := L ≃ₐ[ℚ] L) E.aux_sym_7328 (AuxStruct101.aux_sym_3042 / 2)
    (fun (k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}) τ j => E.flat AuxStruct101.a₀ (R.S k.1) τ j) _ h_step_48416 hdisj
    (fun k τ j h => GaloisNumberFieldNs21.log_le_lem_314 E hβ ha₀ (by linarith) (hpc k.1 τ j h).2) h_step_35628
  have hcard : (Fintype.card {k : R.AuxStruct203 // R.auxDef_8728 k = b} : ℝ) ≤ E.Z :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) h_step_41452
  have h_step_19372 : (E.aux_sym_7328 : ℝ) ≤ E.Z := by
    have h1 : (E.g.K : ℝ) ≤ E.Z := E.aux_sym_8480
    have h2 : (E.g.K : ℝ) = E.N₁ * E.aux_sym_7328 := by exact_mod_cast E.aux_sym_8422
    have h3 : (0 : ℝ) ≤ E.aux_sym_7328 := Nat.cast_nonneg _
    rw [h2] at h1
    exact le_trans (le_mul_of_one_le_left h3 (by linarith)) h1
  have h_step_43196 : 0 ≤ (Real.sqrt E.N₁)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have h_step_7475 : 0 < Real.sqrt (E.N₁ * E.g.η) := Real.sqrt_pos.2 h_step_30653
  have hs0 : 0 ≤ ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) * (2 * AuxStruct101.a₀) / E.P :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) h_step_5230.le
  have hsF : Real.sqrt ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) ≤ ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) :=
    (Real.sqrt_le_sqrt (by nlinarith : ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) ≤ ((AuxStruct101.aux_sym_3042 / 2 : ℕ) : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq (by linarith))
  have h_step_35515 := Real.sqrt_le_sqrt h_step_12366
  have aux_sym_9572 := GaloisNumberFieldNs21.aux_le_lem_9092 (iN := (Real.sqrt E.N₁)⁻¹) (cN := Real.sqrt (E.N₁ * E.g.η)) (Pm := Pm)
    (Sf := ∑ k : {k : R.AuxStruct203 // R.auxDef_8728 k = b}, ∑ τ : L ≃ₐ[ℚ] L, ∑ j ∈ Finset.range E.aux_sym_7328,
      Real.sqrt (E.flat AuxStruct101.a₀ (R.S k.1) τ j))
    (J := Real.log (2 * (R.q₀ : ℝ) ^ 3) / (E.N₁ * E.g.η)) (L₀ := Real.log (2 * (R.q₀ : ℝ) ^ 3))
    h_step_43196 h_step_7475 h_step_40890 (by rw [Real.mul_self_sqrt h_step_30653.le]) h_step_8187 (Nat.cast_nonneg _) (Real.log_nonneg hq3) h_step_39855
    (Real.sqrt_nonneg _) hsF h_step_25088 h_step_1237 hs0 hs (Real.sqrt_nonneg _) h_step_35515 hA1
  have h_step_4717 : E.Z⁻¹ ≤ AuxStruct101.x ^ (-120 : ℝ) := by
    rw [Real.rpow_neg hx0.le]
    exact inv_anti₀ (by positivity) h_step_7783
  have aux_sym_10464 := GaloisNumberFieldNs21.aux_le_lem_4200 (iN := (Real.sqrt E.N₁)⁻¹)
    (aux_sym_2016 := (Fintype.card {k : R.AuxStruct203 // R.auxDef_8728 k = b} : ℝ)) (aux_sym_7328 := (E.aux_sym_7328 : ℝ)) (Pm := Pm)
    h_step_43196 h_step_52249 (Nat.cast_nonneg _) hcard (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_step_19372 aux_sym_1266 aux_sym_9278 h_step_4717 h_step_1237
      (by linarith) h_step_25088 hs0 hs (Real.sqrt_nonneg _) h_step_35515 hA2
  have h_step_33771 : E.g.β * (E.Z ^ k')⁻¹ ≤ AuxStruct101.aux_sym_2818 p.1 * (AuxStruct101.x ^ (-8 : ℝ) / 8) := by
    have hz : (E.Z ^ k')⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_1266)
    have h_step_45916 : 0 ≤ E.g.β := E.g.fld_2271.le
    have h_step_54865 : (0 : ℝ) < R.q₀ := by linarith
    have h80 : ((R.q₀ : ℝ))⁻¹ ≤ AuxStruct101.x ^ (-80 : ℝ) := by
      rw [Real.rpow_neg hx0.le]
      apply inv_anti₀ (by positivity)
      have hc0 : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
      have h1 : AuxStruct101.x ^ (80 : ℝ) ≤ AuxStruct101.x ^ ((a + 12) * cH + 10 * (a + 8)) :=
        Real.rpow_le_rpow_of_exponent_le h_step_7377 (by linarith)
      exact h1.trans R.fld_986
    have h_step_7999 : AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 2 ≤ AuxStruct101.aux_sym_2818 p.1 := by
      show _ ≤ (AuxStruct101.aux_sym_3042 : ℝ) * AuxStruct101.a₀ / E.P
      have hm : (1 : ℝ) ≤ AuxStruct101.aux_sym_3042 := by exact_mod_cast h_step_16459
      calc AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 2 ≤ AuxStruct101.a₀ / E.P := div_le_div_of_nonneg_left ha₀.le h_step_5230 h_step_8840
        _ ≤ (AuxStruct101.aux_sym_3042 : ℝ) * AuxStruct101.a₀ / E.P := by
          rw [mul_div_assoc]
          exact le_mul_of_one_le_left (div_nonneg ha₀.le h_step_5230.le) hm
    have heq : E.g.β = AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 2 * (R.q₀ : ℝ)⁻¹ := by
      rw [hβ]
      field_simp
      try ring
    calc E.g.β * (E.Z ^ k')⁻¹ ≤ E.g.β * 1 := mul_le_mul_of_nonneg_left hz h_step_45916
      _ = AuxStruct101.a₀ / (R.q₀ : ℝ) ^ 2 * (R.q₀ : ℝ)⁻¹ := by rw [mul_one, heq]
      _ ≤ AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-80 : ℝ) := mul_le_mul h_step_7999 h80 (inv_nonneg.2 h_step_54865.le) h_step_14106
      _ ≤ AuxStruct101.aux_sym_2818 p.1 * (AuxStruct101.x ^ (-8 : ℝ) / 8) := mul_le_mul_of_nonneg_left aux_sym_5044 h_step_14106
  have h_step_36130 : 0 ≤ AuxStruct101.aux_sym_2818 p.1 * AuxStruct101.x ^ (-8 : ℝ) := mul_nonneg h_step_14106 (Real.rpow_nonneg hx0.le _)
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left hsum h_step_43196) le_rfl) ?_
  rw [mul_add]
  linarith

end aux_sym_10207.AuxNs601

end
