module

public import Proofs.Measure.MeasureGaloisNumberFieldExists15
public import Proofs.Measure.MeasureGaloisNumberFieldEq17
public import Proofs.Measure.MeasureGaloisNumberField101
public import Proofs.Measure.MeasureNumberFieldDist
public import Proofs.Measure.MeasureGaloisNumberField169
public import Proofs.Measure.MeasureGaloisNumberFieldLe130
public import Proofs.Measure.MeasureGaloisNumberFieldLe262
public import Proofs.Measure.MeasureGaloisNumberFieldLe191
public import Proofs.Measure.MeasurableMeasureGaloisLe3
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4779
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_eq_zero_lem_1589 (E : AuxNs3964 L) {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} {X : aux_sym_1797 → aux_sym_8728 E.w.D q}
    (hf : E.AuxNs2627 m a q) (hX : AuxNs2909 X) : (E.ℛ.aux_sym_3555 a q X).aux_sym_181 = 0 := by
  obtain ⟨h1, hn, -, ha, hq⟩ := hf
  exact (E.indep.size _ _ ⟨m, q, inferInstance, a, a, X, h1, hn, ha, ha, hq, hX, rfl⟩).1.1

theorem sum_eq_of_finset_lem_159 (E : AuxNs3964 L) {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) :
    (aux_sym_4518 s u).aux_sym_181 = ∑ i ∈ s, (u i).aux_sym_181 := by
  have key : ∀ l : List E.w.W.M.F, (l.foldr (· ⊞₂ ·) 0).aux_sym_181 = (l.map aux_sym_6440.aux_sym_181).sum := by
    intro l
    induction l with
    | nil => simpa using aux_sym_6440.aux_sym_8397
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, aux_sym_6440.aux_eq_lem_2289, ih]
  unfold aux_sym_4518
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem aux_eq_zero_lem_1201 : ∀ κ : ℕ, ∃ κ' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
    F.p.aux_sym_181 = 0 ∧ F.aux_sym_7479.aux_sym_181 = 0 ∧ aux_sym_2804 F.p ≤ E.Z ^ κ' ∧ aux_sym_2804 F.aux_sym_7479 ≤ E.Z ^ κ' := by
  intro κ
  obtain ⟨aux_sym_2847, hR⟩ := aux_le_lem_8427 (L := L)
  obtain ⟨cF, hF⟩ := aux_le_lem_6974 (L := L)
  refine ⟨κ + 2, aux_sym_2847 + cF, fun E hE F hM => ?_⟩
  obtain ⟨h_step_34073, -, -, -⟩ := hF E (hE.mono (by omega)) F
  obtain ⟨hUX, h_step_47196, -, -⟩ := aux_lem_6457 F
  have h_step_47633 : E.AuxNs2627 F.m F.aux_sym_5344 F.q := h_step_34073 F.aux_sym_5344 (by simp) F.q (by simp)
  have aux_sym_6822 : E.AuxNs2627 F.m F.s F.q₁ := h_step_34073 F.s (by simp) F.q₁ (by simp)
  have hfy : E.AuxNs2627 F.m F.y F.q₁ := h_step_34073 F.y (by simp) F.q₁ (by simp)
  have h_step_22528 : ∀ k, AuxNs2909 (F.aux_sym_2741 k) := fun k => AuxNs3013.aux_lem_22944 E F.aux_sym_2741 h_step_47196 k
  have hp0 : F.p.aux_sym_181 = 0 := by
    show (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X ⊞₂ aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 k)).aux_sym_181 = 0
    rw [aux_sym_6440.aux_eq_lem_2289, aux_eq_zero_lem_1589 E h_step_47633 hUX, sum_eq_of_finset_lem_159,
      Finset.sum_eq_zero fun k _ => aux_eq_zero_lem_1589 E aux_sym_6822 (h_step_22528 k), add_zero]
  have h_step_15510 : F.aux_sym_7479.aux_sym_181 = 0 := by
    show (aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 k)).aux_sym_181 = 0
    rw [sum_eq_of_finset_lem_159]
    exact Finset.sum_eq_zero fun k _ => aux_eq_zero_lem_1589 E hfy (h_step_22528 k)
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hnr : ∀ {q : ℕ} [NeZero q] {a : aux_sym_4209 L} {X : aux_sym_1797 → aux_sym_8728 E.w.D q}, E.AuxNs2627 F.m a q → AuxNs2909 X →
      aux_sym_2804 (E.ℛ.aux_sym_3555 a q X) ≤ E.Z := by
    intro q _ a X hf hX
    have h := hR E (hE.mono (by omega)) F.m q a X hf hX
    have h0 := aux_sym_6881 (E.ℛ.aux_sym_3555 a q X)
    nlinarith
  have hsum : ∀ a : aux_sym_4209 L, E.AuxNs2627 F.m a F.q₁ →
      aux_sym_2804 (aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 a F.q₁ (F.aux_sym_2741 k)) ≤ E.Z ^ (κ + 1) := by
    intro a hf
    have h1 := aux_sym_10207.AuxNs1752.AuxNs2671.le_of_finset_lem_146 (E := E) Finset.univ fun k => E.ℛ.aux_sym_3555 a F.q₁ (F.aux_sym_2741 k)
    have h2 : ∑ k : Fin F.M, aux_sym_2804 (E.ℛ.aux_sym_3555 a F.q₁ (F.aux_sym_2741 k)) ≤ ∑ _k : Fin F.M, E.Z :=
      Finset.sum_le_sum fun k _ => hnr hf (h_step_22528 k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (F.M : ℝ) * E.Z ≤ E.Z ^ κ * E.Z := mul_le_mul_of_nonneg_right hM (by linarith)
    rw [pow_succ]
    linarith
  have h_step_10123 : E.Z ≤ E.Z ^ (κ + 1) := by simpa using pow_le_pow_right₀ aux_sym_1266 (show 1 ≤ κ + 1 by omega)
  have hZ2 : 2 * E.Z ^ (κ + 1) ≤ E.Z ^ (κ + 2) := by
    rw [show κ + 2 = (κ + 1) + 1 by omega, pow_succ E.Z (κ + 1)]; nlinarith [one_le_pow₀ (n := κ + 1) aux_sym_1266, E.aux_sym_5516]
  refine ⟨hp0, h_step_15510, ?_, ?_⟩
  · show aux_sym_2804 (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X ⊞₂ aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 k)) ≤ _
    have h1 := aux_sym_10207.AuxNs5123.aux_le_lem_3726 (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X) (aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 k))
    have h2 := hnr h_step_47633 hUX
    have h3 := hsum F.s aux_sym_6822
    linarith
  · have h3 := hsum F.y hfy
    have : aux_sym_2804 F.aux_sym_7479 ≤ E.Z ^ (κ + 1) := h3
    linarith [one_le_pow₀ (n := κ + 1) aux_sym_1266]

theorem aux_le_lem_8348 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642,
    (F.M : ℝ) ≤ E.Z ^ κ → (∀ j, -(E.Z ^ k)⁻¹ ≤ aux_sym_6129 (F.aux_sym_3549 j) F.p) ∧ -(E.Z ^ k)⁻¹ ≤ aux_sym_6129 F.p F.aux_sym_1951 := by
  intro κ k
  obtain ⟨cF, hF⟩ := aux_le_lem_6974 (L := L)
  refine ⟨cF + (k + 2 * κ + 3), fun E hE F hM => ?_⟩
  obtain ⟨h_step_34073, -, -, -⟩ := hF E (hE.mono (by omega)) F
  obtain ⟨hUX, h_step_47196, hUc, -⟩ := aux_lem_6457 F
  have h_step_22528 : ∀ k, AuxNs2909 (F.aux_sym_2741 k) := fun k => AuxNs3013.aux_lem_22944 E F.aux_sym_2741 h_step_47196 k
  have h_step_47633 : E.AuxNs2627 F.m F.aux_sym_5344 F.q := h_step_34073 F.aux_sym_5344 (by simp) F.q (by simp)
  have aux_sym_6822 : E.AuxNs2627 F.m F.s F.q₁ := h_step_34073 F.s (by simp) F.q₁ (by simp)
  have hfc : E.AuxNs2627 F.m F.c F.q := h_step_34073 F.c (by simp) F.q (by simp)
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have hneg : ∀ {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : aux_sym_4209 L} {X : aux_sym_1797 → aux_sym_8728 E.w.D q}
      {X' : aux_sym_1797 → aux_sym_8728 E.w.D q'}, E.AuxNs2627 F.m a q → E.AuxNs2627 F.m a' q' → AuxNs2909 X → AuxNs2909 X' →
      -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 (E.ℛ.aux_sym_3555 a q X) (E.ℛ.aux_sym_3555 a' q' X') := by
    intro q q' _ _ a a' X X' hf hf' hX hX'
    obtain ⟨h1, hn, -, ha, hq⟩ := hf
    obtain ⟨h_step_48525, hn', -, ha', hq'⟩ := hf'
    exact E.ℛ.aux_le_lem_4226 hc1 ⟨h1, hn, E.g, E.aux_sym_7415, E.fld_2971, ha⟩ ⟨h_step_48525, hn', E.g, E.aux_sym_7415, E.fld_2971, ha'⟩ hq hq' hX hX'
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg E.sc.aux_sym_1729.le (by positivity)
  have h_step_55761 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2 * κ + 1))⁻¹ := AuxNs6675.aux_le_lem_7702 E _ (hE.mono (by omega))
  set ε := E.sc.e * E.sc.T ^ 2 with hε
  have h_step_12248 : F.p = E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X ⊞₂ aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 k) := rfl
  have h1 : ∀ j, -((F.M : ℝ) + 1) * ε ≤ aux_sym_6129 (F.aux_sym_3549 j) F.p := by
    intro j
    rw [h_step_12248]
    have hb := aux_lem_27896 (F.aux_sym_3549 j) (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X) (aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 k))
    have ht := AuxNs17.sum_le_of_finset_lem_24 Finset.univ (fun k => E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 k)) (F.aux_sym_3549 j)
    have h0 : -ε ≤ aux_sym_6129 (F.aux_sym_3549 j) (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X) := hneg hfc h_step_47633 (hUc j) hUX
    have hs : ∑ _k : Fin F.M, (-ε) ≤ ∑ k : Fin F.M, aux_sym_6129 (F.aux_sym_3549 j) (E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 k)) :=
      Finset.sum_le_sum fun k _ => hneg hfc aux_sym_6822 (hUc j) (h_step_22528 k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith
  have h2 : -((F.M : ℝ) * ((F.M : ℝ) + 1)) * ε ≤ aux_sym_6129 F.p F.C := by
    have ht := AuxNs17.sum_le_of_finset_lem_24 Finset.univ F.aux_sym_3549 F.p
    have hl : ∀ l, -((F.M : ℝ) + 1) * ε ≤ aux_sym_6129 F.p (F.aux_sym_3549 l) := fun l => by rw [aux_sym_876]; exact h1 l
    have hs : ∑ _l : Fin F.M, (-((F.M : ℝ) + 1) * ε) ≤ ∑ l : Fin F.M, aux_sym_6129 F.p (F.aux_sym_3549 l) :=
      Finset.sum_le_sum fun l _ => hl l
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    have hC : aux_sym_4518 Finset.univ F.aux_sym_3549 = F.C := rfl
    rw [hC] at ht
    linarith
  have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.aux_sym_4649
  have hK : 0 ≤ (F.M : ℝ) * ((F.M : ℝ) + 1) * ε := by positivity
  have h3 : -((F.M : ℝ) * ((F.M : ℝ) + 1) * ε) ≤ aux_sym_6129 F.p F.aux_sym_1951 := by
    have aux_sym_7610 : aux_sym_6129 F.p F.aux_sym_1951 = (((F.M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * aux_sym_6129 F.p F.C := by
      show aux_sym_6129 F.p ((F.M : ℝ≥0)⁻¹ • F.C) = _
      rw [eq_of_nnreal_lem_359]
    rw [aux_sym_7610]
    push_cast
    have aux_sym_9449 : 0 ≤ (F.M : ℝ)⁻¹ := by positivity
    have aux_sym_799 : (F.M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1
    have h4 := mul_le_mul_of_nonneg_left h2 aux_sym_9449
    have h5 := mul_le_of_le_one_left hK aux_sym_799
    linarith
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have h_step_40890 : (F.M : ℝ) * ((F.M : ℝ) + 1) ≤ 2 * E.Z ^ (2 * κ) := by
    have h_step_45489 : (1 : ℝ) ≤ E.Z ^ κ := one_le_pow₀ aux_sym_1266
    have aux_sym_10106 : (F.M : ℝ) + 1 ≤ 2 * E.Z ^ κ := by linarith
    calc (F.M : ℝ) * ((F.M : ℝ) + 1) ≤ E.Z ^ κ * (2 * E.Z ^ κ) :=
          mul_le_mul hM aux_sym_10106 (by positivity) (by positivity)
      _ = 2 * E.Z ^ (2 * κ) := by rw [two_mul κ, pow_add]; ring
  have h_step_2030 : 2 * E.Z ^ (2 * κ) * (E.Z ^ (k + 2 * κ + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hA : 0 < E.Z ^ (2 * κ) := by positivity
    have hB : 0 < E.Z ^ k := by positivity
    rw [show E.Z ^ (k + 2 * κ + 1) = E.Z ^ (2 * κ) * E.Z ^ k * E.Z by rw [pow_succ, pow_add]; ring]
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have he : (E.Z ^ k)⁻¹ * (E.Z ^ (2 * κ) * E.Z ^ k * E.Z) = E.Z ^ (2 * κ) * E.Z := by
      field_simp
    rw [he]
    nlinarith
  have h_step_34892 : (F.M : ℝ) * ((F.M : ℝ) + 1) * ε ≤ (E.Z ^ k)⁻¹ := by
    have h7 := mul_le_mul h_step_40890 h_step_55761 hε0 (by positivity)
    linarith
  have h_step_41736 : ((F.M : ℝ) + 1) * ε ≤ (F.M : ℝ) * ((F.M : ℝ) + 1) * ε := by
    have h_step_21241 : 0 ≤ ((F.M : ℝ) + 1) * ε := by positivity
    nlinarith
  refine ⟨fun j => ?_, by linarith⟩
  have := h1 j
  linarith

end aux_sym_10207.AuxNs3964.AuxNs4779

end
