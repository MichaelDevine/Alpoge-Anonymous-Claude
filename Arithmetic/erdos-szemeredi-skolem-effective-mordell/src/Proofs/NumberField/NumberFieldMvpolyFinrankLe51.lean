module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank19
public import Proofs.NumberField.NumberFieldFinrankAlgHom6
public import Proofs.IntermediateField.IntermediateFieldNumberField6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.AuxNs2861
open Finset Real NumberField IsDedekindDomain Module aux_sym_5167.V.aux_sym_7037 Height

private lemma finrank_le_of_number_field_ring_hom_lem_8 {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']
    (φ : K' →+* K) : finrank ℚ K' ≤ finrank ℚ K :=
  LinearMap.finrank_le_finrank_of_injective (f := φ.toRatAlgHom.toLinearMap) φ.injective

private lemma aux_lem_20419 {K K' σ : Type} [Field K] [Field K'] (φ : K' →+* K) (e : ℕ) (t : σ → K')
    (h : aux_sym_6190 e t) : aux_sym_6190 e (fun i => φ (t i)) := by
  obtain ⟨H, hH, hb, h0⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have := DFunLike.congr_fun (MvPolynomial.comp_aeval t φ.toIntAlgHom) H
  simp only [AlgHom.comp_apply, h0, map_zero] at this
  simpa using this.symm

private lemma log_le_of_number_field_lem_33 {K : Type} [Field K] [NumberField K] (x : K) : aux_decl_372 (x - 1) ≤ aux_decl_372 x + Real.log 2 := by
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  have h := logHeight₁_sub_le x 1
  rw [logHeight₁_one, totalWeight_eq_finrank] at h
  unfold aux_decl_372
  rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

theorem aux_lem_30264 : auxDef_11445 := by
  intro aux_sym_8326 G aux_sym_527 r k g ε h_step_5822 h_step_47391 h_step_17449 K _ _ hK S s u T hT hs hu hS h_step_53037 h_step_3958 h_step_36500
  obtain ⟨K', _, _, φ, v, aux_sym_6589, hgen⟩ := aux_sym_9217 K (k + 1) (Fin.cons s u)
  have aux_sym_10642 : φ (v 0) = s := by simpa using aux_sym_6589 0
  have hvs : ∀ j : Fin k, φ (v j.succ) = u j := fun j => by simpa using aux_sym_6589 j.succ
  obtain ⟨h_step_9743, Q, h_step_22712, aux_sym_6647, hunit⟩ := aux_sym_188 K K' φ S
  have h_step_13311 : finrank ℚ K' ≤ finrank ℚ K := finrank_le_of_number_field_ring_hom_lem_8 φ
  have hs' : v 0 ≠ 0 := fun h => hs (by rw [← aux_sym_10642, h, map_zero])
  have hu' : ∀ j : Fin k, v j.succ ≠ 0 ∧ v j.succ ≠ 1 := fun j =>
    ⟨fun h => (hu j).1 (by rw [← hvs j, h, map_zero]), fun h => (hu j).2 (by rw [← hvs j, h, map_one])⟩
  have h_step_39585 : ¬ aux_sym_6190 (G g) (fun o : Option (Fin k) => o.elim (v 0) fun j => v j.succ) := by
    intro h
    apply h_step_36500
    convert aux_lem_20419 φ _ _ h using 2 with o
    cases o <;> simp [aux_sym_10642, hvs]
  have hQ : ∀ p ∉ Q, aux_sym_61 p (v 0) = 0 ∧ ∀ j : Fin k, aux_sym_61 p (v j.succ) = 0 := fun p hp =>
    ⟨hunit _ hs' (fun q hq => by rw [aux_sym_10642]; exact (hS q hq).1) p hp,
      fun j => hunit _ (hu' j).1 (fun q hq => by rw [hvs j]; exact (hS q hq).2 j) p hp⟩
  have main := aux_sym_527 g k h_step_5822 K' (h_step_13311.trans (hK.trans h_step_47391))
    (v 0) (fun j => v j.succ) hs' hu' h_step_39585 Q hQ
  set d' : ℝ := (finrank ℚ K' : ℝ) with h_step_9561
  have hd' : 1 ≤ d' := by
    have := finrank_pos (R := ℚ) (M := K')
    rw [h_step_9561]; exact_mod_cast this
  have hlh : ∀ x : K', logHeight₁ x = d' * aux_decl_372 x := fun x => by
    unfold aux_decl_372; rw [← h_step_9561]; field_simp
  have h_step_21538 : ∀ j : Fin k, aux_decl_372 (v j.succ) = aux_decl_372 (u j) := fun j => by rw [← h_step_9743, hvs]
  have hX : 0 ≤ ∑ j, aux_decl_372 (u j) :=
    sum_nonneg fun j _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hsum : ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1)) ≤
      d' * (3 * ∑ j, aux_decl_372 (u j) + 2 * k * Real.log 2) := by
    calc ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))
        ≤ ∑ j : Fin k, d' * (3 * aux_decl_372 (u j) + 2 * Real.log 2) := by
          refine sum_le_sum fun j _ => ?_
          rw [hlh, hlh, ← h_step_21538]
          have := log_le_of_number_field_lem_33 (v j.succ)
          nlinarith
      _ = d' * (3 * ∑ j, aux_decl_372 (u j) + 2 * k * Real.log 2) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hε' : 3 ≤ ε * g := h_step_17449
  have hε : 0 < ε := by nlinarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have aux_sym_5417 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h_step_3747 : (logHeight₁ (v 0) + ∑ j : Fin k, (logHeight₁ (v j.succ) + 2 * logHeight₁ (v j.succ - 1))) /
      ((g : ℝ) + 1) ≤ d' * (T + ε * ∑ j, aux_decl_372 (u j) + 2 * k * Real.log 2) := by
    rw [div_le_iff₀ (by positivity)]
    have h0 : logHeight₁ (v 0) ≤ d' * T := by rw [hlh, ← h_step_9743, aux_sym_10642]; nlinarith
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have key : T + 3 * ∑ j, aux_decl_372 (u j) + 2 * k * Real.log 2 ≤
        (T + ε * ∑ j, aux_decl_372 (u j) + 2 * k * Real.log 2) * ((g : ℝ) + 1) := by
      nlinarith [mul_nonneg hT hg0, mul_nonneg (mul_nonneg hk aux_sym_5417) hg0, mul_le_mul_of_nonneg_right hε' hX,
        mul_nonneg hε.le hX]
    nlinarith [mul_le_mul_of_nonneg_left key (by linarith : (0 : ℝ) ≤ d')]
  have hdisc : Real.log |(discr K' : ℝ)| ≤ d' * (4 * r ^ 2 * T + 2 * r ^ 2) := by
    refine aux_sym_8326 r K' (k + 1) v T (h_step_13311.trans hK) hT hgen fun j => ?_
    rw [← h_step_9743, aux_sym_6589 j]
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa using h_step_53037
    · simpa using h_step_3958 i
  have h_step_54293 : (∑ q ∈ S, ∑ j, (max 0 (aux_sym_61 q (u j - 1)) : ℝ) * aux_sym_4393 q) / finrank ℚ K ≤
      (∑ p ∈ Q, ∑ j : Fin k, (max 0 (aux_sym_61 p (v j.succ - 1)) : ℝ) * aux_sym_4393 p) / d' := by
    rw [sum_comm, sum_div, sum_comm, sum_div]
    refine sum_le_sum fun j _ => ?_
    have := aux_sym_6647 (v j.succ - 1)
    rwa [map_sub, map_one, hvs] at this
  have hQ' : ∑ p ∈ Q, aux_sym_4393 p ≤ (∑ q ∈ S, aux_sym_4393 q) * d' := by
    rwa [div_le_iff₀ (by linarith)] at h_step_22712
  have hG : (G g : ℝ) ≤ G g * d' := le_mul_of_one_le_right (Nat.cast_nonneg _) hd'
  refine h_step_54293.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have aux_sym_969 : d' * (2 * k * Real.log 2) ≤ d' * (2 * k) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  linarith [main, h_step_3747, hdisc, aux_sym_969, hQ', hG]

end AuxNs3019.AuxNs6261.AuxNs2861
