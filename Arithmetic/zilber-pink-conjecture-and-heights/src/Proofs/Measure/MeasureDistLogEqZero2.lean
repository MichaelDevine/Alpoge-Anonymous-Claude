module
public import Proofs.Measure.MeasureDistLog12
public import Proofs.Measure.MeasurableMeasureIntegrableEq41

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem aux_sym_4081 {L : Type} [aux_sym_7861 L] : (0 : aux_sym_6440 L).aux_sym_181 = 0 := by
  have h := aux_sym_6440.aux_eq_lem_2289 (0 : aux_sym_6440 L) 0
  rw [aux_sym_4249.aux_sym_10020.aux_sym_4274] at h
  linarith

variable (w : AuxNs1686)

theorem AuxNs1686.aux_eq_zero_lem_1168 (P : Nat.Primes) : w.A.auxDef_6224 P 0 = 0 := by
  have h := aux_sym_279.eq_of_nnreal_lem_449 P (0 : ℝ≥0) (0 : w.A.M.F)
  rw [aux_sym_4249.aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4249.aux_sym_10020.nnreal_eq_zero_lem_2] at h
  exact h

theorem AuxNs1686.of_nnreal_lem_461 {x : w.A.M.F} {R B e : ℝ} (h : w.aux_sym_49 x R B e) {c : ℝ≥0} (hc : c ≤ 1)
    (hR : 0 ≤ R) : w.aux_sym_49 (c • x) R B e := by
  obtain ⟨y, hy, hd⟩ := h
  have hB : 0 ≤ B := (AuxNs273.aux_sym_3481 w.d hy.fin).trans hy.ht
  have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, (hy.smul w.aux_sym_8186 c).mono (mul_le_of_le_one_left hR hc') (mul_le_of_le_one_left hB hc'), ?_⟩
  rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
  exact (mul_le_of_le_one_left dist_nonneg hc').trans hd

theorem AuxNs1686.dist_le_of_log_list_lem {ι : Type} (ω : AuxNs26) (z u : ι → w.A.M.F) {N : ℕ} {δ R₁ S B₀ e₀ H K m : ℝ}
    (hδ : 0 < δ) (h_step_21803 : δ ≤ S) (hR₁ : 0 ≤ R₁) (hS : N * R₁ ≤ S) (hK : 0 < K)
    (hm : m = 2000 * S * Real.log (2 * S / δ)) (hH : N * (B₀ + m) ≤ H) (l : List ι) (hl : l.length ≤ N)
    (hz : ∀ i ∈ l, w.A.AuxNs1526 (z i) ∧ AuxNs3783 (z i) δ R₁ ∧ w.d.D (z i) ≤ B₀ ∧ |(z i).aux_sym_181| ≤ 2 * δ ∧
      dist (z i) (u i) ≤ e₀ + 2 * δ) :
    w.A.AuxNs1526 ((l.map z).foldr (· ⊞₂ ·) 0) ∧ AuxNs3783 ((l.map z).foldr (· ⊞₂ ·) 0) δ (l.length * R₁) ∧
      w.d.D ((l.map z).foldr (· ⊞₂ ·) 0) ≤ l.length * (B₀ + m) ∧
      |((l.map z).foldr (· ⊞₂ ·) 0).aux_sym_181| ≤ l.length * (2 * δ) ∧
      dist ((l.map z).foldr (· ⊞₂ ·) 0) ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (e₀ + 2 * δ) ∧
      ω.AuxNs6603 (l.length * (H / (K * ω.Λ))) fun P =>
        dist (w.A.auxDef_6224 P ((l.map z).foldr (· ⊞₂ ·) 0)) ((l.map fun i => w.A.auxDef_6224 P (z i)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
    refine ⟨aux_sym_279.AuxNs1526.aux_sym_256, aux_lem_31007 hδ, le_of_eq (AuxNs273.aux_lem_13119 w.d), by simp [aux_sym_4081],
      (dist_self _).le, ω.aux_lem_2689 fun P _ => by simp [w.aux_eq_zero_lem_1168]⟩
  | cons i l ih =>
    have hl' : l.length ≤ N := by simp only [List.length_cons] at hl; omega
    obtain ⟨aux_sym_403, aux_sym_7331, aux_sym_1382, h_step_29560, aux_sym_9322⟩ := hz i List.mem_cons_self
    obtain ⟨aux_sym_4598, aux_sym_1612, aux_sym_10601, h_step_35544, aux_sym_5730, h_step_32034⟩ := ih hl' fun j hj => hz j (List.mem_cons_of_mem _ hj)
    have hk : (l.length : ℝ) + 1 ≤ N := by
      have : l.length + 1 ≤ N := by simpa only [List.length_cons] using hl
      exact_mod_cast this
    have hlen : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have h_step_46045 : R₁ ≤ S := by nlinarith
    have h_step_16911 : (l.length : ℝ) * R₁ ≤ S := by nlinarith
    have hS0 : 0 ≤ S := hδ.le.trans h_step_21803
    have hB₀ : 0 ≤ B₀ := (AuxNs273.aux_sym_3481 w.d aux_sym_403).trans aux_sym_1382
    have hm0 : 0 ≤ m := by
      rw [hm]
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      rw [le_div_iff₀ hδ]
      linarith
    obtain ⟨hD, hcol, h_step_23599⟩ :=
      w.dist_log_le_lem_32 hδ h_step_21803 aux_sym_403 aux_sym_4598 (aux_lem_3703 aux_sym_7331 h_step_46045) (aux_lem_3703 aux_sym_1612 h_step_16911)
    simp only [List.map_cons, List.foldr_cons, List.length_cons, Nat.cast_succ]
    refine ⟨aux_sym_403.box aux_sym_4598, ?_, ?_, ?_, ?_, ?_⟩
    · have e1 : ((l.length : ℝ) + 1) * R₁ = R₁ + l.length * R₁ := by ring
      rw [e1]
      exact AuxNs3783.box hδ aux_sym_7331 aux_sym_1612
    · have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
      rw [e1]
      linarith
    · rw [aux_sym_6440.aux_eq_lem_2289]
      have e1 : ((l.length : ℝ) + 1) * (2 * δ) = 2 * δ + l.length * (2 * δ) := by ring
      rw [e1]
      exact (abs_add_le _ _).trans (add_le_add h_step_29560 h_step_35544)
    · have e1 : ((l.length : ℝ) + 1) * (e₀ + 2 * δ) = (e₀ + 2 * δ) + l.length * (e₀ + 2 * δ) := by ring
      rw [e1]
      exact (aux_sym_4249.aux_sym_10020.dist_lem_19 _ _ _ _).trans (add_le_add aux_sym_9322 aux_sym_5730)
    · have hB : ∑ P ∈ ω.S, w.A.aux_sym_139 P (z i) ((l.map z).foldr (· ⊞₂ ·) 0) * Real.log P ≤ H := by
        refine (hcol ω.S).trans ?_
        have h1 : ((l.length : ℝ) + 1) * (B₀ + m) ≤ N * (B₀ + m) :=
          mul_le_mul_of_nonneg_right hk (add_nonneg hB₀ hm0)
        have e1 : ((l.length : ℝ) + 1) * (B₀ + m) = l.length * (B₀ + m) + (B₀ + m) := by ring
        rw [← hm]
        linarith
      have hM := ω.lt_of_log_sum_lem (fun P => w.A.aux_sym_139 P (z i) ((l.map z).foldr (· ⊞₂ ·) 0))
        (fun P => aux_sym_279.aux_le_lem_7000 P _ _) hK hB
      refine AuxNs26.AuxNs6603.mono ω (AuxNs26.AuxNs6603.aux_decl_400 ω h_step_32034 hM) (le_of_eq (by ring)) fun P _ hP => ?_
      obtain ⟨h1, h2⟩ := hP
      have hsq : dist (w.A.auxDef_6224 P (z i ⊞₂ (l.map z).foldr (· ⊞₂ ·) 0))
          (w.A.auxDef_6224 P (z i) ⊞₂ w.A.auxDef_6224 P ((l.map z).foldr (· ⊞₂ ·) 0)) ≤ √(8 * S * K) := by
        rw [← abs_of_nonneg dist_nonneg]
        refine Real.abs_le_sqrt ((h_step_23599 P).trans ?_)
        have : 0 ≤ 8 * S := by linarith
        exact mul_le_mul_of_nonneg_left h2.le this
      have h_step_45126 : dist (w.A.auxDef_6224 P (z i) ⊞₂ w.A.auxDef_6224 P ((l.map z).foldr (· ⊞₂ ·) 0))
          (w.A.auxDef_6224 P (z i) ⊞₂ (l.map fun j => w.A.auxDef_6224 P (z j)).foldr (· ⊞₂ ·) 0) ≤
          l.length * √(8 * S * K) := by
        refine (aux_sym_4249.aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact h1
      calc _ ≤ _ := dist_triangle _ (w.A.auxDef_6224 P (z i) ⊞₂ w.A.auxDef_6224 P ((l.map z).foldr (· ⊞₂ ·) 0)) _
        _ ≤ √(8 * S * K) + l.length * √(8 * S * K) := add_le_add hsq h_step_45126
        _ = ((l.length : ℝ) + 1) * √(8 * S * K) := by ring

end aux_sym_9833
