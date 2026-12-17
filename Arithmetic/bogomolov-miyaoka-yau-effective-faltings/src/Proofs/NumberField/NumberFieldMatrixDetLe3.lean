import Proofs.NumberField.NumberFieldMatrixLog3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs4232

theorem le_of_matrix_det_lem_41 {t : Matrix (Fin 2) (Fin 2) ℤ} (h : t.det = 1) : 1 ≤ aux_sym_109 t := by
  by_contra hlt
  have h0 : ∀ i j, t i j = 0 := fun i j => by
    have hle := Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (t p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    unfold aux_sym_109 at hlt
    exact Int.natAbs_eq_zero.1 (by simp only at hle; omega)
  rw [Matrix.det_fin_two, h0 0 0, h0 0 1] at h
  simp at h

theorem aux_sym_90 {A : AuxStruct6} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.AuxStruct209 k R H N z) {s : A.AuxStruct4}
    (hs : ∀ v, s ≠ N v) : C.E.aux_sym_10349 ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.aux_sym_378 v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [aux_sym_10033.AuxStruct29.aux_sym_378, C.E.cast v, C.aux_sym_9587 v, aux_sym_9362, AuxNs2799.aux_sym_118, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem log_finset_le_lem_47 (step : AuxNs3802.AuxNs3790) (zero : AuxNs3802.auxDef_1260) {A : AuxStruct6} {k : ℕ} (E : A.B.AuxNs3693 k)
    (s : A.AuxStruct4) (hp : E.aux_sym_10349 ((s : A.F), 1)) (n : ℕ) :
    -∑ j ∈ Finset.range n, A.aux_sym_377 ((E.aux_decl_973 (j + 1)).map (aux_sym_8762 ((s : A.F), 1) (j + 1))) ≤
      -A.dg.deg (AuxNs3802.auxDef_12954 E s n) + (n : ℝ) ^ 2 * Real.log 2 := by
  induction n with
  | zero => simp [zero A]
  | succ n ih =>
    have h := step A E s hp n
    have hl : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    rw [Finset.sum_range_succ]
    push_cast
    nlinarith

theorem log_le_lem_782 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + 2 * x) ≤ 2 * x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + 2 * x)
  linarith

end AuxNs4232

open AuxNs4232 in
theorem aux_decl_491 : AuxNs3802.AuxNs1164 → AuxNs3802.AuxNs3749 → AuxNs3802.auxDef_1260 → AuxNs3802.AuxNs3790 →
    AuxNs3802.AuxNs4483 → AuxNs3802.logFinsetSumDef_4 → AuxNs4232 := by
  intro fiber sum zero step taylor aux_sym_9676 A k R H N z C s hs
  obtain ⟨hf, hl⟩ := fiber A C s hs
  refine ⟨hf, hl, ?_⟩
  have hp := aux_sym_90 C hs
  have hR : C.E.aux_sym_5734 = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, C.range]
  have hx : (C.E.aux_sym_5734 : ℝ) = k * R := by exact_mod_cast hR
  rw [AuxStruct6.AuxStruct209.aux_sym_347, sum A C.E _ hp]
  have hD : 0 ≤ ∑ v, A.D (z v) :=
    Finset.sum_nonneg fun v _ => A.aux_sym_3481 (C.aux_sym_5829 v ▸ C.E.fin v)
  rcases Nat.eq_zero_or_pos C.E.aux_sym_5734 with h0 | h1
  · have hk : (k : ℝ) * R = 0 := by rw [← hx, h0]; simp
    simp only [h0, mul_zero, Finset.range_zero, Finset.sum_empty, neg_zero, aux_sym_10964, hk]
    simpa using hD
  · have aux_sym_3364 := log_finset_le_lem_47 step zero C.E s hp (2 * C.E.aux_sym_5734)
    have hw : A.B.toAuxStruct53.AuxNs457 (C.E.aux_decl_973 (2 * C.E.aux_sym_5734)) :=
      (C.E.aux_lem_23312 (fun v => (C.E.fin v).2) (2 * C.E.aux_sym_5734) (2 * C.E.aux_sym_5734)).2
    have aux_sym_8814 := taylor A s (2 * C.E.aux_sym_5734) (C.E.aux_decl_973 (2 * C.E.aux_sym_5734)) hw
    have aux_sym_7426 := aux_sym_9676 A C.E (2 * C.E.aux_sym_5734) ∅ h1 (by omega)
    simp only [C.aux_sym_5829, C.aux_sym_7207, Finset.sum_empty, add_zero, Finset.sum_neg_distrib] at aux_sym_7426
    unfold AuxNs3802.auxDef_12954 at aux_sym_3364
    push_cast at aux_sym_3364 aux_sym_8814 aux_sym_7426
    rw [hx] at aux_sym_3364 aux_sym_8814 aux_sym_7426
    obtain ⟨v⟩ : Nonempty (Fin k) := by
      by_contra aux_sym_8036
      rw [not_nonempty_iff] at aux_sym_8036
      simp [aux_sym_10033.AuxStruct29.aux_sym_5734] at h1
    have hH : (1 : ℝ) ≤ H := by
      have := (le_of_matrix_det_lem_41 (C.E.one v)).trans (C.aux_sym_7207 ▸ C.E.bound v)
      exact_mod_cast this
    have hx1 : (1 : ℝ) ≤ k * R := by rw [← hx]; exact_mod_cast h1
    have hL2 : Real.log 2 ≤ Real.log (2 * H * (k * R)) :=
      Real.log_le_log two_pos (by nlinarith)
    have aux_sym_7560 := Real.log_two_gt_d9
    have aux_sym_5417 := log_le_lem_782 (by linarith : (0 : ℝ) ≤ k * R)
    set x : ℝ := k * R
    set L := Real.log (2 * H * x)
    have h2 : x ^ 2 * Real.log 2 ≤ x ^ 2 * L := by gcongr
    have h3 : x * Real.log (1 + 2 * x) ≤ x * (2 * x) := by gcongr
    have h4 : x ^ 2 ≤ x ^ 2 * (3 / 2 * L) := by
      have : (1 : ℝ) ≤ 3 / 2 * L := by linarith
      nlinarith
    unfold aux_sym_10964
    nlinarith

end aux_sym_5167.aux_sym_10058.AuxNs263
