module

public import Proofs.Measure.MeasureGaloisNumberFieldEqZero5
public import Proofs.Measure.MeasureNumberFieldDist
public import Proofs.Galois.GaloisNumberFieldDistLe13

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs127

theorem aux_le_lem_3189 {Z x : ℝ} (aux_sym_5944 : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ κ) (j : ℕ) :
    x * (Z ^ (j + κ))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_step_1054 : 0 < Z := lt_of_lt_of_le one_pos aux_sym_5944
  have hp : 0 < Z ^ κ := pow_pos h_step_1054 κ
  have hq : 0 < Z ^ j := pow_pos h_step_1054 j
  calc x * (Z ^ (j + κ))⁻¹ ≤ Z ^ κ * (Z ^ (j + κ))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos h_step_1054 _).le)
    _ = (Z ^ j)⁻¹ := by rw [pow_add]; field_simp

theorem aux_le_lem_6511 {Z : ℝ} (aux_sym_5944 : 2 ≤ Z) (j : ℕ) : 2 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_step_1054 : 0 < Z := by linarith
  have hq : 0 < Z ^ j := pow_pos h_step_1054 j
  rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  have : 2 * Z⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h_step_1054]; exact aux_sym_5944
  calc (Z ^ j)⁻¹ * (2 * Z⁻¹) ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hq.le)
    _ = (Z ^ j)⁻¹ := mul_one _

def aux_sym_23 {M : ℕ} (w : Fin M → ℝ≥0) (A : Finset (Fin M)) : Fin M → ℝ≥0 := fun j => if j ∈ A then w j else 0

theorem le_of_nnreal_finset_lem_3 {M : ℕ} {w : Fin M → ℝ≥0} (hw : w ≤ 1) (A : Finset (Fin M)) : aux_sym_23 w A ≤ 1 := by
  intro j
  unfold aux_sym_23
  split_ifs
  · exact hw j
  · exact zero_le_one

theorem nnreal_le_lem_16 {M : ℕ} (i : Fin M) : (Pi.single i 1 : Fin M → ℝ≥0) ≤ 1 := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem eq_zero_of_nnreal_finset_lem_2 {M : ℕ} (w : Fin M → ℝ≥0) {A : Finset (Fin M)} {k : Fin M} (hk : k ∉ A) : aux_sym_23 w A k = 0 := by
  simp [aux_sym_23, hk]

theorem finset_eq_lem_160 {E : AuxNs3964 L} (F : E.AuxNs6642) (w : Fin F.M → ℝ≥0) (A : Finset (Fin F.M)) :
    AuxNs17.aux_decl_365 Finset.univ (fun j => w j • F.aux_sym_3549 j) A = F.aux_sym_4159 (aux_sym_23 w A) := by
  unfold AuxNs17.aux_decl_365 AuxNs6642.aux_sym_4159 aux_sym_23
  congr 1
  funext j
  split_ifs <;> simp

end MeasureGaloisNs127

theorem nnreal_sum_le_lem_6 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w w' : Fin F.M → ℝ≥0, w ≤ 1 → w' ≤ 1 →
      (∑ j, (w j : ℝ) * w' j) * F.aux_decl_458 ^ 2 - (E.Z ^ k)⁻¹ ≤ aux_sym_6129 (F.aux_sym_4159 w) (F.aux_sym_4159 w') := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := nnreal_eq_zero_lem_19 hH κ (k + κ + κ)
  obtain ⟨c₂, h₂⟩ := aux_eq_lem_11342 (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM w w' hw hw' => ?_⟩
  have aux_sym_4735 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have aux_sym_2947 : E.AuxNs149 c₂ := hE.mono (le_max_right _ _)
  have aux_sym_5944 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  set e : ℝ := (E.Z ^ (k + κ + κ))⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have aux_sym_7333 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have hoff : ∀ i j : Fin F.M, i ≠ j → -e ≤ aux_sym_6129 (F.aux_sym_3549 j) (F.aux_sym_3549 i) := by
    intro i j hij
    have h := (h₁ E aux_sym_4735 F hM (Pi.single i 1) j (MeasureGaloisNs127.nnreal_le_lem_16 i)
      (by simp [hij.symm])).2
    rwa [F.aux_eq_lem_11723] at h
  have aux_sym_10077 : ∀ j : Fin F.M, (w j : ℝ) * F.aux_decl_458 ^ 2 - F.M * e ≤ aux_sym_6129 (F.aux_sym_3549 j) (F.aux_sym_4159 w) := by
    intro j
    have hsum := AuxNs17.sum_le_of_finset_lem_24 Finset.univ (fun i => w i • F.aux_sym_3549 i) (F.aux_sym_3549 j)
    have h_step_12338 : ∀ i : Fin F.M, (if i = j then (w j : ℝ) * F.aux_decl_458 ^ 2 else 0) - e ≤ aux_sym_6129 (F.aux_sym_3549 j) (w i • F.aux_sym_3549 i) := by
      intro i
      rw [eq_of_nnreal_lem_359]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, aux_sym_2604, h₂ E aux_sym_2947 F i]
        linarith
      · rw [if_neg hij]
        have h1 := hoff i j hij
        have hwi : (w i : ℝ) ≤ 1 := by exact_mod_cast hw i
        have h_step_25225 : (0 : ℝ) ≤ w i := (w i).2
        nlinarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_step_12338 i
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    exact hs.trans hsum
  have hcol := AuxNs17.sum_le_of_finset_lem_24 Finset.univ (fun j => w' j • F.aux_sym_3549 j) (F.aux_sym_4159 w)
  have h_step_22814 : ∀ j : Fin F.M, (w j : ℝ) * w' j * F.aux_decl_458 ^ 2 - F.M * e ≤ aux_sym_6129 (F.aux_sym_4159 w) (w' j • F.aux_sym_3549 j) := by
    intro j
    rw [eq_of_nnreal_lem_359, aux_sym_876]
    have h_step_10780 : (w' j : ℝ) ≤ 1 := by exact_mod_cast hw' j
    have h_step_25430 : (0 : ℝ) ≤ w' j := (w' j).2
    have := aux_sym_10077 j
    have h_step_14710 : 0 ≤ (F.M : ℝ) * e := mul_nonneg aux_sym_7333 he0
    nlinarith
  have aux_sym_4074 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_step_22814 j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul] at aux_sym_4074
  have hnum : (F.M : ℝ) * (F.M * e) ≤ (E.Z ^ k)⁻¹ :=
    (mul_le_mul_of_nonneg_left (MeasureGaloisNs127.aux_le_lem_3189 (by linarith) hM (k + κ)) aux_sym_7333).trans
      (MeasureGaloisNs127.aux_le_lem_3189 (by linarith) hM k)
  calc (∑ j, (w j : ℝ) * w' j) * F.aux_decl_458 ^ 2 - (E.Z ^ k)⁻¹
      ≤ (∑ j, (w j : ℝ) * w' j) * F.aux_decl_458 ^ 2 - F.M * (F.M * e) := by linarith
    _ ≤ aux_sym_6129 (F.aux_sym_4159 w) (F.aux_sym_4159 w') := aux_sym_4074.trans hcol

theorem nnreal_sum_le_lem_5 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → aux_sym_2804 (F.aux_sym_4159 w) ^ 2 ≤ (∑ j, (w j : ℝ) ^ 2) * F.aux_decl_458 ^ 2 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := nnreal_eq_zero_lem_19 hH κ (k + 1 + κ)
  obtain ⟨c₂, h₂⟩ := aux_eq_lem_11342 (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM w hw => ?_⟩
  have aux_sym_4735 : E.AuxNs149 c₁ := hE.mono (le_max_left _ _)
  have aux_sym_2947 : E.AuxNs149 c₂ := hE.mono (le_max_right _ _)
  have aux_sym_5944 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  set e : ℝ := (E.Z ^ (k + 1 + κ))⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have aux_sym_7333 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have key : aux_sym_2804 (AuxNs17.aux_decl_365 Finset.univ (fun j => w j • F.aux_sym_3549 j) Finset.univ) ^ 2 ≤
      (∑ j ∈ Finset.univ, (w j : ℝ) ^ 2 * F.aux_decl_458 ^ 2) + ((Finset.univ : Finset (Fin F.M)).card : ℝ) * (2 * e) := by
    refine AuxNs17.of_finset_lem_376 Finset.univ (fun A => aux_sym_2804 (AuxNs17.aux_decl_365 Finset.univ (fun j => w j • F.aux_sym_3549 j) A) ^ 2 ≤
      (∑ j ∈ A, (w j : ℝ) ^ 2 * F.aux_decl_458 ^ 2) + (A.card : ℝ) * (2 * e)) ?_ ?_
    · simp [AuxNs17.aux_lem_27471]
    · intro A k' _ _ h_step_54914 aux_sym_8526 hQ
      show aux_sym_2804 (AuxNs17.aux_decl_365 Finset.univ (fun j => w j • F.aux_sym_3549 j) (insert k' A)) ^ 2 ≤
        (∑ j ∈ insert k' A, (w j : ℝ) ^ 2 * F.aux_decl_458 ^ 2) + ((insert k' A).card : ℝ) * (2 * e)
      rw [aux_sym_8526 _ (fun j => w j • F.aux_sym_3549 j), aux_eq_lem_15214, Finset.sum_insert h_step_54914, Finset.card_insert_of_notMem h_step_54914,
        aux_eq_lem_14871, h₂ E aux_sym_2947 F k', aux_sym_1725, MeasureGaloisNs127.finset_eq_lem_160]
      have ho := (h₁ E aux_sym_4735 F hM (MeasureGaloisNs127.aux_sym_23 w A) k' (MeasureGaloisNs127.le_of_nnreal_finset_lem_3 hw A)
        (MeasureGaloisNs127.eq_zero_of_nnreal_finset_lem_2 w h_step_54914)).1
      have hr := AuxNs6675.aux_le_lem_9866 E.S (F.aux_sym_3549 k') (F.aux_sym_4159 (MeasureGaloisNs127.aux_sym_23 w A))
      rw [MeasureGaloisNs127.finset_eq_lem_160] at hQ
      have hwk : (w k' : ℝ) ≤ 1 := by exact_mod_cast hw k'
      have h_step_21136 : (0 : ℝ) ≤ w k' := (w k').2
      have hip : (w k' : ℝ) * aux_sym_6129 (F.aux_sym_3549 k') (F.aux_sym_4159 (MeasureGaloisNs127.aux_sym_23 w A)) ≤ e := by
        have := hr.trans ho
        nlinarith
      push_cast
      nlinarith
  rw [AuxNs17.eq_of_finset_lem_56] at key
  have hnum : (F.M : ℝ) * (2 * e) ≤ (E.Z ^ k)⁻¹ := by
    have h1 := MeasureGaloisNs127.aux_le_lem_3189 (by linarith) hM (k + 1)
    have h2 := MeasureGaloisNs127.aux_le_lem_6511 aux_sym_5944 k
    nlinarith
  rw [Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul] at key
  exact key.trans (by linarith)

theorem dist_nnreal_le_lem_28 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 →
      dist (E.S.aux_sym_27 (F.aux_sym_4159 w)) (aux_sym_4518 Finset.univ fun j => w j • E.S.aux_sym_27 (F.aux_sym_3549 j)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := nnreal_eq_zero_lem_19 hH κ (2 * (k + 1 + κ))
  refine ⟨c₁, fun E hE F hM w hw => ?_⟩
  have aux_sym_5944 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  set t : ℝ := (E.Z ^ (k + 1 + κ))⁻¹ with ht
  have aux_sym_9449 : 0 ≤ t := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have he : (E.Z ^ (2 * (k + 1 + κ)))⁻¹ = t ^ 2 := by rw [ht, pow_mul', inv_pow]
  have aux_sym_7333 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have key : dist (E.S.aux_sym_27 (AuxNs17.aux_decl_365 Finset.univ (fun j => w j • F.aux_sym_3549 j) Finset.univ))
      (AuxNs17.aux_decl_365 Finset.univ (fun j => w j • E.S.aux_sym_27 (F.aux_sym_3549 j)) Finset.univ) ≤
      ((Finset.univ : Finset (Fin F.M)).card : ℝ) * (2 * t) := by
    refine AuxNs17.of_finset_lem_376 Finset.univ (fun A => dist (E.S.aux_sym_27 (AuxNs17.aux_decl_365 Finset.univ (fun j => w j • F.aux_sym_3549 j) A))
      (AuxNs17.aux_decl_365 Finset.univ (fun j => w j • E.S.aux_sym_27 (F.aux_sym_3549 j)) A) ≤ (A.card : ℝ) * (2 * t)) ?_ ?_
    · have hr0 : E.S.aux_sym_27 0 = 0 := by
        have h0 := AuxNs2966.GaloisNumberFieldNs95.aux_sym_925 E.S 0 0
        simpa using h0
      simp [AuxNs17.aux_lem_27471, hr0]
    · intro A k' _ _ h_step_54914 aux_sym_8526 hQ
      show dist (E.S.aux_sym_27 (AuxNs17.aux_decl_365 Finset.univ (fun j => w j • F.aux_sym_3549 j) (insert k' A)))
        (AuxNs17.aux_decl_365 Finset.univ (fun j => w j • E.S.aux_sym_27 (F.aux_sym_3549 j)) (insert k' A)) ≤ ((insert k' A).card : ℝ) * (2 * t)
      rw [aux_sym_8526 _ (fun j => w j • F.aux_sym_3549 j), aux_sym_8526 _ (fun j => w j • E.S.aux_sym_27 (F.aux_sym_3549 j)), Finset.card_insert_of_notMem h_step_54914]
      rw [MeasureGaloisNs127.finset_eq_lem_160] at hQ ⊢
      set P := F.aux_sym_4159 (MeasureGaloisNs127.aux_sym_23 w A)
      set Q := AuxNs17.aux_decl_365 Finset.univ (fun j => w j • E.S.aux_sym_27 (F.aux_sym_3549 j)) A
      have ho := (h₁ E hE F hM (MeasureGaloisNs127.aux_sym_23 w A) k' (MeasureGaloisNs127.le_of_nnreal_finset_lem_3 hw A)
        (MeasureGaloisNs127.eq_zero_of_nnreal_finset_lem_2 w h_step_54914))
      rw [he] at ho
      have hwk : (w k' : ℝ) ≤ 1 := by exact_mod_cast hw k'
      have h_step_21136 : (0 : ℝ) ≤ w k' := (w k').2
      have hsq := AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_87 E.S (w k' • F.aux_sym_3549 k') P
      rw [AuxNs2966.GaloisNumberFieldNs95.aux_sym_925, aux_sym_1725, aux_sym_1725] at hsq
      have aux_sym_1538 : dist (E.S.aux_sym_27 (w k' • F.aux_sym_3549 k' ⊞₂ P)) (w k' • E.S.aux_sym_27 (F.aux_sym_3549 k') ⊞₂ E.S.aux_sym_27 P) ≤ 2 * t := by
        have aux_sym_6653 := dist_nonneg (x := E.S.aux_sym_27 (w k' • F.aux_sym_3549 k' ⊞₂ P)) (y := w k' • E.S.aux_sym_27 (F.aux_sym_3549 k') ⊞₂ E.S.aux_sym_27 P)
        have hb : dist (E.S.aux_sym_27 (w k' • F.aux_sym_3549 k' ⊞₂ P)) (w k' • E.S.aux_sym_27 (F.aux_sym_3549 k') ⊞₂ E.S.aux_sym_27 P) ^ 2 ≤ (2 * t) ^ 2 := by
          have h3 : (w k' : ℝ) * aux_sym_6129 (E.S.aux_sym_27 (F.aux_sym_3549 k')) (E.S.aux_sym_27 P) - (w k') * aux_sym_6129 (F.aux_sym_3549 k') P ≤ 2 * t ^ 2 := by
            nlinarith [ho.1, ho.2]
          nlinarith
        nlinarith
      have aux_sym_5488 := dist_lem_19 (w k' • E.S.aux_sym_27 (F.aux_sym_3549 k')) (E.S.aux_sym_27 P) (w k' • E.S.aux_sym_27 (F.aux_sym_3549 k')) Q
      rw [dist_self, zero_add] at aux_sym_5488
      have := dist_triangle (E.S.aux_sym_27 (w k' • F.aux_sym_3549 k' ⊞₂ P)) (w k' • E.S.aux_sym_27 (F.aux_sym_3549 k') ⊞₂ E.S.aux_sym_27 P)
        (w k' • E.S.aux_sym_27 (F.aux_sym_3549 k') ⊞₂ Q)
      push_cast
      linarith
  rw [AuxNs17.eq_of_finset_lem_56, AuxNs17.eq_of_finset_lem_56, Finset.card_univ, Fintype.card_fin] at key
  have hnum : (F.M : ℝ) * (2 * t) ≤ (E.Z ^ k)⁻¹ := by
    have h1 := MeasureGaloisNs127.aux_le_lem_3189 (by linarith) hM (k + 1)
    have h2 := MeasureGaloisNs127.aux_le_lem_6511 aux_sym_5944 k
    nlinarith
  exact key.trans hnum

end aux_sym_10207.AuxNs3964

end
