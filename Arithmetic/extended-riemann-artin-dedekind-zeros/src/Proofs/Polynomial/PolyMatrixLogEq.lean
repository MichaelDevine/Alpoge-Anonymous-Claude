module

public import Proofs.Polynomial.PolyMatrixFinset11
public import Proofs.Polynomial.PolyMatrixSubmodule8
public import Proofs.Polynomial.PolyMatrixLogLe
public import Proofs.Measure.MeasureIntegrableIndicatorLe
public import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial aux_sym_10020

namespace AuxNs6776

namespace PolyMatrixNs16

variable {A : aux_sym_279} {k : ℕ}

theorem sum_eq_lem_883 {b : ℕ} (U : Fin k → Fin (2 * b) → A.M.Sub Unit) :
    aux_sym_3844.aux_sym_6360 (auxDef_7028 U) = ∑ v, ∑ m, aux_sym_3844.aux_sym_6360 (U v m) := by
  unfold auxDef_7028
  rw [aux_sym_3844.sum_eq_lem_443]
  simp only [aux_sym_10033.sum_eq_lem_866]

theorem sum_eq_lem_354 (f : Fin (2 * 1) → ℝ) : ∑ m, f m = f ⟨0, by norm_num⟩ + f ⟨1, by norm_num⟩ :=
  Fin.sum_univ_two f

def auxDef_14269 (z : Fin k → A.M.F) : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun v m => if (m : ℕ) = 0 then ⊥ else (z v).step 0

def auxDef_8774 : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun _ m => if (m : ℕ) = 0 then ⊥ else ⊤

def auxDef_6673 (z : Fin k → A.M.F) : Fin k → Fin (2 * 1) → A.M.Sub Unit :=
  fun v m => (z v).step (((1 : ℕ) : ℝ) - m)

theorem aux_eq_lem_16070 (z : Fin k → A.M.F) : aux_sym_2956 z 1 = auxDef_7028 (auxDef_6673 z) := rfl

theorem sum_eq_lem_606 (z : Fin k → A.M.F) :
    aux_sym_3844.aux_sym_6360 (auxDef_7028 (auxDef_6673 z)) = ∑ v, (aux_sym_3844.aux_sym_6360 ((z v).step 1) + aux_sym_3844.aux_sym_6360 ((z v).step 0)) ∧
    aux_sym_3844.aux_sym_6360 (auxDef_7028 (auxDef_14269 z)) = ∑ v, aux_sym_3844.aux_sym_6360 ((z v).step 0) ∧
    aux_sym_3844.aux_sym_6360 (auxDef_7028 (auxDef_8774 (A := A) (k := k))) = ∑ _v : Fin k, (1 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_eq_lem_883]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_eq_lem_354]
    simp [auxDef_6673]
  · rw [sum_eq_lem_883]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_eq_lem_354]
    simp [auxDef_14269, aux_sym_3844.aux_eq_zero_lem_1398]
  · rw [sum_eq_lem_883]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [sum_eq_lem_354]
    simp [auxDef_8774, aux_sym_3844.aux_eq_zero_lem_1398, aux_sym_3844.aux_eq_lem_930, A.toAuxStruct53.mass]

theorem aux_le_lem_3386 (y : A.M.F) (a : ℝ) : aux_sym_3844.aux_sym_6360 (y.step a) ≤ 1 := by
  calc aux_sym_3844.aux_sym_6360 (y.step a) ≤ aux_sym_3844.aux_sym_6360 (⊤ : A.M.Sub Unit) := aux_sym_3844.aux_le_lem_1915 le_top
    _ = 1 := by simp [aux_sym_3844.aux_eq_lem_930, A.toAuxStruct53.mass]

theorem aux_decl_20 (z : Fin k → A.M.F) (hz : ∀ v, A.AuxNs1526 (z v)) :
    (∀ v, Monotone (auxDef_6673 z v)) ∧ (∀ v, Monotone (auxDef_14269 z v)) ∧ (∀ v, Monotone (auxDef_8774 (A := A) (k := k) v)) ∧
    (∀ v m, auxDef_14269 z v m ≤ auxDef_6673 z v m) ∧ (∀ v m, auxDef_14269 z v m ≤ auxDef_8774 (A := A) (k := k) v m) ∧
    (∀ v m, A.AuxNs457 (auxDef_6673 z v m)) ∧ (∀ v m, A.AuxNs457 (auxDef_14269 z v m)) ∧ (∀ v m, A.AuxNs457 (auxDef_8774 (A := A) (k := k) v m)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v m m' h
    show (z v).step _ ≤ (z v).step _
    apply (z v).anti
    have : ((m : ℕ) : ℝ) ≤ ((m' : ℕ) : ℝ) := by exact_mod_cast h
    linarith
  · intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    simp only [auxDef_14269]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  · intro v m m' h
    have h' : (m : ℕ) ≤ m' := h
    simp only [auxDef_8774]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact bot_le
    · omega
    · exact le_rfl
  · intro v m
    simp only [auxDef_14269, auxDef_6673]
    split_ifs with h1
    · exact bot_le
    · apply (z v).anti
      have : (1 : ℝ) ≤ ((m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h1
      push_cast
      linarith
  · intro v m
    simp only [auxDef_14269, auxDef_8774]
    split_ifs
    · exact le_rfl
    · exact le_top
  · intro v m
    exact (hz v).2 _
  · intro v m
    simp only [auxDef_14269]
    split_ifs
    · exact aux_sym_279.aux_sym_9692
    · exact (hz v).2 _
  · intro v m
    simp only [auxDef_8774]
    split_ifs
    · exact aux_sym_279.aux_sym_9692
    · exact aux_sym_279.aux_sym_5968

end PolyMatrixNs16

open PolyMatrixNs16

theorem log_sum_le_lem_72 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : aux_sym_279) (d : AuxNs273 A) (k : ℕ) (node : Fin k → ℤ) (H R : ℕ)
    (z : Fin k → A.M.F), Function.Injective node → 1 ≤ H → (∀ v, |node v| ≤ H) → (∀ v, A.AuxNs1526 (z v)) →
    (∀ v, AuxNs2652 (z v) R) →
      AuxNs5395 node d 1 (aux_sym_2956 z 1) ≤ C * k * Real.log (2 * H) * ∑ v, aux_sym_2804 (z v) ^ 2 + C * aux_sym_9945 (6 * k) := by
  obtain ⟨C0, aux_sym_9176⟩ := aux_le_lem_7074
  refine ⟨2 * max C0 0, by positivity, fun A d k node H R z hinj hH aux_sym_10268 hz hR => ?_⟩
  have h_step_47210 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have aux_sym_5417 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have aux_sym_6613 : 0 ≤ aux_sym_9945 (6 * k) := aux_le_lem_949 _
  have h_step_54855 : 0 ≤ max C0 0 := le_max_right _ _
  have h_step_35525 : C0 ≤ max C0 0 := le_max_left _ _
  obtain ⟨h_step_19773, hmM, h_step_9677, h_step_22516, h_step_22545, h_step_53232, h_step_43837, hwB⟩ := aux_decl_20 z hz
  have h1 := aux_sym_9176 A d k node H 1 (auxDef_6673 z) (auxDef_14269 z) hinj hH aux_sym_10268 le_rfl h_step_19773 hmM h_step_22516 h_step_53232 h_step_43837
  have h2 := aux_sym_9176 A d k node H 1 (auxDef_8774 (A := A)) (auxDef_14269 z) hinj hH aux_sym_10268 le_rfl h_step_9677 hmM h_step_22545 hwB h_step_43837
  have h0 : AuxNs5395 node d 1 (auxDef_7028 (auxDef_8774 (A := A) (k := k))) = 0 := aux_eq_zero_lem_732 node d hinj
  obtain ⟨aux_sym_7881, aux_sym_2908, h_step_35810⟩ := sum_eq_lem_606 z
  rw [aux_sym_7881, aux_sym_2908] at h1
  rw [h_step_35810, aux_sym_2908] at h2
  have hA : ∑ v, (aux_sym_3844.aux_sym_6360 ((z v).step 1) + aux_sym_3844.aux_sym_6360 ((z v).step 0)) - ∑ v, aux_sym_3844.aux_sym_6360 ((z v).step 0) =
      ∑ v, aux_sym_3844.aux_sym_6360 ((z v).step 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hB : ∑ _v : Fin k, (1 : ℝ) - ∑ v, aux_sym_3844.aux_sym_6360 ((z v).step 0) = ∑ v, (1 - aux_sym_3844.aux_sym_6360 ((z v).step 0)) := by
    rw [← Finset.sum_sub_distrib]
  rw [hA] at h1
  rw [hB] at h2
  simp only [Nat.cast_one, mul_one] at h1 h2
  have h_step_48525 := (abs_le.1 h1).2
  have h2' := (abs_le.1 h2).1
  rw [h0] at h2'
  have ha : 0 ≤ ∑ v, aux_sym_3844.aux_sym_6360 ((z v).step 1) := Finset.sum_nonneg fun v _ => aux_sym_3844.aux_le_lem_9167 _
  have hb : 0 ≤ ∑ v, (1 - aux_sym_3844.aux_sym_6360 ((z v).step 0)) :=
    Finset.sum_nonneg fun v _ => by linarith [aux_le_lem_3386 (z v) 0]
  have hD : ∑ v, aux_sym_3844.aux_sym_6360 ((z v).step 1) + ∑ v, (1 - aux_sym_3844.aux_sym_6360 ((z v).step 0)) ≤ ∑ v, aux_sym_2804 (z v) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := MeasureIntegrableNs38.aux_le_lem_2178 (hR v)
    linarith
  have hN : 0 ≤ ∑ v, aux_sym_2804 (z v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hK : C0 * k * Real.log (2 * H) ≤ max C0 0 * k * Real.log (2 * H) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_35525 hk) aux_sym_5417
  have hK0 : 0 ≤ max C0 0 * k * Real.log (2 * H) := by positivity
  have e1 := mul_le_mul_of_nonneg_left hK (add_nonneg ha hb)
  have e2 := mul_le_mul_of_nonneg_right hD hK0
  have aux_sym_7858 := mul_le_mul_of_nonneg_right h_step_35525 aux_sym_6613
  have aux_sym_755 := mul_nonneg hN hK0
  rw [aux_eq_lem_16070]
  nlinarith [e1, e2, aux_sym_7858, aux_sym_755, h_step_48525, h2']

end AuxNs6776

end aux_sym_10207.aux_sym_4778
