import Proofs.Matrix.MatrixZmodPrime2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

namespace AuxNs3593

variable {n : ℕ} {σ B : Type}

theorem eq_of_nnreal_lem_352 (a : Fin n → ℝ≥0) (i : Fin n) : aux_sym_5807 a i = a i + aux_sym_5807 a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have aux_sym_6589 : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [aux_sym_5807, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem eq_zero_of_nnreal_lem_38 (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : aux_sym_5807 a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def nnrealDef_65 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  aux_sym_5807 (fun j => a (top β, j)) l - aux_sym_5807 (fun j => a (bot β, j)) l

def aux_sym_5493 [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, nnrealDef_65 top bot a x.1 x.2 • nnrealDef_150 (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem eq_of_nnreal_lem_199 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : aux_sym_5493 top bot a (top β, i) = nnrealDef_65 top bot a β i := by
  simp only [aux_sym_5493, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [nnrealDef_150]
  · rintro ⟨β', j⟩ _ aux_sym_8036
    simp only [nnrealDef_150]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact aux_sym_8036 (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem eq_of_nnreal_lem_321 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : aux_sym_5493 top bot a (bot β, i) = nnrealDef_65 top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [aux_sym_5493, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have h_step_12338 : ∀ x : B × Fin n, nnrealDef_65 top bot a x.1 x.2 * nnrealDef_150 (top x.1) (bot x.1) x.2 (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then nnrealDef_65 top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [nnrealDef_150]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [h_step_12338]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ aux_sym_8036
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact aux_sym_8036 (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, nnrealDef_65, eq_zero_of_nnreal_lem_38 _ (by omega), eq_zero_of_nnreal_lem_38 _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem eq_zero_of_nnreal_lem_46 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : aux_sym_5493 top bot a (r, i) = 0 := by
  simp only [aux_sym_5493, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [nnrealDef_150]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

theorem aux_le_lem_2767 {x y : Fin n → ℝ≥0} (hI : aux_sym_437 x y) (i : Fin n) :
    aux_sym_5807 x i - aux_sym_5807 y i ≤ x i ∧ x i - (aux_sym_5807 x i - aux_sym_5807 y i) = aux_sym_5807 y i - aux_sym_5807 x ((i : ℕ) + 1) ∧
    aux_sym_5807 x ((i : ℕ) + 1) - aux_sym_5807 y ((i : ℕ) + 1) ≤ y i ∧
    y i - (aux_sym_5807 x ((i : ℕ) + 1) - aux_sym_5807 y ((i : ℕ) + 1)) = aux_sym_5807 y i - aux_sym_5807 x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨h_step_48525, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := eq_of_nnreal_lem_352 x i
  have hy := eq_of_nnreal_lem_352 y i
  have r1 : ((aux_sym_5807 x i - aux_sym_5807 y i : ℝ≥0) : ℝ) = aux_sym_5807 x i - aux_sym_5807 y i := NNReal.coe_sub h1
  have r2 : ((aux_sym_5807 x ((i : ℕ) + 1) - aux_sym_5807 y ((i : ℕ) + 1) : ℝ≥0) : ℝ) = aux_sym_5807 x ((i : ℕ) + 1) - aux_sym_5807 y ((i : ℕ) + 1) :=
    NNReal.coe_sub h_step_48525
  have aux_sym_1252 : ((aux_sym_5807 y i - aux_sym_5807 x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = aux_sym_5807 y i - aux_sym_5807 x ((i : ℕ) + 1) := NNReal.coe_sub h3
  have hx' : (aux_sym_5807 x i : ℝ) = x i + aux_sym_5807 x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (aux_sym_5807 y i : ℝ) = y i + aux_sym_5807 y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have h_step_54981 : (aux_sym_5807 x ((i : ℕ) + 1) : ℝ) ≤ aux_sym_5807 y i := NNReal.coe_le_coe.mpr h3
  have h_step_16367 : (aux_sym_5807 y ((i : ℕ) + 1) : ℝ) ≤ aux_sym_5807 x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr h_step_48525
  have l1 : aux_sym_5807 x i - aux_sym_5807 y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have aux_sym_2187 : aux_sym_5807 x ((i : ℕ) + 1) - aux_sym_5807 y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, aux_sym_2187, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, aux_sym_1252]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub aux_sym_2187, r2, aux_sym_1252]; linarith

theorem le_of_nnreal_lem_3 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, aux_sym_437 (fun i => a (top β, i)) fun i => a (bot β, i)) : aux_sym_5493 top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [eq_of_nnreal_lem_199 top bot hinj]
      exact (aux_le_lem_2767 (hI β) i).1
    · rw [eq_of_nnreal_lem_321 top bot hinj]
      exact (aux_le_lem_2767 (hI β) i).2.2.1
  · push Not at h
    rw [eq_zero_of_nnreal_lem_46 top bot a r h]
    simp

theorem eq_of_nnreal_lem_202 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, aux_sym_437 (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - aux_sym_5493 top bot a) (top β, i) = (a - aux_sym_5493 top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, eq_of_nnreal_lem_199 top bot hinj, eq_of_nnreal_lem_321 top bot hinj]
  exact (aux_le_lem_2767 (hI β) i).2.1.trans (aux_le_lem_2767 (hI β) i).2.2.2.symm

end AuxNs3593

open AuxNs3593

theorem aux_lem_32072 : AuxNs3593 := by
  intro h_step_40271 h_step_5656 h_step_25942 h_step_37416 h_step_16311 h_step_2609 h_step_47995 h_step_27016 h_step_10567 p _ _ W n ζ ξ κ hn hp2 h_step_9502 h_step_54099 h_step_19766 h_step_41516 h_step_40153
  refine h_step_40271 p W n ξ κ ζ h_step_41516 (h_step_5656 p W n ξ κ ζ h_step_41516 ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have aux_sym_3753 : ∀ x : B × Fin n, ∃ c, WittMatrixZmodStruct ξ κ Z w top bot N s a
      (nnrealDef_65 top bot a x.1 x.2 • nnrealDef_150 (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have aux_sym_8036 : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := h_step_47995 h_step_10567 p W n ζ ξ κ hn hp2 h_step_9502 h_step_54099 h_step_19766 h_step_41516
      (h_step_2609 h_step_10567 h_step_27016 p W n ζ ξ κ hn hp2 h_step_9502 h_step_54099 h_step_19766 h_step_41516 h_step_40153) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : aux_sym_1256.aux_sym_7932 p)) (Finset.univ.image fun v => ((N v : AuxNs265 p).coeff 0 : aux_sym_1256.aux_sym_7932 p)))
      aux_sym_8036 hU hF
    exact ⟨_, h_step_16311 p W n ξ κ ζ h_step_41516 Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using aux_sym_3753
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, WittMatrixZmodStruct ξ κ Z w top bot N s a
      (∑ x ∈ S, nnrealDef_65 top bot a x.1 x.2 • nnrealDef_150 (top x.1) (bot x.1) x.2 + (a - aux_sym_5493 top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, h_step_37416 p W n ξ κ ζ h_step_41516 Z w top bot k N s a _ hU hF hinj (eq_of_nnreal_lem_202 top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, h_step_25942 p W n ξ κ ζ h_step_41516 Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← aux_sym_5493, add_tsub_cancel_of_le (le_of_nnreal_lem_3 top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
