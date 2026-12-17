module
public import Mathlib

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs5455

def aux_decl_454 (e : ℕ → ℕ) (S : ℕ) : ℕ → ℕ := Function.update e S (e S + 1)

def listDef_33 (G : ℕ) : (ℕ → ℕ) → List ℕ → Prop
  | _, [] => True
  | e, S :: L => (∀ s < S, e s + G ≤ e (s + 1)) ∧ listDef_33 G (aux_decl_454 e S) L

theorem of_list_lem_38 (G : ℕ) (L₁ L₂ : List ℕ) (e : ℕ → ℕ) (h₁ : listDef_33 G e L₁)
    (h₂ : listDef_33 G (L₁.foldl aux_decl_454 e) L₂) : listDef_33 G e (L₁ ++ L₂) := by
  induction L₁ generalizing e with
  | nil => simpa using h₂
  | cons S L ih => exact ⟨h₁.1, ih (aux_decl_454 e S) h₁.2 (by simpa using h₂)⟩

theorem list_eq_lem_11 (S k : ℕ) (e : ℕ → ℕ) :
    (List.replicate k S).foldl aux_decl_454 e = Function.update e S (e S + k) := by
  induction k generalizing e with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons, ih]
    funext s
    simp only [aux_decl_454, Function.update_apply]
    split_ifs <;> omega

theorem list_lem_18 (G S k : ℕ) (e : ℕ → ℕ)
    (h : ∀ c, e S ≤ c → ∀ s < S, Function.update e S c s + G ≤ Function.update e S c (s + 1)) :
    listDef_33 G e (List.replicate k S) := by
  induction k generalizing e with
  | zero => trivial
  | succ k ih =>
    refine ⟨fun s hs => by simpa using h (e S) le_rfl s hs, ih _ fun c hc s hs => ?_⟩
    have hc' : e S ≤ c := by simp [aux_decl_454] at hc; omega
    have := h c hc' s hs
    simpa [aux_decl_454, Function.update_idem] using this

theorem finset_list_le_lem {m G : ℕ} {e e' : ℕ → ℕ} (hle : ∀ s ≤ m, e s ≤ e' s) (h0 : e' 0 = e 0)
    (hout : ∀ s, m < s → e' s = e s) (aux_sym_3898 : ∀ s < m, e s + G + 1 ≤ e (s + 1)) :
    ∃ L : List ℕ, (∀ S ∈ L, 1 ≤ S ∧ S ≤ m) ∧ listDef_33 G e L ∧ L.foldl aux_decl_454 e = e' ∧
      L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) := by
  induction m generalizing e with
  | zero =>
    have hee : e' = e := by
      funext s
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · exact h0
      · exact hout s hs
    exact ⟨[], by simp, trivial, by simp [hee], by simp⟩
  | succ m ih =>
    set k := e' (m + 1) - e (m + 1) with hk
    have h_step_3248 : e (m + 1) + k = e' (m + 1) := by have := hle (m + 1) le_rfl; omega
    set e₁ := Function.update e (m + 1) (e (m + 1) + k) with he₁
    have aux_sym_8036 : ∀ s, s ≠ m + 1 → e₁ s = e s := fun s hs => by simp [he₁, Function.update_apply, hs]
    obtain ⟨L₂, hS₂, hV₂, hF₂, h_step_11829⟩ := ih (e := e₁)
      (fun s hs => by rw [aux_sym_8036 s (by omega)]; exact hle s (by omega))
      (by rw [aux_sym_8036 0 (by omega)]; exact h0)
      (fun s hs => by
        by_cases h : s = m + 1
        · subst h; simp [he₁, h_step_3248]
        · rw [aux_sym_8036 s h]; exact hout s (by omega))
      (fun s hs => by rw [aux_sym_8036 s (by omega), aux_sym_8036 (s + 1) (by omega)]; exact aux_sym_3898 s (by omega))
    refine ⟨List.replicate k (m + 1) ++ L₂, ?_, ?_, ?_, ?_⟩
    · intro S hS
      rcases List.mem_append.mp hS with h | h
      · rw [(List.mem_replicate.mp h).2]; omega
      · have := hS₂ S h; omega
    · refine of_list_lem_38 G _ _ e (list_lem_18 G (m + 1) k e fun c hc s hs => ?_) ?_
      · simp only [Function.update_apply]
        by_cases h1 : s + 1 = m + 1
        · have hs' : s ≠ m + 1 := by omega
          rw [if_neg hs', if_pos h1]
          have aux_sym_4595 : s = m := by omega
          subst aux_sym_4595
          have := aux_sym_3898 s (by omega)
          omega
        · have hs' : s ≠ m + 1 := by omega
          rw [if_neg hs', if_neg h1]
          have := aux_sym_3898 s (by omega)
          omega
      · rw [list_eq_lem_11]; exact hV₂
    · rw [List.foldl_append, list_eq_lem_11]; exact hF₂
    · rw [List.sum_append, List.sum_replicate, smul_eq_mul, Finset.sum_range_succ]
      have h_step_44515 : ∑ s ∈ Finset.range (m + 1), (e' s - e₁ s) = ∑ s ∈ Finset.range (m + 1), (e' s - e s) :=
        Finset.sum_congr rfl fun s hs => by rw [aux_sym_8036 s (by simp at hs; omega)]
      rw [h_step_44515] at h_step_11829
      have h_step_50965 : m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) ≤
          (m + 1) * ∑ s ∈ Finset.range (m + 1), (e' s - e s) := Nat.mul_le_mul_right _ (by omega)
      calc k * (m + 1) + L₂.sum ≤ k * (m + 1) + (m + 1) * ∑ s ∈ Finset.range (m + 1), (e' s - e s) := by
            omega
        _ = (m + 1) * (∑ s ∈ Finset.range (m + 1), (e' s - e s) + (e' (m + 1) - e (m + 1))) := by
            rw [hk]; ring

end aux_sym_10207.AuxNs5455
