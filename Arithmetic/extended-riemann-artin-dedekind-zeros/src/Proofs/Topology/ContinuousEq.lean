module
public import Proofs.General.AuxLeLemmas193

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs38

open aux_sym_9833.AuxNs5789

theorem aux_eq_lem_11229 (γ e : ℝ) (N : ℕ) : aux_sym_338 γ e (N + 1) = aux_sym_153 γ e (aux_sym_338 γ e N) :=
  Function.iterate_succ_apply' (aux_sym_153 γ e) N 0

theorem aux_eq_zero_lem_1019 (γ e : ℝ) : aux_sym_338 γ e 0 = 0 := rfl

theorem aux_le_lem_8776 (γ e : ℝ) (N : ℕ) : 0 ≤ aux_sym_338 γ e N := by
  cases N with
  | zero => rw [aux_eq_zero_lem_1019]
  | succ N => rw [aux_eq_lem_11229]; exact aux_le_lem_103 _ _ _

theorem aux_mono_lem_154 (e : ℝ) (N : ℕ) : Monotone fun γ : ℝ => aux_sym_338 γ e N := by
  intro γ γ' h
  dsimp only
  induction N with
  | zero => rw [aux_eq_zero_lem_1019, aux_eq_zero_lem_1019]
  | succ N ih => rw [aux_eq_lem_11229, aux_eq_lem_11229]; exact aux_le_lem_109 h ih

theorem aux_eq_zero_lem_623 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : aux_sym_338 γ e N = 0 := by
  have hm : max (-e) 0 = 0 := max_eq_right (by linarith)
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [aux_eq_lem_11229, ih]
    funext i
    simp only [aux_sym_153, auxDef_4841, auxDef_2225, aux_sym_8356, Pi.zero_apply, max_eq_right hγ]
    split_ifs <;> simp [hm]

theorem aux_eq_lem_12237 {τ : ℝ} (hτ : 0 < τ) (γ e : ℝ) (N : ℕ) : aux_sym_338 (τ * γ) (τ * e) N = τ • aux_sym_338 γ e N := by
  induction N with
  | zero => rw [aux_eq_zero_lem_1019, aux_eq_zero_lem_1019, smul_zero]
  | succ N ih => rw [aux_eq_lem_11229, aux_eq_lem_11229, ih, aux_eq_lem_6660 hτ]

theorem aux_le_lem_9405 (γ e : ℝ) (N i : ℕ) :
    0 ≤ aux_sym_338 γ e N i - aux_sym_338 γ e N (i + 1) ∧ aux_sym_338 γ e N i - aux_sym_338 γ e N (i + 1) ≤ max γ 0 := by
  induction N generalizing i with
  | zero => rw [aux_eq_zero_lem_1019]; exact ⟨by simp, by simp⟩
  | succ N ih => rw [aux_eq_lem_11229]; exact aux_le_lem_6820 ih i

theorem aux_lem_23031 (γ e : ℝ) (N : ℕ) : Antitone (aux_sym_338 γ e N) :=
  antitone_nat_of_succ_le fun i => by linarith [(aux_le_lem_9405 γ e N i).1]

theorem continuous_lem_55 (e : ℝ) (N i : ℕ) : Continuous fun γ : ℝ => aux_sym_338 γ e N i := by
  induction N generalizing i with
  | zero => simp only [aux_eq_zero_lem_1019, Pi.zero_apply]; exact continuous_const
  | succ N ih =>
    simp only [aux_eq_lem_11229, aux_sym_153, auxDef_4841, auxDef_2225, aux_sym_8356]
    rcases i with _ | i
    · have h0 := ih 0
      have h1 := ih (0 + 1)
      simp only [↓reduceIte]
      fun_prop
    · have h0 := ih i
      have h1 := ih (i + 1)
      have h2 := ih (i + 1 + 1)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      fun_prop

end aux_sym_9833.AuxNs38
