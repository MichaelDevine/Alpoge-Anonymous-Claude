import Proofs.Metric.DistExpNnreal

open scoped NNReal
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

section ringHomDef_60
variable {B σ : Type} [Fintype B] [DecidableEq σ]

private theorem aux_eq_lem_9519 (top bot : B → σ) {c : B → ℤ}
    (Z : σ → auxDef_3536) (hc : ∀ β, c β = 0) : aux_sym_10771 (aux_sym_6676 top bot c) Z = Z := by
  funext α ω
  simp [aux_sym_10771, aux_sym_6676, hc]

private theorem aux_eq_lem_16147 {top bot : B → σ} (hs : auxDef_2870 top bot)
    (c : B → ℤ) (Z : σ → auxDef_3536) (β : B) :
    aux_sym_10771 (aux_sym_6676 top bot c) Z (bot β) = Z (bot β) := by
  funext ω
  simp [aux_sym_10771, aux_sym_6676, hs.2]

private theorem mem_of_finset_lem_70 [DecidableEq B] {top bot : B → σ}
    (hs : auxDef_2870 top bot) (c : B → ℤ) (Z : σ → auxDef_3536) {b : B} {s : Finset B}
    (hb : b ∉ s) :
    aux_sym_10771 (aux_sym_6676 top bot fun β => if β ∈ insert b s then c β else 0) Z =
      auxDef_9074 (aux_sym_10771 (aux_sym_6676 top bot fun β => if β ∈ s then c β else 0) Z)
        (top b) (bot b) 1 (c b) := by
  funext α ω
  rw [auxDef_9074, aux_eq_lem_16147 hs]
  by_cases hα : α = top b
  · subst hα
    simp only [Function.update_self, aux_sym_10771, aux_sym_6676, hs.1.eq_iff]
    simp [hb]
  · simp only [Function.update_of_ne hα, aux_sym_10771, aux_sym_6676]
    congr 1
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hβ : top β = α
    · simp [hβ, show β ≠ b by rintro rfl; exact hα hβ.symm]
    · simp [hβ]

end ringHomDef_60

namespace AuxNs3387
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {K : AuxNs3387 d n}

theorem AuxNs6394.exists_of_exp_card_lem (h : K.AuxNs6394) {σ : Type} [Fintype σ] [DecidableEq σ]
    {B : Type} [Fintype B] {top bot : B → σ} (c : B → ℤ) {Z : σ → auxDef_3536} {z : σ → ℝ}
    (hs : auxDef_2870 top bot) (hB : Fintype.card B ≤ K.Q) (aux_sym_5944 : measureDef_6 Z z 0)
    (hc : ∀ β, |(c β : ℝ)| * Real.exp (z (bot β) + K.aux_sym_6269) ≤ Real.exp (z (top β))) :
    ∃ g : aux_sym_4202, auxDef_8549 (auxDef_14037 g Z) (aux_sym_10771 (aux_sym_6676 top bot c) Z) (K.π / 4) := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_1034, h_step_54861⟩ := aux_lem_26229
  set ε := 2 * Real.exp (-K.aux_sym_6269)
  have hε : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε := fun β => by
    rw [show z (bot β) - z (top β) = z (bot β) + K.aux_sym_6269 + (-K.aux_sym_6269 - z (top β)) by ring,
      Real.exp_add]
    calc 2 * |(c β : ℝ)| * (Real.exp (z (bot β) + K.aux_sym_6269) * Real.exp (-K.aux_sym_6269 - z (top β)))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.aux_sym_6269)) *
            Real.exp (-K.aux_sym_6269 - z (top β)) := by ring
      _ ≤ 2 * Real.exp (z (top β)) * Real.exp (-K.aux_sym_6269 - z (top β)) := by gcongr; exact hc β
      _ = ε := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have key : ∀ s : Finset B,
      measureDef_6 (aux_sym_10771 (aux_sym_6676 top bot fun β => if β ∈ s then c β else 0) Z) z
        (s.card * ε) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [aux_eq_lem_9519] using aux_sym_5944
    | insert b s hb ih =>
      rw [mem_of_finset_lem_70 hs c Z hb, Finset.card_insert_of_notMem hb]
      have h := h_step_1034 _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by push_cast; linarith [hε b])⟩
  obtain ⟨g, hg⟩ := h_step_54861 Z _ z 0 _ aux_sym_5944 (by simpa using key Finset.univ)
  refine ⟨g, hg.trans ?_⟩
  have hQ : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := h.aux_le_lem_5181 (by norm_num)
  have hcard : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hB
  have he : 0 < Real.exp (-K.aux_sym_6269) := Real.exp_pos _
  nlinarith [h.aux_sym_10912.2.1, mul_le_mul_of_nonneg_right hcard he.le,
    mul_le_mul_of_nonneg_right hQ he.le]

theorem iff_of_nnreal_lem_9 {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type}
    [Fintype B] {top bot : B → σ} (c : B → ℤ) (Z : σ → auxDef_3536) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i m : ℕ) (hs : auxDef_2870 top bot)
    (hc : ∀ β, c β = 0 ∨
      ∀ l, aux_sym_5807 (fun j => a (top β, j)) l ≤ aux_sym_5807 (fun j => a (bot β, j)) l) :
    K.AuxNs6121 (aux_sym_10771 (aux_sym_6676 top bot c) Z) a y e i m ↔ K.AuxNs6121 Z a y e i m := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_1034, -⟩ :=
    AuxNs6801.aux_lem_16667
  refine and_congr_right' ?_
  have key : ∀ s : Finset B, AuxNs6801.AuxNs4748 K.level
      (aux_sym_10771 (aux_sym_6676 top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
        (m * K.μ) ↔ AuxNs6801.AuxNs4748 K.level Z a y e (i * K.π) (m * K.μ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [aux_eq_lem_9519]
    | insert b s hb ih =>
      rw [mem_of_finset_lem_70 hs c Z hb, ← ih]
      rcases hc b with h0 | hl
      · simp [h0, auxDef_9074]
      · have h := h_step_1034 K.level
          (aux_sym_10771 (aux_sym_6676 top bot fun β => if β ∈ s then c β else 0) Z) a y e (i * K.π)
          (m * K.μ) (top b) (bot b) 1 (c b) 0 (hs.2 b b) one_ne_zero (by simp) hl
        simp only [mul_zero, add_zero] at h
        exact ⟨h.2, h.1⟩
  simpa using key Finset.univ

theorem iff_of_nnreal_lem_3 {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (F : AuxStruct196 dep → auxDef_3536) (z : ι → ℤ) (s t : aux_sym_788 dep → ℝ≥0) (ξ : ℝ≥0) (y : A.M.F)
    (e : ℝ)
    (i m : ℕ) (hst : ∀ β, s β ≤ t β ∨ z (G.aux_sym_788.aux_sym_73 β) = 0) :
    K.AuxNs6121 (G.aux_sym_53 dep z F) (ξ • G.wt dep s t) y e i m ↔
      K.AuxNs6121 F (ξ • G.wt dep s t) y e i m := by
  have hfr : G.aux_sym_53 dep z F =
      aux_sym_10771 (aux_sym_6676 (fun β : aux_sym_788 dep => ((β, false) : AuxStruct196 dep)) (fun β => (β, true))
        fun β => z (G.aux_sym_788.aux_sym_73 β)) F := by
    funext x ω
    rcases x with ⟨β, _ | _⟩ <;> simp [G.aux_sym_53, aux_sym_10771, aux_sym_6676]
  rw [hfr]
  refine iff_of_nnreal_lem_9 _ F _ y e i m
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩ fun β => ?_
  refine (hst β).symm.imp id fun h l => Finset.sum_le_sum fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, G.wt]
  split_ifs <;> simp_all [mul_le_mul_of_nonneg_left h ξ.2]

end AuxNs3387

end aux_sym_4781.AuxStruct286
