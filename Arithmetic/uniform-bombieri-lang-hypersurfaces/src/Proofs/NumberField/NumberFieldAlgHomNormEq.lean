module
public import Proofs.Scheme.SchemeSheafNumberField2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41

@[expose] public section
namespace aux_sym_5167.AuxNs416.AuxNs2018
open AuxNs4790 aux_sym_5167.V.aux_sym_956

variable {F : Type} [Field F] [NumberField F]

theorem norm_eq_lem_7 (hL : AuxNs1230) (w : aux_sym_9762 F) : w.norm 1 = 1 := by
  obtain ⟨hmul, -, -, aux_sym_6647, -⟩ := (hL F).1 w 1 1
  have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (aux_sym_6647.1 h)
  rw [mul_one] at hmul
  exact mul_left_cancel₀ h0 (hmul.symm.trans (mul_one _).symm)

theorem aux_lem_10955 (hL : AuxNs1230) (w : aux_sym_9762 F) (N : ℕ+) (e : ℕ) : w.bound (N ^ e) = w.bound N ^ e := by
  induction e with
  | zero => simp [aux_sym_9762.bound, norm_eq_lem_7 hL w]
  | succ e ih => rw [pow_succ, pow_succ, ((hL F).2.1 w (N ^ e) N).2.1, ih]

theorem prod_le_lem_17 (hL : AuxNs1230) (w : aux_sym_9762 F) {ι : Type} [Fintype ι] (N : ι → ℕ+) (i : ι) :
    w.bound (N i) ≤ w.bound (∏ j, N j) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ i), ((hL F).2.1 w _ _).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w (N i) 1).1) ((hL F).2.1 w _ 1).1

private theorem norm_sum_le_lem (hL : AuxNs1230) (w : aux_sym_9762 F) : ∀ {n : ℕ} (x : Fin n → F) (c : ℝ), 0 ≤ c →
    (∀ a, w.norm (x a) ≤ c) → w.norm (∑ a, x a) ≤ w.bound 2 ^ n * c := by
  intro n
  induction n with
  | zero =>
    intro x c hc _
    have h0 : w.norm 0 = 0 := ((hL F).1 w 0 0).2.2.2.1.2 rfl
    simpa [h0] using hc
  | succ n ih =>
    intro x c hc hx
    have h2 : 1 ≤ w.bound 2 := ((hL F).2.1 w 2 1).1
    have aux_sym_5406 : 1 ≤ w.bound 2 ^ n := one_le_pow₀ h2
    rw [Fin.sum_univ_succ]
    refine (((hL F).1 w (x 0) (∑ a : Fin n, x a.succ)).2.2.2.2).trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left (max_le ?_ (ih _ c hc fun a => hx a.succ)) (zero_le_one.trans h2)
    exact (hx 0).trans (le_mul_of_one_le_left hc aux_sym_5406)

theorem norm_le_of_sum_lem_3 (hL : AuxNs1230) (w : aux_sym_9762 F) {n : ℕ} (x : Fin n → F)
    (hx : ∑ a, x a = 1) : ∃ a, 1 ≤ w.bound (2 ^ n) * w.norm (x a) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hx
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => w.norm (x a)) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  refine ⟨a, ?_⟩
  have h := norm_sum_le_lem hL w x (w.norm (x a)) ((hL F).1 w (x a) 0).2.2.1 fun b => ha b (Finset.mem_univ b)
  rwa [hx, norm_eq_lem_7 hL w, ← aux_lem_10955 hL w 2 n] at h

omit [NumberField F]
variable {k : Type} [Field k] {V : AuxNs4790 k} [Algebra k F]

theorem aux_lem_26912 (P : V.AuxStruct13 F) {f : V.K} (hf : AuxNs1037 P.pt f) (e : ℕ) :
    P.aux_sym_42 (f ^ e) = P.aux_sym_42 f ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), P.aux_lem_450, map_one]
  | succ e ih => rw [pow_succ, pow_succ, P.aux_lem_10141 ((aux_sym_5398 P.pt).pow_mem hf e) hf, ih]

theorem sum_lem_261 (P : V.AuxStruct13 F) {n : ℕ} (f : Fin n → V.K) (hf : ∀ a, AuxNs1037 P.pt (f a)) :
    P.aux_sym_42 (∑ a, f a) = ∑ a, P.aux_sym_42 (f a) := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [← map_zero (algebraMap k V.K), P.aux_lem_450, map_zero]
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, P.aux_lem_4782 (hf 0) ((aux_sym_5398 P.pt).sum_mem fun a _ => hf a.succ),
      ih _ fun a => hf a.succ]

end aux_sym_5167.AuxNs416.AuxNs2018
