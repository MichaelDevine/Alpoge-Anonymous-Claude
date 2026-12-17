import Proofs.Derivation.DerivationMatrixDet30

noncomputable section

open scoped Classical

namespace aux_sym_5167.AuxNs6291.AuxNs253.FinsetSumNs4

open Finset

variable {k A B : Type} [Field k] [AddCommGroup A] [Module k A] {Y : aux_sym_10109 k A B} {n : ℤ} {T : Module.End k A}
  {α : B → ℤ → k}

def auxDef_4820 (β₀ : B) (M : ℕ) (β : B) : ℕ := if β = β₀ then M else 0

variable (Y) in
def shift (β₀ : B) (M : ℕ) : aux_sym_10109 k A B where
  c β i := Y.c β (i - auxDef_4820 β₀ M β)
  t β i := Y.t β (i - auxDef_4820 β₀ M β)
  fin f := by
    refine ((Y.fin f).preimage (f := fun x : B × ℕ => (x.1, x.2 + auxDef_4820 β₀ M x.1)) ?_).subset ?_
    · rintro ⟨b, i⟩ - ⟨b', i'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [Prod.mk.injEq, true_and]
      omega
    · rintro ⟨b, i⟩ hx
      simp only [Function.mem_support, Set.mem_preimage] at hx ⊢
      convert hx using 3
      simp only [aux_sym_6568]
      push_cast
      ring
  dual β i j := by
    rw [Y.dual]
    simp only [sub_left_inj]

theorem aux_lem_12449 {β : B} {i j : ℤ} {f : A} (h : Y.G β i f) (hj : j ≤ i) : Y.G β j f := fun l hl => h l (by omega)

theorem aux_iff_lem_76 {β₀ β : B} {M : ℕ} {i : ℤ} {f : A} :
    (shift Y β₀ M).G β i f ↔ Y.G β (i - auxDef_4820 β₀ M β) f := by
  constructor
  · intro h l hl
    have := h (l + auxDef_4820 β₀ M β) (by omega)
    change Y.c β (l + auxDef_4820 β₀ M β - auxDef_4820 β₀ M β) f = 0 at this
    rwa [add_sub_cancel_right] at this
  · intro h l hl
    exact h (l - auxDef_4820 β₀ M β) (by omega)

theorem of_finset_lem_104 {D : Finset B} {N : ℕ} (hb : Y.AuxNs3906 T D N) (β₀ : B) (M : ℕ) :
    (shift Y β₀ M).AuxNs3906 T (insert β₀ D) N := by
  refine ⟨fun β i f hf => aux_iff_lem_76.2 (aux_lem_12449 (hb.1 β _ f (aux_iff_lem_76.1 hf)) (by omega)), fun β hβ f hf => ?_⟩
  have h0 : auxDef_4820 β₀ M β = 0 := by
    rw [auxDef_4820, ite_eq_right_iff]
    rintro rfl
    exact absurd (mem_insert_self _ _) hβ
  have hf' := aux_iff_lem_76.1 hf
  rw [h0] at hf'
  refine aux_iff_lem_76.2 ?_
  rw [h0]
  exact aux_lem_12449 (hb.2 β (fun h => hβ (mem_insert_of_mem h)) f (aux_lem_12449 hf' (by omega))) (by omega)

theorem aux_decl_412 (h_step_27164 : finsetSumDef_20) {D : Finset B} {N : ℕ} (hb : Y.AuxNs3906 T D N) (β : B) (j lo hi : ℤ) (f : A)
    (hf : Y.G β lo f) (hj : j + N < hi) : Y.c β j (T f) = ∑ l ∈ Ico lo hi, Y.m T β j l * Y.c β l f := by
  have h := ((h_step_27164 k A B (shift Y β j.natAbs)).2.2 T (insert β D) N (of_finset_lem_104 hb β j.natAbs)).2.2.1 β
    (j + j.natAbs).toNat (lo + j.natAbs) (hi + j.natAbs).toNat f
    (aux_iff_lem_76.2 (aux_lem_12449 hf (by simp [auxDef_4820]))) (by omega)
  simp only [aux_sym_10109.m, shift, auxDef_4820, ite_true] at h
  rw [show ((j + j.natAbs).toNat : ℤ) - j.natAbs = j by omega,
    show (((hi + j.natAbs).toNat : ℕ) : ℤ) = hi + j.natAbs by omega] at h
  rw [h]
  refine Finset.sum_nbij' (fun l => l - j.natAbs) (fun l => l + j.natAbs) ?_ ?_ ?_ ?_ fun l _ => rfl
  · intro l hl
    simp only [mem_Ico] at hl ⊢
    omega
  · intro l hl
    simp only [mem_Ico] at hl ⊢
    omega
  · intro l _
    simp
  · intro l _
    simp

theorem aux_eq_zero_lem_289 (h_step_27164 : finsetSumDef_20) (hT : Y.AuxNs323 n T α) {β : B} {lo j : ℤ} {f : A} (hf : Y.G β lo f)
    (h : ∀ l, lo ≤ l → α β (j - l + 1) * ((l + n * (j - l + 1) : ℤ) : k) = 0) : Y.c β j (T f) = 0 := by
  obtain ⟨D, N, hb⟩ := hT.aux_sym_2265
  rw [aux_decl_412 h_step_27164 hb β j lo (max lo (j + N + 1)) f hf (by omega)]
  refine Finset.sum_eq_zero fun l hl => ?_
  rw [hT.entry, h l (Finset.mem_Ico.1 hl).1, zero_mul]

theorem aux_lem_14609 (h_step_27164 : finsetSumDef_20) (hT : Y.AuxNs323 n T α) {β : B} {lo a i : ℤ} {f : A} (hf : Y.G β lo f)
    (ha : ∀ i < a, α β i = 0) (hi : i ≤ lo + a - 1) : Y.G β i (T f) := fun j hj =>
  aux_eq_zero_lem_289 h_step_27164 hT hf fun l hl => by rw [ha _ (by omega), zero_mul]

theorem aux_lem_198 (h_step_27164 : finsetSumDef_20) (hT : Y.AuxNs323 n T α) {β : B} {lo a i : ℤ} {f : A} (hf : Y.G β lo f)
    (ha : ∀ i < a, α β i = 0) (h0 : lo + n * a = 0) (hi : i ≤ lo + a) : Y.G β i (T f) := fun j hj =>
  aux_eq_zero_lem_289 h_step_27164 hT hf fun l hl => by
    rcases lt_or_ge (j - l + 1) a with h | h
    · rw [ha _ h, zero_mul]
    · have e1 : j - l + 1 = a := by omega
      have e2 : l = lo := by omega
      rw [e1, e2, h0, Int.cast_zero, mul_zero]

theorem aux_lem_14903 (β : B) (l : ℤ) : Y.G β l (Y.t β l) := fun i hi => by
  simp [Y.dual, hi.ne]

theorem sum_eq_lem_319 (m : ℕ) (c : ℤ) : 2 * ∑ j ∈ range m, (c - j) = m * (2 * c - m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

theorem aux_sym_9805 (hn : 1 ≤ n) :
    2 * ∑ j ∈ range (n - 1).toNat, ((aux_sym_6568 j + n : ℤ) : k) = ((n * (n - 1) : ℤ) : k) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).toNat, by omega⟩
  have h1 : ((m : ℤ) + 1 - 1).toNat = m := by omega
  rw [h1]
  have h2 : (2 : k) * ∑ j ∈ range m, ((aux_sym_6568 j + ((m : ℤ) + 1) : ℤ) : k) =
      ((2 * ∑ j ∈ range m, ((m : ℤ) - j) : ℤ) : k) := by
    push_cast [aux_sym_6568]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, sum_eq_lem_319]
  push_cast
  ring

end aux_sym_5167.AuxNs6291.AuxNs253.FinsetSumNs4
