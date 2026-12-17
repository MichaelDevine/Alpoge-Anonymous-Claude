import Proofs.Derivation.DerivationAlgHomFinsetEq3

namespace aux_sym_5167.AuxNs6291.AuxNs253

open scoped Classical NNReal

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω} {b : aux_sym_3292 L t}
  {c c' : Ω} {l l' : L}

theorem aux_sym_9106 (l : L) : aux_sym_7087 b.1 (algebraMap L Ω l) l := by simp [aux_sym_7087]

theorem aux_lem_26779 (m : ℤ) : aux_sym_7087 b.1 (m : Ω) (m : L) := by simp [aux_sym_7087]

theorem aux_sym_7087.le (h : aux_sym_7087 b.1 c l) : b.1 c ≤ 1 := by
  simpa using b.1.map_add_le (le_of_lt h) (b.alg_hom_le_lem l)

theorem aux_sym_7087.add (h : aux_sym_7087 b.1 c l) (h' : aux_sym_7087 b.1 c' l') : aux_sym_7087 b.1 (c + c') (l + l') := by
  convert b.1.map_add_lt h h' using 1
  rw [aux_sym_7087, map_add, add_sub_add_comm]

theorem aux_sym_7087.aux_sym_60 (h : aux_sym_7087 b.1 c l) (h' : aux_sym_7087 b.1 c' l') : aux_sym_7087 b.1 (c - c') (l - l') := by
  convert b.1.map_sub_lt h h' using 1
  rw [aux_sym_7087, (algebraMap L Ω).map_sub, sub_sub_sub_comm]

theorem aux_sym_7087.mul (h : aux_sym_7087 b.1 c l) (h' : aux_sym_7087 b.1 c' l') : aux_sym_7087 b.1 (c * c') (l * l') := by
  have e : c * c' - algebraMap L Ω (l * l') =
      c * (c' - algebraMap L Ω l') + algebraMap L Ω l' * (c - algebraMap L Ω l) := by
    rw [map_mul]
    ring
  rw [aux_sym_7087, e]
  refine b.1.map_add_lt ?_ ?_ <;> rw [map_mul]
  · exact mul_lt_one_of_nonneg_of_lt_one_right h.le (by simp) h'
  · exact mul_lt_one_of_nonneg_of_lt_one_right (b.alg_hom_le_lem _) (by simp) h

theorem aux_sym_7087.aux_lem_392 (h : aux_sym_7087 b.1 c l) (h' : aux_sym_7087 b.1 c l') : l = l' := by
  by_contra e
  have := h.aux_sym_60 h'
  rw [aux_sym_7087, sub_self, zero_sub, Valuation.map_neg, b.aux_eq_lem_84 (sub_ne_zero.2 e)] at this
  exact lt_irrefl _ this

theorem aux_sym_7087.aux_eq_lem_43 (h : aux_sym_7087 b.1 c l) (hl : l ≠ 0) : b.1 c = 1 :=
  h.le.antisymm (not_lt.1 fun e => hl (h.aux_lem_392 (by simpa [aux_sym_7087] using e)))

theorem sum_mem_of_finset_lem_57 {κ : Type} (s : Finset κ) {f : κ → Ω} {g : κ → L} (h : ∀ x ∈ s, aux_sym_7087 b.1 (f x) (g x)) :
    aux_sym_7087 b.1 (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  rw [aux_sym_7087, map_sum, ← Finset.sum_sub_distrib]
  exact b.1.map_sum_lt one_ne_zero h

variable {S : AuxNs5357 L} {M : AuxStruct121 Ω F S} {X : Frame Ω F} (hM : AuxNs6188 X b.1 M) {n : ℤ} {i : S.ι} {q q' : F}
include hM

theorem aux_sym_925 {f : F} (h : aux_sym_7087 b.1 c l) (hf : M.v i f ≤ 1) :
    M.v i (c • f) ≤ 1 ∧ M.red i (c • f) = l • M.red i f := by
  refine ⟨by rw [hM.toAuxStruct159.aux_eq_lem_1998]; exact mul_le_one' h.le hf, ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, hM.aux_sym_6601 i _ _ (by rw [hM.ext]; exact h.le) hf,
    hM.toAuxStruct159.alg_hom_eq_lem_282 (b.alg_hom_le_lem l) h]

theorem aux_eq_lem_3380 (c : Ω) (q : F) : M.aux_sym_4658 X n i (c • q) = b.1 c * M.aux_sym_4658 X n i q := by
  rw [AuxStruct121.aux_sym_4658, smul_div_assoc, hM.toAuxStruct159.aux_eq_lem_1998, AuxStruct121.aux_sym_4658]

theorem aux_le_lem_8189 (h : aux_sym_7087 b.1 c l) (hq : M.aux_sym_4658 X n i q ≤ 1) :
    M.aux_sym_4658 X n i (c • q) ≤ 1 ∧ M.aux_sym_8801 X n (c • q) i = l • M.aux_sym_8801 X n q i := by
  simpa only [AuxStruct121.aux_sym_4658, AuxStruct121.aux_sym_8801, smul_div_assoc] using aux_sym_925 hM h hq

theorem aux_le_lem_7954 (hq : M.aux_sym_4658 X n i q ≤ 1) (hq' : M.aux_sym_4658 X n i q' ≤ 1) :
    M.aux_sym_4658 X n i (q + q') ≤ 1 ∧ M.aux_sym_8801 X n (q + q') i = M.aux_sym_8801 X n q i + M.aux_sym_8801 X n q' i := by
  simp only [AuxStruct121.aux_sym_4658, AuxStruct121.aux_sym_8801, add_div] at *
  exact ⟨(M.v i).map_add_le hq hq', hM.aux_sym_3771 i _ _ hq hq'⟩

theorem aux_le_lem_9956 (hq : M.aux_sym_4658 X n i q ≤ 1) (hq' : M.aux_sym_4658 X n i q' ≤ 1) :
    M.aux_sym_4658 X n i (q - q') ≤ 1 ∧ M.aux_sym_8801 X n (q - q') i = M.aux_sym_8801 X n q i - M.aux_sym_8801 X n q' i := by
  simp only [AuxStruct121.aux_sym_4658, AuxStruct121.aux_sym_8801, sub_div] at *
  exact ⟨(M.v i).map_sub_le hq hq', hM.toAuxStruct159.aux_eq_lem_5028 hq hq'⟩

theorem sum_le_of_finset_lem_56 {κ : Type} (s : Finset κ) {f : κ → F} {g : κ → S.K i}
    (h : ∀ x ∈ s, M.aux_sym_4658 X n i (f x) ≤ 1 ∧ M.aux_sym_8801 X n (f x) i = g x) :
    M.aux_sym_4658 X n i (∑ x ∈ s, f x) ≤ 1 ∧ M.aux_sym_8801 X n (∑ x ∈ s, f x) i = ∑ x ∈ s, g x := by
  simp only [AuxStruct121.aux_sym_4658, AuxStruct121.aux_sym_8801, Finset.sum_div] at *
  have := hM.toAuxStruct159.sum_lem_128 s _ fun x hx => (h x hx).1
  exact ⟨this.2, this.1.trans (Finset.sum_congr rfl fun x hx => (h x hx).2)⟩

omit hM in
theorem aux_lem_31098 {V : Type} [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r : ℕ} {e : Fin r → V}
    (h : AuxNs3290 b ν e) : (∀ j, ν (e j) = 1) ∧ ∀ (a : Fin r → Ω) j, b (a j) ≤ ν (∑ j, a j • e j) := by
  have h2 : ∀ (a : Fin r → Ω) j, b (a j) ≤ ν (∑ j, a j • e j) := fun a j => by
    rw [h a]
    exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j)
  refine ⟨fun j => le_antisymm ?_ (by simpa [Pi.single_apply] using h2 (Pi.single j 1) j), h2⟩
  have := h (Pi.single j 1)
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
  rw [this]
  exact Finset.sup_le fun i _ => by split_ifs <;> simp

theorem aux_lem_17857 [AuxNs699 Ω F] (aux_sym_6762 : AuxNs5246) (ht : AuxNs311 L t) (hg : 2 ≤ aux_sym_2928 Ω F) (hn : 1 ≤ n)
    (hq : q ∈ X.R n 0) (s : ℝ≥0) : aux_sym_5384 X n b.1 q ≤ s ↔ ∀ i, M.aux_sym_4658 X n i q ≤ s := by
  simp [(aux_sym_6762 L Ω F t ht hg X b S M hM).2.2.2.1 n hn q hq]

end aux_sym_5167.AuxNs6291.AuxNs253
