module

public import Proofs.Euclidean.EuclideanDistFinset
public import Proofs.Topology.TendstoEventuallyNhdsEqZero

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs1051.AuxNs2780

theorem sum_lem_190 {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) = ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have aux_sym_2075 : ∀ k : Fin h, (finProdFinEquiv (a, k)).divNat = a := fun k =>
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, k))
  have := sum_range_sub' (fun k => φ a (k + h * a)) h
  rw [sum_range, zero_add] at this
  simp only [aux_sym_2075, finProdFinEquiv_apply_val, add_right_comm _ (h * a) 1, this]
  congr 2 <;> ring

variable {P : Type} (F : AuxStruct18 P) {g m h : ℕ} {κ : ℝ} (ι : aux_sym_6503 m → P) (Φ : AuxNs119 → P)

def AuxNs1833 : Prop :=
  ∀ a a' : AuxNs119, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def aux_sym_7087 (κ : ℝ) : Prop := ∀ a : AuxNs119, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (auxDef_4567 p)| ≤ κ

noncomputable def aux_decl_754 (s : AuxNs2966 (2 * m * h)) (l : aux_sym_7379) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (auxDef_13147 s)) (ι (target (aux_decl_164 s) l)) - F.d (Φ (auxDef_2197 (auxDef_7949 s l))) (ι (target (aux_decl_164 s) l)))

variable {F Φ}

theorem AuxNs1833.aux_le_lem_10285 (hΦ : AuxNs1833 F Φ) (s : AuxNs2966 g) (l : aux_sym_7379) :
    F.d (Φ (auxDef_13147 s)) (Φ (auxDef_2197 (auxDef_7949 s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (aux_le_lem_3136 s) (aux_le_lem_9949 _)).trans_eq ?_
  have hg : (0 : ℝ) ≤ 1 / g := by positivity
  rw [aux_eq_lem_12932 s i, aux_eq_lem_1379, aux_eq_lem_1248]
  cases b
  · simp only [Bool.false_eq_true, ite_false, aux_eq_lem_8066, abs_of_nonneg hg]
  · simp only [ite_true, aux_eq_lem_10635, abs_neg, abs_of_nonneg hg]

theorem AuxNs1833.aux_le_lem_8834 (hΦ : AuxNs1833 F Φ) (s : AuxNs2966 (2 * m * h)) (i : Fin 2) (b : Bool) :
    aux_decl_754 F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (aux_sym_283 i (AuxNs225 (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev)))) (ι (target (aux_decl_164 s) (i, b))) -
        F.d (Φ (aux_sym_283 i (AuxNs225 (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev)))) (ι (target (aux_decl_164 s) (i, b)))) := by
  have h₁ := F.aux_le_lem_7654 (Φ (auxDef_2197 (auxDef_7949 s (i, !b)))) (Φ (auxDef_13147 s)) (ι (target (aux_decl_164 s) (i, b)))
  have h₂ := hΦ.aux_le_lem_10285 s (i, !b)
  have h₃ : (2 : ℝ) / (2 * m * h : ℕ) = 1 / (2 * m * h : ℕ) + 1 / (2 * m * h : ℕ) := by ring
  rw [F.aux_sym_336] at h₂
  rw [aux_decl_754]
  rw [aux_eq_lem_1379] at h₁ h₂ ⊢
  cases b <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true] at h₁ h₂ ⊢ <;> linarith

variable {ι}

theorem AuxNs1833.sum_le_lem_10 (hΦ : AuxNs1833 F Φ) (hι : aux_sym_7087 F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2) (b : Bool)
    (r : Fin (2 * m * h)) : ∑ x, aux_decl_754 F ι Φ (auxDef_274 i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by exact_mod_cast r.pos.ne'
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  set φ : Fin (2 * m) → ℕ → ℝ := fun a n =>
    F.d (Φ (aux_sym_283 i (AuxNs225 (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (auxDef_274 i a r.divNat) (i, b))) with hφ
  have hcell : ∀ a : Fin (2 * m),
      1 / m - 1 / m ^ 2 - 2 * κ ≤ (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := fun a => by
    have hE := dist_le_lem_263 hm i b a r
    have h₁ := abs_le.1 (hι _ (aux_le_lem_5448 i (aux_le_lem_8552 (Nat.mul_le_mul_right h a.2.le)) (aux_le_lem_1317 r))
      (target (auxDef_274 i a r.divNat) (i, b)))
    have h₂ := abs_le.1 (hι _ (aux_le_lem_5448 i (aux_le_lem_8552 (Nat.mul_le_mul_right h (Nat.succ_le_of_lt a.2)))
      (aux_le_lem_1317 r)) (target (auxDef_274 i a r.divNat) (i, b)))
    simp only [hφ]
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hE ⊢ <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  calc ∑ x, aux_decl_754 F ι Φ (auxDef_274 i x r) (i, b)
      ≤ ∑ x : Fin (2 * m * h), (2 / (2 * m * h : ℕ) - (if b then 1 else -1 : ℝ) *
          (φ x.divNat x - φ x.divNat (x + 1))) := sum_le_sum fun x _ => by
        simpa only [aux_eq_lem_8993, aux_eq_lem_4198, aux_eq_lem_8185] using hΦ.aux_le_lem_8834 ι (auxDef_274 i x r) i b
    _ = 2 - ∑ a : Fin (2 * m), (if b then 1 else -1 : ℝ) * (φ a (a * h) - φ a ((a + 1) * h)) := by
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_lem_190, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_div_cancel₀ _ hg]
    _ ≤ 2 - ∑ _a : Fin (2 * m), (1 / m - 1 / m ^ 2 - 2 * κ) := sub_le_sub_left (sum_le_sum fun a _ => hcell a) _
    _ = 2 * m * (1 / m ^ 2 + 2 * κ) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
        ring

theorem AuxNs1833.sum_le_lem_83 (hΦ : AuxNs1833 F Φ) (hι : aux_sym_7087 F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : AuxNs2966 (2 * m * h), ∑ l, aux_decl_754 F ι Φ s l ≤ 4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) fun l _ => ?_).trans_eq
    (by simp)
  rw [sum_eq_lem_121 l.1]
  exact (sum_le_card_nsmul _ _ _ fun r _ => hΦ.sum_le_lem_10 hι hm l.1 l.2 r).trans_eq (by simp)

theorem aux_sym_7087.aux_le_lem_7511 (hι : aux_sym_7087 F ι Φ κ) (s : AuxNs2966 (2 * m * h)) (l : aux_sym_7379) :
    |F.d (Φ (auxDef_13147 s)) (ι (target (aux_decl_164 s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le ..).trans (add_le_add (hι _ (aux_le_lem_3136 s) _) (dist_le_lem_149 s l))

theorem aux_sym_7087.aux_le_lem_322 (hι : aux_sym_7087 F ι Φ κ) (e : aux_sym_340 (2 * m * h)) :
    F.d (Φ (auxDef_2197 (auxDef_172 e))) (ι (auxDef_7965 (aux_decl_670 e))) ≤ κ + 1 / m := by
  have := (abs_le.1 (hι _ (aux_le_lem_9949 (auxDef_172 e)) (auxDef_7965 (aux_decl_670 e)))).2
  linarith [dist_le_lem_255 e]

end aux_sym_4249.AuxNs1051.AuxNs2780
