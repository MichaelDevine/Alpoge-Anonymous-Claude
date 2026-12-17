module

public import Proofs.Euclidean.EuclideanDistFinset4
public import Proofs.Topology.TendstoEventuallyNhdsEqZero3

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs1051.AuxNs2780

theorem sum_lem_190 {n h : ℕ} (φ : Fin n → ℕ → ℝ) :
    ∑ x : Fin (n * h), (φ x.divNat x - φ x.divNat (x + 1)) =
      ∑ a : Fin n, (φ a (a * h) - φ a ((a + 1) * h)) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  have e (b : Fin h) : (finProdFinEquiv (a, b)).divNat = a :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a, b))
  simp only [e, finProdFinEquiv_apply_val, add_right_comm _ (h * (a : ℕ)) 1]
  refine (Fin.sum_univ_eq_sum_range (fun b => φ a (b + h * a) - φ a (b + 1 + h * a)) h).trans ?_
  rw [sum_range_sub' (fun i => φ a (i + h * a)), show 0 + h * (a : ℕ) = a * h by ring,
    show h + h * (a : ℕ) = (a + 1) * h by ring]

variable {P : Type} (F : AuxStruct18 P) {g m h : ℕ} {κ : ℝ} (ι : aux_sym_6503 m → P) (Φ : AuxNs119 → P)

def AuxNs1833 : Prop :=
  ∀ a a' : AuxNs119, (∀ i, |a i| ≤ 2) → (∀ i, |a' i| ≤ 2) → F.d (Φ a) (Φ a') ≤ |a 0 - a' 0| + |a 1 - a' 1|

def aux_sym_7087 (κ : ℝ) : Prop :=
  ∀ a : AuxNs119, (∀ i, |a i| ≤ 2) → ∀ p, |F.d (Φ a) (ι p) - dist a (auxDef_4567 p)| ≤ κ

noncomputable def aux_decl_754 (s : AuxNs2966 (2 * m * h)) (l : aux_sym_7379) : ℝ :=
  1 / (2 * m * h : ℕ) -
    (F.d (Φ (auxDef_13147 s)) (ι (target (aux_decl_164 s) l)) -
      F.d (Φ (auxDef_2197 (auxDef_7949 s l))) (ι (target (aux_decl_164 s) l)))

variable {F Φ}

theorem AuxNs1833.aux_le_lem_10285 (hΦ : AuxNs1833 F Φ) (s : AuxNs2966 g) (l : aux_sym_7379) :
    F.d (Φ (auxDef_13147 s)) (Φ (auxDef_2197 (auxDef_7949 s l))) ≤ 1 / g := by
  obtain ⟨i, b⟩ := l
  refine (hΦ _ _ (aux_le_lem_3136 s) (aux_le_lem_9949 _)).trans_eq ?_
  rw [aux_eq_lem_12932 s i, aux_eq_lem_1379, aux_eq_lem_1248]
  cases b <;> simp [aux_eq_lem_8066, aux_eq_lem_10635]

theorem AuxNs1833.aux_le_lem_8834 (hΦ : AuxNs1833 F Φ) (s : AuxNs2966 (2 * m * h)) (i : Fin 2) (b : Bool) :
    aux_decl_754 F ι Φ s (i, b) ≤ 2 / (2 * m * h : ℕ) - (if b then 1 else -1) *
      (F.d (Φ (aux_sym_283 i (AuxNs225 (2 * m * h) (s i)) (mid (2 * m * h) (s i.rev))))
          (ι (target (aux_decl_164 s) (i, b))) -
        F.d (Φ (aux_sym_283 i (AuxNs225 (2 * m * h) (s i + 1)) (mid (2 * m * h) (s i.rev))))
          (ι (target (aux_decl_164 s) (i, b)))) := by
  have k (b' : Bool) := (F.aux_le_lem_7654 _ (Φ (auxDef_13147 s)) (ι (target (aux_decl_164 s) (i, b)))).trans
    (add_le_add ((F.aux_sym_336 _ _).trans_le (hΦ.aux_le_lem_10285 s (i, b'))) le_rfl)
  have aux_sym_5270 := k false
  have aux_sym_5336 := k true
  unfold aux_decl_754
  cases b <;> simp only [aux_eq_lem_1379, Bool.false_eq_true, ite_false, ite_true,
    div_eq_mul_one_div (2 : ℝ)] at aux_sym_5270 aux_sym_5336 ⊢ <;>
    linarith

variable {ι}

theorem AuxNs1833.sum_le_lem_10 (hΦ : AuxNs1833 F Φ) (hι : aux_sym_7087 F ι Φ κ) (hm : 2 ≤ m) (i : Fin 2)
    (b : Bool) (r : Fin (2 * m * h)) :
    ∑ x, aux_decl_754 F ι Φ (auxDef_274 i x r) (i, b) ≤ 2 * m * (1 / m ^ 2 + 2 * κ) := by
  have hh : h ≠ 0 := by rintro rfl; exact r.elim0
  have hg : ((2 * m * h : ℕ) : ℝ) ≠ 0 := by positivity
  have hm' : (m : ℝ) ≠ 0 := by positivity
  set σ : ℝ := if b then 1 else -1
  let φ (a : Fin (2 * m)) (n : ℕ) : ℝ :=
    F.d (Φ (aux_sym_283 i (AuxNs225 (2 * m * h) n) (mid (2 * m * h) r))) (ι (target (auxDef_274 i a r.divNat) (i, b)))
  have step (x : Fin (2 * m * h)) : aux_decl_754 F ι Φ (auxDef_274 i x r) (i, b) ≤
      2 / (2 * m * h : ℕ) - σ * (φ x.divNat x - φ x.divNat (x + 1)) := by
    simpa only [aux_eq_lem_8993, aux_eq_lem_4198, aux_eq_lem_8185] using hΦ.aux_le_lem_8834 ι (auxDef_274 i x r) i b
  have h_step_21201 (a : Fin (2 * m)) :
      1 / m - 1 / m ^ 2 - 2 * κ ≤ σ * (φ a (a * h) - φ a ((a + 1) * h)) := by
    have hd := dist_le_lem_263 hm i b a r
    have aux_sym_10648 {n : ℕ} (hn : n ≤ 2 * m * h) := abs_le.mp <| hι _
      (aux_le_lem_5448 i (aux_le_lem_8552 hn) (aux_le_lem_1317 r)) (target (auxDef_274 i a r.divNat) (i, b))
    have n0 := aux_sym_10648 (Nat.mul_le_mul_right h a.isLt.le)
    have n1 := aux_sym_10648 (Nat.mul_le_mul_right h a.isLt)
    simp only [σ, φ] at hd ⊢
    cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hd ⊢ <;>
      linarith [n0.1, n0.2, n1.1, n1.2]
  refine (sum_le_sum fun x _ => step x).trans ?_
  rw [sum_sub_distrib, ← mul_sum, sum_lem_190, mul_sum]
  have low := sum_le_sum fun a (_ : a ∈ univ) => h_step_21201 a
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at low ⊢
  have e2 : ((2 * m * h : ℕ) : ℝ) * (2 / (2 * m * h : ℕ)) = 2 := by field_simp
  have aux_sym_7858 : ((2 * m : ℕ) : ℝ) * (1 / m - 1 / m ^ 2 - 2 * κ) = 2 - 2 * m * (1 / m ^ 2 + 2 * κ) := by
    push_cast; field_simp; ring
  linarith

theorem AuxNs1833.sum_le_lem_83 (hΦ : AuxNs1833 F Φ) (hι : aux_sym_7087 F ι Φ κ) (hm : 2 ≤ m) :
    ∑ s : AuxNs2966 (2 * m * h), ∑ l, aux_decl_754 F ι Φ s l ≤
      4 * ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ))) := by
  rw [sum_comm]
  refine (sum_le_card_nsmul univ _ ((2 * m * h : ℕ) * (2 * m * (1 / m ^ 2 + 2 * κ)))
    fun l _ => ?_).trans_eq (by norm_num)
  obtain ⟨i, b⟩ := l
  rw [sum_eq_lem_121 i]
  exact (sum_le_card_nsmul univ _ _ fun r _ => hΦ.sum_le_lem_10 hι hm i b r).trans_eq (by simp)

theorem aux_sym_7087.aux_le_lem_7511 (hι : aux_sym_7087 F ι Φ κ) (s : AuxNs2966 (2 * m * h)) (l : aux_sym_7379) :
    |F.d (Φ (auxDef_13147 s)) (ι (target (aux_decl_164 s) l)) - 1| ≤ κ + 2 / m :=
  (abs_sub_le _ _ _).trans (add_le_add (hι _ (aux_le_lem_3136 s) _) (dist_le_lem_149 s l))

theorem aux_sym_7087.aux_le_lem_322 (hι : aux_sym_7087 F ι Φ κ) (e : aux_sym_340 (2 * m * h)) :
    F.d (Φ (auxDef_2197 (auxDef_172 e))) (ι (auxDef_7965 (aux_decl_670 e))) ≤ κ + 1 / m := by
  have := (abs_sub_le_iff.mp (hι _ (aux_le_lem_9949 (auxDef_172 e)) (auxDef_7965 (aux_decl_670 e)))).1
  linarith [dist_le_lem_255 e]

end aux_sym_4249.AuxNs1051.AuxNs2780
