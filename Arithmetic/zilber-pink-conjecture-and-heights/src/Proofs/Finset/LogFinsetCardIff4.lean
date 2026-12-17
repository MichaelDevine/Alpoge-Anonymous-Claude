module

public import Proofs.Finset.LogFinsetCard42
public import Proofs.Topology.FilterLogFinsetInjective2
public import Proofs.Finset.FinsetMod31

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1256
variable {ρ κ : Type} {E : Finset ℝ} {I I' J : Finset auxDef_9505} {j : ℕ} {L : ℝ}

private theorem aux_iff_lem_1576 (Y : aux_sym_384 auxDef_9505) (g : Equiv.Perm (Fin (2 ^ j))) (ω ω' : aux_sym_8238 I j) :
    (g • ω).aux_sym_5829 Y = (g • ω').aux_sym_5829 Y ↔ ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y := by
  simp only [aux_sym_8238.aux_eq_lem_13712, funext_iff]
  exact ⟨fun e i => by simpa using e (g i), fun e i => e _⟩

private theorem iff_of_option_lem_10 (h : I ⊆ J) (h' : I' ⊆ J) (aux_sym_5952 : J ⊆ I ∪ I')
    (hE : ∀ a ∈ E, 0 < a)
    {x : κ → aux_sym_1917 auxDef_9505} {x' : aux_sym_1917 auxDef_9505} (hx : ∀ i, (x i).AuxNs6217 I) (hx' : x'.AuxNs6217 I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) (q : Option (κ × E)) (a b : aux_sym_8238 J j) :
    finsetProdDef_16 (finsetDef_299 x I E j) x' I' j q (g • a.aux_sym_81 h, g' • a.aux_sym_81 h') (g • b.aux_sym_81 h, g' • b.aux_sym_81 h') ↔
      finsetDef_299 (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t⟩
  · exact ⟨fun e => aux_sym_8238.aux_injective_lem_327 h h' aux_sym_5952
      (Prod.ext (smul_left_cancel _ e.1) (smul_left_cancel _ e.2)),
      fun e => Prod.ext_iff.1 (congrArg (fun ω => (g • ω.aux_sym_81 h, g' • ω.aux_sym_81 h')) e)⟩
  · have ht : 0 < (t : ℝ) := hE t t.2
    show ((g • a.aux_sym_81 h).aux_sym_5829 (x i t) = (g • b.aux_sym_81 h).aux_sym_5829 (x i t) ∧
        (g' • a.aux_sym_81 h').aux_sym_5829 (x' t) = (g' • b.aux_sym_81 h').aux_sym_5829 (x' t)) ↔
      a.aux_sym_5829 ((x i).add x' t) = b.aux_sym_5829 ((x i).add x' t)
    rw [aux_iff_lem_1576, aux_iff_lem_1576, show (x i).add x' t = x i t ⊓ x' t from if_neg ht.not_ge,
      aux_sym_8238.aux_iff_lem_1097 h h' ((hx i).pos t ht) (hx'.pos t ht)]

private theorem log_le_lem_442 {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi)
    (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    Real.log m + Real.log A - 2 / k ≤ Real.log lo + Real.log B ∧
      Real.log hi + Real.log B ≤ Real.log m + Real.log A + 2 / k := by
  have hu : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
  have hu0 : 0 < 1 / k := one_div_pos.2 (by linarith)
  have aux_sym_10642 : 0 < 1 - 1 / k := by linarith
  have hw0 : 0 < 1 + 1 / k := by linarith
  have hlo : 0 < lo * B := (mul_pos (mul_pos aux_sym_10642 hm) hA).trans_le h1
  have aux_sym_6589 : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [← one_div, div_le_iff₀ aux_sym_10642]
    nlinarith [mul_nonneg hu0.le (sub_nonneg.2 hu)]
  have l1 := Real.one_sub_inv_le_log_of_pos aux_sym_10642
  have aux_sym_1247 := Real.log_le_sub_one_of_pos hw0
  have a1 := Real.log_le_log (mul_pos (mul_pos aux_sym_10642 hm) hA) h1
  have a2 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by rintro rfl; simp at hlo) hB.ne', Real.log_mul (mul_pos aux_sym_10642 hm).ne' hA.ne',
    Real.log_mul aux_sym_10642.ne' hm.ne'] at a1
  rw [Real.log_mul hhi.ne' hB.ne', Real.log_mul (mul_pos hw0 hm).ne' hA.ne',
    Real.log_mul hw0.ne' hm.ne'] at a2
  have e2 : (2 : ℝ) / k = 2 * (1 / k) := by ring
  constructor <;> linarith

private theorem aux_le_lem_6178 (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : AuxNs896 E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : aux_sym_1917 auxDef_9505, aux_sym_141 (I ∪ I') E x →
      aux_sym_141 (I ∪ I') E x' → x.AuxNs6217 I → x'.AuxNs6217 I' →
        integralFinsetDef_2 (x.add x') (I ∪ I') j ≤ integralFinsetDef_2 x I j + integralFinsetDef_2 x' I' j ∧
        integralFinsetDef_2 x I j + integralFinsetDef_2 x' I' j ≤ integralFinsetDef_2 (x.add x') (I ∪ I') j + K * (aux_sym_197 j * (j + 1)) := by
  obtain ⟨C, hC⟩ := le_of_finset_lem_114 I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.aux_sym_189 (Fin.last n); positivity,
    fun j hj x x' hx hx' hxI h_step_41635 => ?_⟩
  have hS (y) (hy : aux_sym_141 (I ∪ I') E y) :=
    sum_of_finset_lem_2 hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have hs (α : Fin n) := he.mono (Fin.castSucc_lt_succ (i := α))
  have hpos (α : Fin n) : 0 < e α.succ := (he.aux_sym_189 _).trans_lt (hs α)
  have := aux_le_lem_9053 j
  have aux_sym_1264 (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) :=
    if_neg (hpos α).not_ge
  have h_step_5911 (α : Fin n) := hC j hj _ _ (hxI.pos _ (hpos α)) (h_step_41635.pos _ (hpos α))
  rw [hS x hx, hS x' hx', hS _ (aux_lem_18312 hx hx'), ← mul_add, ← sum_add_distrib]
  constructor
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, aux_sym_1264 α]
    exact mul_le_mul_of_nonneg_left (h_step_5911 α).1 (sub_nonneg.2 (hs α).le)
  · have h3 : e (Fin.last n) * |C| / 2 * (aux_sym_197 j * (j + 1)) =
        aux_sym_197 j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) := by
      rw [← sum_mul, he.sum_eq_lem_900]; ring
    rw [h3, ← mul_add, ← sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => ?_) (by positivity)
    rw [← mul_add, ← mul_add, aux_sym_1264 α]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (hs α).le)
    have := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity : (0 : ℝ) ≤ j + 1)
    linarith [(h_step_5911 α).2]

theorem aux_le_lem_700 [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → aux_sym_1917 auxDef_9505}
    {x' : aux_sym_1917 auxDef_9505} (hx : ∀ i, aux_sym_141 (I ∪ I') E (x i)) (hx' : aux_sym_141 (I ∪ I') E x')
    (h : ∀ i, (x i).AuxNs6217 I) (h' : x'.AuxNs6217 I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : aux_sym_190 ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L →
      AuxNs4902 C.φ j L →
      |(C.auxDef_140 (finsetDef_299 (fun i => (x i).add x') (I ∪ I') E j) fun i =>
          β i - integralFinsetDef_2 ((x i).add x') (I ∪ I') j) -
        C.auxDef_140 (finsetDef_299 x I E j) fun i => β i - integralFinsetDef_2 (x i) I j + L * (aux_sym_2064 (I ∪ I') j - aux_sym_2064 I j)| ≤
      L * (2 / 2 ^ j) + K * (aux_sym_197 j * (j + 1)) + K' / L := by
  obtain ⟨n, e, he⟩ := aux_lem_16527 hx'.2.2.1
  obtain ⟨K, hK0, hK⟩ := aux_le_lem_6178 hd he
  obtain ⟨c, hc⟩ := card_le_lem_280 subset_union_left subset_union_right hd Subset.rfl
  refine ⟨K + e (Fin.last n) * c, e (Fin.last n) ^ 2 * Real.log (Fintype.card (aux_decl_75 I')),
    fun j L C β hj hL hC => ?_⟩
  have hj' : #(I ∪ I') ≤ j := by omega
  have h_step_29090 := (card_le_card subset_union_right).trans hj'
  haveI := aux_sym_8238.aux_nonempty_lem ((card_le_card subset_union_left).trans hj')
  haveI := aux_sym_8238.aux_nonempty_lem h_step_29090
  haveI := aux_sym_8238.aux_nonempty_lem hj'
  obtain ⟨m, lo, hi, g, h_step_54627, h_step_34844, h1, h2, h_step_45713⟩ := hc j hj
  have hc0 := h_step_45713 (Classical.arbitrary _) (Classical.arbitrary _)
  have hm : 0 < m := h_step_54627.trans_le (hc0.1.trans ((card_filter_le _ _).trans_eq (by simp)))
  haveI := Fin.pos_iff_nonempty.1 hm
  let τ := fun c (ω : aux_sym_8238 (I ∪ I') j) =>
    ((g c).1 • ω.aux_sym_81 subset_union_left, (g c).2 • ω.aux_sym_81 subset_union_right)
  have hτ := fun c =>
    iff_of_option_lem_10 subset_union_left subset_union_right Subset.rfl hx'.2.2.1 h h' (g c).1 (g c).2
  obtain ⟨γ, hγ, h_step_24141, h_step_27806⟩ := C.log_card_le_lem_116 (finsetDef_299 x I E j) hC he hL hx'.1 hx'.2.2 h_step_29090
  have lc := log_le_lem_442 (le_self_pow₀ (by norm_num) (by omega)) (by exact_mod_cast hm)
    (by exact_mod_cast h_step_54627.trans_le (hc0.1.trans hc0.2)) (by positivity) (by positivity) h1 h2
  rw [Real.log_mul (by positivity) (by positivity)] at lc
  have h_step_27957 : Real.log m ≤ c * (j + 1) := by
    have := Real.log_le_log (by exact_mod_cast hm) (Nat.cast_le.2 h_step_34844)
    push_cast [← pow_mul, Real.log_pow] at this
    nlinarith [Real.log_two_lt_d9, (by positivity : (0 : ℝ) ≤ j * c), (by positivity : (0 : ℝ) ≤ c)]
  have hY := he.aux_sym_189 (Fin.last n)
  have := aux_le_lem_9053 j
  have := Real.log_natCast_nonneg (Fintype.card (aux_decl_75 I'))
  have hKj := fun i => hK j hj' (x i) x' (hx i) hx' (h i) h'
  rw [abs_sub_le_iff]
  constructor
  · have up := C.log_le_lem_126 τ hτ (fun _ _ => id) (fun _ _ => Prod.ext_iff.2)
      (fun ⟨a, a'⟩ => by convert (h_step_45713 a a').2)
      (fun i => β i - integralFinsetDef_2 ((x i).add x') (I ∪ I') j - L * Real.log m)
    simp only [hC.aux_eq_lem_14046 he hL, sub_add_cancel, hγ] at up
    refine sub_le_iff_le_add'.2 (up.trans (C.aux_le_lem_9374 _ (by positivity) fun i => ?_))
    have := mul_le_mul (hC.aux_le_lem_7051 he) h_step_27957 (Real.log_natCast_nonneg m) (by positivity)
    simp only [aux_sym_2064] at *
    linarith [(hKj i).2, mul_le_mul_of_nonneg_left lc.2 hL.le]
  · have aux_sym_9054 := C.log_le_lem_869 τ hτ (fun _ _ => Prod.ext_iff.2) h_step_54627
      (fun ⟨a, a'⟩ => by convert (h_step_45713 a a').1)
      (fun i => β i - integralFinsetDef_2 (x i) I j + L * (aux_sym_2064 (I ∪ I') j - aux_sym_2064 I j) - γ - L * Real.log lo)
    simp only [hC.aux_eq_lem_14046 he hL, sub_add_cancel, hγ] at aux_sym_9054
    refine sub_le_iff_le_add'.2 (aux_sym_9054.trans (C.aux_le_lem_9374 _ (by positivity) fun i => ?_))
    have := mul_le_mul_of_nonneg_right (hC.aux_le_lem_5690 he hL) (Real.log_natCast_nonneg m)
    have : 0 ≤ K * (aux_sym_197 j * (j + 1)) + e (Fin.last n) ^ 2 * Real.log (Fintype.card (aux_decl_75 I')) / L :=
      by positivity
    simp only [aux_sym_2064] at *
    linarith [(hKj i).1, mul_le_mul_of_nonneg_left lc.1 hL.le,
      mul_le_mul_of_nonneg_left h_step_27957 (by positivity : 0 ≤ e (Fin.last n) * aux_sym_197 j)]

end aux_sym_4249.AuxNs65.AuxNs1256
