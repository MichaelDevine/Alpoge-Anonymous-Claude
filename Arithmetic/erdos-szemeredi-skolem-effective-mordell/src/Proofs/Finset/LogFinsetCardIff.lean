module

public import Proofs.Finset.LogFinsetCard18
public import Proofs.Topology.FilterLogFinsetInjective
public import Proofs.Finset.FinsetMod4

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1256
variable {ρ κ : Type} {E : Finset ℝ} {I I' J : Finset auxDef_9505} {j : ℕ} {L : ℝ}

private theorem aux_iff_lem_1576 (Y : aux_sym_384 auxDef_9505) (g : Equiv.Perm (Fin (2 ^ j))) (ω ω' : aux_sym_8238 I j) :
    (g • ω).aux_sym_5829 Y = (g • ω').aux_sym_5829 Y ↔ ω.aux_sym_5829 Y = ω'.aux_sym_5829 Y := by
  rw [aux_sym_8238.aux_eq_lem_13712, aux_sym_8238.aux_eq_lem_13712]
  exact ⟨fun h => funext fun i => by simpa using congrFun h (g i), fun h => by rw [h]⟩

private theorem iff_of_option_lem_10 (h : I ⊆ J) (h' : I' ⊆ J) (aux_sym_5952 : J ⊆ I ∪ I') (hE : ∀ a ∈ E, 0 < a)
    {x : κ → aux_sym_1917 auxDef_9505} {x' : aux_sym_1917 auxDef_9505} (hx : ∀ i, (x i).AuxNs6217 I) (hx' : x'.AuxNs6217 I')
    (g g' : Equiv.Perm (Fin (2 ^ j))) (q : Option (κ × E)) (a b : aux_sym_8238 J j) :
    finsetProdDef_16 (finsetDef_299 x I E j) x' I' j q (g • a.aux_sym_81 h, g' • a.aux_sym_81 h') (g • b.aux_sym_81 h, g' • b.aux_sym_81 h') ↔
      finsetDef_299 (fun i => (x i).add x') J E j q a b := by
  rcases q with _ | ⟨i, t, ht⟩
  · refine ⟨fun ⟨h1, h2⟩ => aux_sym_8238.aux_injective_lem_327 h h' aux_sym_5952 (Prod.ext ?_ ?_), fun hab => ?_⟩
    · exact MulAction.injective g h1
    · exact MulAction.injective g' h2
    · rw [show a = b from hab]
  · have h0 := hE t ht
    refine ((aux_iff_lem_1576 ..).and (aux_iff_lem_1576 ..)).trans
      ((aux_sym_8238.aux_iff_lem_1097 h h' ((hx i).pos t h0) (hx'.pos t h0) a b).symm.trans ?_)
    rw [← show (x i).add x' t = x i t ⊓ x' t from ite_eq_right h0.not_ge]
    rfl

private theorem log_le_lem_442 {k m lo hi A B : ℝ} (hk : 2 ≤ k) (hm : 0 < m) (hhi : 0 < hi) (hA : 0 < A) (hB : 0 < B)
    (h1 : (1 - 1 / k) * m * A ≤ lo * B) (h2 : hi * B ≤ (1 + 1 / k) * m * A) :
    Real.log m + Real.log A - 2 / k ≤ Real.log lo + Real.log B ∧
      Real.log hi + Real.log B ≤ Real.log m + Real.log A + 2 / k := by
  have hu : 0 < 1 / k := by positivity
  have hu' : 1 / k ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk
  have h_step_10441 : 2 / k = 2 * (1 / k) := by ring
  have hp : 0 < (1 - 1 / k) * m * A := mul_pos (mul_pos (by linarith) hm) hA
  have hlo : 0 < lo := (mul_pos_iff_of_pos_right hB).1 (hp.trans_le h1)
  have h3 := Real.log_le_log hp h1
  have h4 := Real.log_le_log (mul_pos hhi hB) h2
  rw [Real.log_mul (by positivity) hA.ne', Real.log_mul (by positivity) hm.ne', Real.log_mul hhi.ne' hB.ne'] at h4
  rw [Real.log_mul (left_ne_zero_of_mul hp.ne') hA.ne', Real.log_mul (by linarith) hm.ne',
    Real.log_mul hlo.ne' hB.ne'] at h3
  have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / k by positivity)
  have aux_sym_10106 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - 1 / k by linarith)
  have h7 : (1 - 1 / k)⁻¹ ≤ 1 + 2 * (1 / k) := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  constructor <;> linarith

private theorem aux_le_lem_6178 (hd : Disjoint I I') {n : ℕ} {e : Fin (n + 1) → ℝ} (he : AuxNs896 E n e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j, #(I ∪ I') ≤ j → ∀ x x' : aux_sym_1917 auxDef_9505, aux_sym_141 (I ∪ I') E x → aux_sym_141 (I ∪ I') E x' →
      x.AuxNs6217 I → x'.AuxNs6217 I' → integralFinsetDef_2 (x.add x') (I ∪ I') j ≤ integralFinsetDef_2 x I j + integralFinsetDef_2 x' I' j ∧
        integralFinsetDef_2 x I j + integralFinsetDef_2 x' I' j ≤ integralFinsetDef_2 (x.add x') (I ∪ I') j + K * (aux_sym_197 j * (j + 1)) := by
  obtain ⟨C, hC⟩ := le_of_finset_lem_114 I I' hd
  refine ⟨e (Fin.last n) * |C| / 2, by have := he.aux_sym_189 (Fin.last n); positivity, fun j hj x x' hx hx' h h' => ?_⟩
  have hsum {y : aux_sym_1917 auxDef_9505} (hy : aux_sym_141 (I ∪ I') E y) := sum_of_finset_lem_2 hy.1.1 e he.mono he.zero (he.image ▸ hy.2.2)
  have aux_sym_5024 (α : Fin n) : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he.mono.monotone α.castSucc_le_succ)
  have hpos (α : Fin n) : 0 < e α.succ := he.zero ▸ he.mono (Fin.succ_pos α)
  have aux_sym_9320 (α : Fin n) := hC j hj _ _ (h.pos _ (hpos α)) (h'.pos _ (hpos α))
  have aux_sym_1264 (α : Fin n) : x.add x' (e α.succ) = x (e α.succ) ⊓ x' (e α.succ) := ite_eq_right (hpos α).not_ge
  have hw : 0 ≤ aux_sym_197 j / 2 := by have := aux_le_lem_9053 j; positivity
  have hK : e (Fin.last n) * |C| / 2 * (aux_sym_197 j * (j + 1)) =
      aux_sym_197 j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (|C| * (j + 1)) := by
    rw [← sum_mul, he.sum_eq_lem_900]
    ring
  simp only [hsum (aux_lem_18312 hx hx'), hsum hx, hsum hx', hK, aux_sym_1264, ← mul_add, ← sum_add_distrib]
  refine ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (aux_sym_9320 α).1 (aux_sym_5024 α)) hw,
    mul_le_mul_of_nonneg_left (sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ((aux_sym_9320 α).2.trans ?_) (aux_sym_5024 α)) hw⟩
  gcongr
  exact le_abs_self C

theorem aux_le_lem_700 [Fintype ρ] [Fintype κ] (hd : Disjoint I I') {x : κ → aux_sym_1917 auxDef_9505} {x' : aux_sym_1917 auxDef_9505}
    (hx : ∀ i, aux_sym_141 (I ∪ I') E (x i)) (hx' : aux_sym_141 (I ∪ I') E x') (h : ∀ i, (x i).AuxNs6217 I) (h' : x'.AuxNs6217 I') :
    ∃ K K' : ℝ, ∀ (j : ℕ) (L : ℝ) (C : aux_sym_190 ρ κ E) (β : κ → ℝ), #(I ∪ I') + 1 ≤ j → 0 < L → AuxNs4902 C.φ j L →
      |(C.auxDef_140 (finsetDef_299 (fun i => (x i).add x') (I ∪ I') E j) fun i => β i - integralFinsetDef_2 ((x i).add x') (I ∪ I') j) -
        C.auxDef_140 (finsetDef_299 x I E j) fun i => β i - integralFinsetDef_2 (x i) I j + L * (aux_sym_2064 (I ∪ I') j - aux_sym_2064 I j)| ≤
      L * (2 / 2 ^ j) + K * (aux_sym_197 j * (j + 1)) + K' / L := by
  classical
  obtain ⟨n, e, he⟩ := aux_lem_16527 hx'.2.2.1
  obtain ⟨K, hK, h_step_6662⟩ := aux_le_lem_6178 hd he
  obtain ⟨c, hc⟩ := card_le_lem_280 (subset_union_left (s₁ := I)) subset_union_right hd subset_rfl
  set Y := e (Fin.last n)
  have hY : 0 ≤ Y := he.aux_sym_189 _
  refine ⟨K + Y * c, Y ^ 2 * Real.log (Fintype.card (aux_decl_75 I')), fun j L C β hj hL hC => ?_⟩
  obtain ⟨m, lo, hi, g, hlo, hm, h1, h2, h_step_40890⟩ := hc j hj
  have hj' : #(I ∪ I') ≤ j := by omega
  have h_step_10507 : #I ≤ j := (card_le_card subset_union_left).trans hj'
  have h_step_29090 : #I' ≤ j := (card_le_card subset_union_right).trans hj'
  have := aux_sym_8238.aux_nonempty_lem hj'
  have := aux_sym_8238.aux_nonempty_lem h_step_10507
  have := aux_sym_8238.aux_nonempty_lem h_step_29090
  have hw := aux_le_lem_9053 j
  have h_step_51213 := h_step_40890 (Classical.arbitrary _) (Classical.arbitrary _)
  have hm0 : 0 < m := (hlo.trans_le h_step_51213.1).trans_le ((card_filter_le ..).trans_eq (by simp))
  have hhi : 0 < hi := hlo.trans_le (h_step_51213.1.trans h_step_51213.2)
  have : Nonempty (Fin m) := ⟨⟨0, hm0⟩⟩
  have hcard (I : Finset auxDef_9505) [Nonempty (aux_sym_8238 I j)] : (0 : ℝ) < Fintype.card (aux_sym_8238 I j) := by
    exact_mod_cast Fintype.card_pos
  have hk : (2 : ℝ) ≤ 2 ^ j := le_self_pow₀ one_le_two (by omega)
  obtain ⟨h_step_50089, h_step_9441⟩ := log_le_lem_442 hk (by exact_mod_cast hm0) (by exact_mod_cast hhi) (hcard _)
    (mul_pos (hcard _) (hcard _)) h1 h2
  rw [Real.log_mul (hcard _).ne' (hcard _).ne', ← aux_sym_2064, ← aux_sym_2064, ← aux_sym_2064] at h_step_50089 h_step_9441
  have h_step_7412 : 0 ≤ Real.log m := Real.log_natCast_nonneg m
  have h_step_27957 : Real.log m ≤ c * (j + 1) := by
    refine (Real.log_le_log (by exact_mod_cast hm0) (Nat.cast_le.2 hm)).trans ?_
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, Nat.cast_ofNat]
    have : j * Real.log 2 ≤ j * 1 := by gcongr; linarith [Real.log_two_lt_d9]
    gcongr
    linarith
  have h_step_31370 : Y * aux_sym_197 j * Real.log m ≤ Y * c * (aux_sym_197 j * (j + 1)) :=
    (mul_le_mul_of_nonneg_left h_step_27957 (by positivity)).trans_eq (by ring)
  have huniv := mul_le_mul_of_nonneg_right (hC.aux_le_lem_5690 he hL) h_step_7412
  have hbase := mul_le_mul_of_nonneg_right (hC.aux_le_lem_7051 he) h_step_7412
  have h_step_16652 := mul_le_mul_of_nonneg_left h_step_50089 hL.le
  have h_step_50966 := mul_le_mul_of_nonneg_left h_step_9441 hL.le
  have hτ := fun c => iff_of_option_lem_10 subset_union_left subset_union_right subset_rfl he.aux_sym_233 h h' (g c).1 (g c).2
  have ht' (a b) (hab : finsetProdDef_16 (finsetDef_299 x I E j) x' I' j none a b) : a = b := Prod.ext hab.1 hab.2
  have aux_sym_8976 := C.log_le_lem_869 _ hτ ht' hlo (fun p => by convert (h_step_40890 p.1 p.2).1)
    fun i => β i - integralFinsetDef_2 ((x i).add x') (I ∪ I') j - C.φ.g univ * Real.log m
  have h_step_18150 := C.log_le_lem_126 _ hτ (fun _ _ hab => hab) ht' (fun p => by convert (h_step_40890 p.1 p.2).2)
    fun i => β i - integralFinsetDef_2 ((x i).add x') (I ∪ I') j - C.φ.g (aux_sym_1207 E) * Real.log m
  obtain ⟨γ, hγ, h_step_33313, h_step_49831⟩ := C.log_card_le_lem_116 (finsetDef_299 x I E j) hC he hL hx'.1 hx'.2.2 h_step_29090
  simp only [sub_add_cancel, hγ, hC.aux_eq_lem_14046 he hL] at aux_sym_8976 h_step_18150
  have e1 : 0 ≤ L * (2 / 2 ^ j) := by positivity
  have e2 : 0 ≤ K * (aux_sym_197 j * (j + 1)) := by positivity
  have aux_sym_7858 : 0 ≤ Y * c * (aux_sym_197 j * (j + 1)) := by positivity
  have aux_sym_755 : 0 ≤ Y ^ 2 * Real.log (Fintype.card (aux_decl_75 I')) / L :=
    div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
  refine ⟨h_step_18150.trans (C.aux_le_lem_9374 _ (by linarith) fun i => ?_),
    (C.aux_le_lem_9374 _ (by linarith) fun i => ?_).trans (add_le_add_left aux_sym_8976 _)⟩
  · linarith [(h_step_6662 j hj' _ _ (hx i) hx' (h i) h').2]
  · linarith [(h_step_6662 j hj' _ _ (hx i) hx' (h i) h').1]

end aux_sym_4249.AuxNs65.AuxNs1256
