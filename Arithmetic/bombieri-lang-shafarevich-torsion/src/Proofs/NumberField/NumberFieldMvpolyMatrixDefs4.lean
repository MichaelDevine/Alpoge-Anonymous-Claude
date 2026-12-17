import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.NumberField.NumberFieldMvpolyFinrankLt

namespace AuxNs4304.AuxNs98

open AuxNs2092.K AuxNs6749 AuxNs2565 MvPolynomial NumberField Height Module

namespace AuxNs798

structure AuxNs139 (g N D : ℕ) (L : Type) [Field L] where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  y : ℕ → aux_sym_6119 (Fin g) N → L
  aux_sym_5808 : aux_sym_4990 Ω
  aux_sym_8965 : ∀ j, AuxNs352 i (y j) (aux_sym_296 N Ω (j • a))
  aux_sym_4849 : AuxNs2506 N D Ω fun j : ℕ => j • a

variable {g N D d : ℕ} {L : Type} [Field L]

theorem AuxNs139.aux_sym_8031 (o : AuxNs139 g N D L) (hN : Even N) (N₀ : N ≠ 0) {Q : MvPolynomial (aux_sym_6119 (Fin g) N) ℂ}
    {n m : ℕ} (hQ : Q.IsHomogeneous n) (hn : n ≤ m) (hm : m ≤ D)
    (z : ∀ j < auxDef_243 g N m, eval (aux_sym_296 N o.Ω (j • o.a)) Q = 0) (x) : eval (aux_sym_296 N o.Ω x) Q = 0 := by
  rcases eq_or_ne n 0 with rfl | n₀
  · have := z 0 (Nat.succ_pos _)
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le), eval_C] at this ⊢
    exact this
  · exact o.aux_sym_4849 Q n (hn.trans hm) hQ ((aux_lem_32223 o.aux_sym_5808 hN id hQ).aux_eq_zero_lem_2131 o.aux_sym_5808 hN N₀ n₀
      fun j hj => z j (hj.trans_le (le_add_right (by gcongr)))) x

theorem AuxNs139.aux_lem_16921 (o : AuxNs139 g N D L) : aux_sym_296 N o.Ω ((0 : ℕ) • o.a) = aux_sym_1156 N o.Ω :=
  _root_.funext fun b => by simp [aux_eq_lem_13289 o.aux_sym_5808, aux_sym_79, aux_eq_zero_lem_719, aux_sym_6445.aux_eq_lem_5043, aux_sym_1156]

theorem AuxNs139.aux_lem_7094 (o : AuxNs139 g N D L) (hN : Even N) (N₀ : N ≠ 0) {m m' : ℕ} (hm : m ≤ m') (hD : m' ≤ D) :
    AuxNs2506 N m o.Ω fun j : Fin (auxDef_243 g N m') => j.1 • o.a :=
  fun _ _ hn hQ z => o.aux_sym_8031 hN N₀ hQ (hn.trans hm) hD fun j hj => z ⟨j, hj⟩

theorem le_of_number_field_lem_9 [NumberField L] {y : ℕ → aux_sym_6119 (Fin g) N → L} {η : ℝ} (h : numberFieldEventuallyFilterDef y η) :
    0 ≤ η := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, k, j₀⟩ := ((h ε hε).and (Filter.eventually_gt_atTop 0)).exists
  exact nonneg_of_mul_nonneg_left ((logHeight_nonneg _).trans k) (by positivity)

theorem AuxNs139.aux_lem_1237 [NumberField L] (o : AuxNs139 g N D L) {η : ℝ} (h : numberFieldEventuallyFilterDef o.y η) (N₀ : N ≠ 0)
    (hN : Even N) (j : ℕ) : logHeight (o.y j) ≤ η * j ^ 2 + logHeight (o.y 0) + 4 ^ g * finrank ℚ L := by
  have c₀ : (0 : ℝ) ≤ 4 ^ g * finrank ℚ L := by positivity
  rcases j.eq_zero_or_pos with rfl | j₀
  · simp
  have step (n : ℕ) := finrank_le_of_matrix_ring_hom_lem o.aux_sym_5808 N₀ hN (o.aux_sym_8965 n) (mul_smul 2 n o.a ▸ o.aux_sym_8965 (2 * n))
    (zero_smul ℕ o.a ▸ o.aux_sym_8965 0)
  generalize (4 : ℝ) ^ g * finrank ℚ L = c at *
  have iterate (i : ℕ) : 4 ^ i * (logHeight (o.y j) - logHeight (o.y 0) - c) ≤
      logHeight (o.y (2 ^ i * j)) - logHeight (o.y 0) - c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      linarith [step (2 ^ i * j)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have j₁ : (0 : ℝ) < j ^ 2 := by positivity
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (h (ε / j ^ 2) (by positivity))
  have k := hn (2 ^ n * j) (n.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ j₀))
  rw [Nat.cast_mul, mul_pow, Nat.cast_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_left_comm, add_mul,
    div_mul_cancel₀ _ j₁.ne', show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num] at k
  have := le_of_mul_le_mul_left ((iterate n).trans (by linarith [logHeight_nonneg (o.y 0)] : _ ≤ 4 ^ n * (η * j ^ 2 + ε)))
    (by positivity)
  linarith

theorem AuxNs139.le_of_number_field_finrank_lem_9 [NumberField L] (o : AuxNs139 g N D L) {η : ℝ} (h : numberFieldEventuallyFilterDef o.y η) (N₀ : N ≠ 0)
    (hN : Even N) (hd : finrank ℚ L ≤ d) {m : ℕ} (j : Fin m) :
    logHeight (o.y j) ≤ η * m ^ 2 + logHeight (o.y 0) + 4 ^ g * d := by
  have := le_of_number_field_lem_9 h
  refine (o.aux_lem_1237 h N₀ hN j).trans ?_
  gcongr
  exact j.2.le

theorem AuxNs139.lt_of_number_field_finrank_lem [NumberField L] (o : AuxNs139 g N D L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N)
    (hd : finrank ℚ L ≤ d) (H : ℕ) (hD : 1 + sumDef_48 (3 ^ (H + d)) ≤ D) :
    ∃ j < auxDef_243 g N (1 + sumDef_48 (3 ^ (H + d))), H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := finset_sum_lem_13 (listDef_27 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  rw [← hB] at hD ⊢
  by_contra! low
  obtain ⟨f, free⟩ := aux_exists_lem_542 o.aux_sym_5808 N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.aux_sym_8031 hN N₀ hom.rename_isHomogeneous (m := 1 + sumDef_48 B)
    (add_le_add_right ((Finset.card_eq_sum_ones Z).ge.trans card) 1) hD (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.aux_sym_8965 j
  obtain ⟨l, hl, l₀, root⟩ := ne_zero_of_finrank_ring_hom_lem (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((aux_le_lem_8101 (o.y j) (f u) (f none)).trans
      (hB ▸ aux_le_lem_8027 ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem AuxNs139.aux_lem_534 [NumberField L] {c : ℕ} (o : AuxNs139 g N D L) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N)
    {η : ℝ} (hD : 1 + sumDef_48 (3 ^ (1 + c * 2 + 4 ^ g * d + d)) ≤ D) (hd : finrank ℚ L ≤ d)
    (k : numberFieldEventuallyFilterDef o.y η) (zero : logHeight (o.y 0) ≤ c * (η + 1)) :
    1 + logHeight (o.y 0) ≤ auxDef_8590 g N d c * η := by
  obtain ⟨j, hj, high⟩ := o.lt_of_number_field_finrank_lem g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d) hD
  have low := o.le_of_number_field_finrank_lem_9 k N₀ hN hd ⟨j, hj⟩
  have h_step_565 := le_of_number_field_lem_9 k
  unfold auxDef_8590
  generalize auxDef_243 g N _ = m at hj low ⊢
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

theorem AuxNs139.le_of_number_field_finrank_lem_13 [NumberField L] {e C : ℕ → ℕ → ℕ} (h : ∀ k ≤ d, numberFieldMvpolyMatrixDef_39 k (e k) (C k))
    (aux_sym_5421 : numberFieldMatrixFinrankDef_13 g N (aux_sym_1997 g N)) (N₀ : N ≠ 0) (hN : Even N) (o : AuxNs139 g N D L) {η : ℝ}
    (hD : ((List.range (d + 1)).map fun k => auxDef_11806 (e k) g N (auxDef_13897 g N d)).sum ≤ D)
    (hd : finrank ℚ L ≤ d) (k : numberFieldEventuallyFilterDef o.y η) : logHeight (o.y 0) ≤ listSumDef_4 e C g N d * (η + 1) := by
  have hS {k n} (hk : k ≤ d) (hn : n < bound (e k) (auxDef_8071 g N (auxDef_13897 g N d))) := (list_sum_le_lem_4 (C k) hn.le).trans
    (list_sum_le_lem_4 (fun k => ((List.range (bound (e k) (auxDef_8071 g N (auxDef_13897 g N d)) + 1)).map (C k)).sum) hk)
  have hW {k} (hk : k ≤ d) := list_sum_le_lem_4 (fun k => auxDef_11806 (e k) g N (auxDef_13897 g N d)) hk
  have hr : auxDef_13897 g N d = d * (auxDef_4748 g N + auxDef_6428 d) + 1 := rfl
  unfold listSumDef_4
  generalize (List.map (fun k => auxDef_11806 (e k) g N _) _).sum = W at hW hD ⊢
  generalize (List.map (fun k => (List.map (C k) _).sum) _).sum = S at hS ⊢
  generalize auxDef_13897 g N d = r at hS hW hr ⊢
  generalize aux_sym_1997 g N = c at aux_sym_5421 ⊢
  have h_step_565 := le_of_number_field_lem_9 k
  have H₀ := logHeight_nonneg (o.y 0)
  have low := o.le_of_number_field_finrank_lem_9 k N₀ hN hd (m := auxDef_243 g N W)
  obtain ⟨F, _, _, f, x, hF, aux_sym_8326, hx⟩ := number_field_finrank_ne_zero_lem_10 hd (by positivity) low
  generalize auxDef_6428 d = A at aux_sym_8326 hr
  have rep (j) : AuxNs352 (o.i.comp f) (x j) (aux_sym_296 N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, aux_sym_6518, q⟩ := o.aux_sym_8965 j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero aux_sym_6518 ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.aux_lem_7094 hN N₀ (hW hF) hD).finrank_le_lem_71
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h _ hF n σ ν B β ρ a b F rfl)
    (fun n hn => add_le_add aux_sym_8326 (Nat.cast_le.2 (hS hF hn))) aux_sym_5421 o.aux_sym_5808 N₀ hN rep (by positivity)
    (fun j => (hx j).2.1.trans (low j)) (o.aux_lem_16921 ▸ rep ⟨0, Nat.succ_pos _⟩)
  have up := mul_le_mul_of_nonneg_left (hx ⟨0, Nat.succ_pos _⟩).2.2 (Nat.cast_nonneg (α := ℝ) r)
  have d₁ : (finrank ℚ F : ℝ) ≤ d := Nat.cast_le.2 hF
  replace this := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) d)
  generalize logHeight (x _) = H at this up
  generalize (auxDef_243 g N W) = m at this ⊢
  generalize auxDef_4748 g N = K at this hr
  subst hr
  push_cast at this up ⊢
  nlinarith [mul_le_mul_of_nonneg_left d₁ (show (0 : ℝ) ≤ d * ((d * (K + A) + 1) * c + K) by positivity),
    show (0 : ℝ) ≤ (d * (K + A) + 1) * (m ^ 2 + ((d * c + 4 ^ g + 1) * d + 1) * η) + d * S * η + m ^ 2 * η +
      (4 ^ g + 1) * d + d * A * d + d * K + 1 by positivity]

end AuxNs798

theorem aux_sym_4006 : AuxNs798 := by
  intro e C g N d Ω a L _ _ i y η h g₀ hN four h_step_54887 hd hy k T
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hN).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
  let o : AuxNs798.AuxNs139 g N (listSumDef_7 e C g N d) L := ⟨Ω, a, i, y, h_step_54887, hy, T⟩
  have zero := o.le_of_number_field_finrank_lem_13 (fun t _ => h t) (aux_lem_23860 hN four) N₀ even
    (by unfold listSumDef_7; exact Nat.le_add_right _ _) hd k
  refine ⟨o.aux_lem_534 g₀ N₀ even (by unfold listSumDef_7; exact Nat.le_add_left _ _) hd k zero, fun j => ?_⟩
  refine (o.aux_lem_1237 k N₀ even j).trans ?_
  gcongr

end AuxNs4304.AuxNs98
