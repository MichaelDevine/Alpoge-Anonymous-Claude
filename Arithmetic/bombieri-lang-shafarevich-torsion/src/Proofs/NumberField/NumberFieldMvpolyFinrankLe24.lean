import Proofs.MvPolynomial.MvpolyMatrixComplex6
import Proofs.NumberField.NumberFieldMvpolyMatrix46
import Proofs.NumberField.NumberFieldMatrixFinrankLe10
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe2
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq5
import Proofs.NumberField.NumberFieldPolyMatrixNeZero4

namespace AuxNs4304

open AuxNs2092.K AuxNs6749 AuxNs2565 MvPolynomial NumberField Height Module

variable {g N d c : ℕ}

theorem number_field_finrank_le_lem_23 (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) (d H : ℕ) : ∃ m : ℕ, ∀ (L : Type) [Field L]
    [NumberField L] (o : AuxNs6058 g N L), finrank ℚ L ≤ d → ∃ j < m, H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, -, mem⟩ := finset_sum_lem_13 (listDef_27 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  refine ⟨auxDef_243 g N (1 + ∑ _t ∈ Z, 1), fun L _ _ o hd => by_contra fun low => ?_⟩
  push Not at low
  obtain ⟨f, free⟩ := aux_exists_lem_542 o.aux_sym_5808 N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.aux_sym_8031 hN N₀ hom.rename_isHomogeneous le_rfl (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.aux_sym_8965 j
  obtain ⟨l, hl, l₀, root⟩ := ne_zero_of_finrank_ring_hom_lem (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((aux_le_lem_8101 (o.y j) (f u) (f none)).trans
      (hB ▸ aux_le_lem_8027 ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem exists_of_log_lem (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) {s D : ℕ} (h : AuxNs1356 g N d c s) {P : ℤ → Prop}
    (hP : ∀ z, P z → s * Real.log |(z : ℝ)| ≤ D) : ∃ c, AuxNs337 g N d c P := by
  obtain ⟨m, hm⟩ := number_field_finrank_le_lem_23 g₀ N₀ hN d (1 + c * (2 + D) + 4 ^ g * d)
  refine ⟨c + (1 + c * (1 + D)) * m ^ 2, fun L _ _ o η hd p k => ?_⟩
  have zero : logHeight (o.y 0) ≤ c * (η + 1 + D) := (h L o η hd k).trans (by gcongr; exact hP _ p)
  have h_step_565 := k.aux_sym_189
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    obtain ⟨j, hj, high⟩ := hm L o hd
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    have : η * j ^ 2 ≤ η * m ^ 2 := by gcongr
    have : (4 : ℝ) ^ g * finrank ℚ L ≤ 4 ^ g * d := by gcongr
    push_cast at high
    linarith [k.aux_lem_1237 N₀ hN j]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c * (1 + D) by positivity)]

section
variable {L : Type} [Field L] (o : AuxNs6058 g N L)

theorem AuxNs6058.aux_lem_16921 : aux_sym_296 N o.Ω ((0 : ℕ) • o.a) = aux_sym_1156 N o.Ω := _root_.funext fun b => by
  simp [aux_eq_lem_13289 o.aux_sym_5808, aux_sym_79, aux_eq_zero_lem_719, aux_sym_6445.aux_eq_lem_5043, aux_sym_1156]

theorem AuxNs6058.aux_sym_4849 (hN : Even N) (N₀ : N ≠ 0) {k k' : ℕ} (hk : k ≤ k') :
    AuxNs2506 N k o.Ω fun j : Fin (auxDef_243 g N k') => j.1 • o.a :=
  fun _ _ hn hQ z => o.aux_sym_8031 hN N₀ hQ (hn.trans hk) fun j hj => z ⟨j, hj⟩

variable {o} in
theorem AuxNs6058.AuxNs6367.le_of_number_field_finrank_lem_9 [NumberField L] {η : ℝ} (h : o.AuxNs6367 η) (N₀ : N ≠ 0)
    (hN : Even N) (hd : finrank ℚ L ≤ d) {m : ℕ} (j : Fin m) :
    logHeight (o.y j) ≤ η * m ^ 2 + logHeight (o.y 0) + 4 ^ g * d := by
  have := h.aux_sym_189
  refine (h.aux_lem_1237 N₀ hN j).trans ?_
  gcongr
  exact j.2.le

end

theorem aux_le_lem_7471 (d : ℕ) (T : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ∃ S, ∀ k ≤ d, ∀ n < T k, C k n ≤ S :=
  ⟨_, fun k hk _ hn => (list_sum_le_lem_4 (C k) hn.le).trans
    (list_sum_le_lem_4 (fun k => ((List.range (T k + 1)).map (C k)).sum) hk)⟩

theorem aux_exists_lem_572 (h : AuxNs417) (aux_sym_5421 : numberFieldMatrixFinrankDef_13 g N c) (N₀ : N ≠ 0) (hN : Even N) (d : ℕ) :
    ∃ c, AuxNs1356 g N d c 1 := by
  obtain ⟨e, C, h⟩ := h
  obtain ⟨S, hS⟩ := aux_le_lem_7471 d (fun _ => bound e (auxDef_8071 g N (auxDef_4748 g N + 1))) fun k n => C n k
  obtain ⟨m, hm⟩ : ∃ m, auxDef_243 g N (auxDef_11806 e g N (auxDef_4748 g N + 1)) = m := ⟨_, rfl⟩
  refine ⟨auxDef_4748 g N * m ^ 2 + (auxDef_4748 g N + 1) * (c + 4 ^ g + 1) * d + S, fun L _ _ o η hd k => ?_⟩
  have D₀ : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  have h_step_565 := k.aux_sym_189
  have H₀ := logHeight_nonneg (o.y 0)
  have := (o.aux_sym_4849 hN N₀ le_rfl).finrank_le_lem_71 (τ := S * (1 + Real.log |(discr L : ℝ)|))
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h n σ ν B β ρ a b L) (fun n hn => by gcongr; exact hS _ hd n hn) aux_sym_5421 o.aux_sym_5808
    N₀ hN (fun j => o.aux_sym_8965 j) (by positivity) (k.le_of_number_field_finrank_lem_9 N₀ hN hd) (o.aux_lem_16921 ▸ o.aux_sym_8965 0)
  have d₁ : (finrank ℚ L : ℝ) ≤ d := Nat.cast_le.2 hd
  rw [hm] at this
  generalize auxDef_4748 g N = K at this ⊢
  generalize Real.log |(discr L : ℝ)| = D at this D₀ ⊢
  push_cast at this ⊢
  nlinarith [mul_le_mul_of_nonneg_left d₁ (show (0 : ℝ) ≤ (K + 1) * c + K by positivity),
    show (0 : ℝ) ≤ K * m ^ 2 * (1 + D) + (K + 1) * (c + 4 ^ g + 1) * d * (η + D) + S * η + (4 ^ g + 1) * d by
      positivity]

theorem aux_exists_lem_55 (h : AuxNs3104) (aux_sym_5421 : numberFieldMatrixFinrankDef_13 g N c) (N₀ : N ≠ 0) (hN : Even N) (d : ℕ) :
    ∃ c, AuxNs1356 g N d c 0 := by
  choose e C h using h
  obtain ⟨A, hA⟩ := number_field_finrank_ne_zero_lem_6 d
  obtain ⟨r, hr⟩ : ∃ r, r = d * (auxDef_4748 g N + A) + 1 := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ := aux_le_lem_7471 d (fun k => bound (e k) (auxDef_8071 g N r)) C
  obtain ⟨W, hW⟩ := aux_le_lem_7471 d (fun _ => 1) fun k _ => auxDef_11806 (e k) g N r
  refine ⟨r * (auxDef_243 g N W ^ 2 + (d * c + 4 ^ g + 1) * d + 1) + d * S, fun L _ _ o η hd k => ?_⟩
  have h_step_565 := k.aux_sym_189
  have H₀ := logHeight_nonneg (o.y 0)
  have low := k.le_of_number_field_finrank_lem_9 N₀ hN hd (m := auxDef_243 g N W)
  obtain ⟨F, _, _, f, x, hF, aux_sym_8326, hx⟩ := hA L _ _ _ _ hd (by positivity) low
  have rep (j) : AuxNs352 (o.i.comp f) (x j) (aux_sym_296 N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, aux_sym_6518, q⟩ := o.aux_sym_8965 j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero aux_sym_6518 ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.aux_sym_4849 hN N₀ (hW _ hF 0 one_pos)).finrank_le_lem_71
    (fun n σ ν B _ _ _ _ _ _ β ρ a b => h _ n σ ν B β ρ a b F rfl)
    (fun n hn => add_le_add aux_sym_8326 (Nat.cast_le.2 (hS _ hF n hn))) aux_sym_5421 o.aux_sym_5808 N₀ hN rep (by positivity)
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

theorem aux_lem_8286 : auxDef_5106 := by
  intro g N d g₀ hN four
  obtain ⟨c, -, hc⟩ := aux_sym_5421
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hN).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
  refine ⟨fun h => (aux_exists_lem_55 h (hc g N hN four) N₀ even d).elim fun _ k =>
    exists_of_log_lem g₀ N₀ even k (D := 0) (by simp), fun h => ?_⟩
  obtain ⟨c', k⟩ := aux_exists_lem_572 h (hc g N hN four) N₀ even d
  refine ⟨⟨c', k⟩, fun D => exists_of_log_lem g₀ N₀ even k (D := D) fun z hz => ?_⟩
  rw [Nat.cast_one, one_mul, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans (Nat.cast_le.2 hz)

end AuxNs4304
