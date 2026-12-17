import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankLe3
import Proofs.Computability.ComputableListSum2
import Proofs.NumberField.NumberFieldMatrixFinrankLe8
import Proofs.Matrix.MatrixFinrankComplex

namespace AuxNs4304

open AuxNs2092.K AuxNs6749 AuxNs2565 MvPolynomial NumberField Height Module

variable {g N d c : ℕ}

theorem AuxNs6058.lt_of_number_field_finrank_lem {L : Type} [Field L] [NumberField L] (o : AuxNs6058 g N L) (g₀ : g ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (hd : finrank ℚ L ≤ d) (H : ℕ) :
    ∃ j < auxDef_243 g N (1 + sumDef_48 (3 ^ (H + d))), H < logHeight (o.y j) := by
  obtain ⟨B, hB⟩ : ∃ B, B = 3 ^ (H + d) := ⟨_, rfl⟩
  obtain ⟨Z, card, mem⟩ := finset_sum_lem_13 (listDef_27 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1))
  rw [← hB]
  by_contra! low
  obtain ⟨f, free⟩ := aux_exists_lem_542 o.aux_sym_5808 N₀ hN
  let u : Option (Fin g) := some ⟨0, g₀.bot_lt⟩
  have hom := (isHomogeneous_X ℂ none).mul (IsHomogeneous.prod Z _ _ fun t _ =>
    (isHomogeneous_X ℂ u).sub ((isHomogeneous_X ℂ none).C_mul t))
  refine mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.2 fun t _ e => ?_) (free _ _ hom fun a => ?_)
  · simpa [u] using congrArg (eval (Pi.single u 1)) e
  rw [← eval_rename]
  refine o.aux_sym_8031 hN N₀ hom.rename_isHomogeneous (k := 1 + sumDef_48 B)
    (add_le_add_right ((Finset.card_eq_sum_ones Z).ge.trans card) 1) (fun j hj => ?_) a
  obtain ⟨κ, -, e⟩ := o.aux_sym_8965 j
  obtain ⟨l, hl, l₀, root⟩ := ne_zero_of_finrank_ring_hom_lem (H := B) o.i
    (hB ▸ (le_add_left hd).trans (Nat.lt_pow_self (by decide)).le) ((aux_le_lem_8101 (o.y j) (f u) (f none)).trans
      (hB ▸ aux_le_lem_8027 ((low j hj).trans (Nat.cast_le.2 le_self_add))))
  rw [eval_rename, map_mul, map_prod, mul_eq_zero, or_iff_not_imp_left]
  refine fun ne => Finset.prod_eq_zero (mem _ l hl l₀ root) ?_
  simp only [e, map_sub, map_mul, eval_X, eval_C, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_div₀] at ne ⊢
  rw [mul_left_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul ne), sub_self]

theorem AuxNs1356.aux_lem_534 (h : AuxNs1356 g N d c 0) (g₀ : g ≠ 0) (N₀ : N ≠ 0) (hN : Even N) :
    AuxNs337 g N d (auxDef_8590 g N d c) fun _ => True := fun L _ _ o η hd _ k => by
  obtain ⟨j, hj, high⟩ := o.lt_of_number_field_finrank_lem g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d)
  have low := k.le_of_number_field_finrank_lem_9 N₀ hN hd ⟨j, hj⟩
  have zero : logHeight (o.y 0) ≤ c * (η + 1) := by simpa using h L o η hd k
  have h_step_565 := k.aux_sym_189
  unfold auxDef_8590
  generalize auxDef_243 g N _ = m at hj low ⊢
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

theorem aux_lem_3814 {e C : ℕ → ℕ → ℕ} (h : ∀ k ≤ d, numberFieldMvpolyMatrixDef_39 k (e k) (C k))
    (aux_sym_5421 : numberFieldMatrixFinrankDef_13 g N (aux_sym_1997 g N)) (N₀ : N ≠ 0) (hN : Even N) : AuxNs1356 g N d (listSumDef_4 e C g N d) 0 := by
  intro L _ _ o η hd k
  have hS {k n} (hk : k ≤ d) (hn : n < bound (e k) (auxDef_8071 g N (auxDef_13897 g N d))) := (list_sum_le_lem_4 (C k) hn.le).trans
    (list_sum_le_lem_4 (fun k => ((List.range (bound (e k) (auxDef_8071 g N (auxDef_13897 g N d)) + 1)).map (C k)).sum) hk)
  have hW {k} (hk : k ≤ d) := list_sum_le_lem_4 (fun k => auxDef_11806 (e k) g N (auxDef_13897 g N d)) hk
  have hr : auxDef_13897 g N d = d * (auxDef_4748 g N + auxDef_6428 d) + 1 := rfl
  unfold listSumDef_4
  generalize (List.map (fun k => auxDef_11806 (e k) g N _) _).sum = W at hW ⊢
  generalize (List.map (fun k => (List.map (C k) _).sum) _).sum = S at hS ⊢
  generalize auxDef_13897 g N d = r at hS hW hr ⊢
  generalize aux_sym_1997 g N = c at aux_sym_5421 ⊢
  have h_step_565 := k.aux_sym_189
  have H₀ := logHeight_nonneg (o.y 0)
  have low := k.le_of_number_field_finrank_lem_9 N₀ hN hd (m := auxDef_243 g N W)
  obtain ⟨F, _, _, f, x, hF, aux_sym_8326, hx⟩ := number_field_finrank_ne_zero_lem_10 hd (by positivity) low
  generalize auxDef_6428 d = A at aux_sym_8326 hr
  have rep (j) : AuxNs352 (o.i.comp f) (x j) (aux_sym_296 N o.Ω (j.1 • o.a)) := by
    obtain ⟨κ, aux_sym_6518, q⟩ := o.aux_sym_8965 j
    obtain ⟨u, u₀, q'⟩ := (hx j).1
    exact ⟨_, mul_ne_zero aux_sym_6518 ((map_ne_zero o.i).2 u₀), q.trans (by ext; simp [q', mul_assoc])⟩
  have := (o.aux_sym_4849 hN N₀ (hW hF)).finrank_le_lem_71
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

theorem aux_lem_17274 : computableDef_147 := fun e C => by
  refine ⟨fun g N d g₀ hN => ?_, fun he hC => ?_⟩
  · have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hN).ne'
    have main (d) (four : 4 ∣ N) (h : ∀ k ≤ d, numberFieldMvpolyMatrixDef_39 k (e k) (C k)) :=
      have even : Even N := even_iff_two_dvd.2 (.trans (by decide) four)
      (aux_lem_3814 h (aux_lem_23860 hN four) N₀ even).aux_lem_534 g₀ N₀ even
    exact ⟨main d, fun h_step_21241 h => (main _ (.trans (by decide) h_step_21241) h).aux_sym_645 N₀ h_step_21241 rfl⟩
  · have hN : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp .snd
    have hd : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp .snd
    exact ⟨computable_lem_272 .fst hN he hC hd, computable_lem_521 .fst hN he hC hd⟩

end AuxNs4304
