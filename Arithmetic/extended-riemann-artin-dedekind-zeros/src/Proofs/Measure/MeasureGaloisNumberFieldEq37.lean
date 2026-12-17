module

public import Proofs.Galois.GaloisNumberFieldAlgHom9

@[expose] public section

noncomputable section

open MeasureTheory

namespace aux_sym_10207.AuxNs5117.MeasureGaloisNs70

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exp_eq_lem_57 (E : AuxNs3964 L) (j : ℕ) :
    E.aux_sym_3794 j = Set.Ioc (E.expDef_32 j) (E.expDef_32 j * Real.exp E.auxDef_5233) := by
  have hmono : Monotone fun t : ℕ => E.g.β * Real.exp (t * E.g.η) := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ E.g.fld_2271.le
    apply Real.exp_le_exp.2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) E.g.fld_2681.le
  have h := hmono.biUnion_Ico_Ioc_map_succ (j * E.N₁) ((j + 1) * E.N₁ - 1)
  have hN : 1 ≤ E.N₁ := le_trans (by norm_num) E.fld_1473
  have e1 : E.expDef_32 j = E.g.β * Real.exp (((j * E.N₁ : ℕ) : ℝ) * E.g.η) := by
    simp only [AuxNs3964.expDef_32]; push_cast; ring_nf
  have e2 : E.expDef_32 j * Real.exp E.auxDef_5233 =
      E.g.β * Real.exp ((((j + 1) * E.N₁ - 1 : ℕ) : ℝ) * E.g.η) := by
    have hle : 1 ≤ (j + 1) * E.N₁ := le_trans hN (Nat.le_mul_of_pos_left _ (Nat.succ_pos j))
    simp only [AuxNs3964.expDef_32, AuxNs3964.auxDef_5233]
    rw [Nat.cast_sub hle, mul_assoc, ← Real.exp_add]
    push_cast; ring_nf
  rw [e2, e1]
  refine Eq.trans ?_ h
  ext μ
  simp [AuxNs3964.aux_sym_3794, AuxNs3964.aux_decl_89, aux_sym_9833.aux_sym_6503.aux_sym_2084, Finset.mem_Ico, Set.mem_Ico, Set.mem_Ioc,
    Order.succ_eq_add_one, and_assoc, and_left_comm]

theorem aux_lt_lem_1328 (E : AuxNs3964 L) (j : ℕ) : 0 < E.expDef_32 j := by
  unfold AuxNs3964.expDef_32; exact mul_pos E.g.fld_2271 (Real.exp_pos _)

theorem aux_eq_lem_2839 (E : AuxNs3964 L) : E.expDef_32 0 = E.g.β := by
  simp [AuxNs3964.expDef_32]

theorem exp_eq_lem_107 (E : AuxNs3964 L) (j : ℕ) :
    E.expDef_32 (j + 1) = E.expDef_32 j * Real.exp E.auxDef_5233 * Real.exp E.g.η := by
  simp only [AuxNs3964.expDef_32, AuxNs3964.auxDef_5233, mul_assoc, ← Real.exp_add]
  congr 1; congr 1; push_cast; ring

theorem aux_lt_lem_99 (E : AuxNs3964 L) {i i' : ℕ} (h : i < i') : E.expDef_32 i < E.expDef_32 i' := by
  unfold AuxNs3964.expDef_32
  apply mul_lt_mul_of_pos_left _ E.g.fld_2271
  apply Real.exp_lt_exp.2
  have hN : (0 : ℝ) < E.N₁ := by have := E.fld_1473; positivity
  have hi : (i : ℝ) < i' := by exact_mod_cast h
  have := mul_lt_mul_of_pos_right hi (mul_pos hN E.g.fld_2681)
  nlinarith

theorem aux_le_lem_8824 (E : AuxNs3964 L) {i i' : ℕ} (h : i ≤ i') : E.expDef_32 i ≤ E.expDef_32 i' := by
  rcases h.lt_or_eq with h | h
  · exact (aux_lt_lem_99 E h).le
  · rw [h]

theorem aux_eq_lem_7306 (E : AuxNs3964 L) (j k : ℕ) :
    E.expDef_32 (j + k * E.m₁) = (E.P : ℝ) ^ k * E.expDef_32 j := by
  have hP : (0 : ℝ) < E.P := by exact_mod_cast E.p.1.P.prop.pos
  have hm := E.aux_sym_5647
  unfold AuxNs3964.expDef_32
  have e : ((j + k * E.m₁ : ℕ) : ℝ) * E.N₁ * E.g.η = j * E.N₁ * E.g.η + k * Real.log E.P := by
    push_cast
    rw [show ((E.P : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) from rfl, ← hm]; ring
  rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_log hP]; ring

theorem exp_le_lem_279 (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)
  have hx := Real.exp_pos x
  have e : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have := mul_le_mul_of_nonneg_right h hx.le
  nlinarith

theorem exp_finset_eq_lem_3 (E : AuxNs3964 L) (M : ℕ) :
    (Real.exp E.auxDef_5233 * Real.exp E.g.η - 1) * ∑ j ∈ Finset.range M, E.expDef_32 j = E.expDef_32 M - E.g.β := by
  induction M with
  | zero => simp [AuxNs3964.expDef_32]
  | succ M ih => rw [Finset.sum_range_succ, mul_add, ih, exp_eq_lem_107 E M]; ring

theorem finset_card_le_lem_87 {A B : ℕ → ℝ} (hAB : ∀ i i', i < i' → B i' < A i) (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (s : Finset ℝ) (M : ℕ) :
    ((Finset.range M).filter (fun j => ∃ v ∈ s, A (φ j) ≤ v ∧ v ≤ B (φ j))).card ≤ s.card := by
  classical
  have hsub : (Finset.range M).filter (fun j => ∃ v ∈ s, A (φ j) ≤ v ∧ v ≤ B (φ j)) ⊆
      s.biUnion (fun v => (Finset.range M).filter (fun j => A (φ j) ≤ v ∧ v ≤ B (φ j))) := by
    intro j hj
    obtain ⟨h_step_27819, v, aux_sym_6589, h1, h2⟩ := Finset.mem_filter.1 hj
    exact Finset.mem_biUnion.2 ⟨v, aux_sym_6589, Finset.mem_filter.2 ⟨h_step_27819, h1, h2⟩⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ v ∈ s, ((Finset.range M).filter (fun j => A (φ j) ≤ v ∧ v ≤ B (φ j))).card
      ≤ ∑ _v ∈ s, 1 := Finset.sum_le_sum fun v _ => by
        refine Finset.card_le_one.2 fun a ha b hb => ?_
        obtain ⟨-, aux_sym_4153, aux_sym_2090⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, hb1, hb2⟩ := Finset.mem_filter.1 hb
        by_contra aux_sym_8036
        rcases lt_or_gt_of_ne aux_sym_8036 with h | h
        · have := hAB _ _ (hφ h); linarith
        · have := hAB _ _ (hφ h); linarith
    _ = s.card := by simp

theorem exp_log_lt_lem (E : AuxNs3964 L) {a₀ : ℝ} (ha : 0 < a₀) {i i' : ℕ} (hii : i < i') :
    Real.log (a₀ / E.expDef_32 i') < Real.log (a₀ / (E.expDef_32 i * Real.exp E.auxDef_5233)) := by
  have aux_sym_8976 := aux_lt_lem_1328 E
  have h_step_52890 : 1 < Real.exp E.auxDef_5233 := by
    have : 0 < E.auxDef_5233 := by
      unfold AuxNs3964.auxDef_5233
      have := E.fld_1473
      have h2 : (1 : ℝ) < E.N₁ := by exact_mod_cast this
      exact mul_pos (by linarith) E.g.fld_2681
    linarith [Real.add_one_le_exp E.auxDef_5233]
  have h1 : E.expDef_32 i * Real.exp E.auxDef_5233 < E.expDef_32 i' := by
    have h2 : E.expDef_32 (i + 1) ≤ E.expDef_32 i' := aux_le_lem_8824 E hii
    have h3 : 1 < Real.exp E.g.η := by linarith [Real.add_one_le_exp E.g.η, E.g.fld_2681]
    have h4 : 0 < E.expDef_32 i * Real.exp E.auxDef_5233 := mul_pos (aux_sym_8976 i) (Real.exp_pos _)
    rw [exp_eq_lem_107] at h2
    have := mul_lt_mul_of_pos_left h3 h4
    linarith
  apply Real.log_lt_log (div_pos ha (aux_sym_8976 i'))
  rw [div_lt_div_iff₀ (aux_sym_8976 i') (mul_pos (aux_sym_8976 i) (Real.exp_pos _))]
  exact mul_lt_mul_of_pos_left h1 ha

theorem finset_card_lem_4 (E : AuxNs3964 L) {a₀ : ℝ} (ha : 0 < a₀) (s s' : Finset ℝ) (d M : ℕ) :
    ((Finset.range M).filter (fun j => ¬((∀ v ∈ s, v < Real.log (a₀ / (E.expDef_32 j * Real.exp E.auxDef_5233)) ∨
        Real.log (a₀ / E.expDef_32 j) < v) ∧ (∀ v ∈ s', v < Real.log (a₀ / (E.expDef_32 (j + d) *
        Real.exp E.auxDef_5233)) ∨ Real.log (a₀ / E.expDef_32 (j + d)) < v)))).card ≤ s.card + s'.card := by
  classical
  have hAB := fun i i' (h : i < i') => exp_log_lt_lem E ha h
  have c1 := finset_card_le_lem_87 (A := fun i => Real.log (a₀ / (E.expDef_32 i * Real.exp E.auxDef_5233)))
    (B := fun i => Real.log (a₀ / E.expDef_32 i)) hAB id strictMono_id s M
  have c2 := finset_card_le_lem_87 (A := fun i => Real.log (a₀ / (E.expDef_32 i * Real.exp E.auxDef_5233)))
    (B := fun i => Real.log (a₀ / E.expDef_32 i)) hAB (fun j => j + d) (fun a b h => Nat.add_lt_add_right h _) s' M
  refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans (add_le_add c1 c2))
  intro j hj
  obtain ⟨h_step_27819, hn⟩ := Finset.mem_filter.1 hj
  rcases not_and_or.1 hn with h | h
  · simp only [not_forall, not_or, not_lt] at h
    obtain ⟨v, aux_sym_6589, h1, h2⟩ := h
    exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h_step_27819, v, aux_sym_6589, h1, h2⟩)
  · simp only [not_forall, not_or, not_lt] at h
    obtain ⟨v, aux_sym_6589, h1, h2⟩ := h
    exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h_step_27819, v, aux_sym_6589, h1, h2⟩)

end aux_sym_10207.AuxNs5117.MeasureGaloisNs70
