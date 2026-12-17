import Proofs.General.AuxDefs32

noncomputable section
namespace aux_sym_5167.AuxNs99.FinsetCardNs15
open aux_sym_6463.V
open scoped Classical

theorem aux_sym_98 {α : Type} {s : Set α} (hs : s.Finite) (g : α → ℤ) :
    ∑ᶠ V ∈ s, g V = ∑ V ∈ hs.toFinset, g V :=
  finsum_mem_eq_finite_toFinset_sum g hs

theorem card_le_of_finset_lem_58 {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) {y : β} (hy : y ∈ N.image φ) :
    2 ≤ (N.filter fun a => φ a = y).card := by
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
  obtain ⟨b', hb', ne, e⟩ := h2 b hb
  have : ({b, b'} : Finset α) ⊆ N.filter (fun a => φ a = φ b) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.2 ⟨hb, rfl⟩
    · exact Finset.mem_filter.2 ⟨hb', e⟩
  have := Finset.card_le_card this
  rwa [Finset.card_pair ne.symm] at this

theorem card_le_of_finset_lem_2 {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) :
    2 * (N.image φ).card ≤ N.card := by
  rw [Finset.card_eq_sum_card_image φ N, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun y hy => card_le_of_finset_lem_58 N φ h2 hy

theorem card_le_of_finset_lem_21 {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) {aux_sym_8407 aux_sym_6691 aux_sym_5404 : α} (m1 : aux_sym_8407 ∈ N) (aux_sym_1112 : aux_sym_6691 ∈ N)
    (aux_sym_9946 : aux_sym_5404 ∈ N) (h_step_46777 : aux_sym_8407 ≠ aux_sym_6691) (h_step_43773 : aux_sym_5404 ≠ aux_sym_8407) (n32 : aux_sym_5404 ≠ aux_sym_6691)
    (e2 : φ aux_sym_8407 = φ aux_sym_6691) (aux_sym_7858 : φ aux_sym_8407 = φ aux_sym_5404) : 2 * (N.image φ).card + 1 ≤ N.card := by
  have key : ∑ _y ∈ N.image φ, 2 < ∑ y ∈ N.image φ, (N.filter fun a => φ a = y).card := by
    refine Finset.sum_lt_sum (fun y hy => card_le_of_finset_lem_58 N φ h2 hy) ⟨φ aux_sym_8407, Finset.mem_image_of_mem φ m1, ?_⟩
    have : ({aux_sym_8407, aux_sym_6691, aux_sym_5404} : Finset α) ⊆ N.filter (fun a => φ a = φ aux_sym_8407) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨m1, rfl⟩
      · exact Finset.mem_filter.2 ⟨aux_sym_1112, e2.symm⟩
      · exact Finset.mem_filter.2 ⟨aux_sym_9946, aux_sym_7858.symm⟩
    have := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, h_step_46777, h_step_43773.symm, n32.symm, rfl⟩] at this
    omega
  rw [Finset.sum_const, smul_eq_mul] at key
  rw [Finset.card_eq_sum_card_image φ N]
  omega

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [aux_sym_6047 K L]
  {W : ValuationSubring K} {f : L} (h : AuxStruct235) (hW : ∀ q : ℚ, (q : K) ∈ W) {m : ℕ}
  {Q : Fin m → aux_sym_360 K L} (ν : AuxNs6813 W f Q)

include h hW ν in
theorem triv : ∃ c : AuxNs4263 W f, c.D = 0 ∧ ∀ V, c.E V = 0 := by
  obtain ⟨c, -⟩ := (h.sections K L W hW f ν.tr).2.1
  obtain ⟨c', -, hD, hE⟩ := (h.sections K L W hW f ν.tr).2.2 c c (-1)
  exact ⟨c', by rw [hD]; simp, fun V => by rw [hE]; simp⟩

include h hW ν in
theorem aux_sym_191 (c : AuxNs4263 W f) : ∃ c' : AuxNs4263 W f, c'.D = -c.D ∧ ∀ V, c'.E V = -c.E V := by
  obtain ⟨c', -, hD, hE⟩ := (h.sections K L W hW f ν.tr).2.2 c c (-2)
  exact ⟨c', by rw [hD]; abel, fun V => by rw [hE]; abel⟩

include h hW ν in
theorem aux_sym_8265 (N' : Finset (AuxNs364 L W)) (hN' : ∀ b ∈ N', b.1 ∈ aux_decl_481 W f) :
    ∑ᶠ V ∈ aux_decl_481 W f, (V.g - 1) + N'.card ≤ ((aux_sym_2928 K L : ℤ) - 1) + (N'.image fun b => b.aux_decl_367 f).card := by
  obtain ⟨c, hD, hE⟩ := triv h hW ν
  have := h.fld_779 K L W hW f ν.tr c N' hN'
  simp only [hD, hE, map_zero, zero_add, finsum_zero] at this
  linarith

include h hW ν in
theorem aux_sym_9519 : 2 * ∑ᶠ V ∈ aux_decl_481 W f, (V.g - 1) + ν.N.card = 2 * (aux_sym_2928 K L : ℤ) - 2 ∧
    ν.N.card = 2 * (ν.N.image fun b => b.aux_decl_367 f).card := by
  have hfin := (h.closure K L W hW f ν.tr).1
  have h1 := aux_sym_8265 h hW ν ν.N ν.on
  have h2 := card_le_of_finset_lem_2 ν.N (fun b => b.aux_decl_367 f) ν.pair
  have h3 := ν.count
  have e : ∑ᶠ V ∈ aux_decl_481 W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ aux_decl_481 W f, (V.g - 1) := by
    rw [aux_sym_98 hfin, aux_sym_98 hfin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at h3
  constructor <;> omega

include h hW ν in
theorem aux_sym_6788 {b b' : AuxNs364 L W} (hb : b.1 ∈ aux_decl_481 W f) (hb' : b'.1 ∈ aux_decl_481 W f) (hl : b.aux_decl_367 f = b'.aux_decl_367 f)
    (aux_sym_8036 : b ≠ b') : b ∈ ν.N := by
  have hc := aux_sym_9519 h hW ν
  by_contra h_step_20824
  by_cases h_step_49715 : b' ∈ ν.N
  · have := aux_sym_8265 h hW ν (insert b ν.N) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      · exact ν.on x hx)
    rw [Finset.card_insert_of_notMem h_step_20824, Finset.image_insert,
      Finset.insert_eq_of_mem (Finset.mem_image.2 ⟨b', h_step_49715, hl.symm⟩)] at this
    push_cast at this
    omega
  · have := aux_sym_8265 h hW ν (insert b (insert b' ν.N)) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb'
      · exact ν.on x hx)
    have c1 : (insert b (insert b' ν.N)).card = ν.N.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [aux_sym_8036, h_step_20824]), Finset.card_insert_of_notMem h_step_49715]
    have c2 : ((insert b (insert b' ν.N)).image fun b => b.aux_decl_367 f).card ≤
        (ν.N.image fun b => b.aux_decl_367 f).card + 1 := by
      rw [Finset.image_insert, Finset.image_insert, hl, Finset.insert_idem]
      exact Finset.card_insert_le _ _
    rw [c1] at this
    push_cast at this
    omega

end FinsetCardNs15

theorem aux_lem_16486 (h : AuxStruct235) : AuxNs124 := by
  unfold AuxNs124 auxDef_14027 auxDef_3935 auxDef_5598
  intro K L _ _ _ _ _ _ W hW f m Q ν
  have hc := FinsetCardNs15.aux_sym_9519 h hW ν
  have hfin := (h.closure K L W hW f ν.tr).1
  refine ⟨?_, fun b b' hb hb' hl aux_sym_8036 => ?_, fun c => ?_, ?_⟩
  · have e : ∑ᶠ V ∈ aux_decl_481 W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ aux_decl_481 W f, (V.g - 1) := by
      rw [FinsetCardNs15.aux_sym_98 hfin, FinsetCardNs15.aux_sym_98 hfin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    omega
  · have h_step_20824 := FinsetCardNs15.aux_sym_6788 h hW ν hb hb' hl aux_sym_8036
    refine ⟨h_step_20824, fun b'' h_step_30975 h_step_1859 => ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    have h_step_49715 := FinsetCardNs15.aux_sym_6788 h hW ν hb' hb hl.symm (Ne.symm aux_sym_8036)
    have h_step_18548 := FinsetCardNs15.aux_sym_6788 h hW ν h_step_30975 hb h_step_1859.symm hcon.1
    have := FinsetCardNs15.card_le_of_finset_lem_21 ν.N (fun b => b.aux_decl_367 f) ν.pair h_step_20824 h_step_49715 h_step_18548 aux_sym_8036 hcon.1 hcon.2 hl h_step_1859
    omega
  · obtain ⟨c', hD', h_step_42058⟩ := FinsetCardNs15.aux_sym_191 h hW ν c
    have g1 := h.fld_779 K L W hW f ν.tr c ν.N ν.on
    have g2 := h.fld_779 K L W hW f ν.tr c' ν.N ν.on
    simp only [hD', h_step_42058, map_neg] at g2
    simp only [FinsetCardNs15.aux_sym_98 hfin] at g1 g2 hc ⊢
    rw [Finset.sum_neg_distrib] at g2
    omega
  · have hloc : ∀ U, AuxNs4698 W U → aux_decl_367 W f⁻¹ U = aux_decl_367 W f U := fun U hU =>
      (h.fld_2605 K L W hW f ν.tr U hU).2.1
    have hcs : aux_decl_481 W f⁻¹ = aux_decl_481 W f := (h.closure K L W hW f ν.tr).2.2.1
    have hbl : ∀ b : AuxNs364 L W, b.aux_decl_367 f⁻¹ = b.aux_decl_367 f := fun b => hloc _ ((h.basic K L W hW).2.2.2.1 b).1
    refine ⟨⟨ν.N, ν.aux_sym_6215, fun c => ν.tr (IsAlgebraic.inv_iff.1 c), ?_, ?_, ?_, ν.off, ν.inj, ?_, ?_⟩,
      rfl, rfl⟩
    · intro b hb
      rw [hcs]
      exact ν.on b hb
    · intro j
      rw [hcs]
      exact ν.fld_797 j
    · intro b hb
      obtain ⟨b', h1, h2, h3⟩ := ν.pair b hb
      exact ⟨b', h1, h2, by rw [hbl, hbl, h3]⟩
    · intro j
      rw [hbl, hloc _ ((h.basic K L W hW).2.2.2.2 (Q j)).1]
      exact ν.centre j
    · rw [hcs]
      exact ν.count

end aux_sym_5167.AuxNs99
