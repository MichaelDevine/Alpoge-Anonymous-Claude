import Proofs.CoreArithmetic.CoreArithmeticNs50CoreArithmeticStruct452

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.CombinatoricsGraphNs902
open ArtinGaloisNs1868.V
open scoped Classical

theorem norm_ne_zero_of_deriv_inj_lem {α : Type} {s : Set α} (hs : s.Finite) (g : α → ℤ) :
    ∑ᶠ V ∈ s, g V = ∑ V ∈ hs.toFinset, g V :=
  finsum_mem_eq_finite_toFinset_sum g hs

theorem card_le_lem_1014 {α β : Type} (N : Finset α) (φ : α → β)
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

theorem card_le_lem_70 {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) :
    2 * (N.image φ).card ≤ N.card := by
  rw [Finset.card_eq_sum_card_image φ N, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun y hy => card_le_lem_1014 N φ h2 hy

theorem card_le_lem_526 {α β : Type} (N : Finset α) (φ : α → β)
    (h2 : ∀ b ∈ N, ∃ b' ∈ N, b' ≠ b ∧ φ b' = φ b) {mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 : α} (m1 : mvpoly_poly_eq_lem_1986 ∈ N) (log_sum_prod_exists_lem : polynomial_rings_eq_lem_4406 ∈ N)
    (abelian_heights_eq_lem_2914 : polynomial_rings_eq_lem_3516 ∈ N) (h_ne_zero_hyp_1738 : mvpoly_poly_eq_lem_1986 ≠ polynomial_rings_eq_lem_4406) (h_ne_hyp_360 : polynomial_rings_eq_lem_3516 ≠ mvpoly_poly_eq_lem_1986) (n32 : polynomial_rings_eq_lem_3516 ≠ polynomial_rings_eq_lem_4406)
    (e2 : φ mvpoly_poly_eq_lem_1986 = φ polynomial_rings_eq_lem_4406) (matrix_linear_eq_lem_9940 : φ mvpoly_poly_eq_lem_1986 = φ polynomial_rings_eq_lem_3516) : 2 * (N.image φ).card + 1 ≤ N.card := by
  have key : ∑ _y ∈ N.image φ, 2 < ∑ y ∈ N.image φ, (N.filter fun a => φ a = y).card := by
    refine Finset.sum_lt_sum (fun y hy => card_le_lem_1014 N φ h2 hy) ⟨φ mvpoly_poly_eq_lem_1986, Finset.mem_image_of_mem φ m1, ?_⟩
    have : ({mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516} : Finset α) ⊆ N.filter (fun a => φ a = φ mvpoly_poly_eq_lem_1986) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.2 ⟨m1, rfl⟩
      · exact Finset.mem_filter.2 ⟨log_sum_prod_exists_lem, e2.symm⟩
      · exact Finset.mem_filter.2 ⟨abelian_heights_eq_lem_2914, matrix_linear_eq_lem_9940.symm⟩
    have := Finset.card_le_card this
    rw [Finset.card_eq_three.2 ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, h_ne_zero_hyp_1738, h_ne_hyp_360.symm, n32.symm, rfl⟩] at this
    omega
  rw [Finset.sum_const, smul_eq_mul] at key
  rw [Finset.card_eq_sum_card_image φ N]
  omega

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [CoreArithmeticNs2252 K L]
  {W : ValuationSubring K} {f : L} (h : CoreArithmeticStruct338) (hW : ∀ q : ℚ, (q : K) ∈ W) {m : ℕ}
  {Q : Fin m → CoreArithmeticNs226 K L} (ν : ArtinGaloisNs3152 W f Q)

include h hW ν in
theorem triv : ∃ c : MatrixLinearNs1722 W f, c.D = 0 ∧ ∀ V, c.E V = 0 := by
  obtain ⟨c, -⟩ := (h.sections K L W hW f ν.tr).2.1
  obtain ⟨c', -, hD, hE⟩ := (h.sections K L W hW f ν.tr).2.2 c c (-1)
  exact ⟨c', by rw [hD]; simp, fun V => by rw [hE]; simp⟩

include h hW ν in
theorem mvpoly_poly_eq_lem_14 (c : MatrixLinearNs1722 W f) : ∃ c' : MatrixLinearNs1722 W f, c'.D = -c.D ∧ ∀ V, c'.E V = -c.E V := by
  obtain ⟨c', -, hD, hE⟩ := (h.sections K L W hW f ν.tr).2.2 c c (-2)
  exact ⟨c', by rw [hD]; abel, fun V => by rw [hE]; abel⟩

include h hW ν in
theorem convexMeasureDef_662 (N' : Finset (MatrixLinearNs118 L W)) (hN' : ∀ b ∈ N', b.1 ∈ tot_deg_sum_prod_exists_lem W f) :
    ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (V.g - 1) + N'.card ≤ ((genus K L : ℤ) - 1) + (N'.image fun b => b.core_arithmetic_eq_lem_236 f).card := by
  obtain ⟨c, hD, hE⟩ := triv h hW ν
  have := h.val_fld_1770 K L W hW f ν.tr c N' hN'
  simp only [hD, hE, map_zero, zero_add, finsum_zero] at this
  linarith

include h hW ν in
theorem core_arithmetic_eq_lem_22174 : 2 * ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (V.g - 1) + ν.N.card = 2 * (genus K L : ℤ) - 2 ∧
    ν.N.card = 2 * (ν.N.image fun b => b.core_arithmetic_eq_lem_236 f).card := by
  have hfin := (h.closure K L W hW f ν.tr).1
  have h1 := convexMeasureDef_662 h hW ν ν.N ν.on
  have h2 := card_le_lem_70 ν.N (fun b => b.core_arithmetic_eq_lem_236 f) ν.pair
  have h3 := ν.count
  have e : ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (V.g - 1) := by
    rw [norm_ne_zero_of_deriv_inj_lem hfin, norm_ne_zero_of_deriv_inj_lem hfin, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e] at h3
  constructor <;> omega

include h hW ν in
theorem combinatorics_graph_mem_lem_256 {b b' : MatrixLinearNs118 L W} (hb : b.1 ∈ tot_deg_sum_prod_exists_lem W f) (hb' : b'.1 ∈ tot_deg_sum_prod_exists_lem W f) (hl : b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f)
    (coeff_ne_zero_of_val_lem : b ≠ b') : b ∈ ν.N := by
  have hc := core_arithmetic_eq_lem_22174 h hW ν
  by_contra h_le_hyp_5800
  by_cases h_mem_hyp_3872 : b' ∈ ν.N
  · have := convexMeasureDef_662 h hW ν (insert b ν.N) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      · exact ν.on x hx)
    rw [Finset.card_insert_of_notMem h_le_hyp_5800, Finset.image_insert,
      Finset.insert_eq_of_mem (Finset.mem_image.2 ⟨b', h_mem_hyp_3872, hl.symm⟩)] at this
    push_cast at this
    omega
  · have := convexMeasureDef_662 h hW ν (insert b (insert b' ν.N)) (by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hb'
      · exact ν.on x hx)
    have c1 : (insert b (insert b' ν.N)).card = ν.N.card + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [coeff_ne_zero_of_val_lem, h_le_hyp_5800]), Finset.card_insert_of_notMem h_mem_hyp_3872]
    have c2 : ((insert b (insert b' ν.N)).image fun b => b.core_arithmetic_eq_lem_236 f).card ≤
        (ν.N.image fun b => b.core_arithmetic_eq_lem_236 f).card + 1 := by
      rw [Finset.image_insert, Finset.image_insert, hl, Finset.insert_idem]
      exact Finset.card_insert_le _ _
    rw [c1] at this
    push_cast at this
    omega

end CombinatoricsGraphNs902

theorem artin_galois_iff_lem_408 (h : CoreArithmeticStruct338) : PolynomialRingsNs34 := by
  unfold PolynomialRingsNs34 IsMatrixLinearPropPred114 IsMatrixLinearMemPred20 MatrixLinearStruct152
  intro K L _ _ _ _ _ _ W hW f m Q ν
  have hc := CombinatoricsGraphNs902.core_arithmetic_eq_lem_22174 h hW ν
  have hfin := (h.closure K L W hW f ν.tr).1
  refine ⟨?_, fun b b' hb hb' hl coeff_ne_zero_of_val_lem => ?_, fun c => ?_, ?_⟩
  · have e : ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (2 * V.g - 2) = 2 * ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (V.g - 1) := by
      rw [CombinatoricsGraphNs902.norm_ne_zero_of_deriv_inj_lem hfin, CombinatoricsGraphNs902.norm_ne_zero_of_deriv_inj_lem hfin, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    omega
  · have h_le_hyp_5800 := CombinatoricsGraphNs902.combinatorics_graph_mem_lem_256 h hW ν hb hb' hl coeff_ne_zero_of_val_lem
    refine ⟨h_le_hyp_5800, fun b'' h_eq_hyp_5382 h_step_hyp_2158 => ?_⟩
    by_contra hcon
    rw [not_or] at hcon
    have h_mem_hyp_3872 := CombinatoricsGraphNs902.combinatorics_graph_mem_lem_256 h hW ν hb' hb hl.symm (Ne.symm coeff_ne_zero_of_val_lem)
    have h_eq_hyp_3256 := CombinatoricsGraphNs902.combinatorics_graph_mem_lem_256 h hW ν h_eq_hyp_5382 hb h_step_hyp_2158.symm hcon.1
    have := CombinatoricsGraphNs902.card_le_lem_526 ν.N (fun b => b.core_arithmetic_eq_lem_236 f) ν.pair h_le_hyp_5800 h_mem_hyp_3872 h_eq_hyp_3256 coeff_ne_zero_of_val_lem hcon.1 hcon.2 hl h_step_hyp_2158
    omega
  · obtain ⟨c', hD', h_exp_le_hyp_114⟩ := CombinatoricsGraphNs902.mvpoly_poly_eq_lem_14 h hW ν c
    have g1 := h.val_fld_1770 K L W hW f ν.tr c ν.N ν.on
    have g2 := h.val_fld_1770 K L W hW f ν.tr c' ν.N ν.on
    simp only [hD', h_exp_le_hyp_114, map_neg] at g2
    simp only [CombinatoricsGraphNs902.norm_ne_zero_of_deriv_inj_lem hfin] at g1 g2 hc ⊢
    rw [Finset.sum_neg_distrib] at g2
    omega
  · have hloc : ∀ U, WittSubspaceWeightNs2 W U → core_arithmetic_eq_lem_236 W f⁻¹ U = core_arithmetic_eq_lem_236 W f U := fun U hU =>
      (h.val_fld_5898 K L W hW f ν.tr U hU).2.1
    have hcs : tot_deg_sum_prod_exists_lem W f⁻¹ = tot_deg_sum_prod_exists_lem W f := (h.closure K L W hW f ν.tr).2.2.1
    have hbl : ∀ b : MatrixLinearNs118 L W, b.core_arithmetic_eq_lem_236 f⁻¹ = b.core_arithmetic_eq_lem_236 f := fun b => hloc _ ((h.basic K L W hW).2.2.2.1 b).1
    refine ⟨⟨ν.N, ν.core_arithmetic_eq_lem_14220, fun c => ν.tr (IsAlgebraic.inv_iff.1 c), ?_, ?_, ?_, ν.off, ν.inj, ?_, ?_⟩,
      rfl, rfl⟩
    · intro b hb
      rw [hcs]
      exact ν.on b hb
    · intro j
      rw [hcs]
      exact ν.prop_fld_576 j
    · intro b hb
      obtain ⟨b', h1, h2, h3⟩ := ν.pair b hb
      exact ⟨b', h1, h2, by rw [hbl, hbl, h3]⟩
    · intro j
      rw [hbl, hloc _ ((h.basic K L W hW).2.2.2.2 (Q j)).1]
      exact ν.centre j
    · rw [hcs]
      exact ν.count

end Arithmetic2.CoreArithmeticNs50
