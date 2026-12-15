import Proofs.MatrixLinear.MilnorWoodAbsEventuallyPred14

noncomputable section

open Filter

namespace Arithmetic2.MilnorWood.CoreArithmeticNs56

private lemma matrix_linear_eq_lem_11598 {G G' : Type*} [AddCommGroup G] [AddCommGroup G'] (g : G →+ G')
    (n : ℕ) (f : ℕ → G) : (fwdDiff 1)^[n] (fun k => g (f k)) = fun k => g ((fwdDiff 1)^[n] f k) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext k
    simp [fwdDiff, map_sub]

private lemma matrix_linear_eq_lem_1416 (n : ℕ) (f g : ℕ → ℝ) (m : ℕ) :
    (fwdDiff 1)^[n] (fun k => f k - g k) m = (fwdDiff 1)^[n] f m - (fwdDiff 1)^[n] g m := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    rw [show (fwdDiff 1 fun k => f k - g k) = fun k => fwdDiff 1 f k - fwdDiff 1 g k from
      funext fun k => by simp only [fwdDiff]; ring]

variable {n : ℕ} {X : Type} {U : MatrixLinearNs626 X (n + 1)}

private lemma matrix_linear_eq_lem_1672 (hl : IsSumFrequentlyPred) {φ : X → ℝ} {b : ℝ}
    (h : ∀ᶠ L in polynomial_rings_exists_of_prime_lem n, (U.poly_eq_lem_2 L).degree_2 φ = b) : U.IsAbsEventuallyPred14 φ = b := by
  have := (hl n).1
  have hs : {b' | ∀ᶠ L in polynomial_rings_exists_of_prime_lem n, (U.poly_eq_lem_2 L).degree_2 φ = b'} = {b} := by
    ext b'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h'
      obtain ⟨L, hL, hL'⟩ := (h.and h').exists
      exact hL'.symm.trans hL
    · rintro rfl
      exact h
  unfold MatrixLinearNs626.IsAbsEventuallyPred14
  rw [hs, csSup_singleton]

variable [TopologicalSpace X]

private lemma matrix_linear_le_lem_112 (hl : CoreArithmeticNs134) (hc : CoreArithmeticNs2632) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {B : X → ℝ}
    (hB : U.MatrixLinearNs220 B) : ∀ᶠ L in polynomial_rings_exists_of_prime_lem n, ∀ m : ℕ, 1 ≤ m →
      (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.matrix_linear_eventually_lem_2 (B + (k : ℝ) • U.α)) : ℝ)) m =
        m * U.deg_ne_lem + (U.poly_eq_lem_2 L).degree_2 B + (U.poly_eq_lem_2 L).genus := by
  filter_upwards [(hl.line n).2.2.2.2.2 X U hU, hc.val_fld_3290 n X U B hU hB] with L hL hG m hm
  obtain ⟨mvpoly_poly_submodule_exists_lem_6, IsPolyCoeffNatDegLePred6, -, -, h_supp_mem_hyp_54, -⟩ := hL
  have h := congrFun (matrix_linear_eq_lem_11598 (Int.castAddHom ℝ) n
    (fun k : ℕ => (dim (U.matrix_linear_eventually_lem_2 (B + (k : ℝ) • U.α)) : ℤ))) m
  simp only [Int.coe_castAddHom, Int.cast_natCast] at h
  rw [h, hG m hm, Int.cast_natCast, hc.val_fld_1850 X (U.poly_eq_lem_2 L) B m mvpoly_poly_submodule_exists_lem_6 (h_supp_mem_hyp_54 B hB) hm, IsPolyCoeffNatDegLePred6]

private lemma matrix_linear_eventually_lem_42 (hl : CoreArithmeticNs134) (hU : U.IsMvpolyPolyAbsNeZeroPred2) :
    ∀ᶠ L in polynomial_rings_exists_of_prime_lem n, (U.poly_eq_lem_2 L).degree_2 0 = 0 := by
  filter_upwards [(hl.line n).2.2.2.2.2 X U hU] with L hL
  have h := ((hl.degree X (U.poly_eq_lem_2 L) hL.1).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
  simpa using h

private lemma matrix_linear_eventually_lem_120 (hl : CoreArithmeticNs134) (hc : CoreArithmeticNs2632) (hU : U.IsMvpolyPolyAbsNeZeroPred2) {φ : X → ℝ}
    (hφ : U.ConvexMeasureAlgebraNs φ) : ∃ b : ℝ, ∀ᶠ L in polynomial_rings_exists_of_prime_lem n, (U.poly_eq_lem_2 L).degree_2 φ = b := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    have h0 := matrix_linear_le_lem_112 hl hc hU ((hl.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hU).2.2.2.2.2.1)
    refine ⟨(fwdDiff 1)^[n] (fun k : ℕ => (dim (U.matrix_linear_eventually_lem_2 (B + (k : ℝ) • U.α)) : ℝ)) 1 -
      (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.matrix_linear_eventually_lem_2 ((0 : X → ℝ) + (k : ℝ) • U.α)) : ℝ)) 1, ?_⟩
    filter_upwards [matrix_linear_le_lem_112 hl hc hU hB, h0, matrix_linear_eventually_lem_42 hl hU] with L h1 h2 h3
    rw [h1 1 le_rfl, h2 1 le_rfl, h3]
    ring
  | zero => exact ⟨0, matrix_linear_eventually_lem_42 hl hU⟩
  | add φ ψ hφ hψ h_step_hyp_44824 h_step_hyp_16992 =>
    obtain ⟨b, hb⟩ := h_step_hyp_44824
    obtain ⟨b', hb'⟩ := h_step_hyp_16992
    refine ⟨b + b', ?_⟩
    filter_upwards [hb, hb', (hl.line n).2.2.2.2.2 X U hU] with L h1 h2 hL
    obtain ⟨mvpoly_poly_submodule_exists_lem_6, -, -, -, -, h_eq_hyp_1204, -⟩ := hL
    rw [(((hl.degree X (U.poly_eq_lem_2 L) mvpoly_poly_submodule_exists_lem_6).2.2.2.2 φ (h_eq_hyp_1204 φ hφ)).2.2.1 ψ (h_eq_hyp_1204 ψ hψ)).1, h1, h2]
  | smul a φ hφ ih =>
    obtain ⟨b, hb⟩ := ih
    refine ⟨a * b, ?_⟩
    filter_upwards [hb, (hl.line n).2.2.2.2.2 X U hU] with L h1 hL
    obtain ⟨mvpoly_poly_submodule_exists_lem_6, -, -, -, -, h_eq_hyp_1204, -⟩ := hL
    rw [((hl.degree X (U.poly_eq_lem_2 L) mvpoly_poly_submodule_exists_lem_6).2.2.2.2 φ (h_eq_hyp_1204 φ hφ)).2.1 a, h1]

theorem matrix_linear_eq_lem_7172 : IsMatrixLinearEqPred242 := by
  intro hl hc hd n X _ U hU
  have := (hl.line n).1
  have key : ∀ φ, U.ConvexMeasureAlgebraNs φ → ∀ᶠ L in polynomial_rings_exists_of_prime_lem n, (U.poly_eq_lem_2 L).degree_2 φ = U.IsAbsEventuallyPred14 φ := fun φ hφ => by
    obtain ⟨b, hb⟩ := matrix_linear_eventually_lem_120 hl hc hU hφ
    rwa [matrix_linear_eq_lem_1672 hl.line hb]
  have h_eq_hyp_7388 := (hl.line n).2.2.2.2.2 X U hU
  refine ⟨fun φ hφ => ⟨key φ hφ, fun a => ?_, fun ψ hψ => ?_⟩, fun B hB => ⟨?_, ?_, ?_⟩⟩
  · apply matrix_linear_eq_lem_1672 hl.line
    filter_upwards [key φ hφ, h_eq_hyp_7388] with L h1 hL
    obtain ⟨mvpoly_poly_submodule_exists_lem_6, -, -, -, -, h_eq_hyp_1204, -⟩ := hL
    rw [((hl.degree X (U.poly_eq_lem_2 L) mvpoly_poly_submodule_exists_lem_6).2.2.2.2 φ (h_eq_hyp_1204 φ hφ)).2.1 a, h1]
  · apply matrix_linear_eq_lem_1672 hl.line
    filter_upwards [key φ hφ, key ψ hψ, h_eq_hyp_7388] with L h1 h2 hL
    obtain ⟨mvpoly_poly_submodule_exists_lem_6, -, -, -, -, h_eq_hyp_1204, -⟩ := hL
    rw [(((hl.degree X (U.poly_eq_lem_2 L) mvpoly_poly_submodule_exists_lem_6).2.2.2.2 φ (h_eq_hyp_1204 φ hφ)).2.2.1 ψ (h_eq_hyp_1204 ψ hψ)).1, h1, h2]
  · obtain ⟨L, h1, hL⟩ := ((key B (Submodule.subset_span hB)).and h_eq_hyp_7388).exists
    obtain ⟨mvpoly_poly_submodule_exists_lem_6, -, -, -, h_supp_mem_hyp_54, -⟩ := hL
    rw [← h1]
    exact (hl.degree X (U.poly_eq_lem_2 L) mvpoly_poly_submodule_exists_lem_6).2.2.2.1 B (h_supp_mem_hyp_54 B hB)
  · obtain ⟨L, h1⟩ := (matrix_linear_le_lem_112 hl hc hU hB).exists
    exact ((hd n _).1 U.deg_ne_lem ((U.poly_eq_lem_2 L).degree_2 B + (U.poly_eq_lem_2 L).genus) fun m hm => by
      rw [h1 m hm, add_assoc]).1
  · have h0 := matrix_linear_le_lem_112 hl hc hU ((hl.matrix_linear_prop_of_norm_lem_16 (n + 1) X U hU).2.2.2.2.2.1)
    obtain ⟨L, h1, h2, h3, h4⟩ := ((matrix_linear_le_lem_112 hl hc hU hB).and
      (h0.and ((matrix_linear_eventually_lem_42 hl hU).and (key B (Submodule.subset_span hB))))).exists
    simp only [zero_add] at h2
    have h := ((hd n (fun m : ℕ => (dim (U.matrix_linear_eventually_lem_2 (B + (m : ℝ) • U.α)) : ℝ) - dim (U.matrix_linear_eventually_lem_2 ((m : ℝ) • U.α)))).1 0
      (U.IsAbsEventuallyPred14 B) fun m hm => by
        rw [matrix_linear_eq_lem_1416, h1 m hm, h2 m hm, h3, h4]
        ring).2 rfl
    exact h

end Arithmetic2.MilnorWood.CoreArithmeticNs56
