import Proofs.CoreArithmetic.CoreArithmeticNs2568CoreArithmetic956
import Proofs.CoreArithmetic.PolynomialRingsNs78CoreArithmeticNs2530

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 3000
namespace PureShimuraBounds.PolynomialRingsNs78
open PureShimura

theorem core_arithmetic_eq_lem_1774 {S : WittSubspaceNs1120} {D : PolynomialRingsNs280} {n R : ℕ} (h : CoreArithmeticNs3754 S D n R) : IsDetExistsPred2 S D n R := by
  obtain ⟨c, l, r, z, hz, -⟩ := h
  refine ⟨c, l, r, z, fun D ι X M a b c d e f => ?_⟩
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := hz D ι X M a b c d e f
  exact ⟨⟨w, h1, h2⟩, fun Ξ h_step_hyp_60028 => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ h_step_hyp_60028; ⟨s, 𝔇, h5⟩, h4⟩
theorem core_arithmetic_le_lem_6554 {R : ℕ} (b : ContainsSpecialLinear R) : (ack 6)^[T.convex_measure_le_lem_54 8] R ≤ ack 8 R := by
  have t : ∀ c, (ack 6)^[c] R ≤ ack 7 (R + c) := fun c => by
    induction c with
    | zero => exact (lt_ack_right 7 R).le
    | succ c h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right 6 h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := R) (by unfold ContainsSpecialLinear at b; omega)
  have p : T.convex_measure_le_lem_54 8 ≤ 2 ^ r := le_trans (by norm_num [T.convex_measure_le_lem_54]) (Nat.pow_le_pow_right two_pos (show 2700 ≤ r by unfold ContainsSpecialLinear at b; omega))
  have q := @Nat.lt_two_pow_self r
  rw [ack_succ_succ]
  refine (t _).trans (ack_mono_right 7 (le_trans ?_ (ack_mono_left r (show 3 ≤ 7 + 1 by decide))))
  generalize T.convex_measure_le_lem_54 8 = x at p
  show _ ≤ ack 3 r
  rw [ack_three, pow_add]; omega
theorem matrix_linear_prop_of_matrix_lem (ty : PolynomialRingsNs606.IsLinearRecurrenceLePred2) (el : PolynomialRingsNs606.artinGaloisDef_426) (matrix_linear_eq_lem_1756 : E.IsMatrixLinearExistsPred252) (val_fld_3346 : F.PolynomialRingsNs1912) (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (up : PolynomialRingsNs606.IsCardExistsPred118) (polynomial_rings_iff_lem_218 : PolynomialRingsNs606.IsPolynomialRingsExistsPred204)
    (fr : ConvexMeasureStruct12) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (core_arithmetic_eq_lem_17608 : ∀ R, ack 8 R ≤ F R) {S : WittSubspaceNs1120} {D D' : PolynomialRingsNs280} {R : ℕ} (cr : CoreArithmeticNs3740.ArtinGaloisNs72 D) (a : CombinatoricsGraphNs140 D R) (b : CombinatoricsGraphNs140 D' R)
    (mvpolyPolyDef_720 : ∀ n R', R ≤ R' → D.n ≤ n → n ≤ R' → IsDetExistsPred2 S D n (F R')) :
    ∃ n ≤ F R, ∀ j R', R ≤ R' → j ≤ R' → CoreArithmeticNs2530 (IsCombinatoricsGraphLePred60 F R') (coreArithmeticDef_2380 D D' n j) := by
  let _ : T.Sc := ⟨ack 6, ack_mono_right 6, fun _ => le_rfl⟩
  let _ : T.Sized2 PolynomialRingsNs280 := ⟨fun X => .convexMeasureDef_16 (CombinatoricsGraphNs140 X)⟩
  have : X.CombinatoricsGraphNs140 := ⟨fun X R (h : ∃ r ≤ R, CombinatoricsGraphNs140 X r) => h.elim fun _ h => ⟨h.2.sz.1.trans h.1, fun i j k =>
    (Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 ((h.2.sz.2 i j k).trans h.1))⟩⟩
  have e : ∀ R', R ≤ R' → T.MatrixLinearNs2282 (T.convex_measure_le_lem_54 8) R' ≤ F R' := fun R' l => (core_arithmetic_le_lem_6554 (le_trans a.matrix_linear_mem_of_mvpoly_poly_lem_134 l)).trans (core_arithmetic_eq_lem_17608 R')
  have i : ∀ x, x ≤ F x := fun x => (lt_ack_right 8 x).le.trans (core_arithmetic_eq_lem_17608 x)
  obtain ⟨c₁, l, h⟩ := (CoreArithmeticNs2568.core_arithmetic_prop_lem_956 ty (fun X => .convexMeasureDef_16 (el X) fun R (h : ∃ r ≤ R, CombinatoricsGraphNs140 X r) => h.elim fun _ h =>
      h.2.linear_recurrence_eq_lem_798.imp fun _ x => ⟨x.1.trans (h.1.trans (T.matrix_linear_le_lem_576 _ _)), x.2⟩)
    (CoreArithmeticNs2568.Ab.combinatorics_graph_eq_lem_3154 cn up polynomial_rings_iff_lem_218 fun n s => ⟨n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2)), (fr n).2.2.2.2 s⟩) matrix_linear_eq_lem_1756 val_fld_3346 aut S
    D D' cr).core_arithmetic_eq_zero_lem_8 (R := R) ⟨⟨R, le_rfl, a⟩, R, le_rfl, b⟩
  obtain ⟨c, k, r, z, w⟩ := mvpolyPolyDef_720 (max D.n c₁) (F R) (i R) (le_max_left _ _) (max_le (a.sz.1.trans (i R)) (le_trans l (e R le_rfl)))
  obtain ⟨n, l, h⟩ := (h c r z fun D ι Y M s k => w D ι Y M s (k.trans (le_max_right _ _))).core_arithmetic_eq_zero_lem_8 (R := R) ⟨⟨R, le_rfl, a⟩, R, le_rfl, b⟩
  refine ⟨n, le_trans l (e R le_rfl), fun j R' p q => ?_⟩
  have u := (i R').trans (i _)
  exact ((h j).core_arithmetic_eq_zero_lem_8 (R := F (F R')) ⟨⟨⟨⟨R, p.trans u, a⟩, R, p.trans u, b⟩, k.trans (g.mono (g.mono p))⟩, q.trans u⟩).imp fun c x =>
    ⟨le_trans x.1 ((e _ (p.trans u)).trans (Function.monotone_iterate_of_id_le i (by decide : 3 ≤ 99) R')), x.2⟩
end PureShimuraBounds.PolynomialRingsNs78
