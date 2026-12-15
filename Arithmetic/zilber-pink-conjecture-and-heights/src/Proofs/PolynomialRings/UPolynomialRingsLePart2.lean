import Proofs.MatrixLinear.MatrixLinearNs2538ConvexMeasureNs1330
import Proofs.PolynomialRings.UPolynomialRingsEq
import Proofs.ArtinGalois.CoreArithmeticNs1482PolynomialRingsEq
import Proofs.ComplexAnalytic.MatrixLinearNs1644ArtinGaloisIff

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds.U
open PureShimura PureShimura.AbelianHeightsNs16 PureShimura.MatrixLinearNs2538 MvPolynomial Set PureShimuraBounds.K
open CoreArithmeticNs1418 (PolynomialRingsNs2300)

theorem polynomial_rings_le_lem_1404 {R : ℕ} (b : ContainsSpecialLinear R) : (sum_eq_lem_62 0 b).convex_measure_le_lem_54 20 ≤ A 1 R := by
  have k : ∀ j, (sum_eq_lem_62 0 b).convex_measure_le_lem_54 j ≤ ack 5 (R + j) := fun j => j.rec (lt_ack_right _ _).le fun j i =>
    ((sum_eq_lem_62 0 b).computable_eq_lem_30 j).trans_le ((ack_mono_right 4 i).trans_eq (ack_succ_succ 4 _).symm)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 19 ≤ R from le_trans (by decide) b)
  refine (k 20).trans ((ack_mono_right 5 ?_).trans_eq (ack_succ_succ 5 (r + 18)).symm)
  exact le_trans (by simp only [ack_two]; omega) (ack_mono_left (r + 18) (show 2 ≤ 6 by omega))
theorem polynomial_rings_eq_lem_3288 (v : ConvexMeasureNs1330) (ch : IsDiffExistsPred10) (fx : CoreArithmeticNs1418.SchemesCurvesNs450) : IsMonoLePred4 := fun D C b c _ _ _ _ g N _ _ _ _ abs_sum_le_of_matrix_det_lem V w => by
  have B := (C.base 3 three_pos dvd_rfl).1
  have h := norm_abs_le_lem_8 v B
  obtain ⟨d, d0, d1, d2, d3⟩ := MatrixLinearNs1644.artin_galois_iff_lem_538 (Γ := D.core_arithmetic_eq_of_matrix_lem_476 3) v.lv v.fr v.ho h.g1
  obtain ⟨k, linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_500, -, matrixLinearDef_580⟩ := N.bs
  refine ⟨?_, fun δ ⟨T, t, e⟩ => ?_⟩
  · obtain ⟨T, t, e⟩ := w
    obtain ⟨_, ⟨δ, rfl⟩, m⟩ := h.n.wf (range fun δ : ℕ => {J ∈ D.X | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, IsForm D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 3) k f},
      ∀ B, IsFrame D.L D.y₀ J B → f B = 0}) (range_nonempty _)
      (forall_mem_range.2 fun δ => h.e ▸ ⟨_, fun f a => t f a.1, rfl⟩)
    exact ⟨δ, _, fun _ => And.right, e.trans (Subset.antisymm (fun J j => ⟨j.1, fun f a => j.2 f a.1⟩) fun J j =>
      ⟨j.1, fun f a => (t f a).elim fun k b => (m ⟨δ + k, rfl⟩ (fun J j => ⟨j.1, fun f a => j.2 f
        ⟨a.1, a.2.imp fun _ z => ⟨z.1.trans le_self_add, z.2⟩⟩⟩) j).2 f ⟨a, k, le_add_self, b⟩⟩)⟩
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := abs_sum_le_of_matrix_det_lem δ V ⟨{P | CoreArithmeticNs1418.PolynomialRingsNs232 univ δ P ∧ ∀ y ∈ V, eval (C.θ 3 y) P = 0}, fun _ => And.left, Subset.antisymm
    (fun y u => ⟨(e.le u).1, fun P p => p.2 y u⟩) fun y u => e.ge ⟨u.1, fun f i G j => by
      obtain ⟨n, l, o⟩ := t f i
      obtain ⟨φ, ⟨a1, a2, a3⟩, a⟩ := d2 f n o
      obtain ⟨P, p1, p2⟩ := matrixLinearDef_580 n (φ ^ k) ⟨pow_mem (matrix_linear_mem_lem_2300 v.nu a1 a3) k, matrix_linear_eq_lem_7852 a2 k⟩
      refine (mul_eq_zero.1 ((a y G j).trans (pow_eq_zero_iff linear_recurrence_eq_lem_476.ne' |>.1 ((p2 y u.1).trans (u.2 P ⟨⟨⟨n, l, p1⟩, fun _ => trivial⟩,
        fun x s => ?_⟩))))).resolve_right (pow_ne_zero _ (d0 y G j))
      obtain ⟨H, r⟩ := d1 x (e.le s).1
      exact (p2 x (e.le s).1).symm.trans (pow_eq_zero_iff linear_recurrence_eq_lem_476.ne' |>.2 ((a x H r).symm.trans
        (mul_eq_zero_of_left ((e.le s).2 f i H r) _)))⟩⟩
  have g' : ContainsSpecialLinear (c δ + b) := g.trans le_add_self
  have : CoreArithmeticNs1070 (sum_eq_lem_62 0 g') k 0 := ⟨linear_recurrence_eq_lem_486.trans le_add_self⟩
  have : CoreArithmeticNs1070 (sum_eq_lem_62 0 g') (C.r 3) 0 := ⟨N.r.trans le_add_self⟩
  have : CoreArithmeticNs1070 (sum_eq_lem_62 0 g') (c δ) 0 := ⟨le_self_add⟩
  have z : k * (1 + (sum_eq_lem_62 0 g').convex_measure_le_lem_54 2 ^ ArtinGaloisNs298.A.IsCoreArithmeticLePred110 (Fintype.card (Fin (C.r 3)))) ≤ A 1 (c δ + b) := by
    rw [ArtinGaloisNs298.A.IsCoreArithmeticLePred110]
    exact (absDef (sum_eq_lem_62 0 g') _ 20).trans (polynomial_rings_le_lem_1404 g')
  unfold Comp2 Optimal defect dim chains_2 Subvariety
  rw [show Closed2 D.L D.y₀ (core_arithmetic_eq_of_matrix_lem_476 D.L D.y₀ 3) = _ from h.e]
  refine ⟨abelianHeightsDef_260, (Nat.cast_le.1 complexAnalyticDef_38).trans ((absDef (sum_eq_lem_62 0 g') _ 20).trans (polynomial_rings_le_lem_1404 g')), fun W o => ⟨W, ?_, ⟨o.1, subset_rfl⟩, fun _ u _ => u.2⟩⟩
  obtain ⟨𝒢, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := ArtinGaloisNs298.A.card_prop_lem_8 fx B.model o.1 (ω := (sum_eq_lem_62 0 g').convex_measure_le_lem_54 2) (absDef _ _ _) fun i => let ⟨_, P, a, p⟩ := complexAnalyticDef_128 W o i
    ⟨P, p.1, CoreArithmeticNs1482.matrix_linear_prop_lem_1856 p.2.1 ((Nat.cast_le.1 a).trans (absDef _ _ _)), p.2.2⟩
  refine ⟨{f | (∃ n ≤ A 1 (c δ + b), IsForm D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 3) n f) ∧ ∀ y ∈ W, ∀ G, IsFrame D.L D.y₀ y G → f G = 0},
    fun _ => And.left, Subset.antisymm (fun y u => ⟨(core_arithmetic_exists_lem_182.le u).1, fun f p => p.2 y u⟩) fun y u => core_arithmetic_exists_lem_182.ge ⟨u.1, fun P p => ?_⟩⟩
  obtain ⟨⟨n, l, m⟩, -⟩ := witt_subspace_eq_lem_336 P p
  obtain ⟨S, s1, s2⟩ := B.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y u.1
  have x : ∀ y, eval (C.θ 3 y) ((∏ i ∈ S, X i) * P) = (∏ i ∈ S, C.θ 3 y i) * eval (C.θ 3 y) P := fun y => by simp
  have a : CoreArithmeticNs1810 D (D.core_arithmetic_eq_of_matrix_lem_476 3) (k * (1 + n)) fun y => eval (C.θ 3 y) ((∏ i ∈ S, X i) * P) := fun γ i y j => by
    have := (IsHomogeneous.prod S X (fun _ => 1) fun i _ => isHomogeneous_X ℂ i).mul m
    rw [← Finset.card_eq_sum_ones, N.one S s1] at this
    rw [pow_mul, ← polynomial_rings_eq_of_mvpoly_poly_lem_856 this]
    exact congrArg (eval · _) (funext fun l => (linear_recurrence_eq_lem_500 l).2 γ i y j)
  obtain ⟨f, f1, f2⟩ := d3 _ _ (mvpoly_poly_mem_lem_102 B.artin_galois_prop_lem_1672 _).1 a (MatrixLinearNs1644.matrix_linear_le_of_mvpoly_poly_lem_2 v.lv ch v.nu three_pos B s1 (mvpoly_poly_mem_lem_102 B.artin_galois_prop_lem_1672 P).2 a x)
  obtain ⟨G, j⟩ := d1 y u.1
  have := u.2 f ⟨⟨_, (Nat.mul_le_mul_left k (Nat.add_le_add_left l 1)).trans z, f1⟩, fun t i H r => by
    rw [f2 t H r, x, (core_arithmetic_exists_lem_182.le i).2 P p, mul_zero, zero_div]⟩ G j
  rw [f2 y G j, x, div_eq_zero_iff, mul_eq_zero] at this
  exact (this.resolve_right (pow_ne_zero _ (d0 y G j))).resolve_left s2

end PureShimuraBounds.U
