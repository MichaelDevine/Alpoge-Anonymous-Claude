import Proofs.CoreArithmetic.BDetNeZero
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticExistsPart4
import Proofs.CoreArithmetic.BCoreArithmeticMem
import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisMem
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.B
open Matrix PolynomialRingsNs280 K
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (MatrixLinearNs2814)
open Lie (MatrixLinearNs34)
open PolynomialRingsNs1684 (ConvexMeasureSitesNs matrixMatrixDef_106)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open E.MatrixLinearNs1048 (coeff_eq_lem_6 mvpoly_poly_eq_lem_914)
variable {D : PolynomialRingsNs280} {p d M N : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} {a b k τ τ' : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)} {q q' : primeDef_186 p} {r : ℝ}
def IsCoreArithmeticExistsPred62 : Prop := CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 2)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} _ _ => IsCoprimeExistsPred10 D p
theorem core_arithmetic_mem_lem_672 (artin_galois_exists_lem_268 : IsPolyDetAbsExistsPred) (combinatoricsGraphDef_234 : IsCoreArithmeticExistsPred448) {C : D.LinearRecurrenceNs6} (g : CoreArithmeticNs3436 D C) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 D).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 C).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 g))) (PureShimuraBounds.Y.convex_measure_le_lem_54 4) PureShimuraBounds.Y.CoreArithmeticNs3798 fun N => 0 < N ∧ ∀ (p : ℕ) (q : primeDef_186 p),
    (∀ a, MatrixLinearNs34 D.L a → a ^ N ∈ PolynomialRingsNs512 D q) ∧ ∃ cl : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p) → Fin N, ∀ a b, MatrixLinearNs34 D.L a → MatrixLinearNs34 D.L b → cl a = cl b → a * b⁻¹ ∈ PolynomialRingsNs512 D q := by
  obtain ⟨σ, ⟨P, hP⟩, -, e, -⟩ := g.artin_galois_exists_lem_806
  rw [← hP] at e
  obtain ⟨N, MatrixLinearNs996, h1, cl, h2⟩ := combinatoricsGraphDef_234 _ _ _ σ
  refine ⟨N, MatrixLinearNs996, fun p q => ?_⟩
  obtain ⟨χ, hχ⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_412 (D := D) q
  obtain ⟨f, hf⟩ : ∃ f : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p) →+* CoreArithmeticNs1920 D.n ℂ, ∀ a, P.1 * f a = χ.mapMatrix a * P.1 :=
    ⟨(val_lt_lem_128 P.inv_mul P.mul_inv).comp χ.mapMatrix, fun a => (congrArg _ (mul_assoc _ _ _)).trans (P.mul_inv_cancel_left _)⟩
  have a1 : ∀ a, MatrixLinearNs34 D.L a → MatrixLinearNs34 g.H₀.L (f a) := fun a h => ⟨h.1.map f, fun x => P.isUnit.mul_left_cancel (by
    rw [← mul_assoc, hf, mul_assoc, e, ← mul_assoc, ← mul_assoc, e, mulVec_mulVec, hf, mul_assoc _ P.1, hf, ← mulVec_mulVec,
      ← mul_assoc]
    exact congrArg (· * _) (artin_galois_eq_lem_9362 χ h.2 _))⟩
  have a2 : ∀ a, f a ∈ MatrixLinearNs1452.G g.H₀ ⊤ ⊤ → a ∈ PolynomialRingsNs512 D q := fun a h => let ⟨_, m, k⟩ := matrix_linear_exists_of_matrix_lem_22 P.mul_inv e (inj_le_lem_28 artin_galois_exists_lem_268 σ h)
    hχ a (Set.mem_of_eq_of_mem (P.isUnit.mul_right_cancel ((hf a).symm.trans k)) m)
  refine ⟨fun a h => a2 _ (by rw [map_pow]; exact (h1 _ (a1 a h)).1), fun a => cl (f a), fun a b h h' k => a2 _ ?_⟩
  rw [map_mul, ← inv_eq_right_inv (show f b * f b⁻¹ = 1 by
    rw [← map_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h'.1), map_one])]
  exact h2 _ _ (a1 a h) (a1 b h') k
variable [Fact p.Prime]
theorem core_arithmetic_exists_lem_566 (combinatoricsGraphDef_234 : IsCoreArithmeticExistsPred448) {C : D.LinearRecurrenceNs6} (e : ConvexMeasureNs1330 D C p) (h : coeff_deg_sum_mem_lem α ∈ U D.L ℂ) {c : CoreArithmeticNs3762.ComplexAnalyticNs64 e.w C e.s M} {x y E} (on : c.ArtinGaloisNs2186 x y E) :
    ∃ g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring ℂ), E * coeff_deg_sum_mem_lem α = g * E := by
  have g2 : U e.s.L ℂ ≤ MatrixLinearNs1452.G e.H ⊤ ⊤ := e.hH.2.1 ▸ core_arithmetic_le_lem_5466 combinatoricsGraphDef_234 e.hH.1
  obtain ⟨f1, f2, -⟩ := (c.fr x y E on).2.1
  obtain ⟨S, s1, -⟩ := SchemesCurvesStruct118 (L.det_ne_zero_lem_14 D.mem) (e.hH.2.1 ▸ e.hH.1.matrix_linear_mem_lem_2370) f1 f2
  exact (matrix_linear_exists_of_matrix_lem_22 s1 f2 h).imp fun _ v => ⟨g2 v.1, v.2⟩
variable (h3 : 3 < p)
include h3
omit h3 in
theorem abs_eq_lem_1216 : IsCoreArithmeticExistsPred322 := fun D C _ _ => ⟨3, three_pos, fun p _ e _ h3 f => by
  induction f with
  | zero =>
    intro y y' u h
    obtain ⟨γ, g, -, k⟩ := (C.one y (C.wf _ _ _ _ h).1 y' u).1 h
    exact ⟨_, core_arithmetic_mem_lem_744 h3 (core_arithmetic_mem_lem_1154 g), fun M m _ => core_arithmetic_eq_lem_21358 combinatorics_graph_prop_lem_2 (k M m)⟩
  | succ f ih =>
    intro y y' u h
    obtain ⟨y₁, v, m, -⟩ := core_arithmetic_exists_lem_584 e (C.wf _ _ _ _ h).1
    obtain ⟨v', m', k⟩ := C.inv _ _ _ _ m
    have t := C.mul _ _ _ _ _ _ _ m' h
    rw [show e.v.σ.symm.trans (e.v.σ ^ (f + 1)) = e.v.σ ^ f from mul_inv_eq_of_eq_mul (pow_succ _ _)] at t
    obtain ⟨a, a1, a2⟩ := ih _ _ _ t
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := core_arithmetic_exists_lem_352 h3 e m
    refine ⟨a * b, matrix_mem_lem_130 a1 mvpoly_poly_eq_lem_1986, fun M m c => norm_le_lem_270.2 fun q => CoreArithmeticNs816.trans ?_ ((norm_le_lem_270.1 (a2 M m c) q).matrix_det_eq_zero_lem_2
      (norm_le_lem_270.1 (polynomial_rings_eq_lem_4406 M m c) q) (norm_nonneg _) (core_arithmetic_eq_lem_18032 _) (core_arithmetic_mem_lem_518 mvpoly_poly_eq_lem_1986))⟩
    have := (norm_le_lem_270.1 (core_arithmetic_eq_lem_21358 combinatorics_graph_prop_lem_2 (L.artin_galois_prop_lem_720 (u M) (k M m))) q).symm
    rwa [mul_one, ← mul_assoc, matrix_eq_lem_1324, matrix_eq_lem_1392] at this⟩
variable (matrix_linear_ne_zero_lem_760 : MatrixLinearNs1452.IsAbsLePred72) (artin_galois_exists_lem_268 : IsPolyDetAbsExistsPred)
include matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268
theorem core_arithmetic_mem_of_norm_lem_12 (h : a ∈ MatrixLinearNs806 D p) {j : ℕ} (l : 1 < j * (q.1.1 - 1)) (e : CoreArithmeticNs816 q (‖(q.1.1 : ℚ_[q.1.1])‖ ^ j) (a - 1)) : a ∈ PolynomialRingsNs512 D q := by
  have n1 := Padic.norm_p_lt_one (p := q.1.1)
  refine core_arithmetic_mem_of_det_prime_lem matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 (L.det_ne_zero_lem_14 D.mem) (matrix_exists_lem_160 (ψ q) (core_arithmetic_eq_lem_15986 h3 h)) (pow_nonneg (core_arithmetic_lt_lem_222 q q.1.2.pos).le j) (fun s t => ?_) fun i j => ?_
  · rw [← Nat.cast_succ, ← map_natCast (algebraMap ℚ_[q.1.1] (PadicAlgCl q.1.1)), norm_algebraMap', ← pow_mul]
    by_cases c : q.1.1 = s + 1
    · obtain rfl := Nat.sub_eq_of_eq_add c
      exact (pow_lt_self_of_lt_one₀ (core_arithmetic_lt_lem_222 q q.1.2.pos) n1 l).trans_eq (congrArg (fun m : ℕ => ‖(m : ℚ_[q.1.1])‖) c)
    · exact (pow_lt_one₀ (norm_nonneg _) n1 (mul_ne_zero (left_ne_zero_of_mul l.ne_bot)
        (Nat.succ_ne_succ_iff.1 t.ne_one))).trans_eq (polynomial_rings_exists_of_coeff_lem_6 t ⟨q.1, c⟩).symm
  · rw [← map_one (ψ q).mapMatrix]
    exact ((congrArg norm (map_sub (algebraMap ℚ_[q.1.1] _) _ _).symm).trans (norm_algebraMap' _ _)).trans_le (e i j)
theorem core_arithmetic_mem_lem_974 (h : k ∈ matrix_linear_exists_lem_1216 D p 3) : k ∈ PolynomialRingsNs512 D ⟨⟨3, Nat.prime_three⟩, h3.ne⟩ :=
  core_arithmetic_mem_of_norm_lem_12 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 h.1 (j := 1) one_lt_two (by rw [pow_one]; exact norm_le_lem_270.1 h.2.1 _)
theorem core_arithmetic_mem_lem_282 (h : k ∈ ConvexMeasureGenNs D p) : k ∈ PolynomialRingsNs512 D q := by
  obtain ⟨γ, g, e⟩ := h _ (pow_pos q.1.2.pos 2) (core_arithmetic_eq_of_prime_lem_4 combinatorics_graph_prop_lem_2 q 2)
  have := mul_mem (submodule_iff_of_lin_indep_lem.2 (submodule_iff_of_lin_indep_lem.1 (core_arithmetic_mem_lem_974 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 (core_arithmetic_mem_lem_744 h3 (core_arithmetic_mem_lem_1154 g))))) (core_arithmetic_mem_of_norm_lem_12 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 (q := q) (j := 2)
    (core_arithmetic_mem_lem_1212 (prime_mem_lem_40 (core_arithmetic_eq_lem_25606 (matrix_linear_mem_lem_924 g))) (core_arithmetic_mem_lem_922 h)) (by have := q.1.2.two_le; omega) (by
      rw [← core_arithmetic_eq_lem_19636 (matrix_linear_mem_lem_924 g), ← mul_sub, ← norm_pow, ← Nat.cast_pow, core_arithmetic_eq_lem_376, ← one_mul ‖_‖]
      exact (core_arithmetic_mem_lem_976 _).mul (norm_le_lem_270.1 e q).symm one_pos.le (norm_nonneg _)))
  rwa [← mul_assoc, core_arithmetic_eq_lem_19198 (matrix_linear_mem_lem_924 g), one_mul] at this
theorem core_arithmetic_mem_lem_510 (h : k ∈ matrix_linear_exists_lem_1216 D p 3) : k ∈ PolynomialRingsNs512 D q := by
  have := core_arithmetic_mem_lem_974 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 h
  obtain ⟨_, α, k, -, rfl, h2⟩ := h.1
  exact mul_mem (submodule_iff_of_lin_indep_lem.2 (submodule_iff_of_lin_indep_lem.1 (matrix_exists_lem_130 (core_arithmetic_mem_lem_282 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 h2) this))) (core_arithmetic_mem_lem_282 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 h2)
theorem det_iff_lem_10 (combinatoricsGraphDef_234 : IsCoreArithmeticExistsPred448) (core_arithmetic_le_lem_4224 : E.ArtinGaloisNs452 D) {C : D.LinearRecurrenceNs6} (e : ConvexMeasureNs1330 D C p) (q : primeDef_186 p) : a ∈ e.IsAbsExistsPred234 ↔ a ∈ MatrixLinearNs806 D p ∧ a ∈ PolynomialRingsNs512 D q := by
  have hk : (matrix_linear_mem_lem_2370 e.s.L ℚ).det ≠ 0 := e.hH.2.1 ▸ e.hH.1.matrix_linear_mem_lem_2370
  have g1 : MatrixLinearNs1452.G e.H ⊤ ⊤ ≤ U e.s.L ℂ := e.hH.2.1 ▸ inj_le_lem_28 artin_galois_exists_lem_268 e.hH.1
  constructor
  · rintro ⟨d, α, k, linear_recurrence_eq_lem_486, a1, rfl, h⟩
    refine ⟨core_arithmetic_mem_lem_1212 (prime_mem_lem_40 a1) linear_recurrence_eq_lem_486.1, mul_mem (submodule_iff_of_lin_indep_lem.2 ?_) (core_arithmetic_mem_lem_510 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 linear_recurrence_eq_lem_486)⟩
    obtain ⟨_, _, -, ⟨i, ch, -⟩, -⟩ := e.prod_mem_of_submodule_lem_12.polynomial_rings_prop_of_mvpoly_poly_lem_702.2
    obtain ⟨c, m, x, E, on⟩ := e.val_fld_2590.cover 1 _ (Nat.coprime_one_left p) ⟨i, ch⟩
    obtain ⟨g, m', eg⟩ := h c m x _ E on
    obtain ⟨f1, f2, linear_recurrence_eq_lem_228, -⟩ := (c.fr x _ E on).2.1
    obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ := SchemesCurvesStruct118 (L.det_ne_zero_lem_14 D.mem) hk f1 f2
    have witt_subspace_eq_lem_3180 : ∀ x, S * ad e.s.L ℂ x = ad D.L ℂ (S *ᵥ x) * S := fun x => by rw [witt_subspace_eq_lem_2272, Matrix.mul_assoc, s1, Matrix.mul_one]
    obtain ⟨v, v1, v2⟩ := matrix_linear_exists_of_matrix_lem_50 (W := S) (fun x ⟨k, z⟩ => ⟨⟨k + 1, by
      rw [pow_succ, congrArg (_ * ·) (witt_subspace_eq_lem_2272 x), ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← matrix_abs_eq_lem_58 (witt_subspace_eq_lem_3180 x), z, Matrix.mul_zero,
        Matrix.zero_mul, Matrix.zero_mul]⟩, witt_subspace_eq_lem_3180 x⟩) (g1 m')
    have c1 : S * E ∈ coeff_eq_lem_6 D.L ℂ := mvpoly_poly_eq_lem_914.2 fun x => by rw [Matrix.mul_assoc, f2, ← Matrix.mul_assoc, ← s2, Matrix.mul_assoc]
    have z : E * (1 - S * E) = 0 := by rw [Matrix.mul_sub, ← Matrix.mul_assoc, s1, Matrix.one_mul, Matrix.mul_one, sub_self]
    exact core_arithmetic_mem_lem_360 core_arithmetic_le_lem_4224 (h_eq_hyp_66 := 1 - S * E) (fun x => (linear_recurrence_eq_lem_228 _).1 (by rw [mulVec_mulVec, z, zero_mulVec])) ⟨sub_mem (one_mem _) c1, by
      rw [sub_mul, one_mul, Matrix.mul_assoc, z, Matrix.mul_zero, sub_zero], v, v1, by
      rw [sub_sub_cancel, matrix_linear_eq_lem_2502 c1 v1, Matrix.mul_assoc, eg, ← Matrix.mul_assoc, v2, Matrix.mul_assoc]⟩
  · rintro ⟨⟨d, α, k, a1, rfl, linear_recurrence_eq_lem_486⟩, h⟩
    exact ⟨d, α, k, core_arithmetic_mem_lem_744 h3 linear_recurrence_eq_lem_486, a1, rfl, fun _ _ _ _ _ => core_arithmetic_exists_lem_566 combinatoricsGraphDef_234 e (submodule_iff_of_lin_indep_lem.1 (matrix_exists_lem_130 (core_arithmetic_mem_lem_282 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 linear_recurrence_eq_lem_486) h))⟩
omit h3
theorem core_arithmetic_exists_lem_632 (combinatoricsGraphDef_234 : IsCoreArithmeticExistsPred448) : CoreArithmeticNs3250 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 7)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) fun {D _ p _} e _ => ∀ d α, ArtinGaloisNs3002 D D d α → matrix_linear_prop_lem_860 p α ∈ matrix_linear_exists_lem_1216 D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.ArtinGaloisNs2186 x y E →
    ∃ g ∈ MatrixLinearNs1452.G e.H ⊤ (⊤ : Subring ℂ), E * coeff_deg_sum_mem_lem α = g * E := fun _ _ _ _ =>
  ⟨3, three_pos, fun _ _ e _ h3 _ _ _ m _ _ _ _ _ => core_arithmetic_exists_lem_566 combinatoricsGraphDef_234 e (submodule_iff_of_lin_indep_lem.1 (core_arithmetic_mem_lem_974 h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 m))⟩
theorem core_arithmetic_prop_lem_3152 (combinatoricsGraphDef_234 : IsCoreArithmeticExistsPred448) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) : IsArtinGaloisMemPred10 := fun D _ g s => by
  obtain ⟨N, MatrixLinearNs996, h⟩ := core_arithmetic_mem_lem_672 artin_galois_exists_lem_268 combinatoricsGraphDef_234 g
  refine ⟨N * 3, by positivity, fun p _ e _ l => ?_⟩
  have h3 : 3 < p := by omega
  have k := fun q a => det_iff_lem_10 (a := a) h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 (artin_galois_exists_lem_806 D _ s g.matrix_linear_mem_of_mvpoly_poly_lem_134).1 e q
  exact ⟨fun a m q => ((k q a).1 m).2, fun a m => ⟨core_arithmetic_eq_lem_15986 h3 m, (k (matrix_eq_lem_888 p).some _).2 ⟨abs_exists_lem_514 m _, by
    rw [pow_mul]; exact pow_mem ((h p _).1 a (core_arithmetic_eq_lem_15986 h3 m)) 3⟩⟩⟩
theorem core_arithmetic_eq_lem_7448 (combinatoricsGraphDef_234 : IsCoreArithmeticExistsPred448) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) (matrix_linear_eq_lem_1756 : E.IsMatrixLinearExistsPred252) (matrix_linear_eq_lem_11916 : IsCoreArithmeticExistsPred62) : IsPrimeCoprimeAbsExistsPred2 := fun D C g s => by
  obtain ⟨c, c0, hc⟩ := artin_galois_exists_lem_268 _ D.L (L.det_ne_zero_lem_14 D.mem)
  obtain ⟨c', -, matrix_linear_eq_lem_11916⟩ := matrix_linear_eq_lem_11916 D C g s
  have core_arithmetic_le_lem_4224 := (artin_galois_exists_lem_806 D _ s g.matrix_linear_mem_of_mvpoly_poly_lem_134).1
  refine ⟨(c' + 3) * c, by positivity, fun p _ e eg l => ?_⟩
  replace l := (Nat.le_mul_of_pos_right _ c0).trans_lt l
  have h3 : 3 < p := by omega
  have gi := fun q a => det_iff_lem_10 (a := a) h3 matrix_linear_ne_zero_lem_760 artin_galois_exists_lem_268 combinatoricsGraphDef_234 core_arithmetic_le_lem_4224 e q
  obtain ⟨q⟩ := matrix_eq_lem_888 p
  refine ⟨?_, fun a m => ((gi q a).1 m).1, fun a m => ⟨?_, ?_⟩, fun _ _ _ => core_arithmetic_exists_lem_352 h3 e, fun q h z => ?_⟩
  · rintro _ ((rfl | rfl) | ⟨M, rfl⟩)
    · exact ⟨core_arithmetic_mem_lem_922 matrix_linear_exists_lem_464, fun a m => ⟨(core_arithmetic_eq_lem_15986 h3 m).1, (core_arithmetic_mem_lem_938 h3 m).2, fun _ => core_arithmetic_mem_lem_1212 m⟩⟩
    · simp only [gi q]
      exact ⟨⟨core_arithmetic_mem_lem_922 matrix_linear_exists_lem_464, one_mem _⟩, fun a m => ⟨(core_arithmetic_eq_lem_15986 h3 m.1).1, ⟨(core_arithmetic_mem_lem_938 h3 m.1).2, matrix_exists_lem_130 m.2 (by
        rw [core_arithmetic_mem_lem_1310 h3 m.1]; exact one_mem _)⟩, fun _ m' => ⟨core_arithmetic_mem_lem_1212 m.1 m'.1, mul_mem m.2 m'.2⟩⟩⟩
    · exact ⟨core_arithmetic_mem_lem_1244, fun a m => ⟨(core_arithmetic_eq_lem_15986 h3 m.1).1, coprime_exists_lem_14 h3 m, fun _ => matrix_mem_lem_130 m⟩⟩
  · have u := (core_arithmetic_eq_lem_15986 h3 m).1
    obtain ⟨d, α, k, a1, rfl, linear_recurrence_eq_lem_486⟩ := m
    refine ⟨d, a1.1, u, (matrix_eq_lem_202 a1.1).2 fun q => ?_, (matrix_eq_lem_202 a1.1).2 fun q => ?_⟩
    · simpa only [mul_one] using (norm_eq_lem_102 a1).mul (matrix_linear_mem_of_mvpoly_poly_lem_196 linear_recurrence_eq_lem_486) (by positivity) one_pos.le
    · rw [Matrix.mul_inv_rev, norm_lt_lem_98 a1]
      simpa only [one_mul] using (core_arithmetic_iff_lem_468.1 (core_arithmetic_mem_lem_744 h3 linear_recurrence_eq_lem_486).2.2 q).mul (norm_eq_lem_102 (core_arithmetic_eq_lem_25606 a1)) one_pos.le (by positivity)
  · obtain ⟨d, α, a1, a2, a3⟩ := sum_exists_of_lin_indep_lem h3 (matrix_linear_eq_lem_11916 p e eg (by omega)) m
    exact ⟨d, _, a1, core_arithmetic_eq_lem_25606 a2, by rwa [inv_eq_left_inv (core_arithmetic_eq_lem_19198 a2)]⟩
  · obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := hc _ h ((q.1.1 : ℚ_[q.1.1]) ^ (c' + 3)) (pow_ne_zero _ (Nat.cast_ne_zero.2 q.1.2.ne_zero)) z
    obtain ⟨τ, t1, rfl, t2⟩ := core_arithmetic_exists_lem_474 h3 matrix_linear_eq_lem_1756 core_arithmetic_le_lem_4224 u1
    exact ⟨τ, (gi q τ).2 ⟨t1, matrix_linear_mem_lem_1934 (algebraMap _ _) u1⟩, t2, fun x i k => by
      rw [core_arithmetic_eq_lem_20322 x i k, ← _root_.zpow_natCast, ← _root_.zpow_mul, Nat.cast_mul, mul_assoc]⟩
end PureShimura.CoreArithmeticNs1734.B
