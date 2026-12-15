import Proofs.ArtinGalois.ArtinGaloisNs2632MatrixLinearEq
import Proofs.CoreArithmetic.ArtinGaloisNs2632AbsEq568
import Proofs.MatrixLinear.MatrixLinearNs1982PolynomialRings952
import Proofs.ArtinGalois.MatrixLinearNs2068NcardSuppEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.ArtinGaloisNs2632
open Matrix MvPolynomial Module PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.CombinatoricsGraphNs1064.P PureShimura.CoreArithmeticNs3740.MatrixLinearNs1982
open PureShimura.ArtinGaloisNs2080.P (artin_galois_iff_lem_484)
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (AlgebraicNumbers ArtinGaloisNs4)
open W (coreArithmeticDef_224 matrix_linear_exists_lem CoreArithmeticNs40 PolynomialRingsNs988 MvpolyPolyAnalyticStruct4)
variable {D D' : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {C' : D'.LinearRecurrenceNs6} {M M' r r' q L : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {z' : IsPolynomialRingsEqPred490 D'.n ℝ → Fin r' → ℂ}
  {σ : ℂ ≃+* ℂ} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {α' : Matrix (Fin D.n) (Fin D'.n) ℚ}

variable (C M z) in
structure Eqv : Prop where
  pos : 0 < M ∧ 3 ∣ M
  ne : ∀ y ∈ D.X, z y ≠ 0
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, ConvexMeasureNs1122 (z y) (z y') → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, y' = arithmeticAction γ y
  eqv : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ AlgebraicNumbers, σ a = a) → ∀ y y', ArtinGaloisNs4 D.X (C.θ M) σ y y' → ConvexMeasureNs1122 (fun i => σ (z y i)) (z y')
theorem mvpoly_poly_exists_lem_174 (s : ∀ a ∈ AlgebraicNumbers, σ a = a) (p : 0 < M) (d : 3 ∣ M) : σ (C.ζ M) = C.ζ M := s _ (artin_galois_iff_lem_484.2 (C.base M p d).2)
theorem absDef_436 {κ : Type} [Fintype κ] {u u' : κ → ℂ} (h : ConvexMeasureNs1122 (fun i => σ (u i)) u') : ∃ t : ℂ, t ≠ 0 ∧ ∀ n (Q : MvPolynomial κ ℂ),
    Q.IsHomogeneous n → eval u' Q = t ^ n * σ (eval u (map σ.symm.toRingHom Q)) := by
  obtain ⟨t, t0, rfl⟩ := h
  refine ⟨t, t0, fun n Q h => (MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 h _ _).trans (congrArg _ (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := eval fun i => σ (u i))
    (g := σ.toRingHom.comp ((eval u).comp (map σ.symm.toRingHom))) (fun a => by simp) fun i => by simp) Q))⟩
theorem polynomial_rings_prop_of_abs_lem_30 (matrix_linear_le_of_matrix_lem_2 : IsMvpolyPolyValIffPred2) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) {w Δ : ℕ} (E : CoreArithmeticNs40 D M w z Δ) (Z : PolynomialRingsNs988 D M w (C.θ M) z) : Eqv C M z := by
  obtain ⟨-, p, d, -⟩ := E.pos
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨⟨β, hβ⟩, -⟩ := matrix_linear_le_of_matrix_lem_2 D
  have sum_eq_lem_1310 : ∀ y ∈ D.X, z y ≠ 0 := fun y hy n => let ⟨J, matrix_eq_zero_lem_168⟩ := E.core_arithmetic_eq_lem_19028 β hβ y hy
    matrix_eq_zero_lem_168 (det_eq_zero_of_column_eq_zero 0 fun j => congrFun n (J j))
  refine ⟨⟨p, d⟩, sum_eq_lem_1310, E.sep, fun σ s y y' h => ?_⟩
  obtain ⟨-, -, e, P, p1, ⟨x₀, x0, a, n0⟩, p2⟩ := Z
  obtain ⟨k, linear_recurrence_eq_lem_476, wt⟩ := (C.base M p d).1.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero linear_recurrence_eq_lem_476.ne'
  choose R r1 r2 using fun i j => (wt w _).1 ((by ring : w + w * k = (k + 1) * w) ▸ witt_subspace_eq_lem_688 (E.polynomial_rings_iff_lem_218 i) (mvpoly_poly_weighted_homog_eq_lem_16 (E.polynomial_rings_iff_lem_218 j) k))
  have matrixMatrixDef_222 : ∀ {n} {Q : MvPolynomial _ ℂ}, Q.IsHomogeneous n → D.ArtinGaloisNs1316 M ((k + 1) * n) fun x => eval (C.θ M x) Q :=
    fun h => (wt _ _).2 ⟨_, h, fun _ _ => rfl⟩
  have pf : ∀ i, map σ.symm.toRingHom (P i) = P i := fun i => MvPolynomial.ext _ _ fun μ =>
    (coeff_map _ _ _).trans (σ.symm_apply_eq.2 (s _ (artin_galois_iff_lem_484.2 ((p1 i).2 μ))).symm)
  obtain ⟨j, n⟩ := Function.ne_iff.1 (sum_eq_lem_1310 y' h.2.1)
  refine matrix_linear_prop_lem_1048 (fun o => sum_eq_lem_1310 y h.1 (_root_.funext fun i => σ.map_eq_zero_iff.1 (congrFun o i))) (sum_eq_lem_1310 y' h.2.1) fun i l => ?_
  have key := congrArg σ (schemes_curves_eq_zero_of_diff_on_diff_lem c (witt_subspace_eq_lem_688 (E.polynomial_rings_iff_lem_218 i) (matrixMatrixDef_222 ((r1 l j).map σ.symm.toRingHom))).1.1
    (witt_subspace_eq_lem_688 (E.polynomial_rings_iff_lem_218 l) (matrixMatrixDef_222 ((r1 i j).map σ.symm.toRingHom))).1.1 (matrixMatrixDef_222 (p1 a).1).1.1 (fun x hx => mul_eq_mul_right_iff.2
      (or_iff_not_imp_right.2 fun n1 => ?_)) ⟨x₀, x0, n0⟩ y h.1)
  · obtain ⟨t, t0, ht⟩ := absDef_436 h.2.2
    have a1 := (r2 l j y' h.2.1).trans (ht _ _ (r1 l j))
    have a2 := (r2 i j y' h.2.1).trans (ht _ _ (r1 i j))
    rw [map_mul, map_mul] at key
    exact mul_right_cancel₀ (pow_ne_zero k n) (by linear_combination σ (z y i) * a1 - σ (z y l) * a2 + t ^ w * key)
  obtain ⟨e1, e2⟩ := C.ex M σ p d (mvpoly_poly_exists_lem_174 s p d)
  obtain ⟨x', u, m, g⟩ := e1 x hx
  obtain ⟨-, hx', h'⟩ := e2 _ _ _ m g
  obtain ⟨t, t0, ht⟩ := absDef_436 h'
  obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := p2 x hx
  obtain ⟨v', hv'⟩ := p2 x' hx'
  have b : ∀ i, v' * z x' i = t ^ e * (σ v * σ (z x i)) := fun i => (congrFun hv' i).symm.trans ((ht _ _ (p1 i).1).trans (by
    rw [pf, ← map_mul]; exact congrArg (fun o => t ^ e * σ o) (congrFun core_arithmetic_eq_lem_15176 i)))
  have v0 : σ v ≠ 0 := σ.map_ne_zero_iff.2 (left_ne_zero_of_mul ((congrFun core_arithmetic_eq_lem_15176 a).symm.trans_ne n1))
  have a1 := (r2 l j x' hx').trans (ht _ _ (r1 l j))
  have a2 := (r2 i j x' hx').trans (ht _ _ (r1 i j))
  have a3 : σ (z x i) * z x' l = σ (z x l) * z x' i := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero e t0) v0) (by
    linear_combination z x' i * b l - z x' l * b i)
  refine σ.injective (mul_left_cancel₀ (pow_ne_zero w t0) ?_)
  rw [map_mul, map_mul]
  linear_combination σ (z x l) * a2 - σ (z x i) * a1 + z x' j ^ k * a3

variable (fn : IsZetaLseriesExistsPred2) (b : CoreArithmeticNs3880 D D' α α' q) (E : Eqv C M z) (E' : Eqv C' M' z') (h_eq_hyp_7516 : 0 < L) (d : M ∣ L) (d' : q * M' ∣ L)
include fn b E E' h_eq_hyp_7516 d d'
theorem both (s : ∀ a ∈ AlgebraicNumbers, σ a = a) {y y' u} (m : C.SchemesCurvesNs244 σ y y' u) (g : MatrixLinearNs774 L (u L) 1) :
    ConvexMeasureNs1122 (fun i => σ (z y i)) (z y') ∧ ConvexMeasureNs1122 (fun i => σ (z' (coreArithmeticDef_224 α y) i)) (z' (coreArithmeticDef_224 α y')) :=
  ⟨E.eqv σ s _ _ ((C.ex M σ E.pos.1 E.pos.2 (mvpoly_poly_exists_lem_174 s E.pos.1 E.pos.2)).2 _ _ _ m
    (core_arithmetic_dvd_lem_168 ((C.wf _ _ _ _ m).2.2.2.1 M L h_eq_hyp_7516 d) (core_arithmetic_eq_lem_21510 d g))),
      E'.eqv σ s _ _ (move fn b C' E'.pos.1 E'.pos.2 h_eq_hyp_7516 d' (mvpoly_poly_exists_lem_174 s E'.pos.1 E'.pos.2) m g)⟩
theorem galois_finrank_card_le_lem_4 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (c2 : F.ArtinGaloisNs674) {y} (hy : y ∈ D.X) : ∃ K : IntermediateField (matrix_linear_exists_lem (z y)) ℂ, FiniteDimensional (matrix_linear_exists_lem (z y)) K ∧
    IsGalois (matrix_linear_exists_lem (z y)) K ∧ finrank (matrix_linear_exists_lem (z y)) K ∣ Nat.card (CoreArithmeticNs1920 D.n (ZMod L))ˣ ∧ matrix_linear_exists_lem (z' (coreArithmeticDef_224 α y)) ≤ K.toSubfield := by
  have : NeZero L := ⟨h_eq_hyp_7516.ne'⟩
  have := (card_le_of_matrix_lem_2 D.n (L := L)).1
  have d3 := E.pos.2.trans d
  have s : ∀ σ : ℂ ≃ₐ[matrix_linear_exists_lem (z y)] ℂ, ∀ a ∈ AlgebraicNumbers, σ.toRingEquiv a = a := fun σ a h => σ.commutes ⟨a, (le_sup_left : AlgebraicNumbers ≤ matrix_linear_exists_lem (z y)) h⟩
  have ex : ∀ σ : ℂ ≃ₐ[matrix_linear_exists_lem (z y)] ℂ, ∃ v, C.SchemesCurvesNs244 σ.toRingEquiv y y v := fun σ => by
    obtain ⟨y', u, m, g⟩ := (C.ex L _ h_eq_hyp_7516 d3 (mvpoly_poly_exists_lem_174 (s σ) h_eq_hyp_7516 d3)).1 y hy
    obtain ⟨t, -, ht⟩ := (both fn b E E' h_eq_hyp_7516 d d' (s σ) m g).1
    obtain ⟨j, n⟩ := Function.ne_iff.1 (E.ne y hy)
    have hy' := (C.wf _ _ _ _ m).2.1
    have k : ∀ i, z y' i = t * (z y i / z y j * σ (z y j)) := fun i => (congrFun ht i).trans (congrArg (t * ·) (by
      rw [← show σ (z y i / z y j) = z y i / z y j from σ.commutes ⟨_, (le_sup_right : _ ≤ matrix_linear_exists_lem (z y))
        (Subfield.subset_closure ⟨(i, j), rfl⟩)⟩, ← map_mul, div_mul_cancel₀ _ n]
      rfl))
    obtain ⟨γ, g1, rfl⟩ := E.sep y hy y' hy' (matrix_linear_prop_lem_1048 (E.ne y hy) (E.ne y' hy') fun i l => by rw [k i, k l]; ring)
    have := ((matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) _ _ _ _ m).2.2.1 γ⁻¹ (inv_mem (core_arithmetic_le_lem_6248 E.pos.2 g1))).1
    rw [matrix_linear_eq_lem_4446] at this
    exact ⟨_, this⟩
  choose v core_arithmetic_eq_lem_15176 using ex
  have un : ∀ {σ u u'}, C.SchemesCurvesNs244 σ y y u → C.SchemesCurvesNs244 σ y y u' → MatrixLinearNs774 L (u' L) (u L) := fun {σ u u'} m m' => by
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (matrixLinearDef_1564 C).matrix_linear_eq_lem_120 m (one_mem _) (by rw [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248]; exact m')
    obtain rfl := MatrixLinearNs826.MatrixLinearNs2068.ncard_supp_eq_zero_of_lin_indep_lem c2 mvpoly_poly_eq_lem_1986 hy polynomial_rings_eq_lem_4406.symm
    simpa only [Units.val_one, mul_one, one_mul] using polynomial_rings_eq_lem_3516 L h_eq_hyp_7516
  let f : (ℂ ≃ₐ[matrix_linear_exists_lem (z y)] ℂ) →* CoreArithmeticNs1920 D.n (ZMod L) := ⟨⟨fun σ => (Int.castRingHom (ZMod L)).mapMatrix (v σ L), by
    have m := (matrixLinearDef_1564 C).one' hy (one_mem _)
    rw [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248] at m
    exact (matrix_linear_iff_lem_260.1 (un m (core_arithmetic_eq_lem_15176 1))).trans (map_one _)⟩, fun σ τ => (matrix_linear_iff_lem_260.1 (un (C.mul _ _ _ _ _ _ _ (core_arithmetic_eq_lem_15176 τ) (core_arithmetic_eq_lem_15176 σ)) (core_arithmetic_eq_lem_15176 (σ * τ)))).trans (map_mul _ _ _)⟩
  obtain ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := sum_ne_zero_lem_72 a2 (card_ne_zero_lem_18 (z y)) f.toHomUnits
  refine ⟨K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, sup_le (fun a h => linear_recurrence_eq_lem_844 a fun σ _ => s σ a h) (Subfield.closure_le.2 (Set.range_subset_iff.2 fun p =>
    linear_recurrence_eq_lem_844 _ fun σ o => ?_))⟩
  obtain ⟨t, t0, ht⟩ := (both fn b E E' h_eq_hyp_7516 d d' (s σ) (core_arithmetic_eq_lem_15176 σ) (matrix_linear_iff_lem_260.2 ((congrArg Units.val o).trans (map_one _).symm))).2
  exact (map_div₀ σ _ _).trans ((mul_div_mul_left _ _ t0).symm.trans (congrArg₂ (· / ·) (congrFun ht p.1) (congrFun ht p.2)).symm)

omit fn b E E' h_eq_hyp_7516 d d' in
theorem linear_recurrence_le_lem (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (dq : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336) (c2 : F.ArtinGaloisNs674) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) : IsComplexAnalyticEqPred90 := fun matrix_linear_le_of_matrix_lem_2 _ _ fn _ S D D' r r' M M' w w' z z' Δ N MatrixLinearNs996 E E' Z Z' => by
  replace E := polynomial_rings_prop_of_abs_lem_30 matrix_linear_le_of_matrix_lem_2 matrix_linear_le_lem_368 E Z
  replace E' := polynomial_rings_prop_of_abs_lem_30 matrix_linear_le_of_matrix_lem_2 matrix_linear_le_lem_368 E' Z'
  have linear_recurrence_eq_lem_476 : ∀ D : PolynomialRingsNs280, 0 < (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (det_ne_zero_lem_14 (R := ℚ) D.mem)))
  have h_eq_hyp_7516 := mul_pos (mul_pos (mul_pos (mul_pos (pow_pos MatrixLinearNs996 2) (linear_recurrence_eq_lem_476 D)) (linear_recurrence_eq_lem_476 D')) E.pos.1) E'.pos.1
  obtain ⟨L, hL⟩ : ∃ L, L = N ^ 2 * (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs * (matrix_linear_mem_lem_2370 D'.L ℤ).det.natAbs * M * M' := ⟨_, rfl⟩
  have d1 : N ^ 2 * (matrix_linear_mem_lem_2370 D'.L ℤ).det.natAbs * M ∣ L := ⟨(matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs * M', by rw [hL]; ring⟩
  have d2 : N ^ 2 * (matrix_linear_mem_lem_2370 D'.L ℤ).det.natAbs * M' ∣ L := ⟨(matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs * M, by rw [hL]; ring⟩
  have d3 := (dvd_mul_left _ _).trans d1
  have core_arithmetic_le_lem_3474 := (dvd_mul_left _ _).trans d2
  have combinatorics_graph_eq_lem_3330 := E.pos.2.trans d3
  rw [← hL] at h_eq_hyp_7516 ⊢
  have : NeZero L := ⟨h_eq_hyp_7516.ne'⟩
  have := (card_le_of_matrix_lem_2 D.n (L := L)).1
  refine ⟨_, Nat.card_pos, (card_le_of_matrix_lem_2 D.n).2, fun α I deriv_norm_integral_le_lem_2 => ?_⟩
  obtain ⟨α', b⟩ := det_exists_lem_20 I deriv_norm_integral_le_lem_2
  have val_lt_lem_128 : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ AlgebraicNumbers, σ a = a) → ∀ y ∈ D'.X, ∃ y' ∈ D'.X, ∃ t : ℂ, t ≠ 0 ∧ ∀ i j,
      z (coreArithmeticDef_224 α y') i * z' y' j = t * σ (z (coreArithmeticDef_224 α y) i * z' y j) := fun σ s y hy => by
    obtain ⟨y', u, m, g⟩ := ((S.C D').ex L σ h_eq_hyp_7516 combinatorics_graph_eq_lem_3330 (mvpoly_poly_exists_lem_174 s h_eq_hyp_7516 combinatorics_graph_eq_lem_3330)).1 y hy
    obtain ⟨⟨t, t0, ht⟩, t', t1, ht'⟩ := both fn b E' E h_eq_hyp_7516 core_arithmetic_le_lem_3474 d1 s m g
    exact ⟨y', ((S.C D').wf _ _ _ _ m).2.1, t' * t, mul_ne_zero t1 t0, fun i j => by rw [ht, ht', map_mul, mul_mul_mul_comm t']; rfl⟩
  refine ⟨⟨dq _ _ _ _ AlgebraicNumbers artin_galois_eq_lem_7014.to_subtype fun σ s y hy => ?_, fun y hy _ => ?_⟩, dq _ _ _ _ AlgebraicNumbers artin_galois_eq_lem_7014.to_subtype fun σ s y hy => ?_,
    fun y hy _ => ?_⟩
  · obtain ⟨y', h, t, t0, ht⟩ := val_lt_lem_128 σ s y hy
    exact ⟨y', hy, h, t, t0, _root_.funext fun p => ht p.1 p.2⟩
  · rw [congrArg (fun n => Nat.card (CoreArithmeticNs1920 n (ZMod L))ˣ) I.2.1.symm]
    exact galois_finrank_card_le_lem_4 fn b E' E h_eq_hyp_7516 core_arithmetic_le_lem_3474 d1 a2 c2 hy
  · obtain ⟨y', h, t, t0, ht⟩ := val_lt_lem_128 σ s y hy
    exact ⟨y', hy, h, t, t0, _root_.funext fun p => (mul_comm _ _).trans ((ht p.2 p.1).trans (congrArg (fun o => t * σ o) (mul_comm _ _)))⟩
  · have := galois_finrank_card_le_lem_4 fn b.symm E E' h_eq_hyp_7516 d3 d2 a2 c2 (y := coreArithmeticDef_224 α y) (b.hom.1.2 y hy)
    rw [← matrix_linear_eq_of_matrix_lem_776, b.inv.2, matrix_linear_eq_lem_4254] at this
    exact this

end PureShimura.PolynomialRingsNs1568.ArtinGaloisNs2632
