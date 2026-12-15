import Proofs.SchemesCurves.CoreArithmeticNs100ConvexMeasureMem

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs526.CoreArithmeticNs100
open Matrix MvPolynomial NumberField PureShimura.CoreArithmeticNs3762 ArtinGaloisNs530 IsLocalRing
open Subring (inclusion)
open MatrixLinearNs2048 (MatrixLinearNs62 ArtinGaloisNs2926)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : WittSubspaceNs8} {K : CoreArithmeticNs2402} {W : ArtinGaloisNs530 D C s K} {l N : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 s.N l} {p : ℕ} [hp : Fact p.Prime] {v : CoreArithmeticNs226 p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.ArtinGaloisNs2300 v M R} {δ' : W.ArtinGaloisNs2300 v M' R'} {a : ComplexAnalyticNs64 v C s M} {b : ComplexAnalyticNs64 v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : IsPolynomialRingsEqPred490 D.n ℝ} {α : CoreArithmeticNs1920 D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem matrix_linear_prop_lem_1382 (schemes_curves_eq_lem_1186 : IsMatrixIffPred16) (tendsto_eq_lem_400 : IsMatrixLinearEqPred1916) (abs_exists_lem_488 : SchemesCurvesStruct180) (polynomial_rings_iff_lem_290 : IsPolynomialRingsExistsPred364) (schemes_curves_exists_lem_148 : SchemesCurvesStruct94) : ArtinGaloisNs1898 := by
  intro D C s K W l H N A p hp v P r m c 𝔱 den M cp a ⟨R, _, δ, ι, h⟩ U hU x y hy E n b g t u
  haveI := artin_galois_eq_lem_8920 v.V
  choose g₀ e₀ using fun l => h.cp.2.2.1 (g l)
  have matrixLinearDef_666 : ∀ z : a.R →+* v.V, IsUnit (∑ l, b l * z (g l)) ↔ ∑ l, residue _ (b l) * residue _ (z (ι (g₀ l))) ≠ 0 := fun z => by
    simp only [← residue_ne_zero_iff_isUnit, map_sum, map_mul, fun l => artin_galois_eq_lem_3120 (val_abs_ne_zero_lem_4 z (e₀ l))]
  have t := matrix_linear_exists_lem_586 h t
  have measurableDef_2 := schemes_curves_eq_lem_1150 A schemes_curves_eq_lem_1186 δ
  obtain ⟨Q, _, η, η', cm, -, e, -, un, -⟩ := schemes_curves_exists_lem_148 δ.S (MvPolynomial (Fin n) δ.S) R MvPolynomial.C δ.lam
  have separable_eq_lem_16 : ∀ (ζ : Q →+* ResidueField v.V) (z : a.R →+* v.V) (ε : δ.S →+* v.V), ζ.comp η = (residue _).comp (eval₂Hom ε b) →
      ζ.comp η' = (residue _).comp (z.comp ι) → (ζ (∑ l, η (X l) * η' (g₀ l)) ≠ 0 ↔ IsUnit (∑ l, b l * z (g l))) := fun ζ z ε e e' => by
    have e : ∀ q, ζ (η q) = _ := RingHom.congr_fun e
    have e' : ∀ q, ζ (η' q) = _ := RingHom.congr_fun e'
    simp only [matrixLinearDef_666, map_sum, map_mul, e, e', RingHom.comp_apply, eval₂Hom_X']
  obtain ⟨ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := un _ ((residue _).comp (eval₂Hom ((x.comp ι).comp δ.lam) b)) ((residue _).comp (x.comp ι))
    (RingHom.ext fun q => congrArg (residue v.V) (eval₂Hom_C _ _ q))
  obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (polynomial_rings_iff_lem_290 _ Unit (fun _ => Q) (fun _ => η) fun _ => e measurableDef_2).1 () _ (RingHom.ker ζ) (RingHom.ker_isPrime ζ)
    ((separable_eq_lem_16 ζ x _ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38).2 u)
  obtain ⟨lv, le, k, h_eq_hyp_4270, linear_recurrence_eq_lem_476, matrix_linear_eq_lem_7212, op⟩ := δ.primeDef_224.val_lt_lem_294
  have polynomial_rings_eq_lem_418 : k ∈ W.B v.V.toSubring (3 * M) (W.i δ.j) :=
    (op 1 (one_mem _)).elim fun n u => ⟨h_eq_hyp_4270, IsIntegral.of_pow n.succ_pos (mul_one (k ^ (n + 1)) ▸ u)⟩
  obtain ⟨G, IsMatrixLinearExistsPred238, h_eq_hyp_2682⟩ := P.norm_le_of_abs_lem_10 _ _ lv k polynomial_rings_eq_lem_418
  have ch : ∀ {y} {ε : δ.S →+* v.V}, W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v ε) → CoreArithmeticNs812 v C (W.i δ.j) y := fun t => A.complex_analytic_eq_lem_4 (ε := RingHom.comp _ (inclusion δ.primeDef_224.le)) (t.tensor_liouville_le_lem_2 δ.primeDef_224.le)
  have key : ∃ (n : ℕ) (f : _), AbelianHeightsNs314 v C (3 * M) (W.i δ.j) f ∧ ∀ y (ε : δ.S →+* v.V), W.ArtinGaloisNs1088 y (polynomialRingsDef_562 v ε) → f y = G y ^ n * eval₂Hom ε b β := by
    clear mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
    induction β using MvPolynomial.induction_on with
    | C q =>
      obtain ⟨n, u⟩ := op q q.2
      obtain ⟨f, B, e⟩ := P.norm_le_of_abs_lem_10 _ _ lv _ ⟨mul_mem (pow_mem h_eq_hyp_4270 _) (le q.2), u⟩
      exact ⟨n + 1, f, B, fun y ε t => by
        rw [eval₂Hom_C]; exact (e y t.convex_measure_mem_lem_12 (ch t).2.1).matrix_linear_eq_of_mvpoly_poly_lem_8 (((h_eq_hyp_2682 y t.convex_measure_mem_lem_12 (ch t).2.1).pow _).mul (t q))⟩
    | add q q' i i' =>
      obtain ⟨n, f, B, e⟩ := i
      obtain ⟨n', f', B', e'⟩ := i'
      exact ⟨n + n', _, (artin_galois_eq_lem_8432 (artin_galois_eq_lem_8432 B (abs_le_lem_1984 IsMatrixLinearExistsPred238 n')).2 (artin_galois_eq_lem_8432 B' (abs_le_lem_1984 IsMatrixLinearExistsPred238 n)).2).1, fun y ε t => by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, e y ε t, e' y ε t, map_add]; push_cast; ring⟩
    | mul_X q l i =>
      obtain ⟨n, f, B, e⟩ := i
      exact ⟨n, _, (artin_galois_eq_lem_8432 B (mvpoly_poly_eq_lem_564 (b l))).2, fun y ε t => by
        simp only [Pi.mul_apply, e y ε t, map_mul, eval₂Hom_X']; push_cast; ring⟩
  obtain ⟨n', f, ArtinGaloisNs1484, IsPolynomialRingsExistsPred180⟩ := key
  have core_arithmetic_le_lem_1694 : ∃ y ∈ D.submoduleAbsDef U c, CoreArithmeticNs812 v C (W.i δ.j) y ∧ v.V.valuation ((f * G) y) = 1 := by
    have c := ch (ε := (x.comp ι).comp δ.lam) t
    obtain ⟨z, h_step_hyp_10892, complexAnalyticDef_58⟩ := (schemes_curves_iff_lem_132 c.1).1 (core_arithmetic_exists_of_coprime_lem_14 (schemes_curves_le_lem_74 A c polynomial_rings_eq_lem_418.2) (schemes_curves_le_lem_360 (sup_le (schemes_curves_exists_lem_176 (ε := (x.comp ι).comp δ.lam) t) (schemes_curves_le_lem_452 A c.1)) matrix_linear_eq_lem_7212))
    have g1 := matrix_linear_ne_zero_lem_16 (IsMatrixLinearExistsPred238.1 y c) h_step_hyp_10892 (by rw [((h_eq_hyp_2682 y c.1 c.2.1).mul complexAnalyticDef_58).matrix_linear_eq_of_mvpoly_poly_lem_8 (mul_inv_cancel₀ linear_recurrence_eq_lem_476 ▸ witt_subspace_eq_lem_1190 c.1), map_one])
    refine ⟨y, hy, c, ?_⟩
    rw [Pi.mul_apply, IsPolynomialRingsExistsPred180 y ((x.comp ι).comp δ.lam) t, map_mul, map_mul, map_pow, g1, abelianHeightsDef_410.1 fun w => mvpoly_poly_eq_lem_1986 ((RingHom.congr_fun matrix_linear_mem_lem_1776 β).trans w)]
    simp
  have MatrixLinearNs502 := (artin_galois_eq_lem_8432 ArtinGaloisNs1484 IsMatrixLinearExistsPred238).2
  obtain ⟨j, α, a1, a2, a3, polynomial_rings_le_lem_1128, c', w⟩ := den M cp U hU _ _ _ MatrixLinearNs502 MatrixLinearNs502 (fun _ => rfl) core_arithmetic_le_lem_1694 core_arithmetic_le_lem_1694
  have w := matrix_linear_ne_zero_lem_16 (MatrixLinearNs502.1 _ c') (MatrixLinearNs502.1 _ c') w
  have g1 := matrix_linear_ne_zero_lem_16 (IsMatrixLinearExistsPred238.1 _ c') (ArtinGaloisNs1484.1 _ c') (mul_comm (f _) _ ▸ w)
  obtain ⟨ε, t'⟩ := schemes_curves_le_lem_30 (S := δ.S) v fun q u => (op q u).elim fun _ u => (schemes_curves_iff_lem_132 c'.1).1 (artin_galois_mem_lem_852 linear_recurrence_eq_lem_476 ((schemes_curves_iff_lem_132 c'.1).2
    ⟨_, (v.V.valuation_le_one_iff _).1 (by rw [map_inv₀, g1, inv_one]), A.core_arithmetic_eq_lem_90 (h_eq_hyp_2682 _ c'.1 c'.2.1) fun e => by simp [e] at g1⟩) (schemes_curves_le_lem_74 A c' u))
  obtain ⟨ζ', matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := polynomial_rings_eq_lem_4406 _ ((residue _).comp (eval₂Hom ε b)) (abelianHeightsDef_410.2 (by
    simpa only [Pi.mul_apply, IsPolynomialRingsExistsPred180 _ ε t', map_mul, map_pow, g1, one_pow, one_mul, mul_one] using w))
  obtain ⟨x₁, ⟨rfl, h_step_hyp_15942⟩, -⟩ := (abs_exists_lem_488 _ _ _ measurableDef_2).1 v.V ε (ζ'.comp η') (by
    rw [RingHom.comp_assoc, ← cm, ← RingHom.comp_assoc, matrix_linear_mem_lem_616]; exact RingHom.ext fun q => congrArg (residue v.V) (eval₂Hom_C _ _ q))
  obtain ⟨x', rfl, E', o⟩ := on tendsto_eq_lem_400 P h (x₀ := x₁) t'
  exact ⟨α, x', E', ⟨⟨j, a1⟩, a2, a3, polynomial_rings_le_lem_1128⟩, o, (separable_eq_lem_16 ζ' x' _ matrix_linear_mem_lem_616 h_step_hyp_15942.symm).1 polynomialRingsDef_754⟩

end PureShimura.PolynomialRingsNs526.CoreArithmeticNs100
