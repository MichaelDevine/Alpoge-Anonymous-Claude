import Proofs.CombinatoricsGraph.MCombinatoricsGraphNs830
import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.MatrixLinear.WFinrankSumSum
import Proofs.MatrixLinear.MatrixLinearNs1944MatrixLinearNe
import Proofs.ArtinGalois.PMatrixLinearEq
import Proofs.MatrixLinear.XMatrixLinearEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.TensorLiouvilleNs172
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs Matrix PureShimuraBounds.K PureShimuraBounds.PolynomialRingsNs274 PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
open CoreArithmeticNs3762 (ArtinGaloisNs3002 WittSubspaceNs24 matrixMatrixDef_106 mvpoly_poly_eq_lem_4)
open scoped Classical

theorem absDef_456 {s : Sc} {n b i : ℕ} (w : List (CoreArithmeticNs1920 n ℚ)) (h : ∀ α ∈ w, MatrixLinearNs1734 b α) [K.CoreArithmeticNs1070 s n i] [K.CoreArithmeticNs1070 s b i] [K.CoreArithmeticNs1070 s w.length i] : MatrixLinearNs1734 (s.convex_measure_le_lem_54 (i + 7)) w.prod := by
  let A : CoreArithmeticNs1920 n ℚ → CoreArithmeticNs1920 n ℤ := fun α => if MatrixLinearNs1734 b α then of fun x y => ((b.factorial : ℚ) * α x y).num else 0
  have a : ∀ α, MatrixLinearNs1734 b α → matrixMatrixDef_106 (A α) = (b.factorial : ℚ) • α := fun α u => Matrix.ext fun x y => by
    simp only [A, if_pos u]
    exact Rat.coe_int_num_of_den_eq_one (combinatorics_graph_eq_lem_1642 (u x y))
  have c := W.core_arithmetic_le_lem_3084 (A := A) (H := b.factorial * (b + 1)) (fun α x y => by
    by_cases u : MatrixLinearNs1734 b α
    · have e : (A α x y : ℚ) = b.factorial * α x y := congrFun (congrFun (a α u) x) y
      have := (CoreArithmeticNs186.norm_le_lem_130 b _ (poly_coeff_nat_deg_eq_lem (u x y))).1
      rw [Complex.norm_ratCast] at this
      have : |α x y| ≤ b + 1 := by exact_mod_cast this
      have : |(A α x y : ℚ)| ≤ b.factorial * (b + 1) := by rw [e, abs_mul, Nat.abs_cast]; gcongr
      exact_mod_cast this
    · simp only [A, if_neg u]
      exact abs_zero.trans_le (by positivity)) w
  have e : ∀ w : List (CoreArithmeticNs1920 n ℚ), (∀ α ∈ w, MatrixLinearNs1734 b α) → matrixMatrixDef_106 (w.map A).prod = ((b.factorial ^ w.length : ℕ) : ℚ) • w.prod := fun w h => by
    induction w with
    | nil => simpa using matrix_eq_lem_350
    | cons α w k =>
      rw [List.map_cons, List.prod_cons, List.prod_cons, matrix_eq_lem_1324, a α (h α List.mem_cons_self), k fun β u => h β (List.mem_cons_of_mem _ u),
        smul_mul_smul_comm, List.length_cons, pow_succ', Nat.cast_mul]
  intro x y
  have q : w.prod x y = ((w.map A).prod x y : ℚ) * (((b.factorial ^ w.length : ℕ) : ℤ) : ℚ)⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ (by positivity)).2 ((mul_comm _ _).trans (congrFun (congrFun (e w h) x) y).symm)
  have t := K.P.IsCoreArithmeticEqPred2 (k := 2) (s.abs_lt_lem_418 (i + 6))
  rw [q]
  refine polynomial_rings_le_lem_1476 (card_sum_le_lem_134 (polynomial_rings_le_of_abs_lem_8 ((c x y).trans ?_) (by omega)) (poly_coeff_nat_deg_ne_zero_lem (polynomial_rings_le_of_abs_lem_8 ?_ (by omega))) t) (s.matrix_linear_le_lem_32 _ 4)
  · exact_mod_cast K.absDef s ((n * (b.factorial * (b + 1)) + 1) ^ w.length) (i + 6)
  · exact (Nat.abs_cast _).trans_le (Int.ofNat_le.2 (K.absDef s _ (i + 6)))

theorem polynomial_rings_prop_of_submodule_sum_lem (linear_recurrence_eq_lem_228 : MatrixLinearNs806.PolynomialRingsNs2176) (matrix_linear_iff_lem_120 : MatrixLinearNs832.matrixMatrixDef_282) (deriv_norm_integral_le_lem_2 : IsPrimeEqZeroPred) {F : ℕ → ℕ} {S : WittSubspaceNs1120} (G : PolynomialRingsNs712 F) (ch : CombinatoricsGraphNs830 F) (matrix_linear_exists_of_surj_lem : IsMatrixLinearEqPred678 F S) (matrix_linear_le_lem_842 : CombinatoricsGraphNs520 F) (tor : IsFinrankNcardAbsLePred8 F)
    (core_arithmetic_le_lem_4974 : ConvexMeasureNs918 F) (core_arithmetic_eq_lem_17954 : IsPrimeLePred48 F) (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred504 F) : IsArtinGaloisExistsPred582 (IsCombinatoricsGraphLePred60 F) S := by
  intro D M T o m R z 𝔱 ρ matrixLinearDef_666
  obtain ⟨sd, -, lv, ms, -⟩ := z.sz
  have B := sd.1
  have := G.complex_analytic_eq_lem_4 B
  have nR : D.n ≤ R := sd.2.1.1
  obtain ⟨x, polynomialRingsDef_452, xs⟩ := (matrix_linear_exists_of_surj_lem R T D D o 1 M m z).2 _ (matrix_linear_iff_lem_120 D _ 𝔱 matrixLinearDef_666.1.1).1 sd.2.2
  rw [matrix_linear_ne_zero_lem_240] at polynomialRingsDef_452
  refine ⟨x, polynomialRingsDef_452, CombinatoricsGraphNs270.up xs (G.IsMatrixLinearLePred76 1), fun d derivDef_48 f fx dg h => ?_⟩
  obtain ⟨r, w, hr, -, prod_eq_of_mvpoly_poly_lem_28, t, u⟩ := CombinatoricsGraphNs520.ex matrix_linear_le_lem_842 (core_arithmetic_eq_lem_14050 (tor D _ 𝔱 M R (PolynomialRingsNs1156.abs_lt_lem_418 matrixLinearDef_666 sd) lv.1 lv.2.2) (core_arithmetic_eq_lem_10130 (core_arithmetic_le_lem_4974 D 𝔱 ρ M R sd matrixLinearDef_666 lv))) (F R)
  choose δ t using fun σ => t _ (MatrixLinearNs228.X.submodule_exists_lem_22 ρ σ)
  replace u : ∀ σ, δ σ ∈ ρ.H w.V r M σ := fun σ => by
    simpa using (u σ).2 w.lt 1 1 1 (δ σ) (Nat.coprime_one_left r) (matrix_iff_lem_14 one_pos) (mul_one 1) (.one_left _) (by simpa using t σ)
  have core_arithmetic_eq_of_matrix_lem_476 : ∀ g, g ∈ m.Γ ↔ ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, o.mat g = matrixMatrixDef_106 γ.1 := fun g => by simpa using z.is.core_arithmetic_eq_of_matrix_lem_476 g
  have core_arithmetic_iff_lem_206 : ∀ g, o.mat g⁻¹ * o.mat g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  let E := {g | Commute (o.mat g) (matrixMatrixDef_106 ρ.ω) ∧ MatrixLinearNs1734 (F (F (F (F R)))) (o.mat g) ∧ MatrixLinearNs1734 (F (F (F (F R)))) (o.mat g⁻¹)}
  have e1 : ∀ g, Commute (o.mat g) (matrixMatrixDef_106 ρ.ω) → MatrixLinearNs1734 (F (F (F R))) (o.mat g) → g ∈ E := fun g c q =>
    ⟨c, combinatorics_graph_le_lem_3198 q, G.cont_measurable_matrix_eq_lem q (core_arithmetic_iff_lem_206 g) ((Fintype.card_fin _).trans_le (by omega))⟩
  have e2 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, MatrixLinearNs1282 (F R) γ → ∀ g, o.mat g = matrixMatrixDef_106 γ.1 → g ∈ E ∩ m.Γ := fun γ a c g e => ⟨e1 g (e ▸ (matrix_eq_lem_1324 ..).symm.trans
    ((congrArg matrixMatrixDef_106 (matrix_linear_eq_lem_7170 linear_recurrence_eq_lem_228 lv.2.1 a ρ.cen.2.1)).trans (matrix_eq_lem_1324 ..))) (e ▸ combinatorics_graph_le_lem_3198 fun i j => polynomial_rings_le_of_abs_lem_8 (c i j).1 (by omega)), (core_arithmetic_eq_of_matrix_lem_476 g).2 ⟨γ, a, e⟩⟩
  have l : m.Γ ≤ .closure (E ∩ m.Γ) := fun g a => by
    obtain ⟨γ, a, e⟩ := (core_arithmetic_eq_of_matrix_lem_476 g).1 a
    obtain ⟨g', a', e'⟩ : ∃ g' ∈ Subgroup.closure (E ∩ m.Γ), o.mat g' = matrixMatrixDef_106 γ.1 := by
      have := ((matrix_linear_exists_lem_470 D R sd).2.2 M lv.1 lv.2.2).1 a
      clear a e
      induction this using Subgroup.closure_induction with
      | mem γ a => exact ((o.inj.2 _).2 ⟨1, SchemesCurvesNs.P.matrix_linear_mem_lem_924 a.1⟩).imp fun g e => ⟨Subgroup.subset_closure (e2 γ a.1 a.2 g e), e⟩
      | one => exact ⟨1, one_mem _, (map_one _).trans matrix_eq_lem_350.symm⟩
      | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun c q => ⟨_, mul_mem p.1 q.1, by rw [map_mul, p.2, q.2, ← matrix_eq_lem_1324]; rfl⟩
      | inv γ _ p => exact p.elim fun a p => ⟨_, inv_mem p.1, left_inv_eq_right_inv (p.2 ▸ core_arithmetic_iff_lem_206 a) (by rw [← matrix_eq_lem_1324, γ.mul_inv, matrix_eq_lem_350])⟩
    exact o.inj.1 (e'.trans e.symm) ▸ a'
  have z' := ArtinGaloisNs846.up z (R' := F (F (F (F R))))
  have k := ch T m (F (F (F (F (F R))))) (MatrixLinearNs14.up ms.1) E x (CombinatoricsGraphNs270.linear_recurrence_le_lem xs) (e2 1 (one_mem _) (fun i j => by
      simp only [inv_one, Units.val_one, one_apply, and_self]; split_ifs <;> simp; omega) 1 ((map_one _).trans matrix_eq_lem_350.symm)).1
    (fun g a => ⟨⟨(Commute.units_inv_left (u := o.mat.toHomUnits g) a.1 :), a.2.2, (inv_inv g).symm ▸ a.2.1⟩,
      (matrix_linear_exists_of_surj_lem _ T D D o 1 M m z').1 D 1 M m g _ z' a.2.1 (by simp)⟩) l d (by omega) f fx dg fun w a c => h _ (by
      have : K.CoreArithmeticNs1070 (coreArithmeticDef_1832 G B) D.n 6 := ⟨nR.trans ((coreArithmeticDef_1832 G B).up (i := 0))⟩
      have : K.CoreArithmeticNs1070 (coreArithmeticDef_1832 G B) (F (F (F (F R)))) 6 := ⟨(coreArithmeticDef_1832 G B).up (i := 4)⟩
      have : K.CoreArithmeticNs1070 (coreArithmeticDef_1832 G B) (w.map o.mat).length 6 := ⟨(List.length_map _).trans_le a⟩
      rw [map_list_prod]
      exact combinatorics_graph_le_lem_3198 (absDef_456 (s := coreArithmeticDef_1832 G B) _ (List.forall_mem_map.2 fun g e => (c g e).2.1)) (G.IsMatrixLinearLePred76 13)) (by
      rw [map_list_prod]
      exact Commute.list_prod_left _ _ (List.forall_mem_map.2 fun g e => (c g e).1))
  have v : ∀ y, T.ev y f = 0 ↔ T.ev (o.sec (o.pr y)) f = 0 := fun y => by
    obtain ⟨s, e⟩ := MatrixLinearNs1944.matrix_linear_eq_lem_2972 o y
    conv_lhs => rw [e, MatrixLinearNs1944.matrix_linear_le_lem_12 dg, mul_eq_zero, or_iff_right (pow_ne_zero _ s.ne_zero)]
  refine finrank_inj_card_eq_lem fun y => (v y).2 (deriv_norm_integral_le_lem_2 D 𝔱 ρ M r w δ _ matrixLinearDef_666.1 lv.1 lv.2.1 hr t (MatrixLinearNs1944.diff_prop_of_deriv_lem o dg) (fun τ a γ c => ?_) _ (MatrixLinearNs1944.matrix_linear_mem_lem_2062 o y))
  obtain ⟨g, a', rfl⟩ : ∃ g ∈ Subgroup.closure E, o.mat g = τ := by
    induction a using Submonoid.closure_induction with
    | mem _ a =>
      obtain ⟨σ, rfl⟩ := a
      obtain ⟨g, e⟩ := (o.inj.2 _).2 ⟨r, (u σ).1⟩
      refine ⟨g, Subgroup.subset_closure (e1 g ?_ ?_), e⟩ <;> rw [e]
      exacts [(u σ).2.2.1, core_arithmetic_eq_lem_17954 D _ 𝔱 (F (F R)) r w M _ _ (CoreArithmeticNs1276.up (PolynomialRingsNs1156.abs_lt_lem_418 matrixLinearDef_666 sd)) hr prod_eq_of_mvpoly_poly_lem_28 (u σ).1 (t σ)]
    | one => exact ⟨1, one_mem _, map_one _⟩
    | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun c q => ⟨_, mul_mem p.1 q.1, by rw [map_mul, p.2, q.2]⟩
  obtain ⟨g', e⟩ := (o.inj.2 _).2 ⟨1, SchemesCurvesNs.P.matrix_linear_mem_lem_924 c⟩
  have := (v _).1 (k _ (mul_mem a' (Subgroup.closure_mono Set.inter_subset_left (l ((core_arithmetic_eq_of_matrix_lem_476 g').2 ⟨γ, c, e⟩)))))
  rwa [mul_smul, o.eqv, o.eqv, polynomialRingsDef_452, e, matrix_eq_lem_2728] at this

end PureShimuraBounds.M.TensorLiouvilleNs172
