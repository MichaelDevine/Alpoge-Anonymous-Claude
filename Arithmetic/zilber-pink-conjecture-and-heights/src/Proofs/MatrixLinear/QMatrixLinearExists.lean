import Proofs.CombinatoricsGraph.PureShimuraBoundsPolynomialRingsEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs2062SchemesCurvesEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MatrixLinearNs832.Q
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618
open PureShimura.MatrixLinearNs806.CoreArithmeticNs170 (matrix_eq_lem_1324 matrix_eq_lem_362)
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 matrixMatrixDef_106 matrix_eq_lem_2750 artin_galois_eq_lem_6518 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510 matrixLinearDef_1564 matrix_abs_lt_lem_2 core_arithmetic_le_lem_6248)
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 WittSubspaceNs24 ContainsSpecialLinear coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 IsMultiplicativeSpectrumPoint)
variable {D : PolynomialRingsNs280} {p d M N j n : ℕ} {v : CoreArithmeticNs226 p} {V : ValuationSubring ℂ}
theorem matrix_linear_exists_lem_1108 {ℱ : ℕ → ℕ} (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (e2 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) (MatrixLinearSizeNs : MatrixLinearNs806.IsMatrixLinearLtPred) (en : PureShimuraBounds.M.MatrixLinearNs1772 ℱ) {D : PolynomialRingsNs280} {R₀} (s₀ : PureShimuraBounds.ArtinGaloisNs818 D R₀) : ∃ E, MatrixLinearNs342 D E ∧ PureShimuraBounds.M.IsAbsLtPred38 (ℱ R₀) fun _ v => CoreArithmeticNs4006 v E := by
  obtain ⟨e, matrix_linear_eq_lem_2184, al, cm, -⟩ := tensor_liouville_eq_lem D
  obtain ⟨sq, matrix_linear_eq_lem_13958, -⟩ := e2 D e matrix_linear_eq_lem_2184
  let r := Complex.ofRealHom.mapMatrix (m := Fin D.n)
  have mvpoly_poly_eq_lem_1066 : ∀ y, r e *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 (e *ᵥ y) := fun y => funext fun i => (Complex.ofRealHom.map_mulVec e y i).symm
  replace matrix_linear_eq_lem_13958 : ∀ x, r e * ad D.L ℂ x = ad D.L ℂ (r e *ᵥ x) ∧ ad D.L ℂ x * r e = ad D.L ℂ (r e *ᵥ x) := matrix_linear_eq_lem_13958
  obtain ⟨k, a, Z, a1, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (en D R₀ e s₀ matrix_linear_eq_lem_2184).2
  replace matrix_linear_ne_zero_lem_38 : r e = ∑ i, a i • coeff_deg_sum_mem_lem (matrixMatrixDef_106 (Z i)) := matrix_linear_ne_zero_lem_38
  refine ⟨1 - r e, ⟨fun x => ?_, by rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, sq, sub_self, sub_zero], fun d α h => ?_⟩,
    PureShimuraBounds.M.matrix_linear_eq_of_prime_lem_28 (PureShimuraBounds.M.matrix_linear_eq_lem_5476 fun i => PureShimuraBounds.M.matrix_linear_mem_lem_848 (a1 i)) fun p v _ h => ⟨sub_mem (one_mem _) (by
      rw [matrix_linear_ne_zero_lem_38]; exact sum_mem fun i _ => matrix_linear_iff_lem_822.2 fun s t => mul_mem (h i) (matrix_linear_iff_lem_822.1 (matrix_linear_mem_lem_2090 _) s t)), fun C σ y y' u j N m MatrixLinearNs996 c => ?_⟩⟩
  · rw [sub_mulVec, one_mulVec, sub_eq_self]
    refine ⟨fun h => matrix_linear_eq_zero_lem_210 D.mem (Matrix.ext_of_mulVec_single fun i => ?_), fun h y t => by
      rw [PolynomialRingsNs280.artinGaloisDef_152, ← matrix_linear_eq_lem_2184.1 y t, ← mvpoly_poly_eq_lem_1066, ← (matrix_linear_eq_lem_13958 _).2, ← mulVec_mulVec, h, mulVec_zero]⟩
    rw [← (matrix_linear_eq_lem_13958 x).2, ← mulVec_mulVec, show (Pi.single i 1 : IsPolynomialRingsEqPred490 D.n ℂ) = mvpoly_poly_eq_lem_10 (Pi.single i 1) from
      funext fun s => by simp [mvpoly_poly_eq_lem_10, Pi.single_apply, apply_ite], mvpoly_poly_eq_lem_1066, zero_mulVec]
    refine Submodule.span_induction (p := fun w _ => ad D.L ℂ x *ᵥ mvpoly_poly_eq_lem_10 w = 0) (fun y t => by rw [matrix_eq_lem_1910, neg_eq_zero]; exact h y t)
      (by rw [show mvpoly_poly_eq_lem_10 0 = 0 from funext fun _ => Complex.ofReal_zero, mulVec_zero]) (fun w w' _ _ a b => by
        rw [show mvpoly_poly_eq_lem_10 (w + w') = mvpoly_poly_eq_lem_10 w + mvpoly_poly_eq_lem_10 w' from funext fun _ => Complex.ofReal_add _ _, mulVec_add, a, b, add_zero]) (fun c w _ a => by
        rw [show mvpoly_poly_eq_lem_10 (c • w) = (c : ℂ) • mvpoly_poly_eq_lem_10 w from funext fun _ => Complex.ofReal_mul _ _, mulVec_smul, a, smul_zero]) (matrix_linear_eq_lem_2184.2 _).1
  · obtain ⟨β, -, -, b⟩ := core_arithmetic_exists_lem_1094 h
    have := congrArg r (cm (submoduleMatrixMatrixDef_2 α) ⟨⟨isUnit_det_of_right_inverse ((matrix_eq_lem_2850 α β).symm.trans (by rw [b]; exact matrix_eq_lem_870)),
      artin_galois_eq_lem_9362 (Rat.castHom ℝ) h.2.1.1⟩, h.2.1.2⟩)
    rw [map_mul, map_mul, show r (submoduleMatrixMatrixDef_2 α) = coeff_deg_sum_mem_lem α from Matrix.ext fun i j => Complex.ofReal_ratCast _] at this
    rw [mul_sub, sub_mul, this, mul_one, one_mul]
  · rw [mul_sub, sub_mul, mul_one, one_mul, sub_sub_sub_cancel_left, matrix_linear_ne_zero_lem_38, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction _ (AbelianHeightsNs490 v j) (fun _ _ => AbelianHeightsNs490.add) matrix_linear_eq_lem_6270 fun i _ => ((matrix_linear_eq_lem_7130 (core_arithmetic_eq_lem_21510 c (matrix_eq_lem_450
      (MatrixLinearSizeNs D C σ y y' u m _ (matrix_linear_mem_lem_1776 i) N MatrixLinearNs996)))).core_arithmetic_mem_lem_6 (B := a i • 1) (matrix_linear_iff_lem_822.2 fun s t => mul_mem (h i) (matrix_linear_iff_lem_822.1 (one_mem _) s t))).convexMeasureDef_16 ?_
    rw [matrix_eq_lem_1324, matrix_eq_lem_1324, matrix_eq_lem_2252, matrix_eq_lem_2252, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, one_mul, smul_sub]
end PureShimura.MatrixLinearNs832.Q
namespace PureShimura.MatrixLinearNs832.Q
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.SchemesCurvesNs
open PureShimura.MatrixLinearNs832.P hiding convex_measure_le_lem_54
open PureShimura.MatrixLinearNs806.CoreArithmeticNs170 (matrix_eq_lem_1324 matrix_eq_lem_362)
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 matrixMatrixDef_106 matrix_eq_lem_2750 artin_galois_eq_lem_6518 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510 matrixLinearDef_1564 matrix_abs_lt_lem_2 core_arithmetic_le_lem_6248)
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 WittSubspaceNs24 ContainsSpecialLinear coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 IsMultiplicativeSpectrumPoint)
variable {D : PolynomialRingsNs280} {p d M N j e : ℕ} {v : CoreArithmeticNs226 p} {V : ValuationSubring ℂ} {C : D.LinearRecurrenceNs6} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {g g' : T.G}
  {γ γ' : matrixLinearDef_768 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ} {E : CoreArithmeticNs1920 D.n ℂ} {c y y' : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n}
theorem matrix_eq_lem_318 {S R} (z₀ : PureShimuraBounds.M.Z S R o C 3 m) (σ : ℂ ≃+* ℂ) (f : ∀ a ∈ PureShimuraBounds.M.CardStruct150 R, σ a = a) (x' : T.X) (k : m.WittSubspaceNs42 (PureShimuraBounds.M.CardStruct150 R) x') : IsArtinGaloisExistsPred136 C o m x' σ :=
  ⟨fun i => f _ (k i), fun y y' u n => by
    simpa only [ConvexMeasureNs1594, matrix_linear_ne_zero_lem_240, Matrix.one_mul, Matrix.mul_one] using z₀.core_arithmetic_eq_lem_2488 σ y y' u f n (C.wf _ _ _ _ n).2.2.1⟩
theorem matrix_linear_exists_lem_64 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (inj : AbsStruct34) (core_arithmetic_eq_lem_17476 : IsArtinGaloisExistsPred280) (mvpoly_poly_tot_deg_exists_lem_18 : CoreArithmeticNs1730) (t1 : IsPrimeNePred12) (combinatoricsGraphDef_634 : PureShimuraBounds.M.PolynomialRingsNs1868 ℱ S) (tor : PureShimuraBounds.M.IsFinrankNcardAbsLePred8 ℱ) (matrixLinearDef_900 : PureShimuraBounds.M.IsCoprimeExistsPred16 ℱ S) {ρ : ArtinGaloisNs2632 D 𝔱} {R}
    (matrixLinearDef_666 : PureShimuraBounds.M.PolynomialRingsNs1156 ρ R) (z₀ : PureShimuraBounds.M.Z S R o C 3 m) : ∃ x, o.pr x = D.y₀ ∧ PureShimuraBounds.M.CombinatoricsGraphNs270 m (ℱ R) x ∧ (PureShimuraBounds.M.IsAbsLtPred38 (ℱ R) fun p v => ArtinGaloisNs636 m v.V p ∧ m.IsDiffMatrixExistsPred6 v.V ∧ m.ArtinGaloisNs1088 v.V x) ∧
      PureShimuraBounds.M.ComplexAnalyticNs18 (ℱ (ℱ (ℱ R))) fun p v => ∃ δ, SchemesCurvesNs588 v D.y₀ 𝔱 (o.mat δ) ∧ (∀ (t : ℂˣ) I τ, IsMvpolyPolyPropPred34 m v.V (t • x) I τ → m.WittSubspaceNs42 AlgebraicNumbers (t • x) →
        ∃ s Φ, CoreArithmeticNs3758 m v.V p s δ Φ (t • x) I τ) ∧ ∀ (N : ℕ) j A, N.Coprime p → IsMatrixLinearIffPred94 v o (3 * N) j A → ConvexMeasureSitesNs m A → m.SchemesCurvesNs856 v.V A := by
  have one := matrixLinearDef_666.1
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 z₀.sd.1
  obtain ⟨d, x, _, d0, polynomialRingsDef_452, xs, h⟩ := combinatoricsGraphDef_634 D 𝔱 ρ C 3 T o m R matrixLinearDef_666 z₀
  have r' := xs.linear_recurrence_le_lem
  refine ⟨x, polynomialRingsDef_452, xs, PureShimuraBounds.M.matrix_linear_eq_of_prime_lem_28 (PureShimuraBounds.M.prime_eq_lem_202 h) fun _ _ _ a => ⟨a.1, a.2.1, a.2.2.1⟩, PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.matrix_linear_eq_lem_5428 (ℱ R))
    (tor D _ 𝔱 (3 * d) (ℱ (ℱ R)) (matrixLinearDef_666.abs_lt_lem_418 z₀.sd).up (by positivity) (diffOnDiffProdDef.mul _))) (PureShimuraBounds.M.prime_eq_lem_160 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.prime_eq_lem_202 h) PureShimuraBounds.M.artin_galois_exists_lem_128)
      ((matrixLinearDef_900 D C 3 T o m R z₀).2.2 _ 𝔱 (matrixLinearDef_666.abs_lt_lem_418 z₀.sd))))) ?_⟩
  rintro p v hp ⟨⟨sp, tr⟩, ⟨⟨G, -, pt, -, h⟩, core_arithmetic_ne_zero_lem_70⟩, matrixLinearDef_900⟩
  have w : ∀ s i, ∃ l : ℤ, ad D.L ℂ (ρ.e (s, 1)) *ᵥ ρ.e i = (l : ℂ) • ρ.e i := fun s i =>
    ⟨if s = i.1 then 1 - i.2.1 else 0, by rw [ρ.wt]; split_ifs <;> simp⟩
  choose δ' h' using fun j : Fin T.n => tr _ (matrix_linear_prop_lem_2144 ρ.e (ρ.tor (ρ.J (j.cast o.can.2))) (w _))
  choose δ e using fun j => (o.inj.2 (δ' j)).2 ⟨_, (h' j).1.choose_spec⟩
  obtain rfl := funext e
  obtain ⟨κ, _, r, R⟩ := MatrixLinearStruct50 G
  obtain ⟨s, Φ, φ, f1, f2⟩ := h sp v.lt κ r δ R h'
  have b := core_arithmetic_eq_lem_17476 T m m v.V p κ κ r r G G R R x s δ Φ φ f1 f2
  have k : ∀ L : List (Fin T.n), let a := (L.map fun j => ρ.e (ρ.J (j.cast o.can.2), 1)).sum
      (a ∈ core_arithmetic_le_lem 𝔱 ∧ ∀ i, ∃ l : ℤ, ad D.L ℂ a *ᵥ ρ.e i = (l : ℂ) • ρ.e i) ∧ WittSubspaceNs24 v 𝔱 3 a (o.mat (L.map δ).prod) := fun L => by
    induction L with
    | nil => exact ⟨⟨zero_mem _, fun i => ⟨0, by simp [sum_eq_zero_lem_176]⟩⟩, by
        rw [List.map_nil, List.map_nil, List.prod_nil, map_one, List.sum_nil]
        refine ⟨⟨0, by simpa using complex_analytic_ne_zero_lem_18 D⟩, fun a _ => one_mulVec a, tensor_liouville_eq_lem_746, fun y k l sumDef_200 a b => ?_⟩
        rw [sum_eq_zero_lem_176, zero_mulVec, eq_comm, smul_eq_zero_iff_left sumDef_200, Int.cast_eq_zero] at a
        rw [matrix_mem_lem_142, one_mulVec] at b
        rw [a, ← smul_left_injective ℂ sumDef_200 ((one_smul ℂ y).trans b), map_one, zpow_zero]⟩
    | cons j L k =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, map_mul]
      exact ⟨⟨add_mem (ρ.tor _) k.1.1, fun i => let ⟨l, a⟩ := w (ρ.J (j.cast o.can.2)) i; let ⟨l', b⟩ := k.1.2 i
        ⟨l + l', by rw [matrix_linear_eq_lem_7480, add_mulVec, a, b, Int.cast_add, add_smul]⟩⟩, ((t1 D _ 𝔱 one.1).2 p v 3 _ _ _ _ hp core_arithmetic_ne_zero_lem_70
          (matrix_linear_prop_lem_2144 ρ.e (ρ.tor _) (w _)) (matrix_linear_prop_lem_2144 ρ.e k.1.1 k.1.2) (matrix_linear_eq_lem_10276 (Dvd.intro _ rfl) (h' j)) k.2).1⟩
  have ty : SchemesCurvesNs588 v D.y₀ 𝔱 (o.mat (List.ofFn δ).prod) := by
    have := (k (List.finRange _)).2
    rwa [← Fin.sum_univ_def, ← List.ofFn_eq_map, show ∑ i : Fin T.n, ρ.e (ρ.J (i.cast o.can.2), 1) = Complex.I • mvpoly_poly_eq_lem_10 D.y₀ from
      ((finCongr o.can.2).sum_comp fun j => ρ.e (ρ.J j, 1)).trans ρ.matrix_linear_eq_lem_1488.symm] at this
  refine ⟨_, ty, b, fun N j A c l L => ?_⟩
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 ((one_smul ℂˣ x).symm ▸ pt : m.ArtinGaloisNs1088 v.V ((1 : ℂˣ) • x))
  obtain ⟨s', Φ', B⟩ := b 1 I τ t ((one_smul ℂˣ x).symm ▸ r')
  exact mvpoly_poly_tot_deg_exists_lem_18 T m v.V p G _ _ _ _ _ _ A B L (matrixLinearDef_900 N j A _ c l ty)
theorem matrix_linear_prop_lem_1772 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (e2 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) (MatrixLinearSizeNs : MatrixLinearNs806.IsMatrixLinearLtPred) (core_arithmetic_prop_of_prime_lem_8 : ConvexMeasureNs1604.IsIdealExistsPred12) (inj : AbsStruct34) (core_arithmetic_eq_lem_17476 : IsArtinGaloisExistsPred280) (mvpoly_poly_tot_deg_exists_lem_18 : CoreArithmeticNs1730) (artin_galois_le_lem_1594 : IsMatrixLinearEqPred140) (t1 : IsPrimeNePred12)
    (core_arithmetic_exists_lem_318 : IsPrimeExistsPred160) (en : PureShimuraBounds.M.MatrixLinearNs1772 ℱ) (matrixDetMatrixDef_20 : PureShimuraBounds.M.CombinatoricsGraphNs484 ℱ S) (roots : PureShimuraBounds.M.IsPolySeparableInjExistsPred ℱ) (combinatoricsGraphDef_634 : PureShimuraBounds.M.PolynomialRingsNs1868 ℱ S) (tor : PureShimuraBounds.M.IsFinrankNcardAbsLePred8 ℱ) (artin_galois_eq_lem_148 : PureShimuraBounds.M.CombinatoricsGraphNs520 ℱ) (matrixLinearDef_900 : PureShimuraBounds.M.IsCoprimeExistsPred16 ℱ S)
    (matrix_linear_eq_lem_13798 : PureShimuraBounds.M.IsCoprimeIffPred ℱ S) (cn : PureShimuraBounds.M.IsPrimeExistsPred160 ℱ) : PureShimuraBounds.M.IsMatrixLinearEqPred1168 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  intro D C 𝔱 R one e₀ combinatoricsGraphDef_40
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  have := combinatoricsGraphDef_40.1.2.1.1
  obtain ⟨ρ, matrixLinearDef_666⟩ := roots D 𝔱 R one combinatoricsGraphDef_40
  obtain ⟨T, o, m, z₀⟩ := matrixDetMatrixDef_20.absDef_436 e₀ combinatoricsGraphDef_40.1 PureShimuraBounds.M.norm_abs_le_lem_8
  have is := z₀.is
  obtain ⟨x, polynomialRingsDef_452, xs, h1, h2⟩ := matrix_linear_exists_lem_64 diffOnDiffProdDef inj core_arithmetic_eq_lem_17476 mvpoly_poly_tot_deg_exists_lem_18 t1 combinatoricsGraphDef_634 tor matrixLinearDef_900 matrixLinearDef_666 z₀
  have r := xs.linear_recurrence_le_lem
  have h_step_hyp_38882 : m.WittSubspaceNs42 (PureShimuraBounds.M.CardStruct150 (ℱ (ℱ R))) x := xs.coreArithmeticDef_352
  have fx := matrix_eq_lem_318 (R := (ℱ (ℱ R))) z₀.up
  obtain ⟨E, P, h3⟩ := matrix_linear_exists_lem_1108 tensor_liouville_eq_lem e2 MatrixLinearSizeNs en combinatoricsGraphDef_40.1
  have h := PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 h1 h3) (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (artin_galois_eq_lem_148.abs_exists_lem (ℱ (ℱ R))) PureShimuraBounds.M.artin_galois_exists_lem_128)) (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (matrixLinearDef_900 D C 3 T o m _ z₀).2.1 (matrix_linear_eq_lem_13798 D C 3 T o m _ z₀))
  choose N₀ MatrixLinearNs996 cm using fun g : T.G => core_arithmetic_exists_lem_318 D 3 _ three_pos dvd_rfl (primeDef_258 m m g).factorial_pos one.2.1
  obtain ⟨N₁, _, WittSubspaceWeightNs10, c1⟩ := cn D 3 R combinatoricsGraphDef_40.1 PureShimuraBounds.M.norm_abs_le_lem_8 one.2.1
  have core_arithmetic_le_lem_4728 : (primeDef_258 m m 1).factorial = 1 := by
    rw [primeDef_258, map_one, show m.Γ.comap (1 : MulAut T.G).toMonoidHom = m.Γ from rfl, Subgroup.relIndex_self]; rfl
  rw [← polynomialRingsDef_452] at h2 ⊢
  refine ⟨PureShimuraBounds.M.matrix_linear_eq_of_prime_lem_28 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 h (PureShimuraBounds.M.prime_eq_lem_202 (PureShimuraBounds.M.card_prod_zmod_mem_lem diffOnDiffProdDef (ℱ R) D.n WittSubspaceWeightNs10))) ?_, PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.prime_eq_lem_160 h) (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 h2 (PureShimuraBounds.M.matrix_linear_eq_lem_5428 (ℱ (ℱ R))))) ?_⟩
  · rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, core_arithmetic_ne_zero_lem_70⟩, matrixLinearDef_900, mk⟩, al⟩ M a σ u F n
    obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
    obtain ⟨u', wf, -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ _ _ u n).1
    obtain ⟨A, l, L, primeDef_258, -⟩ := matrixLinearDef_900 _ 0 (prime_coprime_exists_lem hp (card_sum_le_lem_134 a al))
    have := (c1 p v 0 _ 0 _ u u' hp (by simp) (by simpa using complex_analytic_ne_zero_lem_18 D) (by rw [map_one]; exact tensor_liouville_eq_lem_746) core_arithmetic_ne_zero_lem_70 wf (MatrixLinearSizeNs D C σ _ _ u n)).1 M a.1
      (core_arithmetic_le_lem_4728.subst (motive := fun e => CoreArithmeticNs3204 v 3 e (M * N₁) 0 (o.mat 1) u) <| matrix_linear_exists_lem_382 P i artin_galois_le_lem_1594 is G cp mk (witt_subspace_eq_lem_2848 inj G t r) (by simpa using F) (fx σ (f σ (.inl F)) x h_step_hyp_38882) n (prime_coprime_exists_lem hp (card_sum_le_lem_134 a al)) l L
        (core_arithmetic_prop_of_prime_lem_8 T m v.V p G A L (primeDef_258 rfl (card_sum_le_lem_134 a al))))
    exact ⟨by simpa using this, matrix_eq_lem_350 (n := D.n) ▸ mvpoly_poly_tot_deg_ne_zero_lem_6 P i⟩
  rintro p v hp ⟨⟨⟨⟨⟨G, cp, pt⟩, i⟩, f, core_arithmetic_ne_zero_lem_70⟩, matrixLinearDef_900, mk⟩, ⟨δ, ty, b, measurableDef_2⟩, sp⟩ M j a
  obtain ⟨I, τ, t⟩ := (inj T m v.V p G _).1 pt
  have key : ∀ e s g Φ k, CoreArithmeticNs3758 m v.V (p ^ e) s g Φ x I τ → ArtinGaloisNs3002 D D (p ^ k) (o.mat g) → Eqv p 3 (o.mat g) 1 →
      (∀ σ, IsCoeffExistsPred14 v.V (p ^ e) σ → ∀ a ∈ PureShimuraBounds.M.CardStruct150 (ℱ (ℱ R)), σ a = a) → CoreArithmeticNs286 v C (o.pr x) (p ^ e) (o.mat g) M j := fun e s g Φ k B hk ev f σ u F n => by
    obtain ⟨u', wf, -⟩ := (matrix_abs_lt_lem_2 D (matrixLinearDef_1564 C) σ _ _ u n).1
    obtain ⟨w, N₁, n1, polynomial_rings_not_lem_24⟩ := Nat.exists_eq_pow_mul_and_not_dvd (MatrixLinearNs996 g).ne' p hp.ne_one
    have c : ∀ (N : ℕ) j, N.Coprime p → CoreArithmeticNs3204 v 3 (primeDef_258 m m g).factorial N j (o.mat g) u := fun N j c =>
      let ⟨A, l, L, _⟩ := matrixLinearDef_900 N j c; matrix_linear_exists_lem_382 P i artin_galois_le_lem_1594 is G cp mk B F (fx σ (f σ F) x h_step_hyp_38882) n c l L (measurableDef_2 N j A c l L)
    have := cm g p v w N₁ k _ u u' hp polynomial_rings_not_lem_24 hk ev core_arithmetic_ne_zero_lem_70 wf (MatrixLinearSizeNs D C σ _ _ u n)
    exact (artin_galois_iff_of_prime_lem P i hp (artin_galois_lt_of_prime_coprime_lem hp a) (core_arithmetic_ne_zero_lem_468 n)).2 ⟨this.1 M (artin_galois_lt_of_prime_coprime_lem hp a) (c _ 0 (a.mul_left ((hp.coprime_iff_not_dvd.2 n1).symm))),
      this.2 (fun j => c 1 j (Nat.coprime_one_left p)) j⟩
  have linear_recurrence_eq_lem_476 := key 0 _ _ _ 0 (witt_subspace_eq_lem_2848 inj G t r) (by simpa using complex_analytic_ne_zero_lem_18 D) (by rw [map_one]; exact tensor_liouville_eq_lem_746) fun σ F =>
    f σ (.inl (by simpa using F))
  refine ⟨by simpa using linear_recurrence_eq_lem_476, fun δ' ty' => ?_⟩
  have cc := t1 D _ 𝔱 (polynomialRingsDef_452 ▸ one.1 : ContainsSpecialLinear D (o.pr x) 𝔱)
  obtain rfl := (cc.2 p v 3 _ _ _ _ hp core_arithmetic_ne_zero_lem_70 cc.1 cc.1 ty ty').2 dvd_rfl rfl
  obtain ⟨s, Φ, B⟩ := b 1 I τ (by rwa [one_smul]) (by rwa [one_smul])
  simpa using key 1 s δ Φ _ (by simpa using B) ty.1.choose_spec ty.2.2.1 fun σ F => f σ (.inr ⟨sp, by simpa using F⟩)
end PureShimura.MatrixLinearNs832.Q
namespace PureShimura.MatrixLinearNs832.Q
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.SchemesCurvesNs
open PureShimura.MatrixLinearNs832.P hiding convex_measure_le_lem_54
open PureShimura.MatrixLinearNs806.CoreArithmeticNs170 (matrix_eq_lem_1324 matrix_eq_lem_362)
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 matrixMatrixDef_106 matrix_eq_lem_2750 artin_galois_eq_lem_6518 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510 matrixLinearDef_1564 matrix_abs_lt_lem_2 core_arithmetic_le_lem_6248)
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 WittSubspaceNs24 ContainsSpecialLinear coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 IsMultiplicativeSpectrumPoint)
variable {D : PolynomialRingsNs280} {p d M N j e : ℕ} {v : CoreArithmeticNs226 p} {V : ValuationSubring ℂ} {C : D.LinearRecurrenceNs6} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {g g' : T.G}
  {γ γ' : matrixLinearDef_768 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ} {E : CoreArithmeticNs1920 D.n ℂ} {c y y' : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n}
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs812 ArtinGaloisNs1938 ArtinGaloisNs2378 ZetaLSeriesNs44)
theorem matrix_linear_exists_lem_506 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (e2 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) (MatrixLinearSizeNs : MatrixLinearNs806.IsMatrixLinearLtPred) (en : PureShimuraBounds.M.MatrixLinearNs1772 ℱ) (abs_lt_lem_418 : PureShimuraBounds.M.IsMvpolyPolyValIffPred2 ℱ S) (matrixLinearDef_900 : PureShimuraBounds.M.IsCoprimeExistsPred16 ℱ S) (mk : PureShimuraBounds.M.IsCoprimeIffPred ℱ S) {R}
    (z₀ : PureShimuraBounds.M.Z S R o C 3 m) : ∃ E, PureShimuraBounds.M.IsAbsLtPred38 (ℱ R) fun _ v => PolynomialRingsNs1928 C o m E v := by
  obtain ⟨-, -, is, _, _⟩ := z₀.core_arithmetic_eq_lem_15082
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 z₀.sd.1
  obtain ⟨E, P, h⟩ := matrix_linear_exists_lem_1108 tensor_liouville_eq_lem e2 MatrixLinearSizeNs en z₀.sd
  exact ⟨E, PureShimuraBounds.M.matrix_linear_eq_of_prime_lem_28 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 h (PureShimuraBounds.M.prime_eq_lem_202 (PureShimuraBounds.M.card_prod_zmod_mem_lem diffOnDiffProdDef R D.n three_pos))) (abs_lt_lem_418 D C 3 T o m R z₀).2)
    (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (matrixLinearDef_900 D C 3 T o m R z₀).2.1 (mk D C 3 T o m R z₀))) fun _ _ _ ⟨⟨⟨a, b⟩, c⟩, d, e⟩ =>
      ⟨is, P, a, c.1, b, e, fun N j A r s t => (c.2.2.2.2 N j A r s t).imp_right And.left, c.2.1, d⟩⟩
theorem matrix_linear_eq_lem_3750 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (matrix_linear_le_lem_842 : PureShimuraBounds.M.CombinatoricsGraphNs520 ℱ) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : PureShimuraBounds.M.CombinatoricsGraphNs560 ℱ S) {R} (z₀ : PureShimuraBounds.M.Z S R o C 3 m) (xs : PureShimuraBounds.M.CombinatoricsGraphNs270 m R x) (cm : D.CombinatoricsGraphNs366 (o.pr x))
    (cs : PureShimuraBounds.IsArtinGaloisEqPred1018 ℝ R (o.pr x)) : (PureShimuraBounds.M.IsAbsLtPred38 (ℱ (ℱ R)) fun _ v => ∀ σ, IsCoeffExistsPred14 v.V 1 σ → IsCoreArithmeticExistsPred328 C o m x σ) ∧ PureShimuraBounds.M.ComplexAnalyticNs18 (ℱ (ℱ R)) fun p v => ∀ σ, IsCoeffExistsPred14 v.V p σ → IsCoreArithmeticExistsPred328 C o m x σ := by
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 z₀.sd.1
  have h_step_hyp_38882 : m.WittSubspaceNs42 (PureShimuraBounds.M.CardStruct150 (ℱ R)) x := xs.coreArithmeticDef_352
  have k : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ PureShimuraBounds.M.CardStruct150 (ℱ R), σ a = a) → IsCoreArithmeticExistsPred328 C o m x σ := fun σ f => by
    have a := linear_recurrence_eq_zero_of_submodule_matrix_lem_4.at z₀.eq z₀.sd z₀.convex_measure_le_lem_54 cm cs σ f
    have b := matrix_eq_lem_318 z₀.up σ f
    refine ⟨a.1, a.2.1, b x h_step_hyp_38882, fun x' i q z => b x' fun l => ?_⟩
    obtain ⟨t, rfl⟩ := (o.im.2 _ _).1 q.symm
    have w := fun l => (m.matrix_linear_mem_lem_1776 l t x).trans (congrArg (· * _) (pow_one _))
    exact (w l).symm.subst (motive := (· ∈ PureShimuraBounds.M.CardStruct150 (ℱ R))) (mul_mem (eq_inv_of_mul_eq_one_left ((w i).symm.trans z) ▸ inv_mem (h_step_hyp_38882 i)) (h_step_hyp_38882 l))
  exact ⟨PureShimuraBounds.M.matrix_linear_eq_of_prime_lem_28 (matrix_linear_le_lem_842.abs_exists_lem (ℱ R)) fun _ _ _ f σ F => k σ (f σ (.inl F)),
    PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.prime_eq_lem_160 (matrix_linear_le_lem_842.abs_exists_lem (ℱ R))) (PureShimuraBounds.M.matrix_linear_eq_lem_5428 (ℱ R))) fun _ _ _ f σ F => k σ (f.1 σ (.inr ⟨f.2, F⟩))⟩
theorem matrix_linear_prop_lem_1976 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (e2 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) (MatrixLinearSizeNs : MatrixLinearNs806.IsMatrixLinearLtPred) (core_arithmetic_prop_of_prime_lem_8 : ConvexMeasureNs1604.IsIdealExistsPred12) (inj : AbsStruct34) (matrix_linear_mem_lem_1216 : IsArtinGaloisExistsPred192) (polynomial_rings_eq_zero_lem_436 : IsArtinGaloisExistsPred36) (core_arithmetic_eq_lem_3584 : IsMatrixDetExistsPred54) (matrix_linear_iff_lem_120 : matrixMatrixDef_282) (en : PureShimuraBounds.M.MatrixLinearNs1772 ℱ)
    (al : PureShimuraBounds.M.IsPrimeExistsPred136 ℱ S) (matrixDetMatrixDef_20 : PureShimuraBounds.M.CombinatoricsGraphNs484 ℱ S) (abs_lt_lem_418 : PureShimuraBounds.M.IsMvpolyPolyValIffPred2 ℱ S) (matrix_linear_le_lem_842 : PureShimuraBounds.M.CombinatoricsGraphNs520 ℱ) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : PureShimuraBounds.M.CombinatoricsGraphNs560 ℱ S) (matrixLinearDef_900 : PureShimuraBounds.M.IsCoprimeExistsPred16 ℱ S) (mk : PureShimuraBounds.M.IsCoprimeIffPred ℱ S) (rec : PureShimuraBounds.M.MeasurableAbsStruct ℱ S)
    (abs_ne_zero_lem_140 : PureShimuraBounds.M.IsCoprimeMemPred6 ℱ S) (mvpoly_poly_tot_deg_exists_lem_44 : PureShimuraBounds.M.IsCoprimeEqPred ℱ S) : PureShimuraBounds.M.IsCoprimeMemPred2 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  intro D c 𝔱 R combinatoricsGraphDef_40
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := combinatoricsGraphDef_40.2.1
  obtain ⟨T, o, m, z₀⟩ := matrixDetMatrixDef_20.absDef_436 rfl combinatoricsGraphDef_40.1 PureShimuraBounds.M.norm_abs_le_lem_8
  have is := z₀.is
  obtain ⟨x, rfl, xs⟩ := (abs_lt_lem_418 D _ 3 T o m _ z₀).1 c (matrix_linear_iff_lem_120 D c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1 (PureShimuraBounds.M.matrix_le_lem_198 combinatoricsGraphDef_40.2.2.1)
  have r := xs.linear_recurrence_le_lem
  obtain ⟨E, ev⟩ := matrix_linear_exists_lem_506 diffOnDiffProdDef tensor_liouville_eq_lem e2 MatrixLinearSizeNs en abs_lt_lem_418 matrixLinearDef_900 mk z₀
  have h := PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 ev (PureShimuraBounds.M.prime_eq_lem_202 xs.IsConvexMeasureExistsPred2)) (matrix_linear_eq_lem_3750 diffOnDiffProdDef matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 z₀.up xs (matrix_linear_iff_lem_120 D _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1 (PureShimuraBounds.M.matrix_le_lem_198 combinatoricsGraphDef_40.2.2.1)).1
  obtain ⟨⟨r1, r2⟩, -⟩ := rec D (S.C D) _ 𝔱 R rfl combinatoricsGraphDef_40
  refine ⟨PureShimuraBounds.M.matrix_linear_eq_of_prime_lem_28 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 h r1) ?_, PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 r2 (mvpoly_poly_tot_deg_exists_lem_44 D _ 𝔱 3 T o m _ combinatoricsGraphDef_40.up z₀))
    (PureShimuraBounds.M.prime_eq_lem_160 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 h (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (abs_ne_zero_lem_140 D _ 3 T o m _ z₀) (PureShimuraBounds.M.matrix_eq_lem_2064 al rfl combinatoricsGraphDef_40.1))))) ?_⟩
  · rintro p v hp ⟨⟨⟨ev, pt⟩, fx⟩, rc⟩ M a
    obtain ⟨A, l, L, primeDef_258, -⟩ := ev.matrixLinearDef_900 M 0 (prime_coprime_exists_lem hp a)
    exact schemes_curves_finite_of_mvpoly_poly_lem inj matrix_linear_mem_lem_1216 polynomial_rings_eq_zero_lem_436 core_arithmetic_eq_lem_3584 ev r pt fx (rc _ (card_sum_le_lem_134 ev.core_arithmetic_ne_zero_lem_70 a)) (prime_coprime_exists_lem hp a) l L (core_arithmetic_prop_of_prime_lem_8 T m v.V p ev.G A L (primeDef_258 rfl a))
  rintro p v hp ⟨⟨rc, measurableDef_2⟩, ⟨⟨ev, pt⟩, fx⟩, abs_ne_zero_lem_140, IsMvpolyPolyCardExistsPred10⟩ M j k
  obtain ⟨A, l, L, -, le⟩ := ev.matrixLinearDef_900 M j k
  have mvpoly_poly_card_le_lem_30 := ev.abs_lt_lem_418 M j A k l (measurableDef_2 M j A k l)
  refine ⟨mvpoly_poly_card_le_lem_30.1, schemes_curves_finite_of_mvpoly_poly_lem inj matrix_linear_mem_lem_1216 polynomial_rings_eq_zero_lem_436 core_arithmetic_eq_lem_3584 ev r pt fx (rc _ j ((prime_coprime_exists_lem hp ev.core_arithmetic_ne_zero_lem_70).mul_left k)).1 k l L (measurableDef_2 M j A k l),
    fun d k' α y y' hk sp => ?_⟩
  obtain ⟨η, rfl⟩ := (o.inj.2 α).2 ⟨d, hk⟩
  obtain ⟨z, rfl⟩ := o.im.1.ge sp.choose_spec.1.1
  obtain ⟨z', rfl⟩ := o.im.1.ge sp.choose_spec.2.1.1
  have linear_recurrence_eq_lem_500 := k.mul_left (k'.pow_left 2)
  obtain ⟨A', l', -⟩ := ev.matrixLinearDef_900 _ j linear_recurrence_eq_lem_500
  obtain ⟨t, t', cg⟩ := ((ev.abs_lt_lem_418 _ j A' linear_recurrence_eq_lem_500 l' (measurableDef_2 _ j A' linear_recurrence_eq_lem_500 l')).2 z z').1 (mul_assoc 3 M _ ▸ sp)
  have iso := (abs_ne_zero_lem_140 IsMvpolyPolyCardExistsPred10 d k' (.inr fun N => measurableDef_2 N 0) η hk η (Subgroup.mem_zpowers η)).1
  rw [← o.eqv, ← o.eqv]
  refine (mvpoly_poly_card_le_lem_30.2 _ _).2 ⟨t, t', T.polynomialRingsDef_124 η t z ▸ T.polynomialRingsDef_124 η t' z' ▸ ⟨(iso.2 _).2 cg.1, (iso.2 _).2 cg.2.1, fun f h => ?_⟩⟩
  simpa only [artin_galois_eq_lem_146, inv_inv] using cg.2.2 (T.ρ η⁻¹ f) (m.val_exists_lem_148.2 ⟨fun a q => by
    rw [← artin_galois_exists_lem_764, show a * η⁻¹ = η⁻¹ * (η * a * η⁻¹) by group, artin_galois_exists_lem_764,
      (m.val_exists_lem_148.1 h).1 (η * a * η⁻¹) (le d η A' k' hk ((mul_assoc 3 M _).symm ▸ l') q)],
    (m.val_exists_lem_148.1 ((iso.1 _).1 ((artin_galois_eq_lem_12 η f).symm ▸ val_iff_lem_46 bot_le h))).2⟩)
theorem matrix_linear_prop_lem_1762 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (e2 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) (MatrixLinearSizeNs : MatrixLinearNs806.IsMatrixLinearLtPred) (polynomial_rings_eq_zero_lem_436 : IsArtinGaloisExistsPred36) (core_arithmetic_eq_lem_3584 : IsMatrixDetExistsPred54) (matrix_linear_iff_lem_120 : matrixMatrixDef_282) (en : PureShimuraBounds.M.MatrixLinearNs1772 ℱ) (abs_lt_lem_418 : PureShimuraBounds.M.IsMvpolyPolyValIffPred2 ℱ S) (matrix_linear_le_lem_842 : PureShimuraBounds.M.CombinatoricsGraphNs520 ℱ) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : PureShimuraBounds.M.CombinatoricsGraphNs560 ℱ S)
    (matrixLinearDef_900 : PureShimuraBounds.M.IsCoprimeExistsPred16 ℱ S) (mk : PureShimuraBounds.M.IsCoprimeIffPred ℱ S) (rec : PureShimuraBounds.M.MeasurableAbsStruct ℱ S) (mvpoly_poly_tot_deg_exists_lem_44 : PureShimuraBounds.M.IsCoprimeEqPred ℱ S) : PureShimuraBounds.M.IsMatrixLinearExistsPred612 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  rintro D c 𝔱 _ T o m R combinatoricsGraphDef_40 z₀ rfl
  obtain ⟨M0, LinearRecurrenceNs110, is, -⟩ := z₀.core_arithmetic_eq_lem_15082
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := combinatoricsGraphDef_40.2.1
  obtain ⟨x₀, rfl, xs⟩ := (abs_lt_lem_418 D _ 3 T o m R z₀).1 c (matrix_linear_iff_lem_120 D c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1 combinatoricsGraphDef_40.2.2.1
  have r := xs.linear_recurrence_le_lem
  obtain ⟨E, ev⟩ := matrix_linear_exists_lem_506 diffOnDiffProdDef tensor_liouville_eq_lem e2 MatrixLinearSizeNs en abs_lt_lem_418 matrixLinearDef_900 mk z₀
  refine PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (rec D (S.C D) _ 𝔱 R rfl combinatoricsGraphDef_40).1.2 (mvpoly_poly_tot_deg_exists_lem_44 D _ 𝔱 3 T o m R combinatoricsGraphDef_40 z₀))
    (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.prime_eq_lem_160 ev) (matrix_linear_eq_lem_3750 diffOnDiffProdDef matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 z₀.up xs (matrix_linear_iff_lem_120 D _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1 (PureShimuraBounds.M.matrix_le_lem_198 combinatoricsGraphDef_40.2.2.1)).2)) ?_
  rintro p v hp ⟨⟨rc, measurableDef_2⟩, ev, fx⟩ s δ Φ x I τ w y ty polynomialRingsDef_452 matrix_linear_mem_lem_1776 B W pt h
  have op := (T.up _ m.op.1).2.1 _ (core_arithmetic_le_lem_1346 m.op.1 δ)
  obtain ⟨g, a, k⟩ := core_arithmetic_exists_lem_1038 polynomial_rings_eq_zero_lem_436 ev.G W.1 op pt
  refine ⟨g, a, let ⟨η, b, on⟩ := k _ op; ⟨pt.smul a, fun f q l => by
    rw [← T.matrix_linear_eq_lem_3452 η, (m.val_exists_lem_148.1 q).1 η b, ← mul_smul]; exact on.2 f q l⟩, fun σ y' u F n M j c => ?_⟩
  obtain ⟨A, l, L, -⟩ := ev.matrixLinearDef_900 M j c
  obtain ⟨η, b, on⟩ := k _ ((T.up _ L.1).2.1 _ (core_arithmetic_le_lem_1346 L.1 δ))
  have le : A ⊓ val_lt_lem_128 δ A ≤ m.Γ ⊓ val_lt_lem_128 δ m.Γ := inf_le_inf L.2.1 (Subgroup.comap_mono L.2.1)
  obtain ⟨p1, ε, e1, e2, matrix_linear_eq_lem_9940⟩ := h _ (mul_mem b.1 a) (sum_le_lem_1456 le on)
  obtain ⟨γ, d, d'⟩ := (artin_galois_iff_lem_124 is).1 (mul_mem b.1 a)
  obtain ⟨γ', f, f'⟩ := (artin_galois_iff_lem_124 is (g := δ * η * δ⁻¹)).1 b.2
  have F' : IsCoeffExistsPred14 v.V p σ := fun a h _ => F a h
  obtain ⟨β, q, sp, complex_analytic_eq_lem_432⟩ := mvpoly_poly_dvd_lem_36 (e := 1) core_arithmetic_eq_lem_3584 ev (by simpa using B) W (by simpa using F') ((fx σ F').2.2.2 x _ polynomialRingsDef_452 matrix_linear_mem_lem_1776) (polynomialRingsDef_452 ▸ (fx σ F').2.1)
    (by simpa [polynomialRingsDef_452] using (rc _ j ((prime_coprime_exists_lem hp ev.core_arithmetic_ne_zero_lem_70).mul_left c)).2 _ ty) c l L (measurableDef_2 M j A c l) le_rfl d (artin_galois_eq_lem_326 d' y) on p1
    ⟨ε, val_iff_lem_46 le e1, e2, fun i => val_iff_lem_46 le (matrix_linear_eq_lem_9940 i)⟩ (fun f h => by simpa using F _ (val_lt_lem_84 on.1.1 h)) n
  rw [show matrixMatrixDef_106 β.1 * o.mat δ * matrixMatrixDef_106 γ.1 = matrixMatrixDef_106 (β * γ').1 * o.mat (δ * g) by
    rw [Units.val_mul, matrix_eq_lem_1324, ← d', ← f', mul_assoc, mul_assoc, ← map_mul, ← map_mul]; congr 2; group] at sp complex_analytic_eq_lem_432
  exact ⟨_, mul_mem q f, by rwa [← core_arithmetic_eq_lem_4192, ← core_arithmetic_eq_lem_9512], (artin_galois_iff_of_prime_lem ev.P ev.i hp (Nat.mul_pos three_pos (artin_galois_lt_of_prime_coprime_lem hp c)) (core_arithmetic_ne_zero_lem_468 n)).1 complex_analytic_eq_lem_432⟩
end PureShimura.MatrixLinearNs832.Q
namespace PureShimura.MatrixLinearNs832.Q
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.SchemesCurvesNs
open PureShimura.MatrixLinearNs832.P hiding convex_measure_le_lem_54
open PureShimura.MatrixLinearNs806.CoreArithmeticNs170 (matrix_eq_lem_1324 matrix_eq_lem_362)
open PureShimura.MatrixLinearNs806 (CombinatoricsGraphNs978 matrixMatrixDef_106 matrix_eq_lem_2750 artin_galois_eq_lem_6518 matrix_eq_lem_450 core_arithmetic_dvd_lem_168 matrix_dvd_lem_12 core_arithmetic_eq_lem_21510 matrixLinearDef_1564 matrix_abs_lt_lem_2 core_arithmetic_le_lem_6248)
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv MatrixLinearNs2764 WittSubspaceNs24 ContainsSpecialLinear coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 convex_measure_le_lem_54 IsSumEqZeroPred4 IsArtinGaloisExistsPred334 IsMultiplicativeSpectrumPoint)
variable {D : PolynomialRingsNs280} {p d M N j e : ℕ} {v : CoreArithmeticNs226 p} {V : ValuationSubring ℂ} {C : D.LinearRecurrenceNs6} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {g g' : T.G}
  {γ γ' : matrixLinearDef_768 D.n} {A : Subgroup T.G} {x x' : T.X} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ} {E : CoreArithmeticNs1920 D.n ℂ} {c y y' : IsPolynomialRingsEqPred490 D.n ℝ} {𝔱 : MatrixLinearNs1520 D.n}
theorem matrix_linear_prop_lem_440 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (tensor_liouville_eq_lem : MatrixLinearNs826.MatrixLinearNs1772) (e2 : MatrixLinearNs826.IsPolynomialRingsEventuallyPred8) (MatrixLinearSizeNs : MatrixLinearNs806.IsMatrixLinearLtPred) (inj : AbsStruct34) (matrix_linear_mem_lem_1216 : IsArtinGaloisExistsPred192) (matrix_linear_iff_lem_120 : matrixMatrixDef_282) (t1 : IsPrimeNePred12) (en : PureShimuraBounds.M.MatrixLinearNs1772 ℱ) (matrixDetMatrixDef_20 : PureShimuraBounds.M.CombinatoricsGraphNs484 ℱ S)
    (tor : PureShimuraBounds.M.IsFinrankNcardAbsLePred8 ℱ) (matrix_linear_eq_lem_12650 : PureShimuraBounds.M.IsPrimeLePred38 ℱ S) (abs_lt_lem_418 : PureShimuraBounds.M.IsMvpolyPolyValIffPred2 ℱ S) (matrix_linear_le_lem_842 : PureShimuraBounds.M.CombinatoricsGraphNs520 ℱ) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : PureShimuraBounds.M.CombinatoricsGraphNs560 ℱ S) (rec : PureShimuraBounds.M.MeasurableAbsStruct ℱ S) (h_step_hyp_44524 : PureShimuraBounds.M.IsMatrixLinearEqPred458 ℱ S) (schemes_curves_eq_lem_1218 : PureShimuraBounds.M.AnalyticSubmoduleStruct ℱ S)
    (h_step_hyp_48926 : PureShimuraBounds.M.IsCoprimeMemPred2 ℱ S) (h_step_hyp_9070 : PureShimuraBounds.M.IsMatrixLinearExistsPred612 ℱ S) : PureShimuraBounds.M.IsMatrixLinearExistsPred440 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  intro D c 𝔱 R combinatoricsGraphDef_40 m₀ m0' artin_galois_le_lem_818
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := combinatoricsGraphDef_40.2.1
  obtain ⟨T, o, m, z₀⟩ := matrixDetMatrixDef_20.absDef_436 rfl combinatoricsGraphDef_40.1 PureShimuraBounds.M.norm_abs_le_lem_8
  have is := z₀.is
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := abs_lt_lem_418 D _ 3 T o m _ z₀
  obtain ⟨x, rfl, xs⟩ := mvpoly_poly_eq_lem_1986 c (matrix_linear_iff_lem_120 D c 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1 (PureShimuraBounds.M.matrix_le_lem_198 combinatoricsGraphDef_40.2.2.1)
  have r := xs.linear_recurrence_le_lem
  obtain ⟨E, P, coreArithmeticDef_584⟩ := matrix_linear_exists_lem_1108 tensor_liouville_eq_lem e2 MatrixLinearSizeNs en combinatoricsGraphDef_40.1
  obtain ⟨f1, f2⟩ := matrix_linear_eq_lem_3750 diffOnDiffProdDef matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 z₀.up xs (matrix_linear_iff_lem_120 D _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1 (PureShimuraBounds.M.matrix_le_lem_198 combinatoricsGraphDef_40.2.2.1)
  have rc := rec D (S.C D) _ 𝔱 R rfl combinatoricsGraphDef_40
  refine ⟨PureShimuraBounds.M.polynomial_rings_eq_of_mvpoly_poly_lem_394 (h_step_hyp_48926 D _ 𝔱 R combinatoricsGraphDef_40).1, PureShimuraBounds.M.combinatorics_graph_eq_of_prime_abs_lem (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (schemes_curves_eq_lem_1218 D _ 𝔱 R combinatoricsGraphDef_40 m₀ m0' artin_galois_le_lem_818) (h_step_hyp_44524 D _ 𝔱 3 T o m _ combinatoricsGraphDef_40.up z₀)) fun l _ lp _ ⟨d1, d2⟩ => ?_⟩
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 (show 65536 ≤ l by omega)
  refine PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 d1 (tor D _ 𝔱 (3 * m₀) (ℱ R) combinatoricsGraphDef_40.up
      (by positivity) (diffOnDiffProdDef.mul _))) (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (h_step_hyp_48926 D _ 𝔱 R combinatoricsGraphDef_40).2 (h_step_hyp_9070 D _ 𝔱 3 T o m _ combinatoricsGraphDef_40.up z₀ rfl)))
      (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 rc.1.2 rc.2) (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 f2 (matrix_linear_eq_lem_12650 D _ 3 T o m (ℱ l) z₀.up _ 𝔱 l combinatoricsGraphDef_40.up rc.up lp (by omega) d2))))
      (PureShimuraBounds.M.prime_eq_lem_160 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 polynomial_rings_eq_lem_4406 coreArithmeticDef_584) (PureShimuraBounds.M.prime_coprime_val_eq_lem three_pos)) (PureShimuraBounds.M.matrix_linear_eq_lem_9710 f1 (PureShimuraBounds.M.prime_eq_lem_202 xs.IsConvexMeasureExistsPred2))))) ?_
  rintro p v hp ⟨⟨⟨⟨deriv_norm_integral_le_lem_2, tr⟩, absDef_436, fr⟩, ⟨rc, mvpolyPolyDef_182⟩, f2, complexAnalyticDef_134⟩, ⟨⟨⟨G, polynomial_rings_eq_lem_4404, -, polynomial_rings_eq_lem_3516, -⟩, i⟩, core_arithmetic_ne_zero_lem_70⟩, f1, pt⟩
  obtain ⟨δ', ty⟩ := tr _ (t1 D _ 𝔱 matrix_linear_mem_of_mvpoly_poly_lem_134).1
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 ⟨_, ty.1.choose_spec⟩
  have ty' : SchemesCurvesNs588 v (o.pr x) 𝔱 (o.mat δ) := matrix_linear_eq_lem_10276 (Dvd.intro _ rfl) ty
  obtain ⟨I, τ₀, c₀⟩ := (inj T m v.V p G _).1 pt
  have matrix_linear_mem_lem_1776 := (val_eq_lem_326 G c₀).2
  have z0 : T.ev x (m.z (I 0)) ≠ 0 := fun z => by simp [z] at matrix_linear_mem_lem_1776
  have q : ∀ l, T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z l) = (T.ev x (m.z (I 0)))⁻¹ * T.ev x (m.z l) := fun l => (m.matrix_linear_mem_lem_1776 l _ x).trans (by simp)
  obtain ⟨τ, c⟩ := core_arithmetic_exists_of_val_lem_2 c₀ (t := (Units.mk0 _ z0)⁻¹) (by simp [matrix_linear_mem_lem_1776])
  obtain ⟨s, Φ, B, h⟩ := complexAnalyticDef_134 δ _ I τ ty' (polynomial_rings_exists_lem_664 _ x) (fun l => q l ▸ mul_mem (inv_mem (r _)) (r l)) c
  obtain ⟨w, W⟩ := matrix_linear_mem_lem_1216 T m v.V p G _ I τ c
  obtain ⟨j, f, coreArithmeticDef_1330, fd, linear_recurrence_eq_lem_96, h⟩ := h w W
  obtain ⟨k, H, H1, H2⟩ := (polynomial_rings_eq_lem_3516 rfl).2 j f coreArithmeticDef_1330 fd
  have artin_galois_mem_lem_526 : ∀ {σ}, v.ArtinGaloisNs1728 σ → IsCoeffExistsPred14 v.V 1 σ := fun F a h _ => by rw [pow_one]; exact F a h
  refine ⟨_, ⟨ty, fun h a b => tr h ⟨a, b⟩, fun σ F => (F.elim (fun F => f2 σ fun a h _ => F a h) fun F => f1 σ (artin_galois_mem_lem_526 F)).imp_right And.left,
    deriv_norm_integral_le_lem_2.1, absDef_436, ⟨fun σ y' u F n M j a => ?_, k, H, H1, polynomial_rings_exists_lem_664 _ x ▸ (H2 _ c.1).2 linear_recurrence_eq_lem_96, fun y un => ?_⟩, fun σ u π F => mvpolyPolyDef_182 σ u π (artin_galois_mem_lem_526 F)⟩,
    deriv_norm_integral_le_lem_2.2, (polynomial_rings_eq_lem_3516 rfl).1⟩
  · obtain ⟨u₀, n₀⟩ := (f2 σ fun a h _ => F a h).2.1
    obtain ⟨β, b, rfl, e⟩ := core_arithmetic_exists_lem_518 n₀ n
    have M0 := Nat.mul_pos three_pos (artin_galois_lt_of_prime_coprime_lem hp a)
    obtain ⟨g, g1, g2⟩ := artin_galois_exists_lem_82 is b
    refine ⟨β, b, ?_, (artin_galois_iff_of_prime_lem P i hp M0 (core_arithmetic_ne_zero_lem_468 n)).1 (matrix_linear_eq_lem_13402 P i (matrix_linear_mem_lem_992 P i β.1 ((rc _ j (core_arithmetic_ne_zero_lem_70.mul_left a)).2 _ ty' σ u₀ (fun a h _ => F a h) n₀))
      (matrix_eq_lem_1324 β.1 _ ▸ matrix_linear_eq_lem_7030 P i (matrix_eq_lem_450 (e _ (Nat.mul_pos M0 (pow_pos hp.pos j))))))⟩
    rw [← polynomial_rings_exists_lem_664 (Units.mk0 _ z0)⁻¹ x, ← o.eqv, ← polynomial_rings_exists_lem_664 s, B.pb.2, ← artin_galois_eq_lem_326 g2]
    exact artin_galois_ne_zero_lem_312 ((polynomial_rings_eq_lem_4404 _).2 ⟨1, by rw [one_smul]; exact c.1.smul g1⟩)
  · obtain ⟨z, rfl⟩ := o.im.1.ge un.choose_spec.1.1
    obtain ⟨t, a⟩ := (polynomial_rings_eq_lem_4404 z).1 ⟨_, un.choose_spec.1⟩
    rw [← polynomial_rings_exists_lem_664 t z] at un ⊢
    obtain ⟨g, g1, -, g2⟩ := fr s δ Φ _ I τ w _ ty' (polynomial_rings_exists_lem_664 _ x) (by rw [q, inv_mul_cancel₀ z0]) B W a fun g b =>
      h _ (by rw [← m.artin_galois_mem_lem_1256 coreArithmeticDef_1330 g b, T.matrix_linear_eq_lem_3452]; exact (H2 _ a).1 un)
    obtain ⟨γ, b, b'⟩ := (artin_galois_iff_lem_124 is).1 g1
    exact ⟨γ, b, by rwa [map_mul, b'] at g2⟩
end PureShimura.MatrixLinearNs832.Q
namespace PureShimura.MatrixLinearNs832.CoreArithmeticNs2062
open Matrix PureShimura.L PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832.Q MvPowerSeries
open PureShimura.MatrixLinearNs832.P hiding convex_measure_le_lem_54
open PureShimura.MatrixLinearNs806 (matrixMatrixDef_106 artin_galois_eq_lem_6518 matrix_eq_lem_450 matrixLinearDef_1564)
open PureShimura.CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4)
variable {D : PolynomialRingsNs280} {p d : ℕ} {V : ValuationSubring ℂ} {C : D.LinearRecurrenceNs6} {T : CombinatoricsGraphNs618} {o : ArtinGaloisNs300 T D} {m : T.MatrixLinearNs1644} {g : T.G} {s : ℂˣ} {x : T.X}
  {Φ : LinearRecurrenceNs94 T} {I : MatrixLinearNs1568 m} {τ : WittSubspaceNs304 T} {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ}
theorem sum_eq_lem_1036 {ℱ : ℕ → ℕ} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) {n R} {ι : Type} [Fintype ι] (e : Module.Basis ι ℂ (IsPolynomialRingsEqPred490 n ℂ)) (a : ∀ i j, PureShimuraBounds.PolynomialRingsNs410 R (e i j))
    (l : n ≤ R) (B : PureShimuraBounds.ContainsSpecialLinear R) : ∃ N : ι → Fin n → ℂ, (∀ i b, PureShimuraBounds.PolynomialRingsNs410 (ℱ R) (N i b)) ∧ ∀ (Δ : CoreArithmeticNs1920 n ℂ) a b, Δ a b = ∑ i, (Δ *ᵥ e i) a * N i b := by
  obtain ⟨N, -, h⟩ := sum_eq_lem_2018 e fun i j => PureShimuraBounds.M.bij_iff_lem (a i j)
  let ε := e.indexEquiv (Pi.basisFun ℂ (Fin n))
  refine ⟨N, fun i b => ε.symm_apply_apply i ▸ diffOnDiffProdDef.cont_measurable_matrix_eq_lem (E := of fun s t => e (ε.symm t) s) (E' := of fun t s => N (ε.symm t) s)
    (fun _ _ => a _ _) (mul_eq_one_comm.1 (Matrix.ext fun s t => ?_)) ((Fintype.card_fin n).trans_le l) B (ε i) b, h⟩
  rw [h 1 s t, Matrix.mul_apply, ← ε.symm.sum_comp]
  simp
theorem matrix_linear_prop_lem_832 {ℱ : ℕ → ℕ} {S : WittSubspaceNs1120} (diffOnDiffProdDef : PureShimuraBounds.PolynomialRingsNs712 ℱ) (m0 : MatrixLinearNs806.MatrixLinearNs14) (fn : IsZetaLseriesExistsPred2) (t1 : IsMatrixLinearEqPred1402) (core_arithmetic_eq_lem_1694 : ConvexMeasureNs1604.IsPolynomialRingsIffPred40) (convexMeasureDef_422 : IsFinrankEqPred26) (inj : AbsStruct34) (tan : IsMatrixLinearExistsPred460) (schemes_curves_eq_lem_2736 : IsIdealExistsPred8)
    (core_arithmetic_eq_lem_17476 : IsArtinGaloisExistsPred280) (mvpoly_poly_tot_deg_exists_lem_18 : CoreArithmeticNs1730) (norm_le_of_matrix_abs_lem_2 : IsSumExistsPred130) (core_arithmetic_eq_lem_20708 : IsPrimeValLtPred4) (core_arithmetic_eq_lem_4394 : IsValExistsPred60) (abs_ne_zero_of_mvpoly_poly_lem_6 : IsArtinGaloisEqPred1248) (matrix_linear_iff_lem_120 : matrixMatrixDef_282) (core_arithmetic_eq_lem_19620 : IsPrimeNePred12) (matrixDetMatrixDef_20 : PureShimuraBounds.M.CombinatoricsGraphNs484 ℱ S) (combinatorics_graph_eq_zero_of_mvpoly_poly_lem : PureShimuraBounds.M.IsPolySeparableInjExistsPred ℱ)
    (combinatoricsGraphDef_634 : PureShimuraBounds.M.PolynomialRingsNs1868 ℱ S) (tor : PureShimuraBounds.M.IsFinrankNcardAbsLePred8 ℱ) (matrix_linear_le_lem_842 : PureShimuraBounds.M.CombinatoricsGraphNs520 ℱ) (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : PureShimuraBounds.M.CombinatoricsGraphNs560 ℱ S) (matrixLinearDef_900 : PureShimuraBounds.M.IsCoprimeExistsPred16 ℱ S) (artin_galois_eq_lem_10258 : PureShimuraBounds.M.IsCoprimeExistsPred6 ℱ) (rc : PureShimuraBounds.M.IsMatrixLinearEqPred1168 ℱ S) : PureShimuraBounds.M.IsMatrixLinearEqPred2014 (PureShimuraBounds.IsCombinatoricsGraphLePred60 ℱ) S := by
  intro D C 𝔱 R one e₀ combinatoricsGraphDef_40
  have := diffOnDiffProdDef.complex_analytic_eq_lem_4 combinatoricsGraphDef_40.1.1
  obtain ⟨ρ, matrixLinearDef_666⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem D 𝔱 R one combinatoricsGraphDef_40
  obtain ⟨T, o, m, z₀⟩ := matrixDetMatrixDef_20.absDef_436 e₀ combinatoricsGraphDef_40.1 PureShimuraBounds.M.norm_abs_le_lem_8
  have is := z₀.is
  obtain ⟨x, polynomialRingsDef_452, xs, h1, h2⟩ := matrix_linear_exists_lem_64 diffOnDiffProdDef inj core_arithmetic_eq_lem_17476 mvpoly_poly_tot_deg_exists_lem_18 core_arithmetic_eq_lem_19620 combinatoricsGraphDef_634 tor matrixLinearDef_900 matrixLinearDef_666 z₀
  have r := xs.linear_recurrence_le_lem
  have ae : ∀ i b, PureShimuraBounds.PolynomialRingsNs410 (ℱ R) (ρ.e i b) := fun i b => matrixLinearDef_666.2.2.1 i (b, ())
  obtain ⟨N, coreArithmeticDef_1432, hN⟩ := sum_eq_lem_1036 diffOnDiffProdDef ρ.e ae z₀.sd.2.1.1 z₀.sd.1
  refine PureShimuraBounds.M.core_arithmetic_eq_of_prime_lem_18 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 h2 (PureShimuraBounds.M.core_arithmetic_eq_lem_14050 (rc D C 𝔱 R one e₀ combinatoricsGraphDef_40).2 (artin_galois_eq_lem_10258 D 𝔱 R one combinatoricsGraphDef_40))) (PureShimuraBounds.M.prime_eq_lem_160 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 h1 (PureShimuraBounds.M.matrix_linear_eq_lem_9710 PureShimuraBounds.M.artin_galois_exists_lem_128
    (matrix_linear_eq_lem_3750 diffOnDiffProdDef matrix_linear_le_lem_842 linear_recurrence_eq_zero_of_submodule_matrix_lem_4 z₀.up xs (polynomialRingsDef_452 ▸ (matrix_linear_iff_lem_120 D _ 𝔱 one.1).1) (polynomialRingsDef_452 ▸ PureShimuraBounds.M.matrix_le_lem_198 combinatoricsGraphDef_40.2.2.1)).1)) (PureShimuraBounds.M.matrix_linear_eq_lem_9710 (matrixLinearDef_900 D C 3 T o m _ z₀).2.1
      (PureShimuraBounds.M.matrix_linear_eq_lem_5476 fun i => PureShimuraBounds.M.matrix_linear_eq_lem_5476 fun b => PureShimuraBounds.M.matrix_linear_eq_lem_9710 (PureShimuraBounds.M.matrix_linear_mem_lem_848 (ae i b)) (PureShimuraBounds.M.matrix_linear_mem_lem_848 (coreArithmeticDef_1432 i b))))))) ?_
  rintro p v hp ⟨⟨⟨δ, ty, matrix_linear_le_of_matrix_lem_2, measurableDef_2⟩, rc, artin_galois_eq_lem_10258⟩, ⟨⟨G, cp, pt⟩, core_arithmetic_ne_zero_lem_70, fx⟩, matrixLinearDef_900, IsIdealIffPred14⟩ σ u π F n hπ a b
  obtain ⟨I, τ, c⟩ := (inj T m v.V p G x).1 pt
  have z0 := v.V.valuation.ne_zero_iff.1 ((val_eq_lem_326 G c).2 ▸ one_ne_zero)
  obtain ⟨τ, c⟩ := core_arithmetic_exists_of_val_lem_2 c (t := (Units.mk0 _ z0)⁻¹) (by simp [(val_eq_lem_326 G c).2])
  obtain ⟨s, Φ, B⟩ := matrix_linear_le_of_matrix_lem_2 _ I τ c fun i => (schemes_curves_eq_lem_1672 _ x i).symm.subst (motive := (· ∈ AlgebraicNumbers)) (mul_mem (inv_mem (r _)) (r i))
  have z : T.ev ((Units.mk0 _ z0)⁻¹ • x) (m.z (I 0)) = 1 := (schemes_curves_eq_lem_1672 _ x _).trans (inv_mul_cancel₀ z0)
  have fx' := fun σ F => (fx σ F).2.2.2 _ _ (polynomial_rings_exists_lem_664 _ x) z
  have h_eq_hyp_2506 := (polynomial_rings_exists_lem_664 (Units.mk0 _ z0)⁻¹ x).trans polynomialRingsDef_452
  generalize (Units.mk0 _ z0)⁻¹ • x = y at *
  have u1 : ∀ σ u, IsCoeffExistsPred14 v.V 1 σ → C.SchemesCurvesNs244 σ D.y₀ D.y₀ u → ∀ M : ℕ, M.Coprime p → MatrixLinearNs774 M (u M) 1 := fun σ u F n M k =>
    matrix_eq_lem_450 (coprime_eq_lem_40 k (by simpa only [matrix_eq_lem_350, pow_zero, mul_one] using ((rc M 0 k).1 σ u F n).1))
  obtain ⟨w, tg, mkPlacedTensor⟩ := tan D 𝔱 ρ C 3 T o m one three_pos dvd_rfl is y h_eq_hyp_2506
  obtain ⟨P, coeffDef_30, eg⟩ := norm_le_of_matrix_abs_lem_2 T m v.V p G y I τ w c z tg
  obtain ⟨s₁, l, e₁, -, f₁, d₁, cm⟩ := mkPlacedTensor δ ty.2.1
  obtain rfl : s = s₁ := mul_inv_eq_one.1 (artin_galois_le_lem_368 (m := m) (x := y) fun i => by rw [mul_smul, inv_smul_eq_iff.2 f₁.symm, B.pb.2])
  obtain ⟨i, hδ⟩ := ty.1
  obtain ⟨u', wf, -⟩ := (m0 D (matrixLinearDef_1564 C) σ _ _ u n).1
  obtain ⟨d, θ, W, k, hθ, scheme_eq_lem_284, q⟩ := artin_galois_eq_lem_10258 u u' (2 * i + 1) wf (prod_mem_lem_382 t1 one.1 n)
  obtain ⟨θ, rfl⟩ := (o.inj.2 θ).2 ⟨d, hθ⟩
  obtain ⟨s', l', e₂, -, f₂, d₂, -⟩ := mkPlacedTensor θ scheme_eq_lem_284
  have al := (combinatorics_graph_mem_lem_252 G c B.matrix_linear_eq_lem_3254.2 z f₂).2
  obtain ⟨Θ, pb⟩ := (convexMeasureDef_422 T).2.2 s' θ al
  obtain ⟨A₁, -, L₁, -, j₁⟩ := matrixLinearDef_900 1 0 (Nat.coprime_one_left p)
  obtain ⟨A, iA, L, -⟩ := matrixLinearDef_900 _ 0 (k.pow_left 2)
  have E := measurableDef_2 _ 0 A (k.pow_left 2) iA L
  have le := fun η h => (j₁ d η A k h iA).trans (Subgroup.comap_mono L₁.2.1)
  have iso := core_arithmetic_eq_lem_1694 T m m v.V p θ A A o.can.1 G G L.2.1 L.2.1 E E (le θ hθ) (fun a r => by simpa using le θ⁻¹ (combinatorics_graph_eq_lem_2714 hθ) r)
    fun x => iff_of_true (matrix_linear_exists_lem_198 cp _) (matrix_linear_exists_lem_198 cp _)
  have polynomial_rings_eq_lem_4404 := (schemes_curves_eq_lem_2736 T m v.V p G A L.1 L.2.1 E).1 y I τ c
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have finrankDef_12 := core_arithmetic_eq_lem_4394 T m v.V p G s δ Φ y I τ A π s' θ Θ σ B (witt_subspace_eq_lem_6 fn core_arithmetic_eq_lem_20708 abs_ne_zero_of_mvpoly_poly_lem_6 is G B z fun σ F => ⟨fx' σ F,
      (fx σ F).2.1.imp fun u n => by rw [polynomialRingsDef_452] at n; exact ⟨h_eq_hyp_2506.symm ▸ n, u1 σ u F n⟩⟩) z (by
      have := congrArg det (eg s δ Φ _ B.pb.1 B.pb.2 (d₁ Φ B.pb.1))
      rw [det_mul, det_mul, mul_comm, mul_right_inj' coeffDef_30, det_diagonal] at this
      rw [det_smul, this, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib, map_prod]
      refine Finset.prod_eq_one fun j _ => ?_
      rw [map_mul, ty.2.2.2 _ 1 _ (ρ.e.ne_zero _) (by simpa using mvpoly_poly_weighted_homog_le_lem_2 ρ (ρ.J _, 0)) (e₁ _), zpow_one, ← map_mul, inv_mul_cancel₀ p0, map_one])
    L.1 (le_inf L.2.1 (le θ hθ)) polynomial_rings_eq_lem_4404 hπ pb f₂ (fun j => polynomial_rings_eq_lem_4404 _ (by
      obtain ⟨j', t⟩ := matrix_linear_eq_of_zmod_lem_140 ((iso.2 y).2 c.1)
      have := (v.V.valuation_le_one_iff _).2 (c.1.1 j')
      rw [← f₂, schemes_curves_eq_lem_1672, map_mul, t, mul_one, v.V.valuation_le_one_iff] at this
      refine m.val_exists_lem_148.2 ⟨submodule_matrix_exists_lem_4 (le θ hθ) (core_arithmetic_eq_lem_25726 pb (m.core_arithmetic_mem_lem_118 j)), (m.val_exists_lem_148 (A := ⊥)).1 ?_ |>.2⟩
      rw [combinatorics_graph_eq_lem_604 pb al]
      exact mul_mem (m.artin_galois_le_lem_568 bot_le (m.matrix_linear_mem_lem_932 this)) ((iso.1 _).1 (by rw [artin_galois_eq_lem_12]; exact m.artin_galois_le_lem_568 bot_le (m.core_arithmetic_mem_lem_880 _ j)))))
    F (fx' σ F).1 fun a r => matrix_linear_eq_of_matrix_lem_4 fn m0 is hp v core_arithmetic_ne_zero_lem_70 (fx' σ F) (h_eq_hyp_2506.symm ▸ n) (u1 σ u F n) hδ hθ k (cm θ scheme_eq_lem_284) f₂ q ⟨L.2.1 r, le θ hθ r⟩
  have matrix_linear_le_lem_2338 : ∀ {X : CoreArithmeticNs1920 D.n ℂ}, AbelianHeightsNs490 v 1 X → ∀ a b, v.V.valuation (X a b) < 1 := by
    rintro _ ⟨X, t, rfl⟩ a b
    exact (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le (by rw [pow_one]; exact v.lt) ((v.V.valuation_le_one_iff _).2 (matrix_linear_iff_lem_822.1 t a b)))
  rw [hN (_ - _) a b, ← inv_div (σ π)]
  refine v.V.valuation.map_sum_lt one_ne_zero fun j _ => (map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le
    (fin ρ (g := coeff_deg_sum_mem_lem (o.mat θ)) (g' := coeff_deg_sum_mem_lem (o.mat θ⁻¹)) (fun i a => (IsIdealIffPred14 i a).1) (matrix_linear_le_lem_2338 ?_) (artin_galois_eq_lem_9362 (Rat.castHom ℂ) hθ.2.1.1) (by rw [← matrix_eq_lem_2252, combinatorics_graph_eq_lem_3890, matrix_mem_lem_142])
      (fun _ => submodule_eq_lem_62 scheme_eq_lem_284 (ρ.tor _)) e₂ (fun j => val_lt_of_det_lem coeffDef_30 (eg s' θ Θ _ pb f₂ (d₂ Θ pb)) finrankDef_12 (j.cast o.can.2.symm)) ?_ (fun x t k a => ?_) j a)
    ((v.V.valuation_le_one_iff _).2 (IsIdealIffPred14 j b).2))
  · have t : o.mat θ - matrixMatrixDef_106 (u (p ^ (2 * i + 1))) = (p : ℚ) • (((p ^ (2 * i) : ℕ) : ℚ) / d) • matrixMatrixDef_106 W := by
      rw [(eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 hθ.1.ne')).2 q, smul_smul, smul_smul]; congr 1; push_cast; ring
    refine ((matrix_linear_eq_lem_7130 (show MatrixLinearNs774 (p ^ 1) (u p) (u (p ^ (2 * i + 1))) by
      rw [pow_one]; exact core_arithmetic_ne_zero_lem_468 n p _ (pow_pos hp.pos _) (dvd_pow_self p (2 * i).succ_ne_zero))).add
      (AbelianHeightsNs490.mvpoly_poly_eq_lem_14 ⟨_, mvpolyPolyIdealDef_138 (polynomial_rings_eventually_lem_74 hp k _) (core_arithmetic_eq_zero_lem_70 W), ((congrArg coeff_deg_sum_mem_lem t).trans (matrix_eq_lem_1030 _ _)).trans (by rw [pow_one]; rfl)⟩)).convexMeasureDef_16 ?_
    rw [matrix_eq_lem_2004]; abel
  · refine (pow_eq_one_iff_of_nonneg zero_le (Nat.sub_ne_zero_of_lt hp.one_lt)).1 ?_
    rw [← map_pow, div_pow, ← map_pow, hπ, map_neg, map_natCast, div_self (neg_ne_zero.2 p0), map_one]
  · obtain ⟨w, r, e⟩ := ((rc 1 1 (Nat.coprime_one_left p)).1 σ u F n).2 x t k a
    rw [matrix_eq_lem_2004, matrix_mem_lem_142, one_mul, pow_one, pow_one] at e
    exact (congrArg _ e).trans_lt ((map_mul _ _ _).trans_lt (mul_lt_one_of_lt_of_le v.lt ((v.V.valuation_le_one_iff _).2 r)))
end PureShimura.MatrixLinearNs832.CoreArithmeticNs2062
