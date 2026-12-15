import Proofs.PolynomialRings.MatrixLinearNs2350MvpolyPolyTot
import Proofs.MatrixLinear.MatrixLinearNs2350AbsExistsMvpoly
import Proofs.PolynomialRings.MixedShimuraBoundsMatrixLinear486
import Proofs.CoreArithmetic.ConvexMeasureNs386Surj24
import Proofs.MatrixLinear.PolynomialRingsNs8MatrixLinearNs1060
import Proofs.PolynomialRings.MatrixLinearNs746MatrixLinearLe
import Proofs.PolynomialRings.KArtinGaloisNs2186

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimuraBounds.MatrixLinearNs2350
open Matrix PureShimura MixedShimura MixedShimura.CoreArithmeticNs3622 MixedShimura.ConvexMeasureNs386 Set Filter MvPolynomial
open CoreArithmeticNs1418 (PolynomialRingsNs232)
theorem abs_eq_lem_888 (n δ : ℕ) : {χ : IsPolynomialRingsEqPred490 n ℚ | AbelianHeightsNs252 δ χ}.Finite := Finite.pi' fun _ => (((finite_Icc (-δ : ℤ) δ).prod (finite_le_nat δ)).preimage
  (f := fun q : ℚ => (q.num, q.den)) fun _ _ _ _ e => Rat.ext (congrArg Prod.fst e) (congrArg Prod.snd e)).subset
    fun q (u : q.num.natAbs ≤ δ ∧ q.den ≤ δ) => ⟨⟨show _ ≤ q.num by omega, show q.num ≤ _ by omega⟩, u.2⟩
theorem core_arithmetic_eq_lem_5626 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct38) (d : IsAbsIffPred12) (t : IsComplexAnalyticExistsPred34) (lc : IsCompactClosedAbsExistsPred) (matrixLinearDef_510 : MatrixLinearNs1186) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (ch : IsSubmoduleExistsPred64) (deriv_norm_integral_le_lem_2 : MvpolyPolyStruct118) (fx : ArtinGaloisStruct624) (im : IsNormAbsSumExistsPred2)
    (he : PureShimuraBounds.K.IsMvpolyPolySubmoduleExistsPred20) : IsMonoExistsPred2 := fun n D μ₀ h₀ g r B 𝔲 e M κ _ θ Γ lm gp => by
  obtain ⟨M0, LinearRecurrenceNs110, ⟨c, h_step_hyp_5426, tac_step_4⟩, h_step_hyp_7054, b⟩ := lm.core_arithmetic_eq_of_matrix_lem_476
  obtain ⟨𝒯, finrankDef_12⟩ := lm.mod
  obtain ⟨B₀, k₀, χ₀, E, K⟩ := PolynomialRingsNs8.sum_eq_lem_20 y.cone ch artinGaloisDef_260 h₀
  have top : IsAbsExistsPred6 D μ₀ ⊤ = matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := Set.ext fun μ => and_iff_left (PureShimura.L.matrix_linear_mem_of_submodule_lem_112.2 fun _ => trivial)
  obtain ⟨ad, -, primeSpectrumIdealPrimeSpectrumDef_10⟩ := (matrixLinearDef_510 n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have norm_sum_eq_lem_28 : ArtinGaloisNs1668 (e.IsSubmoduleAbsExistsPred58 ⊤) (e.σ μ₀) := ⟨ad.1.matrix_linear_prop_lem_2132 a.l, PureShimura.L.abelian_heights_eq_lem_404 ad.2⟩
  obtain ⟨G, Φ, π, artinGaloisDef_1108⟩ := polynomial_rings_eq_lem_2166 a y d t lc (surjDef_24 a).core_arithmetic_eq_lem_9840 M0 LinearRecurrenceNs110 norm_sum_eq_lem_28
  have schemesCurvesDef_666 := (lm.alg _ _ norm_sum_eq_lem_28).1
  rw [primeSpectrumIdealPrimeSpectrumDef_10, top] at artinGaloisDef_1108 schemesCurvesDef_666
  have X := fun μ m => artinGaloisDef_1108.im.2 ⟨μ, m, rfl⟩
  have sp : ∀ δ, ∀ᶠ c in atTop, ∀ F ∈ formsLe D.IsWittSubspaceLePred2 μ₀ Γ δ, ∀ p ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, F p ≠ 0 → ∃ P, PolynomialRingsNs232 univ c P ∧
      eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ (e.σ p)) P ≠ 0 ∧ ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, F μ = 0 → eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ (e.σ μ)) P = 0 := fun δ =>
    ((eventually_all_finite (finite_le_nat δ)).2 fun k _ => (abs_eq_lem_888 n δ).toFinset.powerset.eventually_all.2 fun s _ =>
      sum_exists_lem_312 artinGaloisDef_260 fx im h₀ e a y deriv_norm_integral_le_lem_2 gp tac_step_4 b k s artinGaloisDef_1108 (fun R => ⟨_, fun σ μ ν _ _ N u v w => (he ℂ σ μ ν (R + 65536) N le_add_self (le_add_right u)
        (le_add_right v) fun i j => le_add_right (w i j)).1⟩) (surjDef_24 a) M0 finrankDef_12 schemesCurvesDef_666).mono fun c u F ⟨k, l, s, f, f1, f2⟩ p m z =>
      let ⟨F', v⟩ := K.ex p m
      (u k l s (Finset.mem_powerset.2 fun χ o => (Finite.mem_toFinset _).2 (f1 χ o).1) f (fun χ o => ⟨(f1 χ o).2.1.1, (f1 χ o).2.1.2,
        (f1 χ o).2.1.3, (f1 χ o).2.1.4, (f1 χ o).2.1.5⟩) p F' v (mt (f2 p F' v).2 z)).imp fun P w => ⟨w.1, w.2.1, fun μ m z =>
          let ⟨F', v⟩ := K.ex μ m; w.2.2 μ F' v ((f2 μ F' v).1 z)⟩
  obtain ⟨T₀, s₀, z₀⟩ := schemesCurvesDef_666.1
  choose k Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun f : T₀ => s₀ f.2
  obtain ⟨T, q⟩ := abs_exists_of_mvpoly_poly_lem_6 Q
  have core_arithmetic_eq_zero_lem_70 : ∀ {c P}, PolynomialRingsNs232 univ c P → ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ z ∈ abelian_heights_le_lem_94 M {e.σ μ},
      (eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ z) P = 0 ↔ eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ (e.σ μ)) P = 0) := fun ⟨⟨_, _, h⟩, h'⟩ μ m z u =>
    OptimalSubvarieties.convex_measure_eq_zero_lem_1000 ⟨_, _, h, h', rfl⟩ (complex_analytic_prop_lem_50 y (a.b.val_fld_5832 g r M c h_step_hyp_5426 tac_step_4) b (X μ m) u).1
  choose N h using fun δ => eventually_atTop.1 (((sp δ).and (T.eventually_all.2 fun j _ => eventually_ge_atTop (k j))).and
    (matrix_eq_lem_724 K gp.1 (Θ := fun μ => artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ (e.σ μ)) (fun i => ⟨_, ((MatrixLinearNs746.polynomial_rings_eq_lem_3322 artinGaloisDef_260 h₀ e a y M i.1).mul
      (MatrixLinearNs746.polynomial_rings_eq_lem_4012 artinGaloisDef_260 h₀ e a y (b.artin_galois_prop_lem_1672 i.2))).computable_eq_lem_4 artinGaloisDef_260 h₀⟩) (fun μ m => finrankDef_12.ne _ (X μ m)) (fun γ u μ m => (complex_analytic_prop_lem_50 y (a.b.val_fld_5832 g r M c h_step_hyp_5426 tac_step_4) b (X μ m)
        ((gp.2.2 μ m _ (matrix_linear_mem_lem_1144 (F := 0) (gp.1.1 γ u) m).1).1.2 ⟨γ, u, 0, zero_mem _, by rw [PureShimura.L.sum_eq_zero_lem_176, add_zero, mul_one]⟩)).1)
          (H := AbelianHeightsNs252) (fun _ => eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)) (fun c F u p m z => (sp c).exists.elim fun _ v => (v F u p m z).imp fun _ => And.right) δ))
  refine ⟨partialSups N, (partialSups N).monotone, fun δ => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := h δ _ (le_partialSups N δ)
  refine ⟨fun V ⟨S, s, w⟩ => ?_, fun Z ⟨𝒢, s, w⟩ => ⟨{F ∈ formsLe D.IsWittSubspaceLePred2 μ₀ Γ _ | ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ ∈ Z → F μ = 0}, fun _ u => u.1,
    Set.ext fun p => and_congr_right fun m => ⟨fun u F v => v.2 p m u, fun u => w.ge ⟨X p m, fun P v => by_contra fun z =>
      let ⟨F, i, j, l⟩ := h3 P (s P v) p m z; j (u F ⟨i, fun μ m o => l μ m ((w.le o).2 P v)⟩)⟩⟩⟩⟩
  have o := fun z (u : z ∈ abelian_heights_le_lem_94 M (e.σ '' V)) => z₀.le (matrix_linear_subset_lem_24 (image_mono fun μ m => (w.le m).1) u)
  refine ⟨{P | PolynomialRingsNs232 univ _ P ∧ ∀ z ∈ abelian_heights_le_lem_94 M (e.σ '' V), eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ z) P = 0}, fun _ u => u.1, Set.ext fun z =>
    ⟨fun u => ⟨(o z u).1, fun P v => v.2 z u⟩, fun ⟨m, u⟩ => ?_⟩⟩
  obtain ⟨γ, i, β, j, _, ⟨p, m', rfl⟩, l⟩ := z₀.ge ⟨m, fun f v => by_contra fun x =>
    let ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := q _ ⟨f, v⟩ ((congrFun (matrix_linear_ne_zero_lem_334 ⟨f, v⟩) z).symm.trans_ne x)
    core_arithmetic_eq_lem_9840 (u _ ⟨⟨⟨_, h2 j mvpolyPolyDef_950, witt_subspace_eq_lem_336 j⟩, core_arithmetic_exists_lem_182 j⟩, fun z v => (congrFun (matrix_linear_ne_zero_lem_334 j) z).symm.trans ((o z v).2 _ j.2)⟩)⟩
  refine ⟨γ, i, β, j, _, ⟨p, w.ge ⟨m', fun F v => by_contra fun x => ?_⟩, rfl⟩, l⟩
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h1 F (s v) p m' x
  refine p2 ((core_arithmetic_eq_zero_lem_70 p1 p m' z ⟨γ, i, β, j, _, rfl, l⟩).1 (u P ⟨p1, ?_⟩))
  rintro z ⟨γ, i, β, j, _, ⟨μ, m, rfl⟩, l⟩
  exact (core_arithmetic_eq_zero_lem_70 p1 μ (w.le m).1 z ⟨γ, i, β, j, _, rfl, l⟩).2 (core_arithmetic_ne_zero_lem_70 μ (w.le m).1 ((w.le m).2 F v))
end MixedShimuraBounds.MatrixLinearNs2350
