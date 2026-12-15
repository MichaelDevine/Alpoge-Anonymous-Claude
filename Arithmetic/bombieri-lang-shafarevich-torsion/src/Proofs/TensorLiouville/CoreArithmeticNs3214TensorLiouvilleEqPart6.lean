import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouville126

set_option autoImplicit false

open Filter Topology
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem TensorLiouvilleNs134.tensor_liouville_eq_lem_436 {n N : ℕ} {p Y : E n → E N} {z : E n} (hp : AnalyticAt ℂ p z) (hY : AnalyticAt ℂ Y z) : ContDiffAt ℝ ∞ (fun z => tensorLiouvilleDef_126 (p z) (Y z)) z :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => Complex.conjCLE (p z i) * Y z i) fun i _ => (Complex.conjCLE.contDiff.contDiffAt.comp z (contDiffAt_pi.1 (hp.contDiffAt.restrict_scalars ℝ) i)).mul
    (contDiffAt_pi.1 (hY.contDiffAt.restrict_scalars ℝ) i)

theorem TensorLiouvilleNs134.deriv_eq_lem_656 {n : ℕ} (l : Fin n) (f : E n → ℂ) (z : E n) : polynomialRingsDef_2 l (fun z => -f z) z = -polynomialRingsDef_2 l f z := by
  simp only [polynomialRingsDef_2, fderiv_fun_neg, neg_apply, smul_eq_mul]
  ring

theorem tensor_liouville_mem_lem_2 : IsConvexMeasureEqPred44 → IsDerivSumIffPred2 → IsTensorLiouvilleExistsPred68 → IsTensorLiouvilleExistsPred46 → IsIdealExistsPred6 → matrixLinearDef_1530 → IsTensorLiouvilleEqPred42 := by
  rintro core_arithmetic_prop_lem_698 fl combinatorics_graph_eq_lem_5482 polynomial_rings_eq_lem_1228 core_arithmetic_eq_lem_17194 cf n N d J _ θ ⟨m, Γ, Z, ε, K, h⟩ k U G F y hy v h0
  have pr : ∀ t ∈ U, MatrixLinearNs80 d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h _ (combinatorics_graph_eq_lem_5482 n N k d 1 0 J U G F t ht)).1
  obtain ⟨b, ι, fr, hθ⟩ := (h _ (combinatorics_graph_eq_lem_5482 n N k d 1 0 J U G F y hy)).2 _ rfl
  obtain ⟨μ, hμ⟩ := (polynomial_rings_eq_lem_1228.2 n N k d 1 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy v).1
  obtain ⟨e, γ, -, hγ⟩ := F.canonical
  obtain ⟨Ω, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := core_arithmetic_eq_lem_17194 n N d e J (G y) _ _ (γ y) (pr y hy) (hγ y hy)
  have z : matrixLinearDef_1188 b ((K (G y)).sumDef_80 μ) = 0 := Matrix.ext fun i j => by
    have h2 := (smul_eq_zero.1 ((hθ _ μ hμ).symm.trans h0)).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 i.pos))))
    exact congrArg (fun u : EuclideanSpace ℂ _ => u (i, j)) ((map_eq_zero_iff ι ι.injective).1 h2)
  obtain ⟨w, f, hw⟩ := core_arithmetic_prop_lem_698 n _ Γ _ (K (G y)) _ b fr μ Ω matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 z fun x => by
    obtain ⟨c, _, hc, hx, -⟩ := ((polynomial_rings_eq_lem_1228.1 n N d J (G y) _ _ _ (pr y hy)).2.2 μ hμ).1 x
    obtain ⟨p, hp⟩ := ((pr y hy).artin_galois_prop_lem_1672 c).1 hc x hx
    obtain ⟨Y, hY⟩ := hμ.2.1 c p x hc hp
    have polynomial_rings_mem_lem_312 := (pr y hy).metric c p x hc hp
    refine ⟨c, -tensorLiouvilleDef_46 p Y, tensorLiouvilleDef_76 p, fun z => -(tensorLiouvilleDef_126 (p z) (Y z) / tensorLiouvilleDef_126 (p z) (p z)), hμ.2.2 c p Y x hY, ?_, ?_⟩
    · filter_upwards [(fl n N p Y _ hp.2.self_of_nhds.1).2.2.1, polynomial_rings_mem_lem_312] with z h1 h2
      rwa [h2]
    · filter_upwards [hp.2, polynomial_rings_mem_lem_312, hY.2.2.1.eventually_analyticAt] with z h1 h2 h3
      refine ⟨ContDiffAt.neg ?_, fun l => ?_⟩
      · simp only [div_eq_mul_inv]
        exact (TensorLiouvilleNs134.tensor_liouville_eq_lem_436 h1.1.1 h3).mul ((TensorLiouvilleNs134.tensor_liouville_eq_lem_436 h1.1.1 h1.1.1).inv fun e => h1.2.1.1 (dotProduct_star_self_eq_zero.1 e))
      · rw [TensorLiouvilleNs134.deriv_eq_lem_656, ((fl n N p Y z h1.1).2.2.2.2.2.2.1 h3).1 l, h2]
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  exact cf n N k d 1 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy _ μ w f hμ hw

end ProjectiveVarieties.CoreArithmeticNs3214
