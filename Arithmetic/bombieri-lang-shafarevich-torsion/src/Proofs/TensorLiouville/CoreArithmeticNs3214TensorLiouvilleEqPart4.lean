import Proofs.TensorLiouville.CoreArithmeticNs3214Det6
import Proofs.TensorLiouville.CoreArithmeticNs3214TensorLiouvilleEqPart6

set_option autoImplicit false

open Filter Topology
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem tensor_liouville_eq_lem_232 : TensorLiouvilleStruct12 → IsTensorLiouvilleEqPred64 := by
  rintro o n N d a J _ θ ha ⟨m, 𝒢, Z, Y', ε, Γ, π, Ω, K, hθ⟩ k U G F y hy v h0
  have polynomial_rings_eq_lem_1228 := o.MatrixLinearNs2568
  have fl := o.MatrixLinearNs766
  have h := fun t (ht : t ∈ U) => hθ (G t) (by
    obtain ⟨Z', ε', p⟩ := o.PolynomialRingsNs1896 n N _ d a 0 J _ _ F t ht
    obtain ⟨e, γ, -, c⟩ := F.canonical
    obtain ⟨Γ', q, -⟩ := o.MatrixLinearNs1718 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pr : ∀ t ∈ U, MatrixLinearNs80 d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  obtain ⟨b, ι, fr, hθ⟩ := (h y hy).2.2 _ rfl
  obtain ⟨μ, hμ⟩ := (polynomial_rings_eq_lem_1228.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy v).1
  have IsNormLePred22 := (h y hy).2.1
  have z : matrixLinearDef_1188 b ((K (G y)).sumDef_80 (μ ∘ π (G y))) = 0 := Matrix.ext fun i j => by
    have h2 := (smul_eq_zero.1 ((hθ _ μ hμ).symm.trans h0)).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 i.pos))))
    exact congrArg (fun u : EuclideanSpace ℂ _ => u (i, j)) ((map_eq_zero_iff ι ι.injective).1 h2)
  have hm : IsSumEventuallyPred10 (Z (G y)) μ := fun x => by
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
  have nz : ∀ x, Ω (G y) x ≠ 0 := fun x e => (IsNormLePred22.idealMatrixDetDef.2 (π (G y) x)).1 (by rw [← IsNormLePred22.pow, e, zero_pow ha.ne'])
  obtain ⟨w, f, hw⟩ := o.CoreArithmeticNs3146 n a _ _ _ _ _ IsNormLePred22 μ (o.ConvexMeasureNs174 n _ 𝒢 _ (K (G y)) _ b fr (μ ∘ π (G y)) (Ω (G y)) IsNormLePred22.top nz z
    (((o.CoreArithmeticNs3740 n a _ _ _ _ _ IsNormLePred22).2.2.2.2.1 μ).2.2 hm))
  exact o.PolynomialRingsNs804 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy _ μ w f hμ hw

end ProjectiveVarieties.CoreArithmeticNs3214
