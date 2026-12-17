import Proofs.MvPolynomial.MvpolyMatrixDet28
import Proofs.Matrix.MatrixComplexAnalytic9

set_option autoImplicit false

open Filter Topology
open scoped ContDiff ComplexOrder

namespace aux_sym_7646.aux_sym_8701

theorem aux_lem_7897 : AuxStruct87 → auxDef_10606 := by
  rintro o n N d a J _ θ ha ⟨m, 𝒢, Z, Y', ε, Γ, π, Ω, K, hθ⟩ k U G F y hy v h0
  have aux_sym_2124 := o.aux_sym_9640
  have fl := o.aux_sym_2679
  have h := fun t (ht : t ∈ U) => hθ (G t) (by
    obtain ⟨Z', ε', p⟩ := o.aux_sym_9015 n N _ d a 0 J _ _ F t ht
    obtain ⟨e, γ, -, c⟩ := F.canonical
    obtain ⟨Γ', q, -⟩ := o.aux_sym_6754 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pr : ∀ t ∈ U, AuxNs244 d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  obtain ⟨b, ι, fr, hθ⟩ := (h y hy).2.2 _ rfl
  obtain ⟨μ, hμ⟩ := (aux_sym_2124.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy v).1
  have aux_sym_3836 := (h y hy).2.1
  have z : auxDef_10385 b ((K (G y)).aux_sym_1211 (μ ∘ π (G y))) = 0 := Matrix.ext fun i j => by
    have h2 := (smul_eq_zero.1 ((hθ _ μ hμ).symm.trans h0)).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 i.pos))))
    exact congrArg (fun u : EuclideanSpace ℂ _ => u (i, j)) ((map_eq_zero_iff ι ι.injective).1 h2)
  have hm : complexEventuallyNhdsDef_14 (Z (G y)) μ := fun x => by
    obtain ⟨c, _, hc, hx, -⟩ := ((aux_sym_2124.1 n N d J (G y) _ _ _ (pr y hy)).2.2 μ hμ).1 x
    obtain ⟨p, hp⟩ := ((pr y hy).aux_sym_5811 c).1 hc x hx
    obtain ⟨Y, hY⟩ := hμ.2.1 c p x hc hp
    have aux_sym_5495 := (pr y hy).metric c p x hc hp
    refine ⟨c, -aux_decl_538 p Y, aux_sym_3103 p, fun z => -(aux_sym_6129 (p z) (Y z) / aux_sym_6129 (p z) (p z)), hμ.2.2 c p Y x hY, ?_, ?_⟩
    · filter_upwards [(fl n N p Y _ hp.2.self_of_nhds.1).2.2.1, aux_sym_5495] with z h1 h2
      rwa [h2]
    · filter_upwards [hp.2, aux_sym_5495, hY.2.2.1.eventually_analyticAt] with z h1 h2 h3
      refine ⟨ContDiffAt.neg ?_, fun l => ?_⟩
      · simp only [div_eq_mul_inv]
        exact (AuxNs4118.aux_sym_5121 h1.1.1 h3).mul ((AuxNs4118.aux_sym_5121 h1.1.1 h1.1.1).inv fun e => h1.2.1.1 (dotProduct_star_self_eq_zero.1 e))
      · rw [AuxNs4118.aux_lem_24334, ((fl n N p Y z h1.1).2.2.2.2.2.2.1 h3).1 l, h2]
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have nz : ∀ x, Ω (G y) x ≠ 0 := fun x e => (aux_sym_3836.aux_sym_3187.2 (π (G y) x)).1 (by rw [← aux_sym_3836.pow, e, zero_pow ha.ne'])
  obtain ⟨w, f, hw⟩ := o.AuxNs5389 n a _ _ _ _ _ aux_sym_3836 μ (o.AuxNs800 n _ 𝒢 _ (K (G y)) _ b fr (μ ∘ π (G y)) (Ω (G y)) aux_sym_3836.top nz z
    (((o.aux_sym_10278 n a _ _ _ _ _ aux_sym_3836).2.2.2.2.1 μ).2.2 hm))
  exact o.AuxNs2539 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy _ μ w f hμ hw

end aux_sym_7646.aux_sym_8701
