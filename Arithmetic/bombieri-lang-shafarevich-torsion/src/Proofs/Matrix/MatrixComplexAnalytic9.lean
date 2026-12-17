import Proofs.MvPolynomial.MvpolyMatrixDet30

set_option autoImplicit false

open Filter Topology
open scoped ContDiff ComplexOrder

namespace aux_sym_7646.aux_sym_8701

theorem AuxNs4118.aux_sym_5121 {n N : ℕ} {p Y : E n → E N} {z : E n} (hp : AnalyticAt ℂ p z) (hY : AnalyticAt ℂ Y z) : ContDiffAt ℝ ∞ (fun z => aux_sym_6129 (p z) (Y z)) z :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => Complex.conjCLE (p z i) * Y z i) fun i _ => (Complex.conjCLE.contDiff.contDiffAt.comp z (contDiffAt_pi.1 (hp.contDiffAt.restrict_scalars ℝ) i)).mul
    (contDiffAt_pi.1 (hY.contDiffAt.restrict_scalars ℝ) i)

theorem AuxNs4118.aux_lem_24334 {n : ℕ} (l : Fin n) (f : E n → ℂ) (z : E n) : aux_decl_11 l (fun z => -f z) z = -aux_decl_11 l f z := by
  simp only [aux_decl_11, fderiv_fun_neg, neg_apply, smul_eq_mul]
  ring

theorem aux_lem_3461 : complexEventuallyNhdsDef_10 → complexAnalyticDerivDef_6 → auxDef_13457 → complexAnalyticDerivDef_12 → idealComplexDef_2 → auxDef_13519 → auxDef_5526 := by
  rintro aux_sym_2141 fl aux_sym_9551 aux_sym_2124 aux_sym_7413 cf n N d J _ θ ⟨m, Γ, Z, ε, K, h⟩ k U G F y hy v h0
  have pr : ∀ t ∈ U, AuxNs244 d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h _ (aux_sym_9551 n N k d 1 0 J U G F t ht)).1
  obtain ⟨b, ι, fr, hθ⟩ := (h _ (aux_sym_9551 n N k d 1 0 J U G F y hy)).2 _ rfl
  obtain ⟨μ, hμ⟩ := (aux_sym_2124.2 n N k d 1 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy v).1
  obtain ⟨e, γ, -, hγ⟩ := F.canonical
  obtain ⟨Ω, aux_sym_9003, aux_sym_6212⟩ := aux_sym_7413 n N d e J (G y) _ _ (γ y) (pr y hy) (hγ y hy)
  have z : auxDef_10385 b ((K (G y)).aux_sym_1211 μ) = 0 := Matrix.ext fun i j => by
    have h2 := (smul_eq_zero.1 ((hθ _ μ hμ).symm.trans h0)).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 i.pos))))
    exact congrArg (fun u : EuclideanSpace ℂ _ => u (i, j)) ((map_eq_zero_iff ι ι.injective).1 h2)
  obtain ⟨w, f, hw⟩ := aux_sym_2141 n _ Γ _ (K (G y)) _ b fr μ Ω aux_sym_9003 aux_sym_6212 z fun x => by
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
  exact cf n N k d 1 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy _ μ w f hμ hw

end aux_sym_7646.aux_sym_8701
