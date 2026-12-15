import Proofs.ConvexMeasure.ProjectiveVarietiesWittSubspaceExists
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214
namespace ProjectiveVarieties.CoreArithmeticNs3214
theorem tensor_liouville_eq_lem_938 : ConvexMeasureStruct46 → ∀ N n d : ℕ, ∃ u u' : ℕ,
    IsConvexMeasureEqPred88 fun σ J _ _ _ D => σ.N = N → σ.n = n → σ.d = d → ConvexMeasureGenNs.core_arithmetic_eq_of_matrix_zmod_lem J u u' D.ϑ := by
  intro o N n d
  obtain ⟨B, e, constantZero, hB⟩ := o.MatrixLinearNs924 n N d
  refine ⟨e, 2, ?_⟩
  rintro σ J J' _ _ D hD rfl rfl rfl
  obtain ⟨C, C0, hC⟩ := o.CoreArithmeticNs2690 σ.n σ.r D.m D.𝒢
  refine ⟨C * B, fun p U G G' P hc G₁ g f₁ complex_analytic_eq_lem_432 hg y hy j v R ρ ArtinGaloisNs1956 IsCoreArithmeticExistsPred468 hR hρ => ?_⟩
  have MatrixLinearNs1918 : 0 ≤ R := zero_le_one.trans ArtinGaloisNs1956
  rcases IsCoreArithmeticExistsPred468.eq_or_lt with rfl | IsCoreArithmeticExistsPred468
  · rcases j with _ | j
    · rw [Subsingleton.elim v ![]]
      simp
    · rw [zero_pow (by omega), mul_zero]
      positivity
  have h := fun t ht => hD (G' t) (o.PolynomialRingsNs1896 _ _ _ _ 0 0 J' U G' hc.top t ht)
  have pj : ∀ t ∈ U, MatrixLinearNs80 σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht => (h t ht).1
  obtain ⟨X₀, ε₀, -⟩ := o.PolynomialRingsNs1896 _ _ _ _ 0 0 J U G₁ f₁ y hy
  have ex : ∀ t, ∃ (X : MatrixLinearNs2890 σ.n) (ε : X.M → CoreArithmeticNs1920 σ.N), t ∈ U → MatrixLinearNs80 σ.d (G₁ t) X ε := fun t => by
    by_cases ht : t ∈ U
    · exact (o.PolynomialRingsNs1896 _ _ _ _ 0 0 J U G₁ f₁ t ht).imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨X₀, ε₀, fun h => (ht h).elim⟩
  choose X ε₁ h_step_hyp_34336 using ex
  choose μ hμ using fun i => (o.MatrixLinearNs2568.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj y hy (v i)).1
  choose ν hν using fun i => (o.MatrixLinearNs2568.2 _ _ _ _ 0 0 J U G₁ X ε₁ f₁ h_step_hyp_34336 y hy (v i)).1
  obtain ⟨b, -, ι, fr, -, val_fld_2606⟩ := (h y hy).2.1 _ rfl
  obtain ⟨ψ, mp, matrix_linear_eventually_lem_124⟩ := o.PolynomialRingsNs226 σ J J' (G y) (G' y) (P y) _ _ (hc.patch y hy) (pj y hy) (G₁ y) (X y) (ε₁ y) (g y) _ (h_step_hyp_34336 y hy)
    (hg y hy).1 (hg y hy).2 ((h y hy).2.2 (G y) (P y) (hc.patch y hy)).1
  obtain ⟨O, polynomial_rings_eq_lem_7340, -, Φ, μ', mt, coreArithmeticDef_2782, -⟩ := o.CoreArithmeticNs2932 σ J J' D hD p U G G' P hc y hy
  have key := hC _ (X y) (D.K (G' y)) ψ _ _ b j μ ν (B * R ^ e / ρ ^ 2) matrix_linear_eventually_lem_124 fr fun i => ⟨o.PolynomialRingsNs2342 σ J J' p U G G' P hc G₁ g f₁ complex_analytic_eq_lem_432 hg
    y hy _ _ (X y) (ε₁ y) ψ (v i) (μ i) (ν i) (pj y hy) (h_step_hyp_34336 y hy) mp matrix_linear_eventually_lem_124.1 (hμ i) (hν i), by
      rw [← (o.ConvexMeasureNs388 _ _ D.𝒢 _ (D.K (G' y)) _ b fr _ (μ i) ((o.PolynomialRingsNs1990 _ _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt ⟨y, polynomial_rings_eq_lem_7340⟩).2.1 (v i))
        ((o.MatrixLinearNs2568.1 _ _ _ J' _ _ _ _ (pj y hy)).2.2 _ (hμ i)).1).2.1 (coreArithmeticDef_2782 y polynomial_rings_eq_lem_7340 (v i) _ (hμ i))]
      exact o.val_fld_1124 _ _ D.𝒢 _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt y polynomial_rings_eq_lem_7340 _ _ b fr (v i),
    hB J (G₁ y) _ (X y) (ε₁ y) (ν i) R ρ (h_step_hyp_34336 y hy) (hν i) ArtinGaloisNs1956 IsCoreArithmeticExistsPred468 (fun m α => ⟨(hR m α).1, (hR m α).2 i⟩) hρ⟩
  have euclid_norm_eq_lem_8 : ∀ β : Fin (D.K (G' y)).artinGaloisDef_56 → ℂ, matrixNormSumDef β = ‖ι (ev β)‖ ^ 2 := fun β => by
    rw [LinearIsometry.norm_map]
    exact (EuclideanSpace.norm_sq_eq (ev β)).symm
  have e0 : mvpoly_poly_tot_deg_ne_zero_lem D.ϑ G' P y ![] = ι (ev ((D.K (G' y)).IsSubmoduleIffPred b [] (D.Ω (G' y) (P y)))) :=
    (val_fld_2606 (P y) 0 _ (fun i => i.elim0) fun i => i.elim0).trans (by rw [List.ofFn_zero])
  have e1 : mvpoly_poly_tot_deg_ne_zero_lem D.ϑ G' P y v = _ := val_fld_2606 (P y) j _ μ hμ
  rw [euclid_norm_eq_lem_8, euclid_norm_eq_lem_8, ← e0, ← e1, ← mul_pow] at key
  have linear_recurrence_eq_lem_500 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 key
  rw [← le_div_iff₀ (by positivity)]
  refine linear_recurrence_eq_lem_500.trans_eq ?_
  rw [← mul_div_assoc, div_pow, pow_mul, mul_assoc C, div_mul_eq_mul_div]

end ProjectiveVarieties.CoreArithmeticNs3214
