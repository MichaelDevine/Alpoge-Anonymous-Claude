import Proofs.CoreArithmetic.AbelianHeightsStateNsCoreArithmeticStruct36

noncomputable section

namespace Arithmetic2.SmoothCurve.AbelianHeightsStateNs



open CategoryTheory AlgebraicGeometry SchemesCurvesNs914 in
theorem artin_galois_prop_lem_2714 (hS : IsSchemeIffPred4) (hR : CoreArithmeticNs102) {Φ : SchemesCurvesNs914} {E : Type} [Field E]
    (φ : Φ.CoreArithmeticNs1128 E) (P : Φ.ArtinGaloisNs1844) (L : Type) [Field L] [Algebra E L] (t : P.A →+* E)
    (ρ : P.B →+* L) (ht : ∀ g, IsSchemeExistsPred16 φ.t (V := P.V) g (t g))
    (hρ : ρ.comp (algebraMap P.A P.B) = (algebraMap E L).comp t) : sum_eq_lem_44 φ.q ∈ P.U := by
  obtain ⟨p, hp, -⟩ := (hS Φ.X P.U L).2 P.affine ρ
  obtain ⟨hpU, -⟩ := hp 1
  have h1 : ∀ g : P.A, IsSchemeExistsPred16 (p ≫ Φ.π) (V := P.V) g ((algebraMap E L).comp t g) := by
    intro g
    rw [← hρ]
    exact (((hS Φ.X P.U L).1 p).2.2 Φ.T Φ.π P.V P.le g _ hpU).1 (hp _)
  have h2 : ∀ g : P.A,
      IsSchemeExistsPred16 (spec (algebraMap E L) ≫ φ.t) (V := P.V) g ((algebraMap E L).comp t g) :=
    fun g => ((hS Φ.T P.V E).1 φ.t).2.1 L (algebraMap E L) g _ (ht g)
  have heq : p ≫ Φ.π = spec (algebraMap E L) ≫ φ.t :=
    ((hS Φ.T P.V L).2 P.val_fld_1762 ((algebraMap E L).comp t)).unique h1 h2
  have hq : sum_eq_lem_44 (φ.isPullback.lift p _ heq ≫ φ.i) ∈ P.U := by
    rw [φ.isPullback.lift_fst]
    exact hpU
  have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U :=
    (genericPoint_specializes (sum_eq_lem_44 (φ.isPullback.lift p _ heq))).mem_open
      (φ.i ⁻¹ᵁ P.U).isOpen hq
  show sum_eq_lem_44 (schemeDef_124 φ.C.X ≫ φ.i) ∈ P.U
  rw [(hR φ.C.X Φ.X φ.i).1]
  exact hg

theorem artin_galois_eq_lem_1122 : IsCoreArithmeticEqPred98 := by
  intro _ hS hR hA hF Φ E _ _ φ P L _ _ t ρ ht hgen matrix_linear_mem_lem_1702
  have hU := artin_galois_prop_lem_2714 hS hR φ P L t ρ ht hgen.1
  obtain ⟨t₀, ρ₀, hr⟩ := (hF Φ E φ P).1 hU
  obtain ⟨-, h_step_hyp_45892, h_step_hyp_7254, huniv⟩ := (hF Φ E φ P).2 t₀ ρ₀ hr
  obtain ⟨hV, -⟩ := ht 0
  obtain ⟨ψ, hψ⟩ := ((hS Φ.T P.V E).1 φ.t).1 hV
  have h_ne_hyp_304 : t₀ = t := RingHom.ext fun g =>
    (((hψ g).1 _).1 (hr.2.1 g)).symm.trans (((hψ g).1 _).1 (ht g))
  subst h_ne_hyp_304
  obtain ⟨μ, hμ⟩ := huniv L ρ hgen.1
  have h_step_hyp_11562 := hA E φ.C _ _ h_step_hyp_45892 h_step_hyp_7254
  have := h_step_hyp_11562.val_fld_3698
  have := h_step_hyp_11562.finiteType
  have := h_step_hyp_11562.fraction
  have det_exists_lem_30 : RingHom.ker μ = ⊥ := by
    by_contra coeff_ne_zero_of_val_lem
    have : (RingHom.ker μ).IsMaximal := (RingHom.ker_isPrime μ).isMaximal coeff_ne_zero_of_val_lem
    let := Ideal.Quotient.field (RingHom.ker μ)
    have : Algebra.FiniteType E (_ ⧸ RingHom.ker μ) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E _)
        (Ideal.Quotient.mkₐ_surjective E _)
    have := finite_of_finite_type_of_isJacobsonRing E (_ ⧸ RingHom.ker μ)
    have : Algebra.IsIntegral E (_ ⧸ RingHom.ker μ) := Algebra.IsIntegral.of_finite E _
    have hint : ∀ x, IsIntegral E (μ x) := fun x => by
      rw [← Ideal.kerLiftAlg_mk]
      exact (Algebra.IsIntegral.isIntegral _).map _
    have htop : algebraicClosure E L = ⊤ := by
      rw [eq_top_iff, ← hgen.2, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      rw [← hμ a]
      exact hint _
    exact (Algebra.transcendental_iff_not_isAlgebraic.1 matrix_linear_mem_lem_1702)
      ((algebraicClosure.eq_top_iff E L).1 htop)
  have hinj : Function.Injective μ := (injective_iff_map_eq_zero μ).2 fun x hx => by
    have hx' : x ∈ RingHom.ker μ := hx
    rw [det_exists_lem_30] at hx'
    exact hx'
  let f : φ.C.field →ₐ[E] L := IsFractionRing.liftAlgHom (K := φ.C.field) hinj
  have hsurj : Function.Surjective f := by
    have htop : f.fieldRange = ⊤ := by
      rw [eq_top_iff, ← hgen.2, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      rw [← hμ a]
      exact ⟨_, IsFractionRing.lift_algebraMap hinj _⟩
    intro y
    have hy : y ∈ f.fieldRange := htop ▸ IntermediateField.mem_top
    exact hy
  exact ⟨AlgEquiv.ofBijective f ⟨f.toRingHom.injective, hsurj⟩⟩

end Arithmetic2.SmoothCurve.AbelianHeightsStateNs
