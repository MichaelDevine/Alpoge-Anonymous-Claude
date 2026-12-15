import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsExists
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsNonempty
import Proofs.SchemesCurves.PolynomialRingsNs410AbelianHeights758

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField MvPolynomial PolynomialRingsNs410 TensorProduct

theorem PolynomialRingsNs1814.tensorLiouvilleDef_10 {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {ι F Ω : Type} [Field F] [Field Ω] {c : WittSubspaceNs1084 A.X ι} {O : Subring K}
    {π : O} {i : K →+* F} (ψ : F →+* Ω) {T : Subring Ω} (law : PolynomialRingsNs1814 c O π (ψ.comp i) T) :
    PolynomialRingsNs1814 c O π i (T.comap ψ) := by
  let c' : SchemesCurvesNs6 A.X ι := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  have gen : ∀ {x : ι → F}, CoreArithmeticNs18 (T.comap ψ) x 1 ↔ CoreArithmeticNs18 T (fun k => ψ (x k)) 1 := by simp [CoreArithmeticNs18]
  have co : ∀ {P : ArtinGaloisNs1088 A i} {x}, c.SchemesCurvesNs414 P.artinGaloisDef_16 x →
      c.SchemesCurvesNs414 (ArtinGaloisNs1088.map A ψ rfl P).artinGaloisDef_16 fun k => ψ (x k) := fun h => SchemesCurvesNs6.ArtinGaloisNs1958.map c' ψ h
  refine ⟨fun P Q x y hx hy convexMeasureDef_464 gy => ?_, fun Φ Ψ n m hΦ hΨ rel P x hx convexMeasureDef_464 => ?_⟩
  · obtain ⟨z', hz', -, all, j, ne, inv⟩ := law.sub _ _ _ _ (co hx) (co hy) (gen.1 convexMeasureDef_464) (gen.1 gy)
    obtain ⟨z, hz⟩ := c'.schemes_curves_exists_lem_120 (P - Q).artinGaloisDef_16
    obtain ⟨a, rfl⟩ := (SchemesCurvesNs6.ArtinGaloisNs1958.smul c' (co hz)).1 (map_sub (ArtinGaloisNs1088.map A ψ rfl) P Q ▸ hz')
    have z₀ : z j ≠ 0 := fun h => ne (by simp [h])
    refine ⟨(Units.mk0 _ z₀)⁻¹ • z, (SchemesCurvesNs6.ArtinGaloisNs1958.smul c' hz).2 ⟨_, rfl⟩, one_ne_zero, fun k => ?_, j,
      by simp [Units.smul_def, z₀]⟩
    refine Subring.mem_comap.2 (Set.mem_of_eq_of_mem ?_ (mul_mem (all k) inv))
    simp [Units.smul_def, field]
  · have := law.reduced Φ Ψ n m hΦ hΨ rel _ _ (co hx) (gen.1 convexMeasureDef_464)
    rwa [Subring.mem_comap, map_div₀, eval₂_comp_left]

theorem polynomial_rings_eq_lem_1142 : IsPolynomialRingsEqPred872 := by
  intro K _ A w E e ι c π law F _ _ _ _ R _ hR
  let := (e.comp (algebraMap K AlgebraicNumbers)).toAlgebra
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
  obtain ⟨ψ⟩ := polynomial_rings_nonempty_lem_8 K F
  have hw : w = ArtinGaloisNs790.ArtinGaloisNs2322.prime_eventually_lem (E.e.comp (algebraMap K AlgebraicNumbers)) := by
    ext z
    exact E.above z
  obtain ⟨T, _, rfl, hT⟩ := polynomial_rings_eq_lem_3062 ψ ⟨e, fun _ => rfl⟩ (S := valPrimeDef E.e) hR (Subring.ext fun z =>
    (ArtinGaloisNs790.ArtinGaloisNs2322.val_norm_iff_lem_12 (E.e.comp (algebraMap K AlgebraicNumbers))).symm.trans (hw ▸ .rfl))
  exact .tensorLiouvilleDef_10 _ (ψ.comp_algebraMap.symm ▸ law T hT)

end CoreArithmeticNs2522
