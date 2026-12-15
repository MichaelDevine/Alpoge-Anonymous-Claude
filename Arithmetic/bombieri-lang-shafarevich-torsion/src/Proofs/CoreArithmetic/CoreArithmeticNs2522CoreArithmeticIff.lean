import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEqPart5
import Proofs.MatrixLinear.CoreArithmeticNs2522MatrixLinearEqPart8
import Proofs.SchemesCurves.CoreArithmeticNs2522Tor

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4

theorem core_arithmetic_iff_lem_906 (K : AlgClosureLoc10) [NumberField K] {e : AlgebraicNumbers →+* ℂ} {g m : ℕ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ}
    (h : ComplexAnalyticNs28 f Λ) (alg : ∀ (n : ℕ) z, n ≠ 0 → n • z ∈ Λ → ∃ y, PolynomialRingsRepresentsNs e y (f z))
    (schemes_curves_eq_lem_248 : ∀ σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K),
      (∃ a : ℂ, σ.1 ∘ f 0 = a • f 0) ∧ ∀ z, ∃ z', ∃ a : ℂ, σ.1 ∘ f z = a • f z') :
    ∃ (A : SchemesCurvesNs602 K) (F : SchemesCurvesNs684 A e g) (c : WittSubspaceNs1084 A.X (Fin m)) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      (∀ z, F.exp (T z) = 0 ↔ z ∈ Λ) ∧ (∀ y z, PolynomialRingsRepresentsNs e y (f z) → ∃ P, ArtinGaloisNs1088.map A e rfl P = F.exp (T z)) ∧
        (∀ (P : CoreArithmeticNs1034 A) y z, ArtinGaloisNs1088.map A e rfl P = F.exp (T z) → (c.SchemesCurvesNs414 P.artinGaloisDef_16 y ↔ PolynomialRingsRepresentsNs e y (f z))) ∧
        ∀ (P : CoreArithmeticNs1034 A) (y : Fin m → AlgebraicNumbers) (s : CoreArithmeticNs92 K), c.SchemesCurvesNs414 P.artinGaloisDef_16 y →
          (s • P = P ↔ ∀ i j, s.1 (y i / y j) = y i / y j) := by
  have tor : PolynomialRingsNs410.WittSubspaceNs24 e Λ f := ⟨h.1, h.2, h.4, h.3, h.5, fun z n n₀ k =>
    (alg n z n₀ k).elim fun y ⟨c, _, q⟩ => ⟨c, y, q⟩⟩
  obtain ⟨B, c, u, hu⟩ := tor.witt_subspace_exists_lem_108 K fun σ hσ => by
    let τ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K) := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
    refine polynomial_rings_prop_lem_1640 tor (schemes_curves_eq_lem_248 τ).2 (fun w => ?_) (schemes_curves_eq_lem_248 τ).1
    obtain ⟨z, a, q⟩ := (schemes_curves_eq_lem_248 τ⁻¹).2 w
    refine ⟨z, (σ a)⁻¹, funext fun i => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ ((map_ne_zero σ).2 (PolynomialRingsNs410.schemes_curves_ne_zero_lem_114 tor q)), ← map_mul]
    exact (congrArg σ (congrFun q i)).symm.trans (σ.apply_symm_apply _)
  obtain rfl : dim ⟨B.X, B.grp, B.proper, B.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F⟩ := ((matrix_linear_eq_lem_10028 K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F.exp) ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩
  have rep (z) : F.exp (T.symm.toLinearEquiv z) = u z := (hT _).trans (congrArg u (by simp))
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, F, ⟨c.U, c.t, c.mvpolyPolyIdealDef_66, c.cover, c.one, c.inf, c.mul, c.gen⟩,
    T.symm.toLinearEquiv, fun z => ?_, fun y z ⟨a, _, q⟩ => ?_, fun P y z hP => ⟨fun k => ?_, fun ⟨a, a₀, q⟩ => ?_⟩,
    fun P y s (k : c.ArtinGaloisNs1958 P.artinGaloisDef_16 y) => ?_⟩
  · rw [rep]
    exact SetLike.ext_iff.1 hu.ker _
  · rw [rep]
    exact (hu.polynomial_rings_eq_lem_2166 z).2 ⟨a, y, q⟩
  · obtain ⟨a, q⟩ := ((hP.trans (rep z)).symm ▸ hu.co z).smul.1 (PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.map c e k)
    exact ⟨(a : ℂ)⁻¹, inv_ne_zero a.ne_zero, (eq_inv_smul_iff₀ a.ne_zero).2 q.symm⟩
  · obtain ⟨Q, hQ, hQ'⟩ := PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.core_arithmetic_prop_lem_28 c (algebraMap K AlgebraicNumbers) e (P := (u z).hom)
      ((hu.co z).smul.2 ⟨Units.mk0 a⁻¹ (inv_ne_zero a₀), (eq_inv_smul_iff₀ a₀).2 q.symm⟩)
    obtain rfl : Q = P := PolynomialRingsNs410.inj_prop_lem_2 B e ((SchemesCurvesNs36.ArtinGaloisNs1088.ext hQ').trans (hP.trans (rep z)).symm)
    exact hQ
  · have k' : c.ArtinGaloisNs1958 (s • P).artinGaloisDef_16 fun i => s.1 (y i) := PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.map c (s.1 : AlgebraicNumbers →+* AlgebraicNumbers) k
    refine ⟨fun q i j => ?_, fun q => PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.ext c (P := (s • P).hom) (Q := P.hom) k' ?_⟩
    · obtain ⟨a, ha⟩ := k.smul.1 (q ▸ k')
      rw [map_div₀, congrFun ha i, congrFun ha j]
      exact mul_div_mul_left _ _ a.ne_zero
    · obtain ⟨j, -, u, -⟩ := id k
      refine k.smul.2 ⟨Units.mk0 _ (div_ne_zero ((map_ne_zero s.1).2 u.ne_zero) u.ne_zero), funext fun i => ?_⟩
      have := q i j
      rw [map_div₀, div_eq_iff ((map_ne_zero s.1).2 u.ne_zero)] at this
      exact this.trans (div_mul_comm ..)

end CoreArithmeticNs2522
