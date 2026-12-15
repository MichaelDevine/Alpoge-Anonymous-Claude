import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.SchemesCurves.PolynomialRingsNs410AbelianHeights758

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height CategoryTheory AlgebraicGeometry PolynomialRingsNs1366

namespace SchemesCurvesNs98

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {m : ℕ}

def artinGaloisDef_50 (c : WittSubspaceNs1084 A.X (Fin m)) : SchemesCurvesNs6 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

theorem schemes_curves_eq_lem_2684 (c : WittSubspaceNs1084 A.X (Fin m)) {R : Type} [CommRing R] (ψ : K →+* R)
    {P : ArtinGaloisNs1088 A (RingHom.id K)} {y : Fin m → K} (h : c.SchemesCurvesNs414 P.artinGaloisDef_16 y) :
    c.SchemesCurvesNs414 (ArtinGaloisNs1088.map A ψ (RingHom.comp_id ψ) P).artinGaloisDef_16 fun i => ψ (y i) :=
  SchemesCurvesNs6.ArtinGaloisNs1958.map (artinGaloisDef_50 c) ψ h

theorem schemes_curves_ne_zero_lem_14 (c : WittSubspaceNs1084 A.X (Fin m)) {R : Type} [CommRing R] [Nontrivial R]
    {P : Spec (.of R) ⟶ A.X.left} {y : Fin m → R} (h : c.SchemesCurvesNs414 P y) : y ≠ 0 := fun z => by
  obtain ⟨j, -, u, -⟩ := h
  exact u.ne_zero (congrFun z j)

theorem matrix_linear_eq_lem_104 (c : WittSubspaceNs1084 A.X (Fin m)) {R : Type} [Field R] (ψ : K →+* R) :
    Function.Injective (ArtinGaloisNs1088.map A ψ (RingHom.comp_id ψ)) := fun P Q h => by
  let c' := artinGaloisDef_50 c
  obtain ⟨x, hx⟩ := c'.schemes_curves_exists_lem_120 P.artinGaloisDef_16
  obtain ⟨y, hy⟩ := c'.schemes_curves_exists_lem_120 Q.artinGaloisDef_16
  have e : specMap ψ ≫ P.artinGaloisDef_16 = specMap ψ ≫ Q.artinGaloisDef_16 := congrArg ArtinGaloisNs1088.artinGaloisDef_16 h
  have hy' := SchemesCurvesNs6.ArtinGaloisNs1958.map c' ψ hy
  rw [← e] at hy'
  obtain ⟨a, ha⟩ := (SchemesCurvesNs6.ArtinGaloisNs1958.smul c' (SchemesCurvesNs6.ArtinGaloisNs1958.map c' ψ hx)).1 hy'
  obtain ⟨j, -, xj, -⟩ := id hx
  have hψ : ψ (x j) ≠ 0 := (xj.map ψ).ne_zero
  have hj : ψ (y j) = a * ψ (x j) := by simpa [Units.smul_def] using congrFun ha j
  have hb : ∀ i, y i = y j / x j * x i := fun i => ψ.injective (by
    have hi : ψ (y i) = a * ψ (x i) := by simpa [Units.smul_def] using congrFun ha i
    rw [map_mul, map_div₀, hi, hj, mul_div_cancel_right₀ _ hψ])
  have hb₀ : y j / x j ≠ 0 := fun z => schemes_curves_ne_zero_lem_14 c hy (funext fun i => by
    rw [hb i, z, zero_mul, Pi.zero_apply])
  have hP : c'.ArtinGaloisNs1958 P.artinGaloisDef_16 y := (SchemesCurvesNs6.ArtinGaloisNs1958.smul c' hx).2 ⟨Units.mk0 _ hb₀, funext fun i => by
    simp only [Pi.smul_apply, Units.smul_def, Units.val_mk0, smul_eq_mul, ← hb i]⟩
  exact ArtinGaloisNs1088.ext (congrArg (fun f => f.left) (SchemesCurvesNs6.ArtinGaloisNs1958.ext c' (P := P.hom) (Q := Q.hom) hP hy))

end SchemesCurvesNs98

open SchemesCurvesNs98 in
theorem core_arithmetic_eq_lem_20738 : SchemesCurvesNs230 → SchemesCurvesNs98 := by
  intro hS K _ A e m c U t u hu k Z X P hX
  have law := (hS K A e m c U t u hu k Z X hX).2.2
  have h_eq_hyp_1324 := hu.surj
  set ι := e.comp (algebraMap K AlgebraicNumbers)
  let complexAnalyticDef_134 := ArtinGaloisNs1088.map A ι (RingHom.comp_id ι)
  have h_step_hyp_43044 : ∀ Q, (complexAnalyticDef_134 Q).artinGaloisDef_16 = specMap ι ≫ Q.artinGaloisDef_16 := fun Q => rfl
  have artin_galois_eq_of_matrix_lem : Function.Surjective Z.cover := fun Q => by
    obtain ⟨v, rfl⟩ := h_eq_hyp_1324 Q
    obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 Z.det_ne_zero.isUnit) v
    obtain ⟨R, hR⟩ := Z.absDef_314.polynomial_rings_prop_lem_1754
    obtain ⟨x, rfl⟩ := R.surjective w
    exact ⟨x, by rw [Z.schemes_curves_eq_lem_2768, hR]⟩
  obtain ⟨a, ha⟩ := artin_galois_eq_of_matrix_lem (complexAnalyticDef_134 P)
  have hj : ∀ j : ℤ, Z.cover (j • a) = complexAnalyticDef_134 (j • P) := fun j => by rw [map_zsmul, map_zsmul, ha]
  have hn : ∀ j : ℤ, Z.cover (-(j • a)) = complexAnalyticDef_134 (-(j • P)) := fun j => by rw [map_neg, map_neg, hj]
  refine ⟨a, fun σ => (law σ a a).2 ?_, fun j => ⟨?_, ?_, fun y y' hy hy' => ?_⟩⟩
  · have fix : (σ.1 : ℂ →+* ℂ).comp ι = ι := RingHom.ext fun z => σ.2 _ ⟨_, z.2, rfl⟩
    show (Z.cover a).artinGaloisDef_16 = specMap (σ.1 : ℂ →+* ℂ) ≫ (Z.cover a).artinGaloisDef_16
    rw [ha, h_step_hyp_43044, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, fix]
  · show (Z.cover (j • a)).artinGaloisDef_16 = _
    rw [hj]
    rfl
  · rw [hX.periods, hj]
    exact ⟨fun h => matrix_linear_eq_lem_104 c ι (h.trans (map_zero complexAnalyticDef_134).symm), fun h => by rw [h, map_zero]⟩
  · have k₁ := Z.mvpolyPolyDef_1202 (j • a)
    have k₂ := Z.mvpolyPolyDef_1202 (-(j • a))
    rw [hj] at k₁
    rw [hn] at k₂
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (SchemesCurvesNs6.ArtinGaloisNs1958.smul (artinGaloisDef_50 c) (schemes_curves_eq_lem_2684 c ι hy)).1 k₁
    obtain ⟨v', hv'⟩ := (SchemesCurvesNs6.ArtinGaloisNs1958.smul (artinGaloisDef_50 c) (schemes_curves_eq_lem_2684 c ι hy')).1 k₂
    have h₁ : ∀ l, Z.form l (j • a) = v * ι (y l) := fun l => by simpa [Units.smul_def] using congrFun core_arithmetic_eq_lem_15176 l
    have h₂ : ∀ l, Z.form l (-(j • a)) = v' * ι (y' l) := fun l => by simpa [Units.smul_def] using congrFun hv' l
    refine ⟨fun i => y (i 0) * y' (i 1) * (y (i 2) * y' (i 3)),
      ⟨(v : ℂ) ^ 2 * (v' : ℂ) ^ 2, by simp, funext fun i => ?_⟩, ?_⟩
    · simp only [AbelianHeightsBoundsNs2.artin_galois_prop_lem_18, h₁, h₂, Function.comp_apply, Pi.smul_apply, smul_eq_mul, map_mul]
      ring
    · have hx : ∀ b : Fin 4, ![y, y', y, y'] b ≠ 0 := fun b => by
        fin_cases b
        exacts [schemes_curves_ne_zero_lem_14 c hy, schemes_curves_ne_zero_lem_14 c hy',
          schemes_curves_ne_zero_lem_14 c hy, schemes_curves_ne_zero_lem_14 c hy']
      have key := logHeight_fun_prod_eq (ι := fun _ : Fin 4 => Fin m) hx
      simp only [Fin.prod_univ_four, Fin.sum_univ_four] at key
      have hw : (fun i : Fin 4 → Fin m => y (i 0) * y' (i 1) * (y (i 2) * y' (i 3))) =
          fun I => ![y, y', y, y'] 0 (I 0) * ![y, y', y, y'] 1 (I 1) * ![y, y', y, y'] 2 (I 2) *
            ![y, y', y, y'] 3 (I 3) := funext fun i => by simp only [Matrix.cons_val]; ring
      rw [hw, key]
      simp only [Matrix.cons_val]
      ring

end CoreArithmeticNs2522.AbelianHeightsNs4
