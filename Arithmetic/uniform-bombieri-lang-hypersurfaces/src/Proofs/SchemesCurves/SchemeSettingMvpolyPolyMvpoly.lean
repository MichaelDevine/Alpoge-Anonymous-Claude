module
public import Proofs.SchemesCurves.SchemeSettingSchemesCurvesStruct38

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry NumberField MvPolynomial

section PolynomialRingsNs1824

variable {σ R A : Type*} [CommRing R] [CommRing A]

private noncomputable def mvpolyPolyMvpolyDef_210 (p : MvPolynomial σ R) (i : σ) (n : ℕ) :
    MvPolynomial σ R :=
  ∑ α ∈ p.support, monomial α (p.coeff α) * X i ^ (n - α.degree)

private theorem schemes_curves_prop_of_mvpoly_poly_lem_58 (p : MvPolynomial σ R) (i : σ) {n : ℕ}
    (hn : p.totalDegree ≤ n) : (mvpolyPolyMvpolyDef_210 p i n).IsHomogeneous n := by
  classical
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have hα' : α.degree ≤ n := le_trans (le_totalDegree hα) hn
  have h := (isHomogeneous_monomial (d := α) (p.coeff α) rfl).mul
    (isHomogeneous_X_pow i (n - α.degree))
  rwa [Nat.add_sub_cancel' hα'] at h

private theorem deg_eq_lem_88 (α : σ →₀ ℕ) (s : A) (z : σ → A) :
    (α.prod fun j e => (s * z j) ^ e) = s ^ α.degree * α.prod fun j e => z j ^ e := by
  simp only [mul_pow, Finsupp.prod_mul]
  congr 1
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

private theorem schemes_curves_eq_of_mvpoly_poly_lem_32 (φ : R →+* A) (p : MvPolynomial σ R) (i : σ) {n : ℕ}
    (hn : p.totalDegree ≤ n) (s : A) (z : σ → A) (hz : z i = 1) :
    eval₂ φ (fun j => s * z j) (mvpolyPolyMvpolyDef_210 p i n) = s ^ n * eval₂ φ z p := by
  classical
  conv_rhs => rw [p.as_sum]
  simp only [mvpolyPolyMvpolyDef_210, ← coe_eval₂Hom, map_sum, map_mul, map_pow, eval₂Hom_X',
    eval₂Hom_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα' : α.degree ≤ n := le_trans (le_totalDegree hα) hn
  have hs : s ^ n = s ^ α.degree * s ^ (n - α.degree) := by
    rw [← pow_add, Nat.add_sub_cancel' hα']
  rw [deg_eq_lem_88, hz, mul_one, hs]
  ring

end PolynomialRingsNs1824

namespace SchemesCurvesNs610

variable {k : Type} [Field k] (V : SchemesCurvesNs610 k)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1126 (b : Fin (V.M + 1)) (p : MvPolynomial (Fin (V.M + 1)) k)
    {z : V.X} (hz : z ∈ (V.artin_galois_eq_lem_7100 b).1) :
    PolynomialRingsNs314 z (aeval (fun i => V.coord i / V.coord b) p) :=
  (V.prop_fld_1564 b _).2 (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩) z hz

end SchemesCurvesNs610

private theorem schemes_curves_prop_of_scheme_lem_134 {Y : Scheme} [IsIntegral Y] {x : Y}
    {c : Y.presheaf.stalk x} {y : Y.functionField} (hc : algebraMap _ _ c = y) (hy : y ≠ 0)
    (hinv : PolynomialRingsNs314 x y⁻¹) : IsUnit c := by
  obtain ⟨d, hd⟩ := hinv
  have h : c * d = 1 := IsFractionRing.injective (Y.presheaf.stalk x) Y.functionField (by
    rw [map_mul, map_one, hc, hd, mul_inv_cancel₀ hy])
  exact isUnit_iff_exists_inv.2 ⟨d, h⟩

theorem schemes_curves_eq_lem_50 : MvpolyPolyIdealStruct54 := by
  intro k _ _ V D x hx
  classical
  obtain ⟨b₀, hx₀⟩ := V.prop_fld_1276 x
  have h_step_hyp_54742 : x ∉ V.X.zeroLocus (U := (V.artin_galois_eq_lem_7100 b₀).1) (D.ideal (V.artin_galois_eq_lem_7100 b₀)) := by
    rwa [← D.mem_support_iff_of_mem hx₀]
  obtain ⟨f, h_nat_deg_hyp_6, hfx⟩ : ∃ f ∈ D.ideal (V.artin_galois_eq_lem_7100 b₀), x ∈ V.X.basicOpen f := by
    by_contra h
    push Not at h
    exact h_step_hyp_54742 ((Scheme.mem_zeroLocus_iff _ _ _).2 h)
  have : Nonempty (V.artin_galois_eq_lem_7100 b₀).1 := ⟨⟨x, hx₀⟩⟩
  set artinGaloisDef_710 : V.K := V.X.germToFunctionField (V.artin_galois_eq_lem_7100 b₀).1 f with hfK
  have h_step_hyp_46676 : ∀ z (hz : z ∈ (V.artin_galois_eq_lem_7100 b₀).1),
      algebraMap _ V.K (V.X.presheaf.germ (V.artin_galois_eq_lem_7100 b₀).1 z hz f) = artinGaloisDef_710 := fun z hz =>
    Scheme.algebraMap_germ_eq_germToFunctionField _ hz f
  have hmem : artinGaloisDef_710 ∈ Algebra.adjoin k (Set.range fun i => V.coord i / V.coord b₀) :=
    (V.prop_fld_1564 b₀ artinGaloisDef_710).1 fun z hz => ⟨_, h_step_hyp_46676 z hz⟩
  rw [Algebra.adjoin_range_eq_range_aeval] at hmem
  obtain ⟨P, hP⟩ := hmem
  replace hP : aeval (fun i => V.coord i / V.coord b₀) P = artinGaloisDef_710 := hP
  obtain ⟨⟨β, hβ⟩, hint⟩ :=
    IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors (𝓞 k)) P.coeffs
  obtain ⟨Q, hQ⟩ :
      C (algebraMap (𝓞 k) k β) * P ∈
        Set.range (MvPolynomial.map (algebraMap (𝓞 k) k)) := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun a ha => ?_
    obtain ⟨α, hα, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 ha
    rw [coeff_C_mul]
    have coeff_ne_zero_of_val_lem : P.coeff α ≠ 0 := by
      intro h0
      rw [MvPolynomial.mem_support_iff, coeff_C_mul, h0, mul_zero] at hα
      exact hα rfl
    obtain ⟨r, hr⟩ := hint _ (MvPolynomial.coeff_mem_coeffs _ coeff_ne_zero_of_val_lem)
    exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  have h_ne_zero_hyp_1696 : algebraMap (𝓞 k) k β ≠ 0 := by
    rw [map_ne_zero_iff _ (IsFractionRing.injective (𝓞 k) k)]
    exact nonZeroDivisors.ne_zero hβ
  set h_eq_hyp_2962 : V.K := algebraMap k V.K (algebraMap (𝓞 k) k β) with h_deg_le_hyp_2
  have h_ne_zero_hyp_1412 : h_eq_hyp_2962 ≠ 0 := (map_ne_zero _).2 h_ne_zero_hyp_1696
  set n := Q.totalDegree
  have heval : ∀ m, n ≤ m → ∀ b : Fin (V.M + 1),
      aeval (fun i => V.coord i / V.coord b)
          ((mvpolyPolyMvpolyDef_210 Q b₀ m).map (algebraMap (𝓞 k) k)) =
        (V.coord b₀ / V.coord b) ^ m * (h_eq_hyp_2962 * artinGaloisDef_710) := by
    intro m hm b
    have h_eq_hyp_9734 : (fun i => V.coord i / V.coord b) =
        fun i => V.coord b₀ / V.coord b * (V.coord i / V.coord b₀) := by
      funext i
      field_simp [V.core_arithmetic_ne_zero_lem_780 b, V.core_arithmetic_ne_zero_lem_780 b₀]
    rw [aeval_def, eval₂_map, h_eq_hyp_9734, schemes_curves_eq_of_mvpoly_poly_lem_32 _ _ _ hm _ _
      (div_self (V.core_arithmetic_ne_zero_lem_780 b₀)), ← eval₂_map, ← aeval_def, hQ, map_mul, aeval_C, hP]
  have hG : (mvpolyPolyMvpolyDef_210 Q b₀ (n + 1)).IsHomogeneous (n + 1) :=
    schemes_curves_prop_of_mvpoly_poly_lem_58 Q b₀ (Nat.le_succ n)
  have h_mem_hyp_1176 : ∀ b z, z ∈ (V.artin_galois_eq_lem_7100 b).1 → PolynomialRingsNs314 z h_eq_hyp_2962 := fun b z hz => by
    simpa [aeval_C, h_deg_le_hyp_2] using V.polynomial_rings_eq_of_mvpoly_poly_lem_1126 b (C (algebraMap (𝓞 k) k β)) hz
  refine ⟨mvpolyPolyMvpolyDef_210 Q b₀ (n + 1), n + 1, hG, ⟨⟨n + 1, hG⟩, fun z hz b hzb => ?_⟩,
    fun b hxb => ?_⟩
  · obtain ⟨cs, hcs⟩ := (V.mvpoly_poly_eq_lem_1330 b z).1 hzb b₀
    by_cases h_mem_hyp_1992 : z ∈ (V.artin_galois_eq_lem_7100 b₀).1
    · have h_eq_hyp_194 := (D.mem_support_iff_of_mem h_mem_hyp_1992).1 hz
      have hfz : V.X.presheaf.germ (V.artin_galois_eq_lem_7100 b₀).1 z h_mem_hyp_1992 f ∈
          IsLocalRing.maximalIdeal (V.X.presheaf.stalk z) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          ← Scheme.mem_basicOpen _ _ z h_mem_hyp_1992]
        exact (Scheme.mem_zeroLocus_iff _ _ _).1 h_eq_hyp_194 f h_nat_deg_hyp_6
      obtain ⟨cβ, h_step_hyp_44044⟩ := h_mem_hyp_1176 b z hzb
      refine ⟨cs ^ (n + 1) * cβ * V.X.presheaf.germ (V.artin_galois_eq_lem_7100 b₀).1 z h_mem_hyp_1992 f,
        Ideal.mul_mem_left _ _ hfz, ?_⟩
      rw [heval (n + 1) n.le_succ b, map_mul, map_mul, map_pow, hcs, h_step_hyp_44044, h_step_hyp_46676, mul_assoc]
    · have h_ideal_mem_hyp_50 : cs ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk z) := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨d, hd⟩ := hu.exists_right_inv
        apply h_mem_hyp_1992
        refine (V.mvpoly_poly_eq_lem_1330 b₀ z).2 fun i => ?_
        obtain ⟨e, he⟩ := (V.mvpoly_poly_eq_lem_1330 b z).1 hzb i
        refine ⟨e * d, ?_⟩
        have hd' : algebraMap _ V.K d = V.coord b / V.coord b₀ := by
          have h1 : algebraMap _ V.K cs * algebraMap _ V.K d = 1 := by
            rw [← map_mul, hd, map_one]
          rw [hcs] at h1
          rw [eq_div_iff (V.core_arithmetic_ne_zero_lem_780 b₀)]
          field_simp [V.core_arithmetic_ne_zero_lem_780 b, V.core_arithmetic_ne_zero_lem_780 b₀] at h1
          linear_combination h1
        rw [map_mul, he, hd']
        field_simp [V.core_arithmetic_ne_zero_lem_780 b, V.core_arithmetic_ne_zero_lem_780 b₀]
      obtain ⟨c₂, hc₂⟩ :=
        V.polynomial_rings_eq_of_mvpoly_poly_lem_1126 b ((mvpolyPolyMvpolyDef_210 Q b₀ n).map (algebraMap (𝓞 k) k)) hzb
      refine ⟨cs * c₂, Ideal.mul_mem_right _ _ h_ideal_mem_hyp_50, ?_⟩
      rw [heval (n + 1) n.le_succ b, map_mul, hcs, hc₂, heval n le_rfl b, pow_succ]
      ring
  · obtain ⟨cs, hcs⟩ := (V.mvpoly_poly_eq_lem_1330 b x).1 hxb b₀
    obtain ⟨cβ, h_step_hyp_44044⟩ := h_mem_hyp_1176 b x hxb
    have hus : IsUnit cs := schemes_curves_prop_of_scheme_lem_134 hcs
      (div_ne_zero (V.core_arithmetic_ne_zero_lem_780 b₀) (V.core_arithmetic_ne_zero_lem_780 b)) (by
        rw [inv_div]; exact (V.mvpoly_poly_eq_lem_1330 b₀ x).1 hx₀ b)
    have h_step_hyp_58426 : IsUnit cβ := schemes_curves_prop_of_scheme_lem_134 h_step_hyp_44044 h_ne_zero_hyp_1412 (by
      simpa [aeval_C, h_deg_le_hyp_2, map_inv₀] using
        V.polynomial_rings_eq_of_mvpoly_poly_lem_1126 b (C (algebraMap (𝓞 k) k β)⁻¹) hxb)
    have huf : IsUnit (V.X.presheaf.germ (V.artin_galois_eq_lem_7100 b₀).1 x hx₀ f) :=
      (Scheme.mem_basicOpen _ _ x hx₀).1 hfx
    refine ⟨cs ^ (n + 1) * cβ * V.X.presheaf.germ (V.artin_galois_eq_lem_7100 b₀).1 x hx₀ f,
      ((hus.pow _).mul h_step_hyp_58426).mul huf, ?_⟩
    rw [heval (n + 1) n.le_succ b, map_mul, map_mul, map_pow, hcs, h_step_hyp_44044, h_step_hyp_46676, mul_assoc]

end Arithmetic2.V.SchemeSetting
