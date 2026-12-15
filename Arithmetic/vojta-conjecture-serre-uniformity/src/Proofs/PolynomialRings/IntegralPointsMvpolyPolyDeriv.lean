import Proofs.PolynomialRings.IntegralPointsWittSubspaceNs134
import Proofs.MatrixLinear.DMatrixCoeffEq
import Proofs.PolynomialRings.DArtinGaloisEq
import Proofs.PolynomialRings.PolynomialRingsNs2298PolynomialRingsEq
import Proofs.WittSubspace.ConvexMeasureNs2232IntegralLogHeightFinrank

noncomputable section
namespace Arithmetic2.IntegralPoints
open NumberField Polynomial IntermediateField Module
open PlaneModel (AlgebraicNumbers CoreArithmeticNs2430)
open D (ArtinGaloisNs1316 PolynomialRingsNs232 mvpolyPolyCoeffDef_20 mvpolyPolyDef_1364 matrix_det_sum_eq_lem)

namespace PolynomialRingsNs1190
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

theorem mvpoly_poly_deriv_eq_lem_110 (C : CoreArithmeticNs2430 Ω) (i : K →+* AlgebraicNumbers) (s : Ω) (P : K[X][X]) :
    C.d (P.eval₂ (eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp i) C.t) s) =
      (matrix_det_sum_eq_lem P).eval₂ (eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp i) C.t) s +
        (derivative P).eval₂ (eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp i) C.t) s * C.d s := by
  set ψ := eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp i) C.t with hψ
  have hρ : ∀ f : K[X], ψ f = aeval C.t (f.map i) := fun f => by rw [aeval_def, eval₂_map]; rfl
  have e1 : P.eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * s ^ j := eval₂_eq_sum
  have e2 : (matrix_det_sum_eq_lem P).eval₂ ψ s = ∑ j ∈ P.support, ψ (derivative (P.coeff j)) * s ^ j := by
    simp only [matrix_det_sum_eq_lem, Polynomial.sum_def, eval₂_finsetSum, eval₂_monomial]
  have matrix_linear_eq_lem_9940 : (derivative P).eval₂ ψ s = ∑ j ∈ P.support, ψ (P.coeff j) * j * s ^ (j - 1) := by
    rw [derivative_apply, Polynomial.sum_def, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, map_mul, map_natCast, eval₂_natCast]
  rw [e1, e2, matrix_linear_eq_lem_9940, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hρ (P.coeff j), Derivation.map_aeval, C.prop_fld_1214, derivative_map, ← hρ,
    ← hρ]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem supp_le_lem_8 [NumberField K] {F : ArtinGaloisNs1316 K} {n : ℕ} (hF : F.IsHomogeneous n) : D.hU_2 (mvpolyPolyDef_1364 F) ≤ D.hP_2 F := by
  classical
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 1) F.support := fun m hm m' hm' h => by
    have h1 := D.PolynomialRingsNs2298.polynomial_rings_eq_of_mvpoly_poly_lem_964 hF hm
    have h2 := D.PolynomialRingsNs2298.polynomial_rings_eq_of_mvpoly_poly_lem_964 hF hm'
    have h3 : m 1 = m' 1 := h
    ext j
    fin_cases j
    · show m 0 = m' 0
      omega
    · exact h3
  have matrix_linear_eq_lem_10524 : ∀ j, (mvpolyPolyDef_1364 F).coeff j = ∑ m ∈ F.support, if j = m 1 then F.coeff m else 0 := fun j => by
    rw [D.supp_coeff_sum_mem_lem_14, finset_sum_coeff]
    simp only [coeff_C_mul_X_pow]
  have hsub : (mvpolyPolyDef_1364 F).support ⊆ F.support.image fun m => m 1 := fun j hj => by
    rw [Polynomial.mem_support_iff, matrix_linear_eq_lem_10524] at hj
    obtain ⟨m, hm, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    exact Finset.mem_image.2 ⟨m, hm, (ite_ne_right_iff.1 h).1.symm⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => D.ConvexMeasureNs2232.log_height_finrank_log_exists_lem _).trans ?_
  rw [Finset.sum_image hinj]
  refine le_of_eq (Finset.sum_congr rfl fun m hm => ?_)
  rw [matrix_linear_eq_lem_10524, Finset.sum_eq_single_of_mem m hm fun m' hm' coeff_ne_zero_of_val_lem => if_neg fun h => coeff_ne_zero_of_val_lem (hinj hm' hm h.symm), if_pos rfl]

theorem mvpoly_poly_finrank_eq_zero_lem (i : K →+* AlgebraicNumbers) [Algebra.IsAlgebraic K (AlgebraicClosure K)] (C : CoreArithmeticNs2430 Ω) (s : Ω) (l : ℕ) {G : K[X][X]}
    (hm : G.Monic) (IsPolyCoeffNatDegLePred6 : G.natDegree = C.degree_2) (h2 : 2 ≤ C.degree_2) (primeSpectrumIdealPrimeDef : AlgebraicNumbers⟮C.t, s⟯ = ⊤)
    (hs : G.eval₂ (eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp i) C.t) s = 0)
    (hR : ∀ A B : AlgebraicNumbers[X], B ≠ 0 → (Algebra.norm AlgebraicNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      C.degree_2 < B.natDegree) :
    norm_integral_eq_of_measurable_lem G (derivative G) ≠ 0 ∧ (∀ h : K[X], h ∣ norm_integral_eq_of_measurable_lem G (derivative G) →
      h ∣ norm_integral_eq_of_measurable_lem G ((l : K[X][X]) * derivative G - matrix_det_sum_eq_lem G) → h.natDegree + C.degree_2 < (norm_integral_eq_of_measurable_lem G (derivative G)).natDegree) ∧
      Irreducible (G.map (mapRingHom (algebraMap K (AlgebraicClosure K)))) := by
  have : FiniteDimensional AlgebraicNumbers⟮C.t⟯ Ω := C.finite
  let h_step_hyp_22850 : K[X] →+* AlgebraicNumbers⟮C.t⟯ := eval₂RingHom ((algebraMap AlgebraicNumbers AlgebraicNumbers⟮C.t⟯).comp i) (AdjoinSimple.gen AlgebraicNumbers C.t)
  set ψ : K[X] →+* Ω := eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp i) C.t with h_step_hyp_45494
  have hψ : (algebraMap AlgebraicNumbers⟮C.t⟯ Ω).comp h_step_hyp_22850 = ψ := Polynomial.ringHom_ext (fun r => by simp [h_step_hyp_22850, ψ]) (by simp [h_step_hyp_22850, ψ])
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : K[X][X], aeval s (P.map h_step_hyp_22850) = P.eval₂ ψ s := fun P => by rw [aeval_def, eval₂_map, hψ]
  have htop : AlgebraicNumbers⟮C.t⟯⟮s⟯ = ⊤ :=
    restrictScalars_eq_top_iff.1 (by rw [adjoin_adjoin_left, Set.singleton_union]; exact primeSpectrumIdealPrimeDef)
  have hsi : IsIntegral AlgebraicNumbers⟮C.t⟯ s := .of_finite _ s
  have artin_galois_exists_of_submodule_matrix_lem : G.map h_step_hyp_22850 = minpoly AlgebraicNumbers⟮C.t⟯ s := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsi) (hm.map h_step_hyp_22850)
      (minpoly.dvd _ s (by rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact hs)) ?_
    have := IntermediateField.adjoin.finrank hsi
    rw [htop, IntermediateField.finrank_top'] at this
    rw [hm.natDegree_map, IsPolyCoeffNatDegLePred6, ← this]
    rfl
  have hnorm : ∀ p : AlgebraicNumbers⟮C.t⟯[X], Algebra.norm AlgebraicNumbers⟮C.t⟯ (AdjoinRoot.mk (minpoly AlgebraicNumbers⟮C.t⟯ s) p) =
      Algebra.norm AlgebraicNumbers⟮C.t⟯ (aeval s p) := by
    intro p
    let e : AdjoinRoot (minpoly AlgebraicNumbers⟮C.t⟯ s) ≃ₐ[AlgebraicNumbers⟮C.t⟯] Ω :=
      (adjoinRootEquivAdjoin _ hsi).trans ((equivOfEq htop).trans topEquiv)
    have he : e (AdjoinRoot.mk _ p) = aeval s p := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
      congr 1
      simp [e, adjoinRootEquivAdjoin_apply_root]
    rw [← he, Algebra.norm_eq_of_algEquiv]
  have hres : ∀ H : K[X][X], h_step_hyp_22850 (norm_integral_eq_of_measurable_lem G H) = Algebra.norm AlgebraicNumbers⟮C.t⟯ (H.eval₂ ψ s) := fun H => by
    rw [norm_integral_eq_of_measurable_lem, D.matrix_linear_eq_lem_9520 h_step_hyp_22850 hm, artin_galois_exists_of_submodule_matrix_lem, hnorm, matrix_linear_eq_of_mvpoly_poly_lem_12]
  have hd := mvpoly_poly_deriv_eq_lem_110 C i s G
  rw [← h_step_hyp_45494, hs, map_zero] at hd
  have hf : ((l : K[X][X]) * derivative G - matrix_det_sum_eq_lem G).eval₂ ψ s = (derivative G).eval₂ ψ s * ((l : Ω) + C.d s) := by
    rw [eval₂_sub, eval₂_mul, eval₂_natCast]
    linear_combination hd
  have hG' : (derivative G).eval₂ ψ s ≠ 0 := by
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, ← derivative_map, artin_galois_exists_of_submodule_matrix_lem]
    exact (Algebra.IsSeparable.isSeparable _ s).aeval_derivative_ne_zero (minpoly.aeval _ s)
  have hΔ : h_step_hyp_22850 (norm_integral_eq_of_measurable_lem G (derivative G)) ≠ 0 := by
    rw [hres]
    exact Algebra.norm_ne_zero_iff.2 hG'
  have hρ : ∀ P, ((h_step_hyp_22850 P : AlgebraicNumbers⟮C.t⟯) : Ω) = aeval C.t (P.map i) := fun P => by
    rw [aeval_def, eval₂_map]
    exact congrArg (fun f => f P) hψ
  refine ⟨fun h => hΔ (by rw [h, map_zero]), ?_, ?_⟩
  · rintro h ⟨k, hk⟩ ⟨m, hm'⟩
    have hΦ := hres ((l : K[X][X]) * derivative G - matrix_det_sum_eq_lem G)
    rw [hf, map_mul, ← hres, hk, hm', map_mul, map_mul, mul_assoc] at hΦ
    rw [hk, map_mul] at hΔ
    have artin_galois_eq_lem_782 := mul_left_cancel₀ (left_ne_zero_of_mul hΔ) hΦ
    have infPlaceFinPlaceDiscrDef : h ≠ 0 := fun h0 => left_ne_zero_of_mul hΔ (by rw [h0, map_zero])
    have core_arithmetic_exists_lem_758 : k ≠ 0 := fun h0 => right_ne_zero_of_mul hΔ (by rw [h0, map_zero])
    have hN := hR (m.map i) (k.map i) (Polynomial.map_ne_zero core_arithmetic_exists_lem_758) (by rw [← hρ, ← hρ, artin_galois_eq_lem_782]; push_cast; ring)
    rw [natDegree_map] at hN
    rw [hk, natDegree_mul infPlaceFinPlaceDiscrDef core_arithmetic_exists_lem_758]
    omega
  · let _ : Algebra K AlgebraicNumbers := i.toAlgebra
    let j : AlgebraicClosure K →ₐ[K] AlgebraicNumbers := IsAlgClosed.lift
    let h_step_hyp_62218 : (AlgebraicClosure K)[X] →+* AlgebraicNumbers⟮C.t⟯ :=
      eval₂RingHom ((algebraMap AlgebraicNumbers AlgebraicNumbers⟮C.t⟯).comp j.toRingHom) (AdjoinSimple.gen AlgebraicNumbers C.t)
    have hcomp : h_step_hyp_62218.comp (mapRingHom (algebraMap K (AlgebraicClosure K))) = h_step_hyp_22850 := by
      refine Polynomial.ringHom_ext (fun r => ?_) (by simp [h_step_hyp_62218, h_step_hyp_22850])
      simp only [h_step_hyp_62218, h_step_hyp_22850, RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom, eval₂_C,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]
      rfl
    refine Monic.irreducible_of_irreducible_map h_step_hyp_62218 _ (hm.map _) ?_
    rw [Polynomial.map_map, hcomp, artin_galois_exists_of_submodule_matrix_lem]
    exact minpoly.irreducible hsi

end PolynomialRingsNs1190

theorem polynomial_rings_eq_zero_lem_374 : PolynomialRingsNs1190 := by
  intro K _ _ i Ω _ _ C s a l G ha h2 hF primeSpectrumIdealPrimeDef hs hR
  have hs' : (mvpolyPolyCoeffDef_20 G).eval₂ (eval₂RingHom ((algebraMap AlgebraicNumbers Ω).comp i) C.t) s = 0 := by
    rw [mvpolyPolyCoeffDef_20, eval₂_map, ← hs]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun n => ?_
    fin_cases n <;> simp
  obtain ⟨h0, h1, hirr⟩ := PolynomialRingsNs1190.mvpoly_poly_finrank_eq_zero_lem i C s l (D.nat_deg_eq_lem_58 hF) (D.mvpoly_poly_nat_deg_eq_lem_18 hF) h2 primeSpectrumIdealPrimeDef hs' hR
  have hhom : ∀ j, (G.coeff j).IsHomogeneous (a * (C.degree_2 - j)) := fun j => by
    rcases le_or_gt j C.degree_2 with h | h
    · exact hF.hom j h
    · rw [coeff_eq_zero_of_natDegree_lt (hF.deg ▸ h)]
      exact MvPolynomial.isHomogeneous_zero _ _ _
  refine ⟨⟨ha, h2, ⟨D.nat_deg_eq_lem_58 hF, D.mvpoly_poly_nat_deg_eq_lem_18 hF, fun j => ?_⟩, h0, h1⟩, hirr, ?_, fun t₀ s₀ => ?_⟩
  · rw [D.coeff_eq_of_mvpoly_poly_lem_172]
    exact D.nat_deg_le_lem_176 (hhom j)
  · refine (Finset.sum_le_sum fun j _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (support_map_subset _ _)
      fun j _ _ => Finset.sum_nonneg fun _ _ => D.ConvexMeasureNs2232.log_height_finrank_log_exists_lem _)
    rw [D.coeff_eq_of_mvpoly_poly_lem_172]
    exact PolynomialRingsNs1190.supp_le_lem_8 (hhom j)
  · rw [D.linearRecurrenceDef_156, mvpolyPolyCoeffDef_20, eval_map, ← coe_evalRingHom, hom_eval₂, coe_evalRingHom, eval_C]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => by simp) fun n => ?_
    fin_cases n <;> simp

end Arithmetic2.IntegralPoints
