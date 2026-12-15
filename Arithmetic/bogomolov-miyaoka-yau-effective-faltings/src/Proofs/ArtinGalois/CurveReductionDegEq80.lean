module
public import Proofs.ArtinGalois.CurveReductionAlgebraArtinGaloisNs2758

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [CoreArithmeticNs2252 k L]

theorem deg_eq_lem_80 {D : CoreArithmeticNs1746 k L} (hD : 2 * (genus k L : ℤ) - 1 ≤ D.degree) :
    (tensorLiouvilleDef_12 D : ℤ) + genus k L = D.degree + 1 := by
  obtain ⟨_, W, hW⟩ := artin_galois_mem_lem_860 (k := k) (F := L)
  have hc := hW.abelianHeightsDef_12
  have h_le_hyp_4372 : tensorLiouvilleDef_12 (W - D) = 0 := by
    rw [tensorLiouvilleDef_12, matrix_linear_eq_of_deg_lem_10 (by rw [map_sub, hc.deg_ne_lem.1]; omega), finrank_bot]
  have := hc D
  omega

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem ArtinGaloisNs998.matrix_linear_ne_zero_lem_18 {A : CoreArithmeticNs1746 k L} {s : L} {P : CoreArithmeticNs226 k L} (h : ArtinGaloisNs998 A s P) : s ≠ 0 := by
  rintro rfl
  unfold ArtinGaloisNs998 at h
  exact WithZero.exp_ne_zero (h.symm.trans (map_zero _))

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem artin_galois_iff_lem_682 {A : CoreArithmeticNs1746 k L} {s : L} (hs : s ≠ 0) {P : CoreArithmeticNs226 k L} :
    ArtinGaloisNs998 A s P ↔ P.nat_deg_exists_lem s = -A P := by
  rw [ArtinGaloisNs998, P.sum_eq_zero_lem_206 hs, WithZero.exp_inj, neg_eq_iff_eq_neg]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem artin_galois_iff_lem_298 {A : CoreArithmeticNs1746 k L} {s : L} (hs : s ∈ matrixDef_200 A) {P : CoreArithmeticNs226 k L} :
    ArtinGaloisNs998 A s P ↔ s ∉ matrixDef_200 (A - IsConvexMeasureExistsPred2 P) :=
  ⟨matrix_linear_prop_lem_816, matrix_linear_eq_lem_12646 hs⟩

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem ArtinGaloisNs998.mul {A B : CoreArithmeticNs1746 k L} {s t : L} {P : CoreArithmeticNs226 k L} (h : ArtinGaloisNs998 A s P) (h' : ArtinGaloisNs998 B t P) :
    ArtinGaloisNs998 (A + B) (s * t) P := by
  unfold ArtinGaloisNs998 at *
  rw [map_mul, h, h', Finsupp.add_apply, WithZero.exp_add]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] in
theorem ArtinGaloisNs998.pow {A : CoreArithmeticNs1746 k L} {s : L} {P : CoreArithmeticNs226 k L} (h : ArtinGaloisNs998 A s P) (m : ℕ) :
    ArtinGaloisNs998 ((m : ℤ) • A) (s ^ m) P := by
  unfold ArtinGaloisNs998 at *
  rw [map_pow, h, Finsupp.smul_apply, WithZero.exp_zsmul, zpow_natCast]

theorem card_deg_iff_lem_4 {A : CoreArithmeticNs1746 k L} {s : L} (hs : s ∈ matrixDef_200 A) (h0 : s ≠ 0) :
    ∃ Z : Finset (CoreArithmeticNs226 k L), (Z.card : ℤ) ≤ A.degree ∧ ∀ P, P ∈ Z ↔ ¬ArtinGaloisNs998 A s P := by
  have hE := Finsupp.le_def.1 ((artin_galois_iff_lem_658 h0).1 hs)
  refine ⟨(val_iff_lem_160 k s + A).support, ?_, fun P => ?_⟩
  · rw [← zero_add A.degree, ← deriv_deg_le_of_mvpoly_poly_lem (k := k) s, ← map_add, Finsupp.degree_apply,
      Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have := hE P
    have := Finsupp.mem_support_iff.1 hP
    simp only [Finsupp.coe_zero, Pi.zero_apply] at *
    omega
  · rw [Finsupp.mem_support_iff, artin_galois_iff_lem_682 h0, Finsupp.add_apply, supp_eq_lem_4]
    exact not_congr ⟨fun h => by omega, fun h => by omega⟩

theorem artin_galois_eq_of_deg_lem_14 {D D₁ D₂ : CoreArithmeticNs1746 k L} {s s' : L} (hs : s ∈ matrixDef_200 D₁) (hs' : s' ∈ matrixDef_200 D₂)
    (h0 : s ≠ 0) (h_deriv_hyp_28 : s' ≠ 0) (h_supp_mem_hyp_54 : ∀ P, ArtinGaloisNs998 D₁ s P ∨ ArtinGaloisNs998 D₂ s' P)
    (hD : 2 * (genus k L : ℤ) - 1 ≤ (D - D₁ - D₂).degree) :
    matrixDef_200 D = (matrixDef_200 (D - D₁)).map (LinearMap.mulLeft k s) ⊔ (matrixDef_200 (D - D₂)).map (LinearMap.mulLeft k s') := by
  have IsPolyCoeffNatDegLePred6 {E : CoreArithmeticNs1746 k L} {t : L} (ht : t ∈ matrixDef_200 E) (matrix_linear_exists_lem_1318 : t ≠ 0) : 0 ≤ E.degree :=
    not_lt.1 fun h => matrix_linear_exists_lem_1318 (by simpa [matrix_linear_eq_of_deg_lem_10 h] using ht)
  have hle {E : CoreArithmeticNs1746 k L} {t : L} (ht : t ∈ matrixDef_200 E) : (matrixDef_200 (D - E)).map (LinearMap.mulLeft k t) ≤ matrixDef_200 D :=
    Submodule.map_le_iff_le_comap.2 fun f hf => by
      simpa using artin_galois_mem_lem_690 ht hf
  have hrank {E : CoreArithmeticNs1746 k L} {t : L} (matrix_linear_exists_lem_1318 : t ≠ 0) :
      finrank k ((matrixDef_200 (D - E)).map (LinearMap.mulLeft k t)) = ArtinGaloisNs1868.V.tensorLiouvilleDef_12 (D - E) :=
    (Submodule.equivMapOfInjective _ (mul_right_injective₀ matrix_linear_exists_lem_1318) _).finrank_eq.symm
  have hinf : (matrixDef_200 (D - D₁)).map (LinearMap.mulLeft k s) ⊓ (matrixDef_200 (D - D₂)).map (LinearMap.mulLeft k s') ≤
      (matrixDef_200 (D - D₁ - D₂)).map (LinearMap.mulLeft k (s * s')) := by
    rintro x ⟨⟨f, hf, rfl⟩, ⟨f', hf', hx⟩⟩
    simp only [LinearMap.mulLeft_apply] at hx ⊢
    have he : f' / s = f / s' := by
      rw [div_eq_div_iff h0 h_deriv_hyp_28, mul_comm, hx, mul_comm]
    refine ⟨f' / s, artin_galois_iff_lem_392.2 fun P => ?_, by rw [LinearMap.mulLeft_apply, ← hx]; field_simp⟩
    rcases h_supp_mem_hyp_54 P with h | h
    · have e : (D - D₁ - D₂) P = (D - D₂) P - D₁ P := by simp only [Finsupp.sub_apply]; ring
      rw [e, WithZero.exp_sub, map_div₀, ← h, div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      exact artin_galois_iff_lem_392.1 hf' P
    · rw [he, Finsupp.sub_apply, WithZero.exp_sub, map_div₀, ← h, div_eq_mul_inv, div_eq_mul_inv]
      gcongr
      exact artin_galois_iff_lem_392.1 hf P
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq ((matrixDef_200 (D - D₁)).map (LinearMap.mulLeft k s))
    ((matrixDef_200 (D - D₂)).map (LinearMap.mulLeft k s'))
  have hi := (Submodule.finrank_mono hinf).trans (Submodule.finrank_map_le _ _)
  rw [hrank h0, hrank h_deriv_hyp_28] at hsup
  have d₁ := IsPolyCoeffNatDegLePred6 hs h0
  have d₂ := IsPolyCoeffNatDegLePred6 hs' h_deriv_hyp_28
  have e := deg_eq_lem_80 hD
  simp only [map_sub] at hD
  have e₁ := deg_eq_lem_80 (D := D - D₁) (by rw [map_sub]; omega)
  have e₂ := deg_eq_lem_80 (D := D - D₂) (by rw [map_sub]; omega)
  have e₀ := deg_eq_lem_80 (D := D) (by omega)
  simp only [map_sub] at e e₁ e₂
  refine (Submodule.eq_of_le_of_finrank_le (sup_le (hle hs) (hle hs')) ?_).symm
  change ArtinGaloisNs1868.V.tensorLiouvilleDef_12 D ≤ _
  change _ ≤ ArtinGaloisNs1868.V.tensorLiouvilleDef_12 _ at hi
  omega

end Arithmetic2.CurveReduction
