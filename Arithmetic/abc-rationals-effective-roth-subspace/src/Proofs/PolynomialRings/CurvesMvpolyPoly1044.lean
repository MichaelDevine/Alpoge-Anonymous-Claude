import Proofs.WittSubspace.CurvesPolynomialRings362

noncomputable section

namespace ExplicitBounds.Curves

open Polynomial PlacedTensorLiouville Arithmetic2 Arithmetic2.D

section
variable {K : Type} [Field K]

def mvpolyPolyDef_1044 (m j : K) : ArtinGaloisNs1316 K →ₐ[K] ArtinGaloisNs1316 K :=
  MvPolynomial.aeval ![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1]

def mvpolyPolyDef_652 (m j : K) : ArtinGaloisNs1316 K →ₐ[K] ArtinGaloisNs1316 K :=
  MvPolynomial.aeval
    ![MvPolynomial.C m⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C j * MvPolynomial.X 1),
      MvPolynomial.C m⁻¹ * MvPolynomial.X 1]

@[simp] theorem mvpoly_poly_eq_lem_2010 (m j : K) :
    mvpolyPolyDef_1044 m j (MvPolynomial.X 0) =
      MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) := by
  simp [mvpolyPolyDef_1044]

@[simp] theorem mvpoly_poly_eq_lem_862 (m j : K) :
    mvpolyPolyDef_1044 m j (MvPolynomial.X 1) = MvPolynomial.C m * MvPolynomial.X 1 := by
  simp [mvpolyPolyDef_1044]

@[simp] theorem mvpoly_poly_eq_lem_1698 (m j c : K) :
    mvpolyPolyDef_1044 m j (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [mvpolyPolyDef_1044]

def mvpolyPolyDef_1134 {m : K} (hm : m ≠ 0) (j : K) : ArtinGaloisNs1316 K ≃ₐ[K] ArtinGaloisNs1316 K :=
  AlgEquiv.ofAlgHom (mvpolyPolyDef_1044 m j) (mvpolyPolyDef_652 m j)
    (by
      have h : MvPolynomial.C m * MvPolynomial.C m⁻¹ = (1 : ArtinGaloisNs1316 K) := by
        rw [← map_mul, mul_inv_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [mvpolyPolyDef_652, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_add, mvpoly_poly_eq_lem_1698,
          mvpoly_poly_eq_lem_2010, mvpoly_poly_eq_lem_862]
        linear_combination (MvPolynomial.X 0 : ArtinGaloisNs1316 K) * h
      · simp only [mvpolyPolyDef_652, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, mvpoly_poly_eq_lem_1698,
          mvpoly_poly_eq_lem_862]
        linear_combination (MvPolynomial.X 1 : ArtinGaloisNs1316 K) * h)
    (by
      have h : MvPolynomial.C m⁻¹ * MvPolynomial.C m = (1 : ArtinGaloisNs1316 K) := by
        rw [← map_mul, inv_mul_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.zero_eta, mvpoly_poly_eq_lem_2010,
          AlgHom.coe_id, id_eq]
        simp only [mvpolyPolyDef_652, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (MvPolynomial.X 0 : ArtinGaloisNs1316 K) * h
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.mk_one, mvpoly_poly_eq_lem_862,
          AlgHom.coe_id, id_eq]
        simp only [mvpolyPolyDef_652, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (MvPolynomial.X 1 : ArtinGaloisNs1316 K) * h)

private theorem polynomial_rings_eq_lem_3856 {m : K} (hm : m ≠ 0) (j : K) (p : ArtinGaloisNs1316 K) :
    mvpolyPolyDef_1134 hm j p = mvpolyPolyDef_1044 m j p := rfl

private theorem mvpoly_poly_prop_lem_62 (m j : K) (i : Fin 2) :
    (mvpolyPolyDef_1044 m j (MvPolynomial.X i)).IsHomogeneous 1 := by
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : ArtinGaloisNs1316 K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, mvpoly_poly_eq_lem_2010, mvpoly_poly_eq_lem_862]
  · exact ((hX 0).sub ((hX 1).C_mul j)).C_mul m
  · exact (hX 1).C_mul m

private theorem polynomial_rings_prop_lem_588 (m j : K) {p : ArtinGaloisNs1316 K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (mvpolyPolyDef_1044 m j p).IsHomogeneous n := by
  have h := hp.aeval _ fun i => by simpa [mvpolyPolyDef_1044] using mvpoly_poly_prop_lem_62 m j i
  rwa [one_mul] at h

private theorem tot_deg_le_lem_234 (m j : K) (p : ArtinGaloisNs1316 K) :
    (mvpolyPolyDef_1044 m j p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← p.sum_homogeneousComponent, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (polynomial_rings_prop_lem_588 m j
    (MvPolynomial.homogeneousComponent_isHomogeneous i p)).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem mvpoly_poly_eq_lem_482 {L : Type} [Field L] (φ : K →+* L) (m j : K) :
    (MvPolynomial.map φ).comp (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K) =
      (mvpolyPolyDef_1044 (φ m) (φ j) : ArtinGaloisNs1316 L →+* ArtinGaloisNs1316 L).comp (MvPolynomial.map φ) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

private theorem mvpoly_poly_deriv_eq_lem_230 (m j : K) (p : ArtinGaloisNs1316 K) :
    MvPolynomial.pderiv 0 (mvpolyPolyDef_1044 m j p) =
        MvPolynomial.C m * mvpolyPolyDef_1044 m j (MvPolynomial.pderiv 0 p) ∧
      MvPolynomial.pderiv 1 (mvpolyPolyDef_1044 m j p) =
        MvPolynomial.C m * mvpolyPolyDef_1044 m j (MvPolynomial.pderiv 1 p) -
          MvPolynomial.C (m * j) * mvpolyPolyDef_1044 m j (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ring
  | mul_X p i ih =>
    fin_cases i <;>
    · simp [Derivation.leibniz, ih.1, ih.2]
      constructor <;> ring

private theorem mvpoly_poly_eq_lem_1784 (G : (ArtinGaloisNs1316 K)[X]) (α β m j : K) (lam : ArtinGaloisNs1316 K) :
    mvpolyPolyDerivDef_68 (G.map (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K)) (m * (α + j * β)) (m * β)
             (MvPolynomial.C (m ^ 2) * mvpolyPolyDef_1044 m j lam) =
      C (MvPolynomial.C (m ^ 2)) * (mvpolyPolyDerivDef_68 G α β lam).map (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K) := by
  ext1 n
  simp only [mvpolyPolyDerivDef_68, coeff_add, coeff_C_mul, mvpoly_poly_deriv_eq_lem_104, coeff_map, coeff_derivative, RingHom.coe_coe,
    (mvpoly_poly_deriv_eq_lem_230 m j _).1, (mvpoly_poly_deriv_eq_lem_230 m j _).2]
  simp only [map_mul, map_add, map_pow, mvpoly_poly_eq_lem_1698, map_natCast, map_one]
  ring

private theorem polynomial_rings_iff_lem_410 {R : Type} [CommRing R] {G H : R[X]} {u : R} (hu : IsUnit u)
    (h : R) :
    h ∣ Algebra.norm R (AdjoinRoot.mk G (C u * H)) ↔ h ∣ Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]
  exact ((hu.map (AdjoinRoot.of G)).map (Algebra.norm R)).dvd_mul_left

theorem mvpoly_poly_eq_lem_1098 (m j : K) (x z : K) (p : ArtinGaloisNs1316 K) :
    MvPolynomial.eval ![x, z] (mvpolyPolyDef_1044 m j p) =
      MvPolynomial.eval ![m * (x - j * z), m * z] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem deriv_eq_lem_178 {G : (ArtinGaloisNs1316 K)[X]} (hG : G.Monic) (m j : K) :
    tensor_liouville_le_lem_2 (G.map (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K))
            (derivative (G.map (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K))) =
      mvpolyPolyDef_1044 m j (tensor_liouville_le_lem_2 G (derivative G)) := by
  rw [derivative_map, tensor_liouville_le_lem_2, tensor_liouville_le_lem_2]
  exact (ExplicitBounds.matrix_linear_eq_lem_9520 (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K) hG (derivative G)).symm

theorem mvpoly_poly_prop_lem_300 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} {α β : K} {lam : ArtinGaloisNs1316 K}
    (hD : Data2 a N G α β lam) {m : K} (hm : m ≠ 0) (j : K) :
    Data2 a N (G.map (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K)) (m * (α + j * β)) (m * β)
      (MvPolynomial.C (m ^ 2) * mvpolyPolyDef_1044 m j lam) where
  a1 := hD.a1
  N2 := hD.N2
  form := ⟨hD.form.monic.map _, by rw [hD.form.monic.natDegree_map, hD.form.deg], fun i hi => by
    rw [coeff_map]
    exact polynomial_rings_prop_lem_588 m j (hD.form.hom i hi)⟩
  val_fld_4140 := (polynomial_rings_prop_lem_588 m j hD.val_fld_4140).C_mul _
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 := by
    let ι := algebraMap K (AlgebraicClosure K)
    rw [Polynomial.map_map, mvpoly_poly_eq_lem_482, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv
      (mvpolyPolyDef_1134 ((map_ne_zero ι).2 hm) (ι j)).toRingEquiv).toMulEquiv).2 hD.complex_analytic_eq_zero_of_mvpoly_poly_lem_12
  R := by
    intro h h1 h2
    let e := mvpolyPolyDef_1134 hm j
    have hu : IsUnit (MvPolynomial.C (m ^ 2) : ArtinGaloisNs1316 K) := (pow_ne_zero 2 hm).isUnit.map _
    rw [deriv_eq_lem_178 hD.form.monic] at h1
    rw [mvpoly_poly_eq_lem_1784, tensor_liouville_le_lem_2, polynomial_rings_iff_lem_410 hu,
      ← ExplicitBounds.matrix_linear_eq_lem_9520 (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K) hD.form.monic] at h2
    have linear_recurrence_eq_lem_486 : e.symm h ∣ tensor_liouville_le_lem_2 G (derivative G) := by
      have := map_dvd e.symm h1
      rwa [← polynomial_rings_eq_lem_3856 hm j, AlgEquiv.symm_apply_apply] at this
    have linear_recurrence_eq_lem_500 : e.symm h ∣ tensor_liouville_le_lem_2 G (mvpolyPolyDerivDef_68 G α β lam) := by
      have := map_dvd e.symm h2
      rwa [RingHom.coe_coe, ← polynomial_rings_eq_lem_3856 hm j, AlgEquiv.symm_apply_apply] at this
    have IsPolyCoeffNatDegLePred6 : h.totalDegree ≤ (e.symm h).totalDegree := by
      simpa [e, ← polynomial_rings_eq_lem_3856 hm j] using tot_deg_le_lem_234 m j (e.symm h)
    have := hD.R _ linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    omega

theorem mvpoly_poly_eq_lem_658 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) (m j s t : K)
    (h_step_hyp_17044 : 1 + j * t ≠ 0) :
    (G.map (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K)).eval₂ (MvPolynomial.eval ![1, t / (1 + j * t)])
        ((m / (1 + j * t)) ^ a * s) =
      (m / (1 + j * t)) ^ (a * N) * G.eval₂ (MvPolynomial.eval ![1, t]) s := by
  have hf : (MvPolynomial.eval ![1, t / (1 + j * t)]).comp (mvpolyPolyDef_1044 m j : ArtinGaloisNs1316 K →+* ArtinGaloisNs1316 K) =
      MvPolynomial.eval ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, mvpoly_poly_eq_lem_1098]
    congr 2
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
  rw [eval₂_map, hf, mvpoly_poly_eq_lem_314 hG]

end

end ExplicitBounds.Curves
