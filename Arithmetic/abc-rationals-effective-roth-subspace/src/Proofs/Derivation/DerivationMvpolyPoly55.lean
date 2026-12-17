import Proofs.WittVector.WittNumberFieldDerivation2

noncomputable section

namespace aux_sym_4781.AuxNs6255

open Polynomial aux_sym_4249 aux_sym_5167 aux_sym_5167.D

section
variable {K : Type} [Field K]

def mvpolyAlgHomAevalDef_29 (m j : K) : AuxStruct153 K →ₐ[K] AuxStruct153 K :=
  MvPolynomial.aeval ![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1]

def mvpolyAlgHomAevalDef_15 (m j : K) : AuxStruct153 K →ₐ[K] AuxStruct153 K :=
  MvPolynomial.aeval
    ![MvPolynomial.C m⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C j * MvPolynomial.X 1),
      MvPolynomial.C m⁻¹ * MvPolynomial.X 1]

@[simp] theorem mvpoly_lem_240 (m j : K) :
    mvpolyAlgHomAevalDef_29 m j (MvPolynomial.X 0) =
      MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) := by
  simp [mvpolyAlgHomAevalDef_29]

@[simp] theorem mvpoly_eq_lem_74 (m j : K) :
    mvpolyAlgHomAevalDef_29 m j (MvPolynomial.X 1) = MvPolynomial.C m * MvPolynomial.X 1 := by
  simp [mvpolyAlgHomAevalDef_29]

@[simp] theorem mvpoly_eq_lem_156 (m j c : K) :
    mvpolyAlgHomAevalDef_29 m j (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [mvpolyAlgHomAevalDef_29]

def mvpolyMatrixAlgHomDef_5 {m : K} (hm : m ≠ 0) (j : K) : AuxStruct153 K ≃ₐ[K] AuxStruct153 K :=
  AlgEquiv.ofAlgHom (mvpolyAlgHomAevalDef_29 m j) (mvpolyAlgHomAevalDef_15 m j)
    (by
      have h : MvPolynomial.C m * MvPolynomial.C m⁻¹ = (1 : AuxStruct153 K) := by
        rw [← map_mul, mul_inv_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [mvpolyAlgHomAevalDef_15, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_add, mvpoly_eq_lem_156,
          mvpoly_lem_240, mvpoly_eq_lem_74]
        linear_combination (MvPolynomial.X 0 : AuxStruct153 K) * h
      · simp only [mvpolyAlgHomAevalDef_15, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, mvpoly_eq_lem_156,
          mvpoly_eq_lem_74]
        linear_combination (MvPolynomial.X 1 : AuxStruct153 K) * h)
    (by
      have h : MvPolynomial.C m⁻¹ * MvPolynomial.C m = (1 : AuxStruct153 K) := by
        rw [← map_mul, inv_mul_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.zero_eta, mvpoly_lem_240,
          AlgHom.coe_id, id_eq]
        simp only [mvpolyAlgHomAevalDef_15, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (MvPolynomial.X 0 : AuxStruct153 K) * h
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.mk_one, mvpoly_eq_lem_74,
          AlgHom.coe_id, id_eq]
        simp only [mvpolyAlgHomAevalDef_15, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (MvPolynomial.X 1 : AuxStruct153 K) * h)

private theorem aux_eq_lem_8628 {m : K} (hm : m ≠ 0) (j : K) (p : AuxStruct153 K) :
    mvpolyMatrixAlgHomDef_5 hm j p = mvpolyAlgHomAevalDef_29 m j p := rfl

private theorem mvpoly_lem_45 (m j : K) (i : Fin 2) :
    (mvpolyAlgHomAevalDef_29 m j (MvPolynomial.X i)).IsHomogeneous 1 := by
  have hX : ∀ i : Fin 2, (MvPolynomial.X i : AuxStruct153 K).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X K
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, mvpoly_lem_240, mvpoly_eq_lem_74]
  · exact ((hX 0).sub ((hX 1).C_mul j)).C_mul m
  · exact (hX 1).C_mul m

private theorem aux_lem_9558 (m j : K) {p : AuxStruct153 K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (mvpolyAlgHomAevalDef_29 m j p).IsHomogeneous n := by
  have h := hp.aeval _ fun i => by simpa [mvpolyAlgHomAevalDef_29] using mvpoly_lem_45 m j i
  rwa [one_mul] at h

private theorem mvpoly_le_lem_352 (m j : K) (p : AuxStruct153 K) :
    (mvpolyAlgHomAevalDef_29 m j p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← p.sum_homogeneousComponent, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (aux_lem_9558 m j
    (MvPolynomial.homogeneousComponent_isHomogeneous i p)).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

private theorem mvpoly_ring_hom_lem_2 {L : Type} [Field L] (φ : K →+* L) (m j : K) :
    (MvPolynomial.map φ).comp (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K) =
      (mvpolyAlgHomAevalDef_29 (φ m) (φ j) : AuxStruct153 L →+* AuxStruct153 L).comp (MvPolynomial.map φ) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

private theorem mvpoly_lem_246 (m j : K) (p : AuxStruct153 K) :
    MvPolynomial.pderiv 0 (mvpolyAlgHomAevalDef_29 m j p) =
        MvPolynomial.C m * mvpolyAlgHomAevalDef_29 m j (MvPolynomial.pderiv 0 p) ∧
      MvPolynomial.pderiv 1 (mvpolyAlgHomAevalDef_29 m j p) =
        MvPolynomial.C m * mvpolyAlgHomAevalDef_29 m j (MvPolynomial.pderiv 1 p) -
          MvPolynomial.C (m * j) * mvpolyAlgHomAevalDef_29 m j (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ring
  | mul_X p i ih =>
    fin_cases i <;>
    · simp [Derivation.leibniz, ih.1, ih.2]
      constructor <;> ring

private theorem mvpoly_ring_hom_lem_12 (G : (AuxStruct153 K)[X]) (α β m j : K) (lam : AuxStruct153 K) :
    aux_sym_9992 (G.map (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K)) (m * (α + j * β)) (m * β)
             (MvPolynomial.C (m ^ 2) * mvpolyAlgHomAevalDef_29 m j lam) =
      C (MvPolynomial.C (m ^ 2)) * (aux_sym_9992 G α β lam).map (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K) := by
  ext1 n
  simp only [aux_sym_9992, coeff_add, coeff_C_mul, mvpoly_coeff_eq_lem_25, coeff_map, coeff_derivative, RingHom.coe_coe,
    (mvpoly_lem_246 m j _).1, (mvpoly_lem_246 m j _).2]
  simp only [map_mul, map_add, map_pow, mvpoly_eq_lem_156, map_natCast, map_one]
  ring

private theorem norm_iff_of_poly_lem {R : Type} [CommRing R] {G H : R[X]} {u : R} (hu : IsUnit u)
    (h : R) :
    h ∣ Algebra.norm R (AdjoinRoot.mk G (C u * H)) ↔ h ∣ Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]
  exact ((hu.map (AdjoinRoot.of G)).map (Algebra.norm R)).dvd_mul_left

theorem mvpoly_eval_lem_10 (m j : K) (x z : K) (p : AuxStruct153 K) :
    MvPolynomial.eval ![x, z] (mvpolyAlgHomAevalDef_29 m j p) =
      MvPolynomial.eval ![m * (x - j * z), m * z] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => fin_cases i <;> simp [ih]

theorem ring_hom_of_poly_lem {G : (AuxStruct153 K)[X]} (hG : G.Monic) (m j : K) :
    aux_sym_81 (G.map (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K))
            (derivative (G.map (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K))) =
      mvpolyAlgHomAevalDef_29 m j (aux_sym_81 G (derivative G)) := by
  rw [derivative_map, aux_sym_81, aux_sym_81]
  exact (aux_sym_4781.norm_of_poly_ring_hom_lem_2 (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K) hG (derivative G)).symm

theorem mvpoly_ring_hom_lem_15 {a N : ℕ} {G : (AuxStruct153 K)[X]} {α β : K} {lam : AuxStruct153 K}
    (hD : AuxStruct29 a N G α β lam) {m : K} (hm : m ≠ 0) (j : K) :
    AuxStruct29 a N (G.map (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K)) (m * (α + j * β)) (m * β)
      (MvPolynomial.C (m ^ 2) * mvpolyAlgHomAevalDef_29 m j lam) where
  a1 := hD.a1
  N2 := hD.N2
  form := ⟨hD.form.monic.map _, by rw [hD.form.monic.natDegree_map, hD.form.deg], fun i hi => by
    rw [coeff_map]
    exact aux_lem_9558 m j (hD.form.hom i hi)⟩
  aux_sym_6910 := (aux_lem_9558 m j hD.aux_sym_6910).C_mul _
  aux_sym_4779 := by
    let ι := algebraMap K (AlgebraicClosure K)
    rw [Polynomial.map_map, mvpoly_ring_hom_lem_2, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv
      (mvpolyMatrixAlgHomDef_5 ((map_ne_zero ι).2 hm) (ι j)).toRingEquiv).toMulEquiv).2 hD.aux_sym_4779
  R := by
    intro h h1 h2
    let e := mvpolyMatrixAlgHomDef_5 hm j
    have hu : IsUnit (MvPolynomial.C (m ^ 2) : AuxStruct153 K) := (pow_ne_zero 2 hm).isUnit.map _
    rw [ring_hom_of_poly_lem hD.form.monic] at h1
    rw [mvpoly_ring_hom_lem_12, aux_sym_81, norm_iff_of_poly_lem hu,
      ← aux_sym_4781.norm_of_poly_ring_hom_lem_2 (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K) hD.form.monic] at h2
    have aux_sym_5336 : e.symm h ∣ aux_sym_81 G (derivative G) := by
      have := map_dvd e.symm h1
      rwa [← aux_eq_lem_8628 hm j, AlgEquiv.symm_apply_apply] at this
    have aux_sym_5555 : e.symm h ∣ aux_sym_81 G (aux_sym_9992 G α β lam) := by
      have := map_dvd e.symm h2
      rwa [RingHom.coe_coe, ← aux_eq_lem_8628 hm j, AlgEquiv.symm_apply_apply] at this
    have aux_sym_8921 : h.totalDegree ≤ (e.symm h).totalDegree := by
      simpa [e, ← aux_eq_lem_8628 hm j] using mvpoly_le_lem_352 m j (e.symm h)
    have := hD.R _ aux_sym_5336 aux_sym_5555
    omega

theorem mvpoly_ring_hom_lem_4 {a N : ℕ} {G : (AuxStruct153 K)[X]} (hG : AuxNs781 a N G) (m j s t : K)
    (h_step_15035 : 1 + j * t ≠ 0) :
    (G.map (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K)).eval₂ (MvPolynomial.eval ![1, t / (1 + j * t)])
        ((m / (1 + j * t)) ^ a * s) =
      (m / (1 + j * t)) ^ (a * N) * G.eval₂ (MvPolynomial.eval ![1, t]) s := by
  have hf : (MvPolynomial.eval ![1, t / (1 + j * t)]).comp (mvpolyAlgHomAevalDef_29 m j : AuxStruct153 K →+* AuxStruct153 K) =
      MvPolynomial.eval ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    refine RingHom.ext fun p => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, mvpoly_eval_lem_10]
    congr 2
    ext i
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
  rw [eval₂_map, hf, mvpoly_eval_lem_4 hG]

end

end aux_sym_4781.AuxNs6255
