import Proofs.PolynomialRings.SmoothHypersurfacesDefsConvexMeasureNs88
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces

def mvpolyPolyMatrixDef_56 {n : ℕ} {A : Type} (x : Fin n × Fin n → A) : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => x (i, j)

def mvpolyPolyMvpolyDef_288 {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  subst (mvpolyPolyMatrixDef_56 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)

theorem mvpoly_poly_eq_lem_2128 {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R) :
    (mvpolyPolyMatrixDef_56 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).map (eval x) = mvpolyPolyMatrixDef_56 x := by
  ext i j
  simp [mvpolyPolyMatrixDef_56]

theorem mvpoly_poly_eq_lem_2602 {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R) (F : MvPolynomial (Fin n) R) :
    map (eval x) (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F) = F := by
  rw [map_map]
  have h : (eval x).comp (C : R →+* MvPolynomial (Fin n × Fin n) R) = RingHom.id R := by
    ext a
    simp
  rw [h, map_id]

theorem matrix_linear_eq_of_mvpoly_poly_lem_228 (artin_galois_le_lem_2234 : IsMvpolyPolyEqPred100) {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R)
    (F : MvPolynomial (Fin n) R) : map (eval x) (mvpolyPolyMvpolyDef_288 F) = subst (mvpolyPolyMatrixDef_56 x) F := by
  have h := ((artin_galois_le_lem_2234 n (MvPolynomial (Fin n × Fin n) R)
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)).2.2.2.2.2.1 R (eval x)).1
    (mvpolyPolyMatrixDef_56 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
  rw [mvpoly_poly_eq_lem_2128, mvpoly_poly_eq_lem_2602] at h
  exact h

theorem deriv_coeff_eq_of_mvpoly_poly_lem_6 (artin_galois_le_lem_2234 : IsMvpolyPolyEqPred100) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (r : Fin n × Fin n) (α : ConvexMeasureNs88 n) :
    pderiv r ((mvpolyPolyMvpolyDef_288 F).coeff α) = (X r.2 * mvpolyPolyMvpolyDef_288 (pderiv r.1 F)).coeff α := by
  classical
  have h1 := ((artin_galois_le_lem_2234 n (MvPolynomial (Fin n × Fin n) R) (mvpolyPolyMvpolyDef_288 F)).2.2.2.2.2.2.2.2.2 R (pderiv r)).1 α
  have h2 := (artin_galois_le_lem_2234 n (MvPolynomial (Fin n × Fin n) R)
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)).2.2.2.2.2.2.2.2.2 R (pderiv r)
  have h3 : coeff_abs_eq_lem_2 (pderiv r : Derivation R (MvPolynomial (Fin n × Fin n) R) (MvPolynomial (Fin n × Fin n) R))
      (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F) = 0 := by
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [h2.1 β, coeff_map, pderiv_C]
    simp
  have h4 := h2.2.2.1 (mvpolyPolyMatrixDef_56 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
  have h5 : subst (mvpolyPolyMatrixDef_56 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
      (0 : MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R)) = 0 := by
    unfold subst
    exact map_zero _
  rw [h3, h5, zero_add] at h4
  rw [← h1]
  unfold mvpolyPolyMvpolyDef_288
  rw [h4]
  congr 1
  rw [Finset.sum_eq_single r.1, Finset.sum_eq_single r.2]
  · have : pderiv r (mvpolyPolyMatrixDef_56 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) r.1 r.2) = 1 :=
      pderiv_X_self r
    rw [this, C_1, one_mul, pderiv_map]
  · intro j _ hj
    have : pderiv r (mvpolyPolyMatrixDef_56 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) r.1 j) = 0 :=
      pderiv_X_of_ne (fun h => hj (congrArg Prod.snd h))
    rw [this, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : pderiv r (mvpolyPolyMatrixDef_56 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) i j) = 0 :=
      pderiv_X_of_ne (fun h => hi (congrArg Prod.fst h))
    rw [this, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mvpoly_poly_det_eq_lem_6 (artin_galois_le_lem_2234 : IsMvpolyPolyEqPred100) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (I : Fin n × Fin n → ConvexMeasureNs88 n) (x : Fin n × Fin n → R) :
    eval x ((mvpolyPolyMatrixDef_56 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).det * (trans I (mvpolyPolyMvpolyDef_288 F)).det) =
      (mvpolyPolyMatrixDef_56 x).det * (trans I (subst (mvpolyPolyMatrixDef_56 x) F)).det := by
  have h := ((artin_galois_le_lem_2234 n (MvPolynomial (Fin n × Fin n) R) (mvpolyPolyMvpolyDef_288 F)).2.2.2.2.2.1 R (eval x)).2.2.1 I
  rw [matrix_linear_eq_of_mvpoly_poly_lem_228 artin_galois_le_lem_2234] at h
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, mvpoly_poly_eq_lem_2128, h]

theorem matrix_det_eq_of_mvpoly_poly_lem_4 (artin_galois_le_lem_2234 : IsMvpolyPolyEqPred100) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (I : Fin n × Fin n → ConvexMeasureNs88 n) (x : Fin n × Fin n → R) (hx : mvpolyPolyMatrixDef_56 x = 1) :
    eval x (Matrix.of fun q r => pderiv r ((mvpolyPolyMvpolyDef_288 F).coeff (I q))).det = (trans I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun q r => ?_
  show eval x (pderiv r ((mvpolyPolyMvpolyDef_288 F).coeff (I q))) = (X r.2 * pderiv r.1 F).coeff (I q)
  rw [deriv_coeff_eq_of_mvpoly_poly_lem_6 artin_galois_le_lem_2234, ← coeff_map, map_mul, map_X, matrix_linear_eq_of_mvpoly_poly_lem_228 artin_galois_le_lem_2234, hx, (artin_galois_le_lem_2234 n R (pderiv r.1 F)).1]

theorem matrix_linear_eq_lem_4360 : IsMvpolyPolyEqPred100 → IsMvpolyPolyDetExistsPred → Lift → IsMvpolyPolyExistsPred90 := by
  intro artin_galois_le_lem_2234 tr li n d k L _ _ _ _ _ O F hd hO hF hG
  classical
  obtain ⟨F₀, rfl, hs⟩ := hG
  let f : k →+* O := (algebraMap k L).codRestrict O hO
  letI : Algebra k O := f.toAlgebra
  haveI : IsAlgClosed (FractionRing O) :=
    IsAlgClosed.of_ringEquiv L (FractionRing O) (FractionRing.algEquiv O L).symm.toRingEquiv
  have hF₀ : F₀.IsHomogeneous d := IsHomogeneous.of_map O.subtype_injective hF
  haveI : CharZero (IsLocalRing.ResidueField O) :=
    charZero_of_injective_ringHom ((IsLocalRing.residue O).comp f).injective
  have hb := (artin_galois_le_lem_2234 n O F₀).2.2.2.2.2.1 (IsLocalRing.ResidueField O) (IsLocalRing.residue O)
  obtain ⟨I, hI⟩ := tr n d (IsLocalRing.ResidueField O) (map (IsLocalRing.residue O) F₀) hd
    (hF₀.map _) (hb.2.2.2.2 hs)
  have hu : IsUnit (trans I F₀).det := by
    rw [hb.2.2.1 I, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hI
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hI
  let x₀ : Fin n × Fin n → O := fun r => (1 : Matrix (Fin n) (Fin n) O) r.1 r.2
  have hx₀ : mvpolyPolyMatrixDef_56 x₀ = 1 := rfl
  obtain ⟨x, hx1, hx2⟩ := li k O (Fin n × Fin n) (fun q => (mvpolyPolyMvpolyDef_288 F₀).coeff (I q))
    ((mvpolyPolyMatrixDef_56 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) O)).det * (trans I (mvpolyPolyMvpolyDef_288 F₀)).det) x₀ (by
      rw [map_mul, mvpoly_poly_det_eq_lem_6 artin_galois_le_lem_2234, matrix_det_eq_of_mvpoly_poly_lem_4 artin_galois_le_lem_2234 F₀ I x₀ hx₀, hx₀, (artin_galois_le_lem_2234 n O F₀).1, Matrix.det_one, one_mul]
      exact hu.mul hu)
  rw [mvpoly_poly_det_eq_lem_6 artin_galois_le_lem_2234] at hx2
  have h1 : IsUnit (mvpolyPolyMatrixDef_56 x).det := isUnit_of_mul_isUnit_left hx2
  have h2 : IsUnit (trans I (subst (mvpolyPolyMatrixDef_56 x) F₀)).det := isUnit_of_mul_isUnit_right hx2
  let g₀ : GL (Fin n) O := Matrix.GeneralLinearGroup.mk'' (mvpolyPolyMatrixDef_56 x) h1
  let g : GL (Fin n) L := Matrix.GeneralLinearGroup.map O.subtype g₀
  have hg : g.val = (mvpolyPolyMatrixDef_56 x).map O.subtype := rfl
  have hgi : (g⁻¹).val = (g₀⁻¹).val.map O.subtype := rfl
  have hsub : subst g.val (map O.subtype F₀) = map O.subtype (subst (mvpolyPolyMatrixDef_56 x) F₀) := by
    rw [hg]
    exact (((artin_galois_le_lem_2234 n O F₀).2.2.2.2.2.1 L O.subtype).1 (mvpolyPolyMatrixDef_56 x)).symm
  refine ⟨g, I, fun i j => ⟨?_, ?_⟩, fun q => ?_, ?_⟩
  · rw [hg]
    exact (mvpolyPolyMatrixDef_56 x i j).2
  · rw [hgi]
    exact ((g₀⁻¹).val i j).2
  · obtain ⟨c, hc⟩ := hx1 q
    refine ⟨c, ?_⟩
    rw [hsub, coeff_map, ← matrix_linear_eq_of_mvpoly_poly_lem_228 artin_galois_le_lem_2234, coeff_map, ← hc]
    rfl
  · rw [hsub, ((artin_galois_le_lem_2234 n O (subst (mvpolyPolyMatrixDef_56 x) F₀)).2.2.2.2.2.1 L O.subtype).2.2.1 I, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact (O.valuation_eq_one_iff _).1 h2

end SmoothHypersurfaces
