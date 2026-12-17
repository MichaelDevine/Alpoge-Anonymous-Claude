import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly5
set_option autoImplicit false

noncomputable section

open MvPolynomial

namespace aux_sym_4033

def matrixDef_154 {n : ℕ} {A : Type} (x : Fin n × Fin n → A) : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => x (i, j)

def mvpolyRingHomDef_10 {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R) :
    MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R) :=
  subst (matrixDef_154 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)

theorem mvpoly_eval_eq_lem_37 {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R) :
    (matrixDef_154 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).map (eval x) = matrixDef_154 x := by
  ext i j
  simp [matrixDef_154]

theorem mvpoly_ring_hom_eq_lem_20 {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R) (F : MvPolynomial (Fin n) R) :
    map (eval x) (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F) = F := by
  rw [map_map]
  have h : (eval x).comp (C : R →+* MvPolynomial (Fin n × Fin n) R) = RingHom.id R := by
    ext a
    simp
  rw [h, map_id]

theorem eval_eq_of_mvpoly_lem_29 (aux_sym_6682 : derivationMvpolyMatrixDef_4) {n : ℕ} {R : Type} [CommRing R] (x : Fin n × Fin n → R)
    (F : MvPolynomial (Fin n) R) : map (eval x) (mvpolyRingHomDef_10 F) = subst (matrixDef_154 x) F := by
  have h := ((aux_sym_6682 n (MvPolynomial (Fin n × Fin n) R)
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)).2.2.2.2.2.1 R (eval x)).1
    (matrixDef_154 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
  rw [mvpoly_eval_eq_lem_37, mvpoly_ring_hom_eq_lem_20] at h
  exact h

theorem mvpoly_coeff_eq_lem_34 (aux_sym_6682 : derivationMvpolyMatrixDef_4) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (r : Fin n × Fin n) (α : AuxNs408 n) :
    pderiv r ((mvpolyRingHomDef_10 F).coeff α) = (X r.2 * mvpolyRingHomDef_10 (pderiv r.1 F)).coeff α := by
  classical
  have h1 := ((aux_sym_6682 n (MvPolynomial (Fin n × Fin n) R) (mvpolyRingHomDef_10 F)).2.2.2.2.2.2.2.2.2 R (pderiv r)).1 α
  have h2 := (aux_sym_6682 n (MvPolynomial (Fin n × Fin n) R)
    (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F)).2.2.2.2.2.2.2.2.2 R (pderiv r)
  have h3 : aux_decl_520 (pderiv r : Derivation R (MvPolynomial (Fin n × Fin n) R) (MvPolynomial (Fin n × Fin n) R))
      (map (C : R →+* MvPolynomial (Fin n × Fin n) R) F) = 0 := by
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [h2.1 β, coeff_map, pderiv_C]
    simp
  have h4 := h2.2.2.1 (matrixDef_154 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
  have h5 : subst (matrixDef_154 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R))
      (0 : MvPolynomial (Fin n) (MvPolynomial (Fin n × Fin n) R)) = 0 := by
    unfold subst
    exact map_zero _
  rw [h3, h5, zero_add] at h4
  rw [← h1]
  unfold mvpolyRingHomDef_10
  rw [h4]
  congr 1
  rw [Finset.sum_eq_single r.1, Finset.sum_eq_single r.2]
  · have : pderiv r (matrixDef_154 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) r.1 r.2) = 1 :=
      pderiv_X_self r
    rw [this, C_1, one_mul, pderiv_map]
  · intro j _ hj
    have : pderiv r (matrixDef_154 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) r.1 j) = 0 :=
      pderiv_X_of_ne (fun h => hj (congrArg Prod.snd h))
    rw [this, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : pderiv r (matrixDef_154 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R) i j) = 0 :=
      pderiv_X_of_ne (fun h => hi (congrArg Prod.fst h))
    rw [this, C_0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mvpoly_det_lem_2 (aux_sym_6682 : derivationMvpolyMatrixDef_4) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (I : Fin n × Fin n → AuxNs408 n) (x : Fin n × Fin n → R) :
    eval x ((matrixDef_154 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) R)).det * (trans I (mvpolyRingHomDef_10 F)).det) =
      (matrixDef_154 x).det * (trans I (subst (matrixDef_154 x) F)).det := by
  have h := ((aux_sym_6682 n (MvPolynomial (Fin n × Fin n) R) (mvpolyRingHomDef_10 F)).2.2.2.2.2.1 R (eval x)).2.2.1 I
  rw [eval_eq_of_mvpoly_lem_29 aux_sym_6682] at h
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, mvpoly_eval_eq_lem_37, h]

theorem mvpoly_matrix_eq_lem_3 (aux_sym_6682 : derivationMvpolyMatrixDef_4) {n : ℕ} {R : Type} [CommRing R] (F : MvPolynomial (Fin n) R)
    (I : Fin n × Fin n → AuxNs408 n) (x : Fin n × Fin n → R) (hx : matrixDef_154 x = 1) :
    eval x (Matrix.of fun q r => pderiv r ((mvpolyRingHomDef_10 F).coeff (I q))).det = (trans I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun q r => ?_
  show eval x (pderiv r ((mvpolyRingHomDef_10 F).coeff (I q))) = (X r.2 * pderiv r.1 F).coeff (I q)
  rw [mvpoly_coeff_eq_lem_34 aux_sym_6682, ← coeff_map, map_mul, map_X, eval_eq_of_mvpoly_lem_29 aux_sym_6682, hx, (aux_sym_6682 n R (pderiv r.1 F)).1]

theorem aux_lem_10367 : derivationMvpolyMatrixDef_4 → auxDef_231 → Lift → auxDef_3702 := by
  intro aux_sym_6682 tr li n d k L _ _ _ _ _ O F hd hO hF hG
  classical
  obtain ⟨F₀, rfl, hs⟩ := hG
  let f : k →+* O := (algebraMap k L).codRestrict O hO
  letI : Algebra k O := f.toAlgebra
  haveI : IsAlgClosed (FractionRing O) :=
    IsAlgClosed.of_ringEquiv L (FractionRing O) (FractionRing.algEquiv O L).symm.toRingEquiv
  have hF₀ : F₀.IsHomogeneous d := IsHomogeneous.of_map O.subtype_injective hF
  haveI : CharZero (IsLocalRing.ResidueField O) :=
    charZero_of_injective_ringHom ((IsLocalRing.residue O).comp f).injective
  have hb := (aux_sym_6682 n O F₀).2.2.2.2.2.1 (IsLocalRing.ResidueField O) (IsLocalRing.residue O)
  obtain ⟨I, hI⟩ := tr n d (IsLocalRing.ResidueField O) (map (IsLocalRing.residue O) F₀) hd
    (hF₀.map _) (hb.2.2.2.2 hs)
  have hu : IsUnit (trans I F₀).det := by
    rw [hb.2.2.1 I, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hI
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 hI
  let x₀ : Fin n × Fin n → O := fun r => (1 : Matrix (Fin n) (Fin n) O) r.1 r.2
  have hx₀ : matrixDef_154 x₀ = 1 := rfl
  obtain ⟨x, hx1, hx2⟩ := li k O (Fin n × Fin n) (fun q => (mvpolyRingHomDef_10 F₀).coeff (I q))
    ((matrixDef_154 (X : Fin n × Fin n → MvPolynomial (Fin n × Fin n) O)).det * (trans I (mvpolyRingHomDef_10 F₀)).det) x₀ (by
      rw [map_mul, mvpoly_det_lem_2 aux_sym_6682, mvpoly_matrix_eq_lem_3 aux_sym_6682 F₀ I x₀ hx₀, hx₀, (aux_sym_6682 n O F₀).1, Matrix.det_one, one_mul]
      exact hu.mul hu)
  rw [mvpoly_det_lem_2 aux_sym_6682] at hx2
  have h1 : IsUnit (matrixDef_154 x).det := isUnit_of_mul_isUnit_left hx2
  have h2 : IsUnit (trans I (subst (matrixDef_154 x) F₀)).det := isUnit_of_mul_isUnit_right hx2
  let g₀ : GL (Fin n) O := Matrix.GeneralLinearGroup.mk'' (matrixDef_154 x) h1
  let g : GL (Fin n) L := Matrix.GeneralLinearGroup.map O.subtype g₀
  have hg : g.val = (matrixDef_154 x).map O.subtype := rfl
  have hgi : (g⁻¹).val = (g₀⁻¹).val.map O.subtype := rfl
  have hsub : subst g.val (map O.subtype F₀) = map O.subtype (subst (matrixDef_154 x) F₀) := by
    rw [hg]
    exact (((aux_sym_6682 n O F₀).2.2.2.2.2.1 L O.subtype).1 (matrixDef_154 x)).symm
  refine ⟨g, I, fun i j => ⟨?_, ?_⟩, fun q => ?_, ?_⟩
  · rw [hg]
    exact (matrixDef_154 x i j).2
  · rw [hgi]
    exact ((g₀⁻¹).val i j).2
  · obtain ⟨c, hc⟩ := hx1 q
    refine ⟨c, ?_⟩
    rw [hsub, coeff_map, ← eval_eq_of_mvpoly_lem_29 aux_sym_6682, coeff_map, ← hc]
    rfl
  · rw [hsub, ((aux_sym_6682 n O (subst (matrixDef_154 x) F₀)).2.2.2.2.2.1 L O.subtype).2.2.1 I, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
    exact (O.valuation_eq_one_iff _).1 h2

end aux_sym_4033
