module

public import Proofs.ArtinGalois.SchemeSettingMvpolyPoly54
public import Proofs.SchemesCurves.SchemeSettingIdealPrimeLe
public import Proofs.SchemesCurves.PolynomialRingsNs260SchemesCurvesEq

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting

open MvPolynomial Arithmetic2.V.EffectiveForm

variable {K : Type} [Field K]

namespace SchemesCurvesNs632

private theorem deriv_sum_eq_of_mvpoly_poly_lem_144 {R M σ : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] [Fintype σ] (D : Derivation R K M) (z : σ → K)
    (q : MvPolynomial σ ℤ) :
    D (aeval z q) = ∑ l, aeval z (pderiv l q) • D (z l) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c =>
    simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_smul]
  | mul_X p i hp =>
    have e : ∀ l, aeval z (pderiv l (p * X i)) • D (z l) =
        z i • (aeval z (pderiv l p) • D (z l)) +
          (if l = i then aeval z p • D (z i) else 0) := by
      intro l
      rw [Derivation.leibniz, pderiv_X]
      by_cases h : l = i
      · subst h; simp [add_smul, mul_smul, add_comm]
      · simp [h, mul_smul]
    rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, ← Finset.smul_sum, ← hp,
      Finset.sum_ite_eq']
    simp [Derivation.leibniz, add_comm]

theorem mvpoly_poly_mem_lem_236 {σ : Type} {B : Subring K} (z : σ → K) (hz : ∀ m, z m ∈ B)
    (p : MvPolynomial σ ℤ) : aeval z p ∈ B := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using B.add_mem hp hq
  | mul_X p m hp => simpa using B.mul_mem hp (hz m)


variable [CharZero K] {n : ℕ} {y : Fin 0 → K}

def polynomialRingsDef_294 (A : SchemesCurvesNs632 y n) :
    Matrix (Fin A.s) (Fin A.s) (MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ) :=
  Matrix.of fun i j => pderiv (.inr (.inr j)) (A.ρ i)

def mvpolyPolyDef_386 (A : SchemesCurvesNs632 y n) (j : Fin A.s) (l : Fin n) :
    MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ :=
  -(A.inv * ∑ i, (polynomialRingsDef_294 A).adjugate j i * pderiv (.inr (.inl l)) (A.ρ i))

theorem sum_eq_lem_1296 {R M : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] (D : Derivation R K M) (A : SchemesCurvesNs632 y n) (j : Fin A.s) :
    D (A.x (.inr j)) =
      ∑ l, aeval (Sum.elim y A.x) (mvpolyPolyDef_386 A j l) • D (A.x (.inl l)) := by
  set z := Sum.elim y A.x
  set J : Matrix (Fin A.s) (Fin A.s) K := (aeval z).toRingHom.mapMatrix (polynomialRingsDef_294 A)
  have artin_galois_le_lem_3434 : ∀ i, ∑ j', J i j' • D (A.x (.inr j')) =
      -∑ l, aeval z (pderiv (.inr (.inl l)) (A.ρ i)) • D (A.x (.inl l)) := by
    intro i
    have h := deriv_sum_eq_of_mvpoly_poly_lem_144 D z (A.ρ i)
    rw [A.root i, map_zero, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa [J, z, polynomialRingsDef_294] using h.symm
  have diff_det_eq_of_matrix_lem_6 : aeval z A.inv * J.det = 1 := by
    have h := A.unit
    rw [map_mul] at h
    rw [← h, show J.det = aeval z (polynomialRingsDef_294 A).det from
      (RingHom.map_det (aeval z).toRingHom (polynomialRingsDef_294 A)).symm]
    rfl
  have hadj : ∀ j i, aeval z ((polynomialRingsDef_294 A).adjugate j i) = J.adjugate j i := by
    intro j i
    rw [show J.adjugate = (aeval z).toRingHom.mapMatrix (polynomialRingsDef_294 A).adjugate from
      (RingHom.map_adjugate _ _).symm]
    rfl
  have h_step_hyp_59492 : J.det • D (A.x (.inr j)) = ∑ i, J.adjugate j i •
      -∑ l, aeval z (pderiv (.inr (.inl l)) (A.ρ i)) • D (A.x (.inl l)) := by
    simp_rw [← artin_galois_le_lem_3434, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    simp
  calc D (A.x (.inr j)) = aeval z A.inv • (J.det • D (A.x (.inr j))) := by
        rw [smul_smul, diff_det_eq_of_matrix_lem_6, one_smul]
    _ = _ := by
        rw [h_step_hyp_59492]
        simp only [mvpolyPolyDef_386, map_neg, map_mul, map_sum, hadj, Finset.smul_sum, smul_neg,
          Finset.sum_neg_distrib, smul_smul, neg_smul, Finset.mul_sum, Finset.sum_smul]
        rw [Finset.sum_comm]

theorem schemes_curves_mem_lem_318 {ι : Type} {x : ι → K} (h : gen x = ⊤) (F : Subfield K)
    (hF : ∀ i, x i ∈ F) (w : K) : w ∈ F := by
  let F' : IntermediateField ℚ K :=
    { F with algebraMap_mem' := fun q => by simp }
  have hle : gen x ≤ F' := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hF i)
  exact hle (h ▸ IntermediateField.mem_top)

private def linearRecurrenceDef_196 {R M : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] (D : Derivation R K M) (V : Submodule K M) : Subfield K where
  carrier := {w | D w ∈ V}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz] at *
    exact V.add_mem (V.smul_mem _ hb) (V.smul_mem _ ha)
  one_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact V.add_mem ha hb
  zero_mem' := by simp
  neg_mem' ha := by
    simp only [Set.mem_ofPred_eq, map_neg] at *
    exact V.neg_mem ha
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq, Derivation.leibniz_inv] at *
    exact V.smul_mem _ ha


section Independent

open scoped IntermediateField.algebraAdjoinAdjoin

variable {k : Type} [Field k] [Algebra k K]

private theorem schemes_curves_eq_lem_3406 (A : SchemesCurvesNs632 y n) (w : K) :
    KaehlerDifferential.D (IntermediateField.adjoin k (Set.range fun l => A.x (.inl l))) K w =
      0 := by
  set L := IntermediateField.adjoin k (Set.range fun l => A.x (.inl l))
  have hu : ∀ l, KaehlerDifferential.D L K (A.x (.inl l)) = 0 := fun l =>
    (KaehlerDifferential.D L K).map_algebraMap
      (⟨A.x (.inl l), IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩ : L)
  have hmem := schemes_curves_mem_lem_318 A.top (linearRecurrenceDef_196 (KaehlerDifferential.D L K) ⊥) ?_ w
  · exact (Submodule.mem_bot K).mp hmem
  rintro (i | m)
  · exact i.elim0
  · change KaehlerDifferential.D L K (A.x m) ∈ (⊥ : Submodule K _)
    rw [Submodule.mem_bot]
    rcases m with l | j
    · exact hu l
    · rw [sum_eq_lem_1296 _ A j]
      exact Finset.sum_eq_zero fun l _ => by rw [hu l, smul_zero]

private theorem schemes_curves_eq_lem_2968 (A : SchemesCurvesNs632 y n) (matrix_linear_mem_lem_1702 : HasTrdeg k K n) :
    IsTranscendenceBasis k fun l => A.x (.inl l) := by
  classical
  set u : Fin n → K := fun l => A.x (.inl l)
  set L := IntermediateField.adjoin k (Set.range u)
  have hsub : Subsingleton Ω[K⁄L] := by
    have key : ∀ ω : Ω[K⁄L], ω = 0 := by
      intro ω
      have hω : ω ∈ Submodule.span K (Set.range (KaehlerDifferential.D L K)) := by
        rw [KaehlerDifferential.span_range_derivation]; trivial
      induction hω using Submodule.span_induction with
      | mem x hx => obtain ⟨w, rfl⟩ := hx; exact schemes_curves_eq_lem_3406 A w
      | zero => rfl
      | add _ _ _ _ h1 h2 => rw [h1, h2, add_zero]
      | smul c _ _ h => rw [h, smul_zero]
    exact ⟨fun a b => by rw [key a, key b]⟩
  have : Algebra.FormallyUnramified L K := ⟨hsub⟩
  have hfg : (⊤ : IntermediateField L K).FG := by
    refine ⟨Finset.univ.image A.x, ?_⟩
    rw [eq_top_iff]
    intro w _
    refine schemes_curves_mem_lem_318 A.top
      (IntermediateField.adjoin L (↑(Finset.univ.image A.x) : Set K)).toSubfield ?_ w
    rintro (i | m)
    · exact i.elim0
    · exact IntermediateField.subset_adjoin L _ (by simp)
  have : Algebra.EssFiniteType L K := IntermediateField.fg_top_iff.mp hfg
  have : Algebra.IsSeparable L K := Algebra.FormallyUnramified.isSeparable L K
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range u)) K :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range u)) L K
  obtain ⟨s, hs⟩ := matrix_linear_mem_lem_1702
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k u
    hs.cardinalMk_eq_trdeg.le

end Independent

section Presentation

variable (k : Type) [Field k]

private abbrev MvpolyPolyStruct170 (n s : ℕ) : Type := MvPolynomial (Fin s ⊕ Unit) (MvPolynomial (Fin n) k)

private def mvpolyPolyDef_252 (n s : ℕ) : Fin 0 ⊕ Fin n ⊕ Fin s → MvpolyPolyStruct170 k n s :=
  Sum.elim (fun i => i.elim0) (Sum.elim (fun l => C (X l)) (fun j => X (.inl j)))

private def mvpolyPolyDef_1164 (n s : ℕ) : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ →ₐ[ℤ] MvpolyPolyStruct170 k n s :=
  aeval (mvpolyPolyDef_252 k n s)

private def detDef_30 (A : SchemesCurvesNs632 y n) : Fin A.s ⊕ Unit → MvpolyPolyStruct170 k n A.s :=
  Sum.elim (fun i => mvpolyPolyDef_1164 k n A.s (A.ρ i))
    (fun _ => X (.inr ()) * mvpolyPolyDef_1164 k n A.s (polynomialRingsDef_294 A).det - 1)

private abbrev MvpolyPolyIdealStruct14 (A : SchemesCurvesNs632 y n) : Type :=
  MvpolyPolyStruct170 k n A.s ⧸ Ideal.span (Set.range (detDef_30 k A))

private theorem deriv_eq_of_mvpoly_poly_lem_62 {s : ℕ} (a : Fin s) (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ) :
    pderiv (.inl a) (mvpolyPolyDef_1164 k n s g) = mvpolyPolyDef_1164 k n s (pderiv (.inr (.inr a)) g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [mvpolyPolyDef_1164]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add]
    rw [show mvpolyPolyDef_1164 k n s (X m) = mvpolyPolyDef_252 k n s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [mvpolyPolyDef_252, pderiv_X]
    · simp [mvpolyPolyDef_252, pderiv_X, Pi.single_apply]

private theorem deriv_eq_zero_of_mvpoly_poly_lem_56 {s : ℕ} (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ) :
    pderiv (.inr ()) (mvpolyPolyDef_1164 k n s g) = 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [mvpolyPolyDef_1164]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p m hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, mul_zero, add_zero]
    rw [show mvpolyPolyDef_1164 k n s (X m) = mvpolyPolyDef_252 k n s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [mvpolyPolyDef_252]
    · simp [mvpolyPolyDef_252, pderiv_X]

variable (A : SchemesCurvesNs632 y n)

private def matrixLinearDef_198 : Algebra.PreSubmersivePresentation (MvPolynomial (Fin n) k) (MvpolyPolyIdealStruct14 k A)
    (Fin A.s ⊕ Unit) (Fin A.s ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := detDef_30 k A) id Function.injective_id

private theorem matrix_deriv_eq_lem_2 (i j : Fin A.s ⊕ Unit) :
    (matrixLinearDef_198 k A).jacobiMatrix i j = pderiv i (detDef_30 k A j) :=
  Algebra.PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ i j

private theorem matrix_det_deriv_eq_lem_24 : (matrixLinearDef_198 k A).jacobiMatrix.det =
    mvpolyPolyDef_1164 k n A.s (polynomialRingsDef_294 A).det * mvpolyPolyDef_1164 k n A.s (polynomialRingsDef_294 A).det := by
  set M := (matrixLinearDef_198 k A).jacobiMatrix
  have h21 : M.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun u b => ?_
    cases u
    simp [M, Matrix.toBlocks₂₁, matrix_deriv_eq_lem_2, detDef_30, deriv_eq_zero_of_mvpoly_poly_lem_56]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  · have : M.toBlocks₁₁ = (mvpolyPolyDef_1164 k n A.s).toRingHom.mapMatrix (polynomialRingsDef_294 A).transpose := by
      refine Matrix.ext fun a b => ?_
      simp [M, Matrix.toBlocks₁₁, matrix_deriv_eq_lem_2, detDef_30, deriv_eq_of_mvpoly_poly_lem_62, polynomialRingsDef_294]
    rw [this, ← RingHom.map_det, Matrix.det_transpose]
    rfl
  · rw [Matrix.det_unique]
    simp [M, Matrix.toBlocks₂₂, matrix_deriv_eq_lem_2, detDef_30, deriv_eq_zero_of_mvpoly_poly_lem_56, pderiv_X]

private theorem det_prop_of_matrix_zmod_lem : IsUnit (algebraMap (MvpolyPolyStruct170 k n A.s) (MvpolyPolyIdealStruct14 k A)
    (mvpolyPolyDef_1164 k n A.s (polynomialRingsDef_294 A).det)) := by
  refine isUnit_iff_exists_inv.mpr
    ⟨algebraMap _ (MvpolyPolyIdealStruct14 k A) (X (Sum.inr ()) : MvpolyPolyStruct170 k n A.s), ?_⟩
  rw [← map_mul, mul_comm, ← map_one (algebraMap (MvpolyPolyStruct170 k n A.s) (MvpolyPolyIdealStruct14 k A)),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨.inr (), rfl⟩

private def matrixLinearDef_1224 : Algebra.SubmersivePresentation (MvPolynomial (Fin n) k) (MvpolyPolyIdealStruct14 k A)
    (Fin A.s ⊕ Unit) (Fin A.s ⊕ Unit) where
  __ := matrixLinearDef_198 k A
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, matrix_det_deriv_eq_lem_24, map_mul]
    exact (det_prop_of_matrix_zmod_lem k A).mul (det_prop_of_matrix_zmod_lem k A)

private theorem mvpoly_poly_eq_lem_1396 : Algebra.Etale (MvPolynomial (Fin n) k) (MvpolyPolyIdealStruct14 k A) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin n) k)
      (MvpolyPolyIdealStruct14 k A) :=
    (matrixLinearDef_1224 k A).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  infer_instance

end Presentation

section Quotient

variable (k : Type) [Field k] [Algebra k K] (A : SchemesCurvesNs632 y n)

private def mvpolyPolyDef_1238 : MvpolyPolyStruct170 k n A.s →+* K :=
  eval₂Hom (aeval fun l => A.x (.inl l) : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom
    (Sum.elim (fun j => A.x (.inr j)) fun _ => aeval (Sum.elim y A.x) A.inv)

private theorem schemes_curves_eq_of_mvpoly_poly_lem_58 (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ) :
    mvpolyPolyDef_1238 k A (mvpolyPolyDef_1164 k n A.s g) = aeval (Sum.elim y A.x) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [mvpolyPolyDef_1164]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    rw [map_mul, map_mul, hp, map_mul]
    congr 1
    rw [show mvpolyPolyDef_1164 k n A.s (X m) = mvpolyPolyDef_252 k n A.s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [mvpolyPolyDef_252, mvpolyPolyDef_1238]
    · simp [mvpolyPolyDef_252, mvpolyPolyDef_1238]

private theorem ideal_le_lem_98 :
    Ideal.span (Set.range (detDef_30 k A)) ≤ RingHom.ker (mvpolyPolyDef_1238 k A) := by
  rw [Ideal.span_le]
  rintro _ ⟨i | _, rfl⟩
  · simp [detDef_30, schemes_curves_eq_of_mvpoly_poly_lem_58, A.root i]
  · have h : aeval (Sum.elim y A.x) A.inv * aeval (Sum.elim y A.x) (polynomialRingsDef_294 A).det = 1 := by
      rw [← map_mul]; exact A.unit
    simp only [SetLike.mem_coe, RingHom.mem_ker, detDef_30, Sum.elim_inr, map_sub, map_mul, map_one,
      schemes_curves_eq_of_mvpoly_poly_lem_58]
    rw [show mvpolyPolyDef_1238 k A (X (Sum.inr ())) = aeval (Sum.elim y A.x) A.inv by simp [mvpolyPolyDef_1238], h,
      sub_self]

private def mvpolyPolyIdealDef_100 : MvpolyPolyIdealStruct14 k A →+* K :=
  Ideal.Quotient.lift _ (mvpolyPolyDef_1238 k A) fun _ ha => RingHom.mem_ker.mp (ideal_le_lem_98 k A ha)

private theorem schemes_curves_eq_of_mvpoly_poly_lem_158 (r : MvPolynomial (Fin n) k) :
    mvpolyPolyIdealDef_100 k A (algebraMap _ (MvpolyPolyIdealStruct14 k A) r) = aeval (fun l => A.x (.inl l)) r := by
  rw [IsScalarTower.algebraMap_apply _ (MvpolyPolyStruct170 k n A.s) (MvpolyPolyIdealStruct14 k A),
    Ideal.Quotient.algebraMap_eq, mvpolyPolyIdealDef_100, Ideal.Quotient.lift_mk]
  simp [mvpolyPolyDef_1238]

private theorem schemes_curves_mem_lem_172 (c : MvpolyPolyIdealStruct14 k A) :
    mvpolyPolyIdealDef_100 k A c ∈ Algebra.adjoin k (Set.range A.x) := by
  set B := Algebra.adjoin k (Set.range A.x)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [mvpolyPolyIdealDef_100, Ideal.Quotient.lift_mk]
  induction g using MvPolynomial.induction_on with
  | C r =>
    have hr : aeval (fun l => A.x (.inl l)) r ∈
        Algebra.adjoin k (Set.range fun l => A.x (.inl l)) := by
      rw [← MvPolynomial.aeval_range]; exact ⟨r, rfl⟩
    have hle : Algebra.adjoin k (Set.range fun l => A.x (.inl l)) ≤ B :=
      Algebra.adjoin_mono (by rintro _ ⟨l, rfl⟩; exact ⟨.inl l, rfl⟩)
    simpa [mvpolyPolyDef_1238] using hle hr
  | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
  | mul_X p m hp =>
    rw [map_mul]
    refine B.mul_mem hp ?_
    rcases m with j | _
    · have h : A.x (.inr j) ∈ B := Algebra.subset_adjoin ⟨.inr j, rfl⟩
      simpa [mvpolyPolyDef_1238] using h
    · simp only [mvpolyPolyDef_1238, coe_eval₂Hom, eval₂_X, Sum.elim_inr]
      refine mvpoly_poly_mem_lem_236 (B := B.toSubring) _ (fun m => ?_) _
      rcases m with i | m
      · exact i.elim0
      · exact Algebra.subset_adjoin ⟨m, rfl⟩

private def surjDef_8 : MvpolyPolyIdealStruct14 k A →+* Algebra.adjoin k (Set.range A.x) :=
  (mvpolyPolyIdealDef_100 k A).codRestrict _ (schemes_curves_mem_lem_172 k A)

private theorem surj_exists_lem_18 : Function.Surjective (surjDef_8 k A) := by
  rintro ⟨b, hb⟩
  suffices ∃ c, mvpolyPolyIdealDef_100 k A c = b by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, Subtype.ext hc⟩
  induction hb using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨m, rfl⟩ := hw
    rcases m with l | j
    · exact ⟨algebraMap (MvPolynomial (Fin n) k) (MvpolyPolyIdealStruct14 k A) (X l), by
        rw [schemes_curves_eq_of_mvpoly_poly_lem_158, aeval_X]⟩
    · refine ⟨Ideal.Quotient.mk _ (X (.inl j)), ?_⟩
      simp [mvpolyPolyIdealDef_100, mvpolyPolyDef_1238]
  | algebraMap r =>
    exact ⟨algebraMap (MvPolynomial (Fin n) k) (MvpolyPolyIdealStruct14 k A) (C r), by
      rw [schemes_curves_eq_of_mvpoly_poly_lem_158, aeval_C]⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [map_add, hc, hd]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c * d, by rw [map_mul, hc, hd]⟩

private theorem mvpoly_poly_eq_lem_2484 (matrix_linear_mem_lem_1702 : HasTrdeg k K n) :
    (RingHom.ker (surjDef_8 k A)).under (MvPolynomial (Fin n) k) = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  rw [Ideal.mem_bot]
  have h1 : surjDef_8 k A (algebraMap _ _ r) = 0 := hr
  have h2 : aeval (fun l => A.x (.inl l)) r = 0 := by
    rw [← schemes_curves_eq_of_mvpoly_poly_lem_158]
    exact congrArg Subtype.val h1
  exact (schemes_curves_eq_lem_2968 A matrix_linear_mem_lem_1702).1 (h2.trans (map_zero _).symm)

theorem ideal_prime_prop_lem_10 (matrix_linear_mem_lem_1702 : HasTrdeg k K n)
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range A.x))) :
    IsRegularLocalRing (Localization.AtPrime q.asIdeal) := by
  set R := MvPolynomial (Fin n) k
  set φ := surjDef_8 k A
  have := mvpoly_poly_eq_lem_1396 k A
  set q' := q.asIdeal.comap φ
  have : q'.IsPrime := Ideal.comap_isPrime _ _
  set D := Localization.AtPrime q'
  have : IsRegularLocalRing D := prime_prop_of_ideal_lem_12 R _ q'
  have : IsDomain D := Arithmetic2.PolynomialRingsNs260.prime_prop_of_ideal_lem_22 (P := R) q'
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have : (RingHom.ker (algebraMap (MvpolyPolyIdealStruct14 k A) D)).IsPrime := RingHom.ker_isPrime _
  have hle : RingHom.ker (algebraMap (MvpolyPolyIdealStruct14 k A) D) ≤ RingHom.ker φ := by
    intro c hc
    obtain ⟨⟨t, ht⟩, htc⟩ := (IsLocalization.map_eq_zero_iff q'.primeCompl D c).mp hc
    have h1 : φ t * φ c = 0 := by rw [← map_mul, htc, map_zero]
    have matrix_linear_exists_lem_1318 : φ t ≠ 0 := fun h => ht (by
      change φ t ∈ q.asIdeal
      rw [h]
      exact q.asIdeal.zero_mem)
    exact (mul_eq_zero.mp h1).resolve_left matrix_linear_exists_lem_1318
  have h_eq_hyp_5534 : (RingHom.ker (algebraMap (MvpolyPolyIdealStruct14 k A) D)).under R =
      (RingHom.ker φ).under R := by
    rw [mvpoly_poly_eq_lem_2484 k A matrix_linear_mem_lem_1702]
    exact le_bot_iff.mp ((Ideal.comap_mono hle).trans (mvpoly_poly_eq_lem_2484 k A matrix_linear_mem_lem_1702).le)
  have det_exists_lem_30 := Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) _ _ hle h_eq_hyp_5534
  let e := RingHom.quotientKerEquivOfSurjective (surj_exists_lem_18 k A)
  let matrixLinearDef_936 : MvpolyPolyIdealStruct14 k A ⧸ RingHom.ker φ →+* D :=
    Ideal.Quotient.lift _ (algebraMap (MvpolyPolyIdealStruct14 k A) D) fun c hc => by
      rw [← det_exists_lem_30] at hc
      exact hc
  let g : Algebra.adjoin k (Set.range A.x) →+* D := matrixLinearDef_936.comp e.symm.toRingHom
  have hg : ∀ c, g (φ c) = algebraMap (MvpolyPolyIdealStruct14 k A) D c := by
    intro c
    have : e.symm (φ c) = Ideal.Quotient.mk _ c := by
      rw [RingEquiv.symm_apply_eq]
      rfl
    change matrixLinearDef_936 (e.symm (φ c)) = _
    rw [this]
    rfl
  let : Algebra (Algebra.adjoin k (Set.range A.x)) D := g.toAlgebra
  have hloc : IsLocalization q.asIdeal.primeCompl D := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨b, hb⟩
      obtain ⟨c, rfl⟩ := surj_exists_lem_18 k A b
      change IsUnit (g (φ c))
      rw [hg]
      exact IsLocalization.map_units D (⟨c, hb⟩ : q'.primeCompl)
    · intro d
      obtain ⟨⟨c, t⟩, hd⟩ := IsLocalization.surj q'.primeCompl d
      refine ⟨⟨φ c, ⟨φ t, t.2⟩⟩, ?_⟩
      change d * g (φ t) = g (φ c)
      rw [hg, hg]
      exact hd
    · intro mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 h
      obtain ⟨c1, rfl⟩ := surj_exists_lem_18 k A mvpoly_poly_eq_lem_1986
      obtain ⟨c2, rfl⟩ := surj_exists_lem_18 k A polynomial_rings_eq_lem_4406
      change g (φ c1) = g (φ c2) at h
      rw [hg, hg] at h
      obtain ⟨⟨t, ht⟩, htc⟩ := IsLocalization.exists_of_eq (M := q'.primeCompl) h
      exact ⟨⟨φ t, ht⟩, by simpa using congrArg φ htc⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.asIdeal.primeCompl D (Localization.AtPrime q.asIdeal)).toRingEquiv

end Quotient

end SchemesCurvesNs632

end Arithmetic2.V.SchemeSetting
