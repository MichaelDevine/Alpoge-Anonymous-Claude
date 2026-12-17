module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldKaehler3
public import Proofs.Ideal.IdealLocalRingLocalizationLe
public import Proofs.MvPolynomial.MvpolyPolyIdealEqZero2

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956

open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable {K : Type} [Field K]

namespace AuxNs4495

private theorem mvpoly_aeval_of_derivation_lem_4 {R M σ : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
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

theorem aeval_mem_of_mvpoly_lem_46 {σ : Type} {B : Subring K} (z : σ → K) (hz : ∀ m, z m ∈ B)
    (p : MvPolynomial σ ℤ) : aeval z p ∈ B := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simpa using B.add_mem hp hq
  | mul_X p m hp => simpa using B.mul_mem hp (hz m)


variable [CharZero K] {n : ℕ} {y : Fin 0 → K}

def auxDef_3176 (A : AuxNs4495 y n) :
    Matrix (Fin A.s) (Fin A.s) (MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ) :=
  Matrix.of fun i j => pderiv (.inr (.inr j)) (A.ρ i)

def mvpolyMatrixSumDef_5 (A : AuxNs4495 y n) (j : Fin A.s) (l : Fin n) :
    MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ :=
  -(A.inv * ∑ i, (auxDef_3176 A).adjugate j i * pderiv (.inr (.inl l)) (A.ρ i))

theorem aeval_sum_of_derivation_lem {R M : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
    [Module K M] [Module R M] (D : Derivation R K M) (A : AuxNs4495 y n) (j : Fin A.s) :
    D (A.x (.inr j)) =
      ∑ l, aeval (Sum.elim y A.x) (mvpolyMatrixSumDef_5 A j l) • D (A.x (.inl l)) := by
  set z := Sum.elim y A.x
  set J : Matrix (Fin A.s) (Fin A.s) K := (aeval z).toRingHom.mapMatrix (auxDef_3176 A)
  have aux_sym_10077 : ∀ i, ∑ j', J i j' • D (A.x (.inr j')) =
      -∑ l, aeval z (pderiv (.inr (.inl l)) (A.ρ i)) • D (A.x (.inl l)) := by
    intro i
    have h := mvpoly_aeval_of_derivation_lem_4 D z (A.ρ i)
    rw [A.root i, map_zero, Fintype.sum_sum_type, Fintype.sum_sum_type] at h
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa [J, z, auxDef_3176] using h.symm
  have aux_sym_6395 : aeval z A.inv * J.det = 1 := by
    have h := A.unit
    rw [map_mul] at h
    rw [← h, show J.det = aeval z (auxDef_3176 A).det from
      (RingHom.map_det (aeval z).toRingHom (auxDef_3176 A)).symm]
    rfl
  have hadj : ∀ j i, aeval z ((auxDef_3176 A).adjugate j i) = J.adjugate j i := by
    intro j i
    rw [show J.adjugate = (aeval z).toRingHom.mapMatrix (auxDef_3176 A).adjugate from
      (RingHom.map_adjugate _ _).symm]
    rfl
  have h_step_52640 : J.det • D (A.x (.inr j)) = ∑ i, J.adjugate j i •
      -∑ l, aeval z (pderiv (.inr (.inl l)) (A.ρ i)) • D (A.x (.inl l)) := by
    simp_rw [← aux_sym_10077, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    simp
  calc D (A.x (.inr j)) = aeval z A.inv • (J.det • D (A.x (.inr j))) := by
        rw [smul_smul, aux_sym_6395, one_smul]
    _ = _ := by
        rw [h_step_52640]
        simp only [mvpolyMatrixSumDef_5, map_neg, map_mul, map_sum, hadj, Finset.smul_sum, smul_neg,
          Finset.sum_neg_distrib, smul_smul, neg_smul, Finset.mul_sum, Finset.sum_smul]
        rw [Finset.sum_comm]

theorem mem_of_subfield_lem {ι : Type} {x : ι → K} (h : gen x = ⊤) (F : Subfield K)
    (hF : ∀ i, x i ∈ F) (w : K) : w ∈ F := by
  let F' : IntermediateField ℚ K :=
    { F with algebraMap_mem' := fun q => by simp }
  have hle : gen x ≤ F' := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hF i)
  exact hle (h ▸ IntermediateField.mem_top)

private def derivationSubfieldDef_2 {R M : Type} [CommRing R] [Algebra R K] [AddCommGroup M]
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

private theorem intermediate_field_kaehler_lem (A : AuxNs4495 y n) (w : K) :
    KaehlerDifferential.D (IntermediateField.adjoin k (Set.range fun l => A.x (.inl l))) K w =
      0 := by
  set L := IntermediateField.adjoin k (Set.range fun l => A.x (.inl l))
  have hu : ∀ l, KaehlerDifferential.D L K (A.x (.inl l)) = 0 := fun l =>
    (KaehlerDifferential.D L K).map_algebraMap
      (⟨A.x (.inl l), IntermediateField.subset_adjoin k _ ⟨l, rfl⟩⟩ : L)
  have hmem := mem_of_subfield_lem A.top (derivationSubfieldDef_2 (KaehlerDifferential.D L K) ⊥) ?_ w
  · exact (Submodule.mem_bot K).mp hmem
  rintro (i | m)
  · exact i.elim0
  · change KaehlerDifferential.D L K (A.x m) ∈ (⊥ : Submodule K _)
    rw [Submodule.mem_bot]
    rcases m with l | j
    · exact hu l
    · rw [aeval_sum_of_derivation_lem _ A j]
      exact Finset.sum_eq_zero fun l _ => by rw [hu l, smul_zero]

private theorem aux_lem_24240 (A : AuxNs4495 y n) (aux_sym_6778 : HasTrdeg2 k K n) :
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
      | mem x hx => obtain ⟨w, rfl⟩ := hx; exact intermediate_field_kaehler_lem A w
      | zero => rfl
      | add _ _ _ _ h1 h2 => rw [h1, h2, add_zero]
      | smul c _ _ h => rw [h, smul_zero]
    exact ⟨fun a b => by rw [key a, key b]⟩
  have : Algebra.FormallyUnramified L K := ⟨hsub⟩
  have hfg : (⊤ : IntermediateField L K).FG := by
    refine ⟨Finset.univ.image A.x, ?_⟩
    rw [eq_top_iff]
    intro w _
    refine mem_of_subfield_lem A.top
      (IntermediateField.adjoin L (↑(Finset.univ.image A.x) : Set K)).toSubfield ?_ w
    rintro (i | m)
    · exact i.elim0
    · exact IntermediateField.subset_adjoin L _ (by simp)
  have : Algebra.EssFiniteType L K := IntermediateField.fg_top_iff.mp hfg
  have : Algebra.IsSeparable L K := Algebra.FormallyUnramified.isSeparable L K
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range u)) K :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin k (Set.range u)) L K
  obtain ⟨s, hs⟩ := aux_sym_6778
  exact Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k u
    hs.cardinalMk_eq_trdeg.le

end Independent

section Presentation

variable (k : Type) [Field k]

private abbrev mvpolyDef_149 (n s : ℕ) : Type := MvPolynomial (Fin s ⊕ Unit) (MvPolynomial (Fin n) k)

private def auxDef_2303 (n s : ℕ) : Fin 0 ⊕ Fin n ⊕ Fin s → mvpolyDef_149 k n s :=
  Sum.elim (fun i => i.elim0) (Sum.elim (fun l => C (X l)) (fun j => X (.inl j)))

private def mvpolyAlgHomAevalDef_34 (n s : ℕ) : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ →ₐ[ℤ] mvpolyDef_149 k n s :=
  aeval (auxDef_2303 k n s)

private def detDef_17 (A : AuxNs4495 y n) : Fin A.s ⊕ Unit → mvpolyDef_149 k n A.s :=
  Sum.elim (fun i => mvpolyAlgHomAevalDef_34 k n A.s (A.ρ i))
    (fun _ => X (.inr ()) * mvpolyAlgHomAevalDef_34 k n A.s (auxDef_3176 A).det - 1)

private abbrev idealDef_13 (A : AuxNs4495 y n) : Type :=
  mvpolyDef_149 k n A.s ⧸ Ideal.span (Set.range (detDef_17 k A))

private theorem mvpoly_eq_lem_73 {s : ℕ} (a : Fin s) (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ) :
    pderiv (.inl a) (mvpolyAlgHomAevalDef_34 k n s g) = mvpolyAlgHomAevalDef_34 k n s (pderiv (.inr (.inr a)) g) := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [mvpolyAlgHomAevalDef_34]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, map_add]
    rw [show mvpolyAlgHomAevalDef_34 k n s (X m) = auxDef_2303 k n s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [auxDef_2303, pderiv_X]
    · simp [auxDef_2303, pderiv_X, Pi.single_apply]

private theorem mvpoly_eq_zero_lem_68 {s : ℕ} (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin s) ℤ) :
    pderiv (.inr ()) (mvpolyAlgHomAevalDef_34 k n s g) = 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C c => simp [mvpolyAlgHomAevalDef_34]
  | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  | mul_X p m hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, hp, mul_zero, add_zero]
    rw [show mvpolyAlgHomAevalDef_34 k n s (X m) = auxDef_2303 k n s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [auxDef_2303]
    · simp [auxDef_2303, pderiv_X]

variable (A : AuxNs4495 y n)

private def auxDef_1731 : Algebra.PreSubmersivePresentation (MvPolynomial (Fin n) k) (idealDef_13 k A)
    (Fin A.s ⊕ Unit) (Fin A.s ⊕ Unit) :=
  Algebra.PreSubmersivePresentation.naive (v := detDef_17 k A) id Function.injective_id

private theorem mvpoly_eq_lem_34 (i j : Fin A.s ⊕ Unit) :
    (auxDef_1731 k A).jacobiMatrix i j = pderiv i (detDef_17 k A j) :=
  Algebra.PreSubmersivePresentation.jacobiMatrix_naive _ _ _ _ i j

private theorem det_lem_51 : (auxDef_1731 k A).jacobiMatrix.det =
    mvpolyAlgHomAevalDef_34 k n A.s (auxDef_3176 A).det * mvpolyAlgHomAevalDef_34 k n A.s (auxDef_3176 A).det := by
  set M := (auxDef_1731 k A).jacobiMatrix
  have h21 : M.toBlocks₂₁ = 0 := by
    refine Matrix.ext fun u b => ?_
    cases u
    simp [M, Matrix.toBlocks₂₁, mvpoly_eq_lem_34, detDef_17, mvpoly_eq_zero_lem_68]
  rw [← Matrix.fromBlocks_toBlocks M, h21, Matrix.det_fromBlocks_zero₂₁]
  congr 1
  · have : M.toBlocks₁₁ = (mvpolyAlgHomAevalDef_34 k n A.s).toRingHom.mapMatrix (auxDef_3176 A).transpose := by
      refine Matrix.ext fun a b => ?_
      simp [M, Matrix.toBlocks₁₁, mvpoly_eq_lem_34, detDef_17, mvpoly_eq_lem_73, auxDef_3176]
    rw [this, ← RingHom.map_det, Matrix.det_transpose]
    rfl
  · rw [Matrix.det_unique]
    simp [M, Matrix.toBlocks₂₂, mvpoly_eq_lem_34, detDef_17, mvpoly_eq_zero_lem_68, pderiv_X]

private theorem det_lem : IsUnit (algebraMap (mvpolyDef_149 k n A.s) (idealDef_13 k A)
    (mvpolyAlgHomAevalDef_34 k n A.s (auxDef_3176 A).det)) := by
  refine isUnit_iff_exists_inv.mpr
    ⟨algebraMap _ (idealDef_13 k A) (X (Sum.inr ()) : mvpolyDef_149 k n A.s), ?_⟩
  rw [← map_mul, mul_comm, ← map_one (algebraMap (mvpolyDef_149 k n A.s) (idealDef_13 k A)),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨.inr (), rfl⟩

private def auxDef_10625 : Algebra.SubmersivePresentation (MvPolynomial (Fin n) k) (idealDef_13 k A)
    (Fin A.s ⊕ Unit) (Fin A.s ⊕ Unit) where
  __ := auxDef_1731 k A
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, det_lem_51, map_mul]
    exact (det_lem k A).mul (det_lem k A)

private theorem mvpoly_lem_161 : Algebra.Etale (MvPolynomial (Fin n) k) (idealDef_13 k A) := by
  have : Algebra.IsStandardSmoothOfRelativeDimension 0 (MvPolynomial (Fin n) k)
      (idealDef_13 k A) :=
    (auxDef_10625 k A).isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
  infer_instance

end Presentation

section Quotient

variable (k : Type) [Field k] [Algebra k K] (A : AuxNs4495 y n)

private def mvpolyRingHomAlgHomDef_18 : mvpolyDef_149 k n A.s →+* K :=
  eval₂Hom (aeval fun l => A.x (.inl l) : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom
    (Sum.elim (fun j => A.x (.inr j)) fun _ => aeval (Sum.elim y A.x) A.inv)

private theorem aeval_eq_of_mvpoly_lem_100 (g : MvPolynomial (Fin 0 ⊕ Fin n ⊕ Fin A.s) ℤ) :
    mvpolyRingHomAlgHomDef_18 k A (mvpolyAlgHomAevalDef_34 k n A.s g) = aeval (Sum.elim y A.x) g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [mvpolyAlgHomAevalDef_34]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    rw [map_mul, map_mul, hp, map_mul]
    congr 1
    rw [show mvpolyAlgHomAevalDef_34 k n A.s (X m) = auxDef_2303 k n A.s m from aeval_X _ _]
    rcases m with i | l | j
    · exact i.elim0
    · simp [auxDef_2303, mvpolyRingHomAlgHomDef_18]
    · simp [auxDef_2303, mvpolyRingHomAlgHomDef_18]

private theorem ideal_ring_hom_le_lem_4 :
    Ideal.span (Set.range (detDef_17 k A)) ≤ RingHom.ker (mvpolyRingHomAlgHomDef_18 k A) := by
  rw [Ideal.span_le]
  rintro _ ⟨i | _, rfl⟩
  · simp [detDef_17, aeval_eq_of_mvpoly_lem_100, A.root i]
  · have h : aeval (Sum.elim y A.x) A.inv * aeval (Sum.elim y A.x) (auxDef_3176 A).det = 1 := by
      rw [← map_mul]; exact A.unit
    simp only [SetLike.mem_coe, RingHom.mem_ker, detDef_17, Sum.elim_inr, map_sub, map_mul, map_one,
      aeval_eq_of_mvpoly_lem_100]
    rw [show mvpolyRingHomAlgHomDef_18 k A (X (Sum.inr ())) = aeval (Sum.elim y A.x) A.inv by simp [mvpolyRingHomAlgHomDef_18], h,
      sub_self]

private def idealRingHomDef_9 : idealDef_13 k A →+* K :=
  Ideal.Quotient.lift _ (mvpolyRingHomAlgHomDef_18 k A) fun _ ha => RingHom.mem_ker.mp (ideal_ring_hom_le_lem_4 k A ha)

private theorem alg_hom_aeval_eq_of_mvpoly_lem_29 (r : MvPolynomial (Fin n) k) :
    idealRingHomDef_9 k A (algebraMap _ (idealDef_13 k A) r) = aeval (fun l => A.x (.inl l)) r := by
  rw [IsScalarTower.algebraMap_apply _ (mvpolyDef_149 k n A.s) (idealDef_13 k A),
    Ideal.Quotient.algebraMap_eq, idealRingHomDef_9, Ideal.Quotient.lift_mk]
  simp [mvpolyRingHomAlgHomDef_18]

private theorem aux_mem_lem_907 (c : idealDef_13 k A) :
    idealRingHomDef_9 k A c ∈ Algebra.adjoin k (Set.range A.x) := by
  set B := Algebra.adjoin k (Set.range A.x)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [idealRingHomDef_9, Ideal.Quotient.lift_mk]
  induction g using MvPolynomial.induction_on with
  | C r =>
    have hr : aeval (fun l => A.x (.inl l)) r ∈
        Algebra.adjoin k (Set.range fun l => A.x (.inl l)) := by
      rw [← MvPolynomial.aeval_range]; exact ⟨r, rfl⟩
    have hle : Algebra.adjoin k (Set.range fun l => A.x (.inl l)) ≤ B :=
      Algebra.adjoin_mono (by rintro _ ⟨l, rfl⟩; exact ⟨.inl l, rfl⟩)
    simpa [mvpolyRingHomAlgHomDef_18] using hle hr
  | add p q hp hq => rw [map_add]; exact B.add_mem hp hq
  | mul_X p m hp =>
    rw [map_mul]
    refine B.mul_mem hp ?_
    rcases m with j | _
    · have h : A.x (.inr j) ∈ B := Algebra.subset_adjoin ⟨.inr j, rfl⟩
      simpa [mvpolyRingHomAlgHomDef_18] using h
    · simp only [mvpolyRingHomAlgHomDef_18, coe_eval₂Hom, eval₂_X, Sum.elim_inr]
      refine aeval_mem_of_mvpoly_lem_46 (B := B.toSubring) _ (fun m => ?_) _
      rcases m with i | m
      · exact i.elim0
      · exact Algebra.subset_adjoin ⟨m, rfl⟩

private def ringHomDef_57 : idealDef_13 k A →+* Algebra.adjoin k (Set.range A.x) :=
  (idealRingHomDef_9 k A).codRestrict _ (aux_mem_lem_907 k A)

private theorem aux_surjective_lem_74 : Function.Surjective (ringHomDef_57 k A) := by
  rintro ⟨b, hb⟩
  suffices ∃ c, idealRingHomDef_9 k A c = b by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, Subtype.ext hc⟩
  induction hb using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨m, rfl⟩ := hw
    rcases m with l | j
    · exact ⟨algebraMap (MvPolynomial (Fin n) k) (idealDef_13 k A) (X l), by
        rw [alg_hom_aeval_eq_of_mvpoly_lem_29, aeval_X]⟩
    · refine ⟨Ideal.Quotient.mk _ (X (.inl j)), ?_⟩
      simp [idealRingHomDef_9, mvpolyRingHomAlgHomDef_18]
  | algebraMap r =>
    exact ⟨algebraMap (MvPolynomial (Fin n) k) (idealDef_13 k A) (C r), by
      rw [alg_hom_aeval_eq_of_mvpoly_lem_29, aeval_C]⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c + d, by rw [map_add, hc, hd]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, hc⟩ := ha
    obtain ⟨d, hd⟩ := hb
    exact ⟨c * d, by rw [map_mul, hc, hd]⟩

private theorem mvpoly_ring_hom_eq_lem_19 (aux_sym_6778 : HasTrdeg2 k K n) :
    (RingHom.ker (ringHomDef_57 k A)).under (MvPolynomial (Fin n) k) = ⊥ := by
  rw [eq_bot_iff]
  intro r hr
  rw [Ideal.mem_bot]
  have h1 : ringHomDef_57 k A (algebraMap _ _ r) = 0 := hr
  have h2 : aeval (fun l => A.x (.inl l)) r = 0 := by
    rw [← alg_hom_aeval_eq_of_mvpoly_lem_29]
    exact congrArg Subtype.val h1
  exact (aux_lem_24240 A aux_sym_6778).1 (h2.trans (map_zero _).symm)

theorem localization_lem_4 (aux_sym_6778 : HasTrdeg2 k K n)
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range A.x))) :
    IsRegularLocalRing (Localization.AtPrime q.asIdeal) := by
  set R := MvPolynomial (Fin n) k
  set φ := ringHomDef_57 k A
  have := mvpoly_lem_161 k A
  set q' := q.asIdeal.comap φ
  have : q'.IsPrime := Ideal.comap_isPrime _ _
  set D := Localization.AtPrime q'
  have : IsRegularLocalRing D := localization_of_ideal_lem_4 R _ q'
  have : IsDomain D := aux_sym_5167.AuxStruct51.localization_of_ideal_lem_7 (P := R) q'
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have : (RingHom.ker (algebraMap (idealDef_13 k A) D)).IsPrime := RingHom.ker_isPrime _
  have hle : RingHom.ker (algebraMap (idealDef_13 k A) D) ≤ RingHom.ker φ := by
    intro c hc
    obtain ⟨⟨t, ht⟩, htc⟩ := (IsLocalization.map_eq_zero_iff q'.primeCompl D c).mp hc
    have h1 : φ t * φ c = 0 := by rw [← map_mul, htc, map_zero]
    have aux_sym_9449 : φ t ≠ 0 := fun h => ht (by
      change φ t ∈ q.asIdeal
      rw [h]
      exact q.asIdeal.zero_mem)
    exact (mul_eq_zero.mp h1).resolve_left aux_sym_9449
  have h_step_31812 : (RingHom.ker (algebraMap (idealDef_13 k A) D)).under R =
      (RingHom.ker φ).under R := by
    rw [mvpoly_ring_hom_eq_lem_19 k A aux_sym_6778]
    exact le_bot_iff.mp ((Ideal.comap_mono hle).trans (mvpoly_ring_hom_eq_lem_19 k A aux_sym_6778).le)
  have aux_sym_5181 := Algebra.QuasiFinite.eq_of_le_of_under_eq (R := R) _ _ hle h_step_31812
  let e := RingHom.quotientKerEquivOfSurjective (aux_surjective_lem_74 k A)
  let aux_sym_6713 : idealDef_13 k A ⧸ RingHom.ker φ →+* D :=
    Ideal.Quotient.lift _ (algebraMap (idealDef_13 k A) D) fun c hc => by
      rw [← aux_sym_5181] at hc
      exact hc
  let g : Algebra.adjoin k (Set.range A.x) →+* D := aux_sym_6713.comp e.symm.toRingHom
  have hg : ∀ c, g (φ c) = algebraMap (idealDef_13 k A) D c := by
    intro c
    have : e.symm (φ c) = Ideal.Quotient.mk _ c := by
      rw [RingEquiv.symm_apply_eq]
      rfl
    change aux_sym_6713 (e.symm (φ c)) = _
    rw [this]
    rfl
  let : Algebra (Algebra.adjoin k (Set.range A.x)) D := g.toAlgebra
  have hloc : IsLocalization q.asIdeal.primeCompl D := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨b, hb⟩
      obtain ⟨c, rfl⟩ := aux_surjective_lem_74 k A b
      change IsUnit (g (φ c))
      rw [hg]
      exact IsLocalization.map_units D (⟨c, hb⟩ : q'.primeCompl)
    · intro d
      obtain ⟨⟨c, t⟩, hd⟩ := IsLocalization.surj q'.primeCompl d
      refine ⟨⟨φ c, ⟨φ t, t.2⟩⟩, ?_⟩
      change d * g (φ t) = g (φ c)
      rw [hg, hg]
      exact hd
    · intro aux_sym_8407 aux_sym_6691 h
      obtain ⟨c1, rfl⟩ := aux_surjective_lem_74 k A aux_sym_8407
      obtain ⟨c2, rfl⟩ := aux_surjective_lem_74 k A aux_sym_6691
      change g (φ c1) = g (φ c2) at h
      rw [hg, hg] at h
      obtain ⟨⟨t, ht⟩, htc⟩ := IsLocalization.exists_of_eq (M := q'.primeCompl) h
      exact ⟨⟨φ t, ht⟩, by simpa using congrArg φ htc⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv q.asIdeal.primeCompl D (Localization.AtPrime q.asIdeal)).toRingEquiv

end Quotient

end AuxNs4495

end aux_sym_5167.V.aux_sym_956
