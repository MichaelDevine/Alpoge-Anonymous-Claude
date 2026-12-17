module
public import Proofs.Derivation.DerivationMatrixSubmodule
public import Proofs.Measure.MeasureDerivationMvpolyEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51 aux_sym_5167.AuxNs256

section Lift

variable {M : ℕ}

variable {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]

def auxDef_3242 (a₀ : aux_sym_10374 g M) (j : Fin g) : auxDef_9557 g :=
  derivationComplexDef_9 j (algHomDef_256 M a₀) / algHomDef_256 M a₀

def derivationComplexDef_10 (a₀ : aux_sym_10374 g M) (t : optionDef_95 g) : Derivation ℂ (auxDef_9557 g) (auxDef_9557 g) :=
  t.elim (derivationComplexDef_2 none) fun p => derivationComplexDef_2 (some p) - algHomComplexDef_5 g •
    (auxDef_3242 a₀ p.1.1 • derivationComplexDef_9 p.1.2 + auxDef_3242 a₀ p.1.2 • derivationComplexDef_9 p.1.1)

theorem aux_lem_14877 (a₀ : aux_sym_10374 g M) (t : optionDef_95 g) (F : aux_sym_765 g) :
    derivationComplexDef_10 a₀ t (algHomComplexDef_19 g F) =
      algHomComplexDef_19 g (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) F) := by
  cases t with
  | none => exact aux_lem_19818 none F
  | some p =>
    simp only [derivationComplexDef_10, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply, Derivation.add_apply,
      aux_eq_zero_lem_702, smul_zero, add_zero, sub_zero, aux_lem_19818]

private theorem eq_of_derivation_complex_lem_9 (D : Derivation ℂ (auxDef_9557 g) (auxDef_9557 g)) (u : auxDef_9557 g)
    {w : auxDef_9557 g} (hw : w ≠ 0) : D (u / w) = (w * D u - u * D w) / w ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hw), mul_comm, eq_of_derivation_lem_455 D u hw]

theorem aux_lem_2694 (a₀ a : aux_sym_10374 g M) (t : optionDef_95 g) :
    derivationComplexDef_10 a₀ t (algHomDef_256 M a / algHomDef_256 M a₀) =
      ((algHomMultisetDef 0 M a₀ ^ 2)⁻¹ • ((auxDef_9442 g)⁻¹ • auxDef_13852 M a a₀) -
        (algHomMultisetDef 0 M a / algHomMultisetDef 0 M a₀ / algHomMultisetDef 0 M a₀ ^ 2) •
          ((auxDef_9442 g)⁻¹ • auxDef_13852 M a₀ a₀)) t := by
  have hw := aux_ne_zero_lem_761 a₀
  have hκ := aux_ne_zero_lem_107 (g := g)
  simp only [aux_eq_lem_6515, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  cases t with
  | none =>
    simp only [derivationComplexDef_10, auxDef_13852, Option.elim_none]
    rw [eq_of_derivation_complex_lem_9 _ _ hw, eq_zero_of_multiset_lem, eq_zero_of_multiset_lem]
    field_simp
    ring
  | some p =>
    have h1 : ∀ j (e : aux_sym_10374 g M), derivationComplexDef_9 j (algHomMultisetDef 0 M e) = algHomMultisetDef {j} M e :=
      fun j e => eq_of_multiset_lem_11 j 0 e
    have h2 : ∀ e : aux_sym_10374 g M, derivationComplexDef_2 (some p) (algHomMultisetDef 0 M e) =
        algHomComplexDef_5 g * algHomMultisetDef {p.1.1, p.1.2} M e := fun e => eq_of_multiset_lem_5 p 0 e
    simp only [derivationComplexDef_10, auxDef_13852, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply,
      Derivation.add_apply, smul_eq_mul, auxDef_3242, aux_eq_lem_6515]
    rw [eq_of_derivation_complex_lem_9 _ _ hw, eq_of_derivation_complex_lem_9 _ _ hw, eq_of_derivation_complex_lem_9 _ _ hw, h1, h1, h1, h1, h2, h2, auxDef_4093,
      auxDef_4093]
    field_simp
    ring

def auxDef_10051 (g : ℕ) : auxDef_9557 g :=
  algHomComplexDef_19 g (((2 * Real.pi * I) ^ Fintype.card (auxDef_8359 g))⁻¹ • auxDef_13853 g ^ (2 * g + 3))

def matrixDef_338 (f : Frame g M) : Matrix (optionDef_95 g) (optionDef_95 g) (auxDef_9557 g) :=
  Matrix.of fun s t => auxDef_1063 M (f s) t

def detSumDef_4 (f : Frame g M) (i : optionDef_95 g) (v : optionDef_95 g → auxDef_9557 g) : auxDef_9557 g :=
  ∑ t, auxDef_10051 g * ((matrixDef_338 f).updateRow i (Pi.single t 1)).det * v t

theorem det_eq_lem_51 (f : Frame g M) (i : optionDef_95 g) (v : optionDef_95 g → auxDef_9557 g) :
    detSumDef_4 f i v = auxDef_10051 g * ((matrixDef_338 f).updateRow i v).det := by
  have h : v = ∑ t, v t • (Pi.single t 1 : optionDef_95 g → auxDef_9557 g) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h, ← Matrix.cramer_transpose_apply, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_transpose_apply,
    detSumDef_4, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem aux_eq_lem_3875 (f : Frame g M) (i : optionDef_95 g) (v w : optionDef_95 g → auxDef_9557 g) :
    detSumDef_4 f i (v + w) = detSumDef_4 f i v + detSumDef_4 f i w := by
  simp only [detSumDef_4, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem aux_eq_lem_4928 (f : Frame g M) (i : optionDef_95 g) (v w : optionDef_95 g → auxDef_9557 g) :
    detSumDef_4 f i (v - w) = detSumDef_4 f i v - detSumDef_4 f i w := by
  simp only [detSumDef_4, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem aux_eq_lem_10775 (f : Frame g M) (i : optionDef_95 g) (u : auxDef_9557 g) (v : optionDef_95 g → auxDef_9557 g) :
    detSumDef_4 f i (u • v) = u * detSumDef_4 f i v := by
  simp only [detSumDef_4, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => by ring

theorem aux_lem_29860 (f : Frame g M) (i : optionDef_95 g) (F : aux_sym_765 g) :
    detSumDef_4 f i (fun t => algHomComplexDef_19 g (AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) F)) =
      algHomComplexDef_19 g (cardDef_99 (Function.update (fun s => aux_sym_3115 M (f s)) i F)) := by
  have hA : (Matrix.of fun s t : optionDef_95 g => AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1)
      (Function.update (fun s => aux_sym_3115 M (f s)) i F s)) =
      (Matrix.of fun s t : optionDef_95 g => AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) (aux_sym_3115 M (f s))).updateRow
        i fun t => AuxNs6910.derivation_aux_2 (aux_sym_1936 g) (Pi.single t 1) F := by
    ext s t
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [det_eq_lem_51, cardDef_99, AuxNs6910.aux_sym_343, hA, ← smul_mul_assoc, map_mul, AlgHom.map_det,
    AlgHom.mapMatrix_apply, Matrix.map_updateRow]
  rfl

theorem aux_eq_lem_11602 (f : Frame g M) (i : optionDef_95 g) (e : aux_sym_10374 g M) :
    detSumDef_4 f i (auxDef_1063 M e) = algHomComplexDef_19 g (auxDef_10476 M (Function.update f i e)) := by
  have h : Function.update (fun s => aux_sym_3115 M (f s)) i (aux_sym_3115 M e) =
      fun s => aux_sym_3115 M (Function.update f i e s) := by
    funext s
    by_cases hs : s = i
    · subst hs
      simp
    · simp [hs]
  rw [auxDef_10476, ← h, ← aux_lem_29860]
  rfl

theorem mem_of_alg_hom_lem_13 (hW : ∀ f : Frame g M, algHomComplexDef_19 g (auxDef_10476 M f) ∈
      (algebraMap B (auxDef_9557 g)).range) (f : Frame g M) (i : optionDef_95 g) {a₀ : aux_sym_10374 g M}
    {v : optionDef_95 g → auxDef_9557 g} (aux_sym_6589 : v ∈ submoduleDef_109 M B) :
    detSumDef_4 f i v ∈ aux_sym_7565 B (algHomDef_256 M) a₀ := by
  induction aux_sym_6589 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    obtain ⟨b, hb⟩ := hW (Function.update f i e)
    rw [aux_eq_lem_11602, ← hb]
    exact Subalgebra.algebraMap_mem _ b
  | zero =>
    simp [detSumDef_4]
  | add x y _ _ hx hy =>
    rw [aux_eq_lem_3875]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [← algebraMap_smul (auxDef_9557 g) b x, aux_eq_lem_10775]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

theorem mem_of_alg_hom_lem_12 (hW : ∀ f : Frame g M, algHomComplexDef_19 g (auxDef_10476 M f) ∈
      (algebraMap B (auxDef_9557 g)).range) (f : Frame g M) (i : optionDef_95 g) {a₀ : aux_sym_10374 g M}
    {u : auxDef_9557 g} (hu : ∀ a b, u * algHomMultisetDef 0 M a * algHomMultisetDef 0 M b ∈ aux_sym_7565 B (algHomDef_256 M) a₀)
    {v : optionDef_95 g → auxDef_9557 g} (aux_sym_6589 : v ∈ submoduleDef_42 M B) :
    detSumDef_4 f i (u • v) ∈ aux_sym_7565 B (algHomDef_256 M) a₀ := by
  induction aux_sym_6589 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, w, hw, rfl⟩ := hx
    rw [smul_smul, aux_eq_lem_10775, ← mul_assoc]
    exact mul_mem (hu a b) (mem_of_alg_hom_lem_13 hW f i hw)
  | zero =>
    simp [detSumDef_4]
  | add x y _ _ hx hy =>
    rw [smul_add, aux_eq_lem_3875]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [smul_comm, ← algebraMap_smul (auxDef_9557 g) b, aux_eq_lem_10775]
    exact mul_mem (Subalgebra.algebraMap_mem _ b) hx

end Lift

theorem AuxNs4417.derivation_complex_mem_of_alg_hom_lem {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : AuxNs4417 g M c B)
    (hW : ∀ f : Frame g M, algHomComplexDef_19 g (auxDef_10476 M f) ∈ (algebraMap B (auxDef_9557 g)).range)
    (f : Frame g M) (i : optionDef_95 g) (a₀ : aux_sym_10374 g M) :
    ∃ E : Derivation ℂ (auxDef_9557 g) (auxDef_9557 g),
      (∀ F : aux_sym_765 g, E (algHomComplexDef_19 g F) =
        algHomComplexDef_19 g (cardDef_99 (Function.update (fun s => aux_sym_3115 M (f s)) i F))) ∧
      ∀ a, E (algHomDef_256 M a / algHomDef_256 M a₀) ∈ aux_sym_7565 B (algHomDef_256 M) a₀ := by
  let E : Derivation ℂ (auxDef_9557 g) (auxDef_9557 g) :=
    ∑ t, (auxDef_10051 g * ((matrixDef_338 f).updateRow i (Pi.single t 1)).det) • derivationComplexDef_10 a₀ t
  have hE : ∀ x, E x = detSumDef_4 f i fun t => derivationComplexDef_10 a₀ t x := by
    intro x
    rw [show E x = Derivation.coeFnAddMonoidHom E x from rfl, map_sum, Finset.sum_apply]
    rfl
  refine ⟨E, fun F => ?_, fun a => ?_⟩
  · rw [hE, ← aux_lem_29860]
    simp only [aux_lem_14877]
  · have hw := aux_ne_zero_lem_761 a₀
    have hmem : ∀ r, algHomMultisetDef 0 M r / algHomMultisetDef 0 M a₀ ∈ aux_sym_7565 B (algHomDef_256 M) a₀ :=
      fun r => aux_mem_lem_2352 (algHomDef_256 M) r a₀
    rw [hE]
    simp only [aux_lem_2694]
    rw [show (fun t => ((algHomMultisetDef 0 M a₀ ^ 2)⁻¹ • ((auxDef_9442 g)⁻¹ • auxDef_13852 M a a₀) -
        (algHomMultisetDef 0 M a / algHomMultisetDef 0 M a₀ / algHomMultisetDef 0 M a₀ ^ 2) •
          ((auxDef_9442 g)⁻¹ • auxDef_13852 M a₀ a₀)) t) = _ from rfl, aux_eq_lem_4928]
    refine sub_mem (mem_of_alg_hom_lem_12 hW f i (fun r q => ?_) (T.aux_mem_lem_2142 hM h2 a a₀))
      (mem_of_alg_hom_lem_12 hW f i (fun r q => ?_) (T.aux_mem_lem_2142 hM h2 a₀ a₀))
    · rw [show (algHomMultisetDef 0 M a₀ ^ 2)⁻¹ * algHomMultisetDef 0 M r * algHomMultisetDef 0 M q =
          algHomMultisetDef 0 M r / algHomMultisetDef 0 M a₀ * (algHomMultisetDef 0 M q / algHomMultisetDef 0 M a₀) by
        field_simp]
      exact mul_mem (hmem r) (hmem q)
    · rw [show algHomMultisetDef 0 M a / algHomMultisetDef 0 M a₀ / algHomMultisetDef 0 M a₀ ^ 2 * algHomMultisetDef 0 M r *
          algHomMultisetDef 0 M q = algHomMultisetDef 0 M a / algHomMultisetDef 0 M a₀ *
            (algHomMultisetDef 0 M r / algHomMultisetDef 0 M a₀) * (algHomMultisetDef 0 M q / algHomMultisetDef 0 M a₀) by
        field_simp]
      exact mul_mem (mul_mem (hmem a) (hmem r)) (hmem q)

end aux_sym_5167.aux_sym_6953
