module
public import Proofs.Derivation.DerivationMatrixDet21
public import Proofs.Derivation.DerivationMvpolyMatrixEq31

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1337

open aux_sym_5167.aux_sym_6953 aux_sym_5167.AuxStruct51 aux_sym_5167.AuxNs256 Matrix Complex

variable {g M : ℕ}

def auxDef_6796 (f : Frame g M) (i t : optionDef_95 g) : auxDef_9557 g :=
  auxDef_10051 g * ((matrixDef_338 f).updateRow i (Pi.single t 1)).det

def derivationComplexSumDef_2 (f : Frame g M) (i : optionDef_95 g) (a₀ : aux_sym_10374 g M) :
    Derivation ℂ (auxDef_9557 g) (auxDef_9557 g) :=
  ∑ t, auxDef_6796 f i t • derivationComplexDef_10 a₀ t

theorem sum_eq_lem_468 (f : Frame g M) (i : optionDef_95 g) (v : optionDef_95 g → auxDef_9557 g) :
    detSumDef_4 f i v = ∑ t, auxDef_6796 f i t * v t := rfl

theorem aux_eq_lem_14702 (f : Frame g M) (i : optionDef_95 g) (a₀ : aux_sym_10374 g M) (x : auxDef_9557 g) :
    derivationComplexSumDef_2 f i a₀ x = detSumDef_4 f i fun t => derivationComplexDef_10 a₀ t x := by
  rw [show derivationComplexSumDef_2 f i a₀ x = Derivation.coeFnAddMonoidHom (derivationComplexSumDef_2 f i a₀) x from rfl, derivationComplexSumDef_2, map_sum,
    Finset.sum_apply]
  rfl

theorem aux_lem_33192 (f : Frame g M) (i : optionDef_95 g) (a₀ : aux_sym_10374 g M) (F : aux_sym_765 g) :
    derivationComplexSumDef_2 f i a₀ (algHomComplexDef_19 g F) =
      algHomComplexDef_19 g (cardDef_99 (Function.update (fun s => aux_sym_3115 M (f s)) i F)) := by
  rw [aux_eq_lem_14702, ← aux_lem_29860]
  simp only [aux_lem_14877]

theorem aux_eq_lem_15886 (f : Frame g M) (i : optionDef_95 g) (a₀ e : aux_sym_10374 g M) :
    derivationComplexSumDef_2 f i a₀ (algHomComplexDef_19 g (aux_sym_3115 M e)) = detSumDef_4 f i (auxDef_1063 M e) := by
  rw [aux_eq_lem_14702]
  simp only [aux_lem_14877]
  rfl

theorem aux_eq_lem_5535 (f : Frame g M) (i j : optionDef_95 g) (a₀ : aux_sym_10374 g M) :
    derivationComplexSumDef_2 f i a₀ (algHomComplexDef_19 g (aux_sym_3115 M (f j))) =
      if i = j then algHomComplexDef_19 g (auxDef_10476 M f) else 0 := by
  rw [aux_lem_33192]
  split_ifs with hij
  · subst hij
    rw [Function.update_eq_self]
    rfl
  · rw [aux_eq_zero_lem_656 f hij, map_zero]

theorem mem_of_alg_hom_lem_10 {c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)] (hM : 0 < M) (h2 : 2 ∣ M)
    (T : AuxNs4417 g M c B)
    (hW : ∀ f : Frame g M, algHomComplexDef_19 g (auxDef_10476 M f) ∈ (algebraMap B (auxDef_9557 g)).range)
    (f : Frame g M) (i : optionDef_95 g) (a₀ a : aux_sym_10374 g M) :
    derivationComplexSumDef_2 f i a₀ (algHomDef_256 M a / algHomDef_256 M a₀) ∈ aux_sym_7565 B (algHomDef_256 M) a₀ := by
  have hw := aux_ne_zero_lem_761 a₀
  have hmem : ∀ r, algHomMultisetDef 0 M r / algHomMultisetDef 0 M a₀ ∈ aux_sym_7565 B (algHomDef_256 M) a₀ :=
    fun r => aux_mem_lem_2352 (algHomDef_256 M) r a₀
  rw [aux_eq_lem_14702]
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

theorem alg_hom_mem_lem_68 {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]
    (hW : ∀ f : Frame g M, algHomComplexDef_19 g (auxDef_10476 M f) ∈ (algebraMap B (auxDef_9557 g)).range)
    (f : Frame g M) (i : optionDef_95 g) {v : optionDef_95 g → auxDef_9557 g} (aux_sym_6589 : v ∈ submoduleDef_109 M B) :
    detSumDef_4 f i v ∈ (algebraMap B (auxDef_9557 g)).range := by
  induction aux_sym_6589 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, rfl⟩ := hx
    rw [aux_eq_lem_11602]
    exact hW _
  | zero =>
    simp [detSumDef_4]
  | add x y _ _ hx hy =>
    rw [aux_eq_lem_3875]
    exact add_mem hx hy
  | smul b x _ hx =>
    rw [← algebraMap_smul (auxDef_9557 g) b x, aux_eq_lem_10775]
    exact mul_mem ⟨b, rfl⟩ hx

def matrixDef_239 (f : Frame g M) (i : optionDef_95 g) : Matrix (Fin g) (Fin g) (auxDef_9557 g) :=
  Matrix.of fun j l => algHomComplexDef_5 g * ∑ p : auxDef_8359 g, auxDef_6796 f i (some p) *
    ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0))

private theorem sum_eq_lem_180 {X : Fin g → Fin g → auxDef_9557 g} (a b : Fin g) :
    ∑ j, ∑ l, (if a = l ∧ b = j then (1 : auxDef_9557 g) else 0) * X j l = X b a := by
  simp only [ite_and, ite_mul, one_mul, zero_mul]
  simp [Finset.sum_ite_eq, eq_comm]

theorem sum_lem_98 (f : Frame g M) (i : optionDef_95 g) (X : Fin g → Fin g → auxDef_9557 g) :
    ∑ j, ∑ l, matrixDef_239 f i j l * X j l =
      algHomComplexDef_5 g * ∑ p : auxDef_8359 g, auxDef_6796 f i (some p) * (X p.1.2 p.1.1 + X p.1.1 p.1.2) := by
  have h : ∀ j l, matrixDef_239 f i j l * X j l = algHomComplexDef_5 g * ∑ p : auxDef_8359 g, auxDef_6796 f i (some p) *
      ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) * X j l + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0) * X j l) := by
    intro j l
    simp only [matrixDef_239, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by ring
  have key : ∀ p : auxDef_8359 g, ∑ j, ∑ l, auxDef_6796 f i (some p) *
      ((if p.1.1 = l ∧ p.1.2 = j then 1 else 0) * X j l + (if p.1.2 = l ∧ p.1.1 = j then 1 else 0) * X j l) =
        auxDef_6796 f i (some p) * (X p.1.2 p.1.1 + X p.1.1 p.1.2) := by
    intro p
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_eq_lem_180, sum_eq_lem_180]
  simp only [h, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_congr rfl fun p _ => key p]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem sum_lem_84 (f : Frame g M) (i : optionDef_95 g) (u w : Fin g → auxDef_9557 g) :
    u ⬝ᵥ matrixDef_239 f i *ᵥ w =
      algHomComplexDef_5 g * ∑ p : auxDef_8359 g, auxDef_6796 f i (some p) * (u p.1.2 * w p.1.1 + u p.1.1 * w p.1.2) := by
  rw [← sum_lem_98 f i (fun j l => u j * w l)]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

theorem aux_eq_lem_15279 (e : aux_sym_10374 g M) (j : Fin g) :
    auxDef_640 M e j = auxDef_9442 g * multisetDef_5 {j} M e :=
  map_mul _ _ _

theorem aux_lem_29742 (f : Frame g M) (i : optionDef_95 g) (e e' : aux_sym_10374 g M) :
    auxDef_640 M e ⬝ᵥ matrixDef_239 f i *ᵥ auxDef_640 M e' =
      detSumDef_4 f i (auxDef_9442 g • auxDef_9028 M e e') := by
  rw [sum_lem_84, sum_eq_lem_468, Fintype.sum_option, Finset.mul_sum]
  simp only [Pi.smul_apply, auxDef_9028, Option.elim_none, Option.elim_some, smul_zero, mul_zero, zero_add,
    smul_eq_mul, aux_eq_lem_15279]
  exact Finset.sum_congr rfl fun p _ => by ring

private theorem eq_of_derivation_complex_lem_9 (D : Derivation ℂ (auxDef_9557 g) (auxDef_9557 g)) (u : auxDef_9557 g)
    {w : auxDef_9557 g} (hw : w ≠ 0) : D (u / w) = (w * D u - u * D w) / w ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 hw), mul_comm, eq_of_derivation_lem_455 D u hw]

theorem aux_lem_19209 (c c₀ : aux_sym_10374 g M) (l : Fin g) :
    derivationComplexDef_9 l (algHomDef_256 M c / algHomDef_256 M c₀) /
        (algHomDef_256 M c / algHomDef_256 M c₀) =
      auxDef_3242 c l - auxDef_3242 c₀ l := by
  have h1 := aux_ne_zero_lem_680 M c
  have h2 := aux_ne_zero_lem_680 M c₀
  rw [eq_of_derivation_complex_lem_9 _ _ h2, auxDef_3242, auxDef_3242]
  field_simp

theorem sum_eq_lem_280 (f : Frame g M) (i : optionDef_95 g) (c c₀ : aux_sym_10374 g M) (z : auxDef_9557 g) :
    derivationComplexSumDef_2 f i c z = derivationComplexSumDef_2 f i c₀ z - ∑ j, ∑ l, matrixDef_239 f i j l *
      (derivationComplexDef_9 l (algHomDef_256 M c / algHomDef_256 M c₀) /
        (algHomDef_256 M c / algHomDef_256 M c₀) * derivationComplexDef_9 j z) := by
  rw [sum_lem_98, aux_eq_lem_14702, aux_eq_lem_14702, sum_eq_lem_468, sum_eq_lem_468,
    Fintype.sum_option, Fintype.sum_option]
  simp only [derivationComplexDef_10, Option.elim_none, Option.elim_some, Derivation.sub_apply, Derivation.smul_apply,
    Derivation.add_apply, smul_eq_mul, aux_lem_19209]
  rw [Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs1337
