module
public import Proofs.Galois.GaloisIntermediateFieldNumberField31
public import Proofs.IntermediateField.IntermediateFieldDerivationSubmoduleEq
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe9

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs5537
variable (S : AuxNs1802) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem eq_of_derivation_lem_296 (D : Derivation S.E L L) {P : S.G.AuxStruct13 L} {o x} (h : P.AuxNs346 x) (ho : S.ω.auxDef_5983 o x)
    (a : Fin S.ω.g) : S.derivationDef_128 D P a = S.ω.aux_sym_42 a o x D :=
  AuxNs3590.AuxNs4382.aux_lem_11449 S.G S.homogeneous a _ h ho

theorem eq_of_derivation_lem_697 (D D' : Derivation S.E L L) (P : S.G.AuxStruct13 L) (a : Fin S.ω.g) :
    S.derivationDef_128 (D + D') P a = S.derivationDef_128 D P a + S.derivationDef_128 D' P a := by
  obtain ⟨o, x, ho, hx⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous P
  simp only [eq_of_derivation_lem_296 S _ hx ho, AuxNs3590.aux_sym_42, Derivation.coe_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem eq_of_derivation_lem_734 (f : L) (D : Derivation S.E L L) (P : S.G.AuxStruct13 L) (a : Fin S.ω.g) :
    S.derivationDef_128 (f • D) P a = f * S.derivationDef_128 D P a := by
  obtain ⟨o, x, ho, hx⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous P
  simp only [eq_of_derivation_lem_296 S _ hx ho, AuxNs3590.aux_sym_42, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem eq_of_derivation_lem_253 (t u : Derivation S.E L L) (P : S.G.AuxStruct13 L) (a : Fin S.ω.g) :
    t (S.derivationDef_128 u P a) - u (S.derivationDef_128 t P a) = S.derivationDef_128 ⁅t, u⁆ P a := by
  obtain ⟨o, x, ho, hx⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous P
  have hb : (⇑(⁅t.restrictScalars S.k, u.restrictScalars S.k⁆ : Derivation S.k L L)) =
      ⇑(⁅t, u⁆ : Derivation S.E L L) := by
    funext y
    simp [Derivation.commutator_apply, Derivation.coe_restrictScalars]
  have h := S.closed L o x ho a (t.restrictScalars S.k) (u.restrictScalars S.k)
  rw [hb] at h
  rw [eq_of_derivation_lem_296 S _ hx ho, eq_of_derivation_lem_296 S _ hx ho, eq_of_derivation_lem_296 S _ hx ho]
  exact h

def derivationLinearMapRingHomDef_6 (n p : ℕ) (η : Fin n → S.G.AuxStruct13 L) (lam : Fin p → Fin S.ω.g → S.E) :
    Derivation S.E L L →ₗ[L] (Fin (n * p) → L) where
  toFun D i := ∑ a, lam (finProdFinEquiv.symm i).2 a • S.derivationDef_128 D (η (finProdFinEquiv.symm i).1) a
  map_add' D D' := by
    funext i
    simp only [eq_of_derivation_lem_697, smul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' f D := by
    funext i
    simp only [eq_of_derivation_lem_734, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring

theorem eq_of_derivation_lem_74 (n p : ℕ) (η : Fin n → S.G.AuxStruct13 L) (lam : Fin p → Fin S.ω.g → S.E)
    (t u : Derivation S.E L L) (i : Fin (n * p)) :
    t (derivationLinearMapRingHomDef_6 S n p η lam u i) - u (derivationLinearMapRingHomDef_6 S n p η lam t i) = derivationLinearMapRingHomDef_6 S n p η lam ⁅t, u⁆ i := by
  simp only [derivationLinearMapRingHomDef_6, LinearMap.coe_mk, AddHom.coe_mk, map_sum, Derivation.map_smul, ← Finset.sum_sub_distrib,
    ← smul_sub, eq_of_derivation_lem_253]

theorem eq_zero_of_intermediate_field_derivation_lem (n p : ℕ) (η : Fin n → S.G.AuxStruct13 L) (lam : Fin p → Fin S.ω.g → S.E)
    (C : IntermediateField S.E L) (s : L) (μ : Fin (n * p) → C)
    (hs : ∀ v : Derivation C L L, v s = ∑ i, μ i • derivationLinearMapRingHomDef_6 S n p η lam (v.restrictScalars S.E) i)
    (v : Derivation C L L) : v s = 0 := by
  classical
  haveI : IsScalarTower S.k C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  choose o x hx h_step_19527 using fun j => AuxNs3590.AuxStruct13.aux_exists_lem_557 S.homogeneous (η j)
  refine eq_zero_of_derivation_mvpoly_lem_6 S.homogeneous S.ω (E := C) o x hx s
    (fun j a => ∑ b, μ (finProdFinEquiv (j, b)) * algebraMap S.E C (lam b a)) (fun v' => ?_) v
  rw [hs v']
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [derivationLinearMapRingHomDef_6, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    eq_of_derivation_lem_296 S _ (h_step_19527 j) (hx j), Finset.smul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply S.E C L, map_mul]
  rw [mul_assoc]
  rfl

end AuxNs5537

theorem aux_lem_14352 : AuxNs5537 := by
  intro S L _ _ _ _ n p η lam w
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  obtain ⟨Y, h_step_40752, h_step_33477⟩ := AuxNs5537.intermediate_field_ring_hom_eq_zero_of_derivation_lem (AuxNs5537.derivationLinearMapRingHomDef_6 S n p η lam)
    (AuxNs5537.eq_of_derivation_lem_74 S n p η lam) (AuxNs5537.eq_zero_of_intermediate_field_derivation_lem S n p η lam)
  have hT : ∀ D i, AuxNs5537.derivationLinearMapRingHomDef_6 S n p η lam D i = w D (finProdFinEquiv.symm i) := fun _ _ => rfl
  refine ⟨Y, fun s hs => h_step_40752 s fun D => ?_, fun μ hμ => ?_⟩
  · obtain ⟨D', hD'⟩ := hs D
    exact ⟨D', funext fun i => by rw [hT, hT]; exact congrFun hD' _⟩
  · obtain ⟨N, t, y, halg, hrep⟩ := h_step_33477 (fun i => μ (finProdFinEquiv.symm i)) fun v' ⟨D, hD⟩ => by
      have aux_sym_6589 : w D = fun aux_sym_9285 => algebraMap S.E L (v' (finProdFinEquiv aux_sym_9285)) := funext fun aux_sym_9285 => by
        have := congrFun hD (finProdFinEquiv aux_sym_9285)
        rw [hT, Equiv.symm_apply_apply] at this
        exact this
      have h := hμ _ ⟨D, aux_sym_6589⟩
      rw [← h]
      exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i => by simp only [Equiv.apply_symm_apply]
    refine ⟨N, t, y, halg, fun D => ?_⟩
    rw [← hrep D]
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun aux_sym_9285 => by simp only [hT, Equiv.symm_apply_apply]

end AuxNs3019.AuxNs3294
