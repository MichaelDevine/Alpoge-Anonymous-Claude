module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly107

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3388
open MvPolynomial

namespace AuxNs5888
variable (S : AuxNs1802) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]

def aux_sym_313 (ξ : Fin (S.r + 1) → Ω) : Fin (S.r + 1) → IntermediateField.adjoin S.E (Set.range ξ) :=
  fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem intermediate_field_eq_lem_6 (ξ : Fin (S.r + 1) → Ω) :
    IntermediateField.adjoin S.E (Set.range (aux_sym_313 S ξ)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem aeval_eq_of_mvpoly_lem_94 (ξ : Fin (S.r + 1) → Ω) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (aux_sym_313 S ξ) p : IntermediateField.adjoin S.E (Set.range ξ)) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    rfl
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, IntermediateField.coe_mul, hp]; rfl

theorem aux_lem_11951 {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (ho : S.ω.auxDef_5983 o ξ) :
    S.ω.auxDef_5983 o (aux_sym_313 S ξ) :=
  ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.ext ((aeval_eq_of_mvpoly_lem_94 S ξ (S.ρ i)).trans (ho.2.2 i))⟩

def aux_decl_105 {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (hD : ∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ), D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) :
    Derivation S.E (IntermediateField.adjoin S.E (Set.range ξ)) (IntermediateField.adjoin S.E (Set.range ξ)) where
  toFun x := ⟨D x, hD x x.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' x y := Subtype.ext (by simp [Derivation.leibniz])

theorem eq_of_intermediate_field_derivation_lem_6 {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (hD : ∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ), D x ∈ IntermediateField.adjoin S.E (Set.range ξ))
    (x : IntermediateField.adjoin S.E (Set.range ξ)) : (aux_decl_105 S D hD x : Ω) = D x := rfl

theorem eq_of_derivation_lem_607 {ξ : Fin (S.r + 1) → Ω} (D : Derivation S.E Ω Ω)
    (D' : Derivation S.E (IntermediateField.adjoin S.E (Set.range ξ)) (IntermediateField.adjoin S.E (Set.range ξ)))
    (hD : ∀ x, (D' x : Ω) = D x) (a : Fin S.ω.g) (o : Fin (S.r + 1)) :
    ((S.ω.aux_sym_42 a o (aux_sym_313 S ξ) D' : IntermediateField.adjoin S.E (Set.range ξ)) : Ω) = S.ω.aux_sym_42 a o ξ D := by
  simp only [AuxNs3590.aux_sym_42, IntermediateField.coe_sum, IntermediateField.coe_mul, aeval_eq_of_mvpoly_lem_94, hD]
  rfl

theorem eq_of_derivation_lem_555 {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} (hP : P.AuxNs346 ξ)
    (ho : S.ω.auxDef_5983 o ξ) (D : Derivation S.E Ω Ω) (a : Fin S.ω.g) : S.derivationDef_128 D P a = S.ω.aux_sym_42 a o ξ D := by
  rw [AuxNs1802.derivationDef_128, AuxNs3590.AuxNs4382.aux_lem_11449 S.G S.homogeneous a _ hP ho]
  rfl

end AuxNs5888

open AuxNs5888 in
theorem intermediate_field_derivation_eq_zero_of_sum_lem (hCK : intermediateFieldDerivationMvpolyDef_5) (S : AuxNs1802) {Ω : Type} [Field Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (ho : S.ω.auxDef_5983 o ξ) (hP : P.AuxNs346 ξ) {q : ℕ} (e : Fin q → Fin S.ω.g → Ω) (σ : Fin q → Fin S.ω.g)
    (he : ∀ s, ∃ D : Derivation S.E Ω Ω, (∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ),
      D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) ∧ S.derivationDef_128 D P = e s)
    (h_step_26873 : ∀ D : Derivation S.E Ω Ω, S.derivationDef_128 D P = ∑ s, S.derivationDef_128 D P (σ s) • e s) :
    ∃ (m : ℕ) (f : Fin m → Fin S.ω.g → S.E),
      (∀ j, ∃ D : Derivation S.E Ω Ω, S.derivationDef_128 D P = fun a => algebraMap S.E Ω (f j a)) ∧
      ∀ D : Derivation S.E Ω Ω, (∀ x ∈ IntermediateField.adjoin S.E (Set.range ξ),
        D x ∈ IntermediateField.adjoin S.E (Set.range ξ)) → (∀ s a, D (e s a) = 0) →
        S.derivationDef_128 D P ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  set K := IntermediateField.adjoin S.E (Set.range ξ) with h_step_23840
  have h_step_18108 := (hCK S.k S.r S.ι S.ρ S.homogeneous S.ω S.spanning S.closed S.E K o (aux_sym_313 S ξ)
    (aux_lem_11951 S ho) (intermediate_field_eq_lem_6 S ξ)).1
  obtain ⟨m, f, hf⟩ := h_step_18108
  refine ⟨m, f, fun j => ?_, fun D hD h_step_12634 => ?_⟩
  · obtain ⟨D', -, hD'⟩ := (hf fun a => algebraMap S.E K (f j a)).2
      (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨D, hD⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (K := Ω) D'
    refine ⟨D, funext fun a => ?_⟩
    rw [eq_of_derivation_lem_555 S hP ho, ← eq_of_derivation_lem_607 S D D' (fun x => (hD x).symm) a o]
    exact congrArg (fun v : Fin S.ω.g → K => (v a : Ω)) hD'
  · set D' := aux_decl_105 S D hD
    choose aux_sym_9779 hDs using he
    have hwe : ∀ s a, ((S.ω.aux_sym_42 a o (aux_sym_313 S ξ) (aux_decl_105 S (aux_sym_9779 s) (hDs s).1) : K) : Ω) = e s a :=
      fun s a => (eq_of_derivation_lem_607 S (aux_sym_9779 s) _ (fun _ => rfl) a o).trans
        ((eq_of_derivation_lem_555 S hP ho (aux_sym_9779 s) a).symm.trans (congrFun (hDs s).2 a))
    have h_step_48534 : AuxNs2099 (fun (D : Derivation S.E K K) a => S.ω.aux_sym_42 a o (aux_sym_313 S ξ) D) D' := by
      intro U
      obtain ⟨U', hU'⟩ := IntermediateFieldDerivationNs38.derivation_alg_hom_eq_lem_13 (K := Ω) U
      have h_step_36136 : ∀ b, ((D' (S.ω.aux_sym_42 b o (aux_sym_313 S ξ) U) : K) : Ω) = D (S.derivationDef_128 U' P b) := by
        intro b
        rw [eq_of_intermediate_field_derivation_lem_6, eq_of_derivation_lem_607 S U' U (fun x => (hU' x).symm) b o, eq_of_derivation_lem_555 S hP ho]
      refine ⟨∑ s, D' (S.ω.aux_sym_42 (σ s) o (aux_sym_313 S ξ) U) • aux_decl_105 S (aux_sym_9779 s) (hDs s).1, funext fun a => ?_⟩
      have aux_sym_8385 := congrFun (map_sum (AuxNs1822.derivationLinearMapFinsetDef_2 (E := S.E) S.ω o (aux_sym_313 S ξ))
        (fun s => D' (S.ω.aux_sym_42 (σ s) o (aux_sym_313 S ξ) U) • aux_decl_105 S (aux_sym_9779 s) (hDs s).1) Finset.univ) a
      simp only [map_smul, AuxNs1822.eq_of_derivation_lem_365, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at aux_sym_8385
      have aux_sym_2720 := congrFun (h_step_26873 U') a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at aux_sym_2720
      apply Subtype.ext
      calc ((D' (S.ω.aux_sym_42 a o (aux_sym_313 S ξ) U) : K) : Ω) = D (S.derivationDef_128 U' P a) := h_step_36136 a
        _ = D (∑ s, S.derivationDef_128 U' P (σ s) * e s a) := by rw [aux_sym_2720]
        _ = ∑ s, D (S.derivationDef_128 U' P (σ s)) * e s a := by
          simp [map_sum, Derivation.leibniz, h_step_12634, mul_comm]
        _ = _ := by
          beta_reduce
          rw [aux_sym_8385, IntermediateField.coe_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [IntermediateField.coe_mul, h_step_36136, hwe]
    have hmem := (hf fun a => S.ω.aux_sym_42 a o (aux_sym_313 S ξ) D').1 ⟨D', h_step_48534, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
    refine (Submodule.mem_span_range_iff_exists_fun Ω).2 ⟨fun j => (c j : Ω), funext fun a => ?_⟩
    have hca := congrArg (fun v : Fin S.ω.g → K => (v a : Ω)) hc
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, IntermediateField.coe_sum,
      IntermediateField.coe_mul] at hca ⊢
    rw [eq_of_derivation_lem_555 S hP ho, ← eq_of_derivation_lem_607 S D D' (fun _ => rfl) a o, ← hca]
    rfl

end AuxNs3019.AuxNs3294.AuxNs3388
