module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly84

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1802.IntermediateFieldNumberFieldNs34
open NumberField MvPolynomial AuxNs3590 Pointwise
variable (S : AuxNs1802) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem aux_eq_lem_9235 (c : S.G.AuxStruct13 S.E) : S.const S.E c = c := by
  have := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (AuxStruct13.aux_lem_21389 c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact AuxStruct13.AuxNs346.ext this (AuxStruct13.aux_lem_21389 c)

private theorem aux_lem_347 (f : K →ₐ[S.E] L) (c : S.G.AuxStruct13 S.E) :
    S.G.map S.homogeneous (f.restrictScalars S.k) (S.const K c) = S.const L c := by
  unfold AuxNs1802.const
  have e : (f.restrictScalars S.k).comp (IsScalarTower.toAlgHom S.k S.E K) = IsScalarTower.toAlgHom S.k S.E L :=
    AlgHom.ext fun t => f.commutes t
  rw [S.G.aux_eq_lem_195, e]

private theorem aux_eq_lem_220 (P : S.G.AuxStruct13 K) : S.G.map S.homogeneous ((AlgHom.id S.E K).restrictScalars S.k) P = P :=
  AuxStruct13.AuxNs346.ext (S.G.aux_lem_17408 S.homogeneous _ (AuxStruct13.aux_lem_21389 P)) (AuxStruct13.aux_lem_21389 P)

theorem aux_eq_lem_2865 (P : S.G.AuxStruct13 K) (b : S.G.AuxStruct13 S.E) : S.aux_sym_2671 (P + S.const K b) = b +ᵥ S.aux_sym_2671 P := by
  ext p
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  constructor
  · intro hp
    have := IntermediateFieldNumberFieldNs17.aux_lem_4870 S hp (-b)
    have e1 : P + S.const K b + S.const K (-b) = P := by rw [map_neg, add_neg_cancel_right]
    have e2 : p + S.const S.E (-b) = -b + p := by rw [aux_eq_lem_9235, add_comm]
    rw [e1, e2] at this
    exact this
  · intro hp
    have := IntermediateFieldNumberFieldNs17.aux_lem_4870 S hp b
    have e : -b + p + S.const S.E b = p := by rw [aux_eq_lem_9235]; abel
    rw [e] at this
    exact this

private theorem aeval_lem_65 (F : IntermediateField S.E K) {n : Type} (v : n → K) (aux_sym_6589 : ∀ s, v s ∈ F)
    (p : MvPolynomial n S.k) : aeval v p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, IsScalarTower.algebraMap_apply S.k S.E K]; exact F.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (aux_sym_6589 i)

private theorem intermediate_field_le_lem_2 {Q : S.G.AuxStruct13 K} {x ξ : Fin (S.r + 1) → K} (hx : Q.AuxNs346 x)
    (c : S.G.AuxStruct13 S.E) {b : Fin (S.r + 1)} (hξ : (Q - S.const K c).AuxNs346 ξ) (hb : ξ b = 1) :
    IntermediateField.adjoin S.E (Set.range ξ) ≤ IntermediateField.adjoin S.E (Set.range x) := by
  let F := IntermediateField.adjoin S.E (Set.range x)
  have hc := S.G.aux_lem_17408 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (AuxStruct13.aux_lem_21389 c)
  obtain ⟨j, l, hjl⟩ := S.G.complete K Q (S.const K c) _ _ hx hc
  let w := fun m => aeval (Sum.elim x fun l => (IsScalarTower.toAlgHom S.k S.E K) (c.1.rep l)) (S.G.law j m)
  have hw : (Q - S.const K c).AuxNs346 w := S.G.sound K Q (S.const K c) _ _ hx hc j l hjl
  have h_step_35565 : ∀ m, w m ∈ F := fun m => aeval_lem_65 S F _ (by
    rintro (s | s)
    · exact IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩
    · simpa using F.algebraMap_mem (c.1.rep s)) _
  obtain ⟨u, -, h_step_53878⟩ := hw.aux_lem_11091 hξ
  have hu : u = (w b)⁻¹ := by
    have := congrFun h_step_53878 b
    simp only [hb, Pi.smul_apply, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨m, rfl⟩
  rw [h_step_53878, Pi.smul_apply, smul_eq_mul, hu]
  exact mul_mem (inv_mem (h_step_35565 b)) (h_step_35565 m)

theorem aux_iff_lem_1318 (P : S.G.AuxStruct13 K) (b : S.G.AuxStruct13 S.E) :
    b ∈ S.aux_sym_9847 P ↔ ∀ p ∈ S.aux_sym_2671 P, p + b ∈ S.aux_sym_2671 P := by
  change b +ᵥ S.aux_sym_2671 P = S.aux_sym_2671 P ↔ _
  constructor
  · intro hb p hp
    rw [← hb, add_comm]
    exact Set.vadd_mem_vadd_set hp
  · intro h
    have hsub : b +ᵥ S.aux_sym_2671 P ⊆ S.aux_sym_2671 P := by
      rintro _ ⟨p, hp, rfl⟩
      change b + p ∈ S.aux_sym_2671 P
      rw [add_comm]
      exact h p hp
    have h1 : P.AuxNs3351 S.E (P + S.const K b) := by
      rw [← IntermediateFieldNumberFieldNs17.aux_iff_lem_537]
      intro q e hq h_step_17180
      refine (IntermediateFieldNumberFieldNs17.aux_iff_lem_537 S (P + S.const K b) (P + S.const K b)).2 (fun q e hq h0 => h0) q e hq
        fun p hp => h_step_17180 p (hsub ?_)
      rwa [← aux_eq_lem_2865]
    obtain ⟨aux_sym_3389, ξ, x, h_step_39708, hpx, h_step_31287, hxc, -⟩ := h1.aux_lem_7012 S.homogeneous
    have hle := intermediate_field_le_lem_2 S hpx b (by rw [add_sub_cancel_right]; exact h_step_39708) h_step_31287.2.1
    have h2 : (P + S.const K b).AuxNs3351 S.E P := h1.of_intermediate_field_lem_3 h_step_39708 hpx h_step_31287.2.1 hxc.2.1
      (trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle))
    refine Set.Subset.antisymm hsub fun p hp => ?_
    rw [← aux_eq_lem_2865]
    exact h2.trans hp

theorem AuxNs48.aux_lem_14754 {P : S.G.AuxStruct13 K} (h : S.AuxNs48 P) :
    ∃ τ : Multiplicative (S.aux_sym_9847 P) →* (K ≃ₐ[S.E] K), ∀ b : S.aux_sym_9847 P,
      S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b := by
  have aux_sym_2720 : ∀ b : S.aux_sym_9847 P, P.AuxNs3351 S.E (P + S.const K b) ∧ (P + S.const K b).AuxNs3351 S.E P := by
    intro b
    have hl : S.aux_sym_2671 (P + S.const K b) = S.aux_sym_2671 P := by
      rw [aux_eq_lem_2865]
      exact AddAction.mem_stabilizer_iff.1 b.2
    refine ⟨?_, ?_⟩
    · rw [← IntermediateFieldNumberFieldNs17.aux_iff_lem_537, ← hl, IntermediateFieldNumberFieldNs17.aux_iff_lem_537]
      exact fun q e hq h0 => h0
    · rw [← IntermediateFieldNumberFieldNs17.aux_iff_lem_537, hl, IntermediateFieldNumberFieldNs17.aux_iff_lem_537]
      exact fun q e hq h0 => h0
  choose F hF using fun b => IntermediateFieldNumberFieldNs17.AuxNs48.alg_hom_eq_lem_17 S h (aux_sym_2720 b).1 (aux_sym_2720 b).2
  have hcomp : ∀ b c, (F b).comp (F c) = F (b + c) := fun b c => IntermediateFieldNumberFieldNs17.AuxNs48.eq_of_alg_hom_lem_3 S h (by
    have e : ((F b).comp (F c)).restrictScalars S.k = ((F b).restrictScalars S.k).comp ((F c).restrictScalars S.k) :=
      rfl
    rw [e, ← S.G.aux_eq_lem_195, hF c, map_add, hF b, aux_lem_347, hF (b + c), AddSubgroup.coe_add, map_add, add_assoc])
  have aux_sym_6647 : F 0 = AlgHom.id S.E K := IntermediateFieldNumberFieldNs17.AuxNs48.eq_of_alg_hom_lem_3 S h (by
    rw [hF 0, aux_eq_lem_220, AddSubgroup.coe_zero, map_zero, add_zero])
  let e : S.aux_sym_9847 P → (K ≃ₐ[S.E] K) := fun b => AlgEquiv.ofAlgHom (F b) (F (-b))
    (by rw [hcomp, add_neg_cancel, aux_sym_6647]) (by rw [hcomp, neg_add_cancel, aux_sym_6647])
  refine ⟨{ toFun := fun b => e b.toAdd, map_one' := ?_, map_mul' := ?_ }, fun b => hF b⟩
  · ext x
    show F 0 x = x
    rw [aux_sym_6647]
    rfl
  · intro b c
    ext x
    show F (b.toAdd + c.toAdd) x = F b.toAdd (F c.toAdd x)
    rw [← hcomp]
    rfl

end AuxNs3019.AuxNs3294.AuxNs1802.IntermediateFieldNumberFieldNs34
