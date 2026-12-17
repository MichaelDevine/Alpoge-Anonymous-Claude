module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs1802
open MvPolynomial aux_sym_5167.V.aux_sym_7037

variable (S : AuxNs1802)

private theorem derivation_eq_lem_17 {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.E Ω]
    (D : Derivation ℚ Ω Ω) : ∃ D' : Derivation S.E Ω Ω, ∀ x, D' x = D x := by
  have hE : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  refine ⟨{ toFun := D
            map_add' := D.map_add
            map_smul' := fun c x => ?_
            map_one_eq_zero' := D.map_one_eq_zero
            leibniz' := D.leibniz }, fun _ => rfl⟩
  have hc : D (algebraMap S.E Ω c) = 0 :=
    IntermediateFieldDerivationNs38.eq_zero_of_derivation_lem_96 D (hE.isAlgebraic c).algebraMap
  rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, hc, smul_zero, add_zero,
    smul_eq_mul]

private theorem derivation_eq_lem_20 {F Ω : Type} [Field F] [Field Ω] [CharZero Ω] [Algebra F Ω]
    (D : Derivation F Ω Ω) : ∃ D' : Derivation ℚ Ω Ω, ∀ x, D' x = D x :=
  ⟨{ toFun := D
     map_add' := D.map_add
     map_smul' := fun c x => map_rat_smul D c x
     map_one_eq_zero' := D.map_one_eq_zero
     leibniz' := D.leibniz }, fun _ => rfl⟩

theorem AuxNs5504.aux_lem_25460 {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (Γ : S.AuxNs5504 g θ P o ξ C) :
    ∃ t : Fin Γ.p → Fin Γ.a → C, ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.derivationDef_128 D P b = ∑ j, algebraMap C Ω (t i j) * D (algebraMap C Ω (Γ.u j)) := by
  classical
  set y : Fin Γ.a ⊕ Γ.T → Ω := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t with hy
  have hbasis : IsTranscendenceBasis ℚ y := Γ.basis
  obtain ⟨e, he⟩ := IntermediateFieldDerivationNs38.aux_lem_33423 (E := ℚ) (C := Ω) (K := Ω) hbasis
  have aux_sym_4200 : ∀ (D : Derivation ℚ Ω Ω) x, D x = ∑ k, D (y k) * e k x := by
    intro D x
    have h0 : (D - ∑ k, D (y k) • e k) x = 0 := by
      refine IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14 _ ?_ (hbasis.isAlgebraic_field.isAlgebraic x)
      rintro _ ⟨j, rfl⟩
      simp [he, -Fintype.sum_sum_type]
    simpa [sub_eq_zero, -Fintype.sum_sum_type] using h0
  have hcomm : ∀ k l x, e k (e l x) = e l (e k x) := by
    intro k l x
    rw [← sub_eq_zero, ← Derivation.commutator_apply, aux_sym_4200]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [Derivation.commutator_apply, he, he]
    split_ifs <;> simp
  choose aux_sym_801 heE using fun k => derivation_eq_lem_17 S (e k)
  have h_step_48668 : ∀ (D : Derivation S.E Ω Ω) b, S.derivationDef_128 D P b = S.ω.aux_sym_42 b o ξ (D.restrictScalars S.k) :=
    fun D b => S.G.aux_lem_11449 S.homogeneous b (D.restrictScalars S.k) Γ.aux_sym_10975 Γ.aux_sym_9201
  have h_step_51977 : ∀ (D : Derivation S.E Ω Ω) b, S.derivationDef_128 D P b = ∑ l, aeval ξ (S.ω.c b o l) * D (ξ l) :=
    fun D b => h_step_48668 D b
  have aux_sym_8385 : ∀ (D : Derivation S.E Ω Ω) i, ∑ b, Γ.lam i b • S.derivationDef_128 D P b =
      ∑ k, D (y k) * ∑ b, Γ.lam i b • S.derivationDef_128 (aux_sym_801 k) P b := by
    intro D i
    obtain ⟨D₀, h_step_19176⟩ := derivation_eq_lem_20 D
    have h_step_14463 : ∀ l, D (ξ l) = ∑ k, D (y k) * aux_sym_801 k (ξ l) := fun l => by
      rw [← h_step_19176, aux_sym_4200]
      simp only [h_step_19176, heE]
    simp only [h_step_51977, Algebra.smul_def, h_step_14463, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
    refine Finset.sum_comm.trans ?_
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
  set τ : Fin Γ.p → Fin Γ.a → Ω := fun i j => ∑ b, Γ.lam i b • S.derivationDef_128 (aux_sym_801 (Sum.inl j)) P b with hτ
  have h_step_11103 : ∀ (s : Γ.T) j, aux_sym_801 (Sum.inr s) (algebraMap C Ω (Γ.u j)) = 0 := by
    intro s j
    rw [heE]
    simpa [hy] using he (Sum.inr s) (Sum.inl j)
  have aux_sym_6647 : ∀ s i, ∑ b, Γ.lam i b • S.derivationDef_128 (aux_sym_801 (Sum.inr s)) P b = 0 :=
    fun s => (Γ.kernel _).1 (h_step_11103 s)
  have aux_sym_4336 : ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.derivationDef_128 D P b = ∑ j, τ i j * D (algebraMap C Ω (Γ.u j)) := by
    intro D i
    rw [aux_sym_8385, Fintype.sum_sum_type]
    simp only [aux_sym_6647, mul_zero, Finset.sum_const_zero, add_zero, hy, Sum.elim_inl]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hclosed : ∀ s i j, e (Sum.inr s) (τ i j) = 0 := by
    intro s i j
    have hc : ∀ b, aux_sym_801 (Sum.inr s) (S.derivationDef_128 (aux_sym_801 (Sum.inl j)) P b) =
        aux_sym_801 (Sum.inl j) (S.derivationDef_128 (aux_sym_801 (Sum.inr s)) P b) := by
      intro b
      have h : aux_sym_801 (Sum.inr s) (S.ω.aux_sym_42 b o ξ (aux_sym_801 (Sum.inl j))) -
          aux_sym_801 (Sum.inl j) (S.ω.aux_sym_42 b o ξ (aux_sym_801 (Sum.inr s))) =
          S.ω.aux_sym_42 b o ξ (fun x => aux_sym_801 (Sum.inr s) (aux_sym_801 (Sum.inl j) x) - aux_sym_801 (Sum.inl j) (aux_sym_801 (Sum.inr s) x)) :=
        S.closed Ω o ξ Γ.aux_sym_9201 b ((aux_sym_801 (Sum.inr s)).restrictScalars S.k) ((aux_sym_801 (Sum.inl j)).restrictScalars S.k)
      rw [h_step_48668, h_step_48668, ← sub_eq_zero]
      refine h.trans (Finset.sum_eq_zero fun l _ => ?_)
      simp only [heE, hcomm, sub_self, mul_zero]
    rw [← heE, hτ, map_sum]
    calc ∑ b, aux_sym_801 (Sum.inr s) (Γ.lam i b • S.derivationDef_128 (aux_sym_801 (Sum.inl j)) P b)
        = ∑ b, aux_sym_801 (Sum.inl j) (Γ.lam i b • S.derivationDef_128 (aux_sym_801 (Sum.inr s)) P b) :=
          Finset.sum_congr rfl fun b _ => by rw [Derivation.map_smul, Derivation.map_smul, hc]
      _ = aux_sym_801 (Sum.inl j) (∑ b, Γ.lam i b • S.derivationDef_128 (aux_sym_801 (Sum.inr s)) P b) := (map_sum _ _ _).symm
      _ = 0 := by rw [aux_sym_6647, map_zero]
  have halg : ∀ i j, IsAlgebraic (gen fun j => algebraMap C Ω (Γ.u j)) (τ i j) := by
    intro i j
    have : CharZero (gen fun j => algebraMap C Ω (Γ.u j)) :=
      charZero_of_injective_algebraMap (algebraMap ℚ (gen fun j => algebraMap C Ω (Γ.u j))).injective
    refine IntermediateFieldDerivationNs38.of_derivation_lem_247 (fun D => ?_)
    obtain ⟨D₀, h_step_19176⟩ := derivation_eq_lem_20 D
    have hU : ∀ j, D₀ (algebraMap C Ω (Γ.u j)) = 0 := fun j => by
      rw [h_step_19176]
      exact D.map_algebraMap ⟨_, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
    rw [← h_step_19176, aux_sym_4200, Fintype.sum_sum_type]
    simp [hy, hU, hclosed]
  choose t ht using fun i j => RingHom.mem_range.1 ((Γ.closure (τ i j)).2 (halg i j))
  refine ⟨t, fun D i => ?_⟩
  rw [aux_sym_4336]
  simp only [ht]

end AuxNs3019.AuxNs3294.AuxNs1802
