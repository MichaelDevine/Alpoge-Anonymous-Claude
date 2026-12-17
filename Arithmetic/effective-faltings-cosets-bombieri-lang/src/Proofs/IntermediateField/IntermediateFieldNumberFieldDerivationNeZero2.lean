module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs8
public import Proofs.NumberField.NumberFieldMvpolyMatrix86
public import Proofs.Matrix.MatrixDetLinearMapEq16
public import Proofs.Derivation.DerivationSubmoduleFinsetEqZero
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEqZero9
public import Proofs.Submodule.SubmoduleLinIndepLinearMapEqZero
public import Proofs.Matrix.MatrixDetFinrank6
public import Proofs.NumberField.NumberFieldDerivationMvpolyEq8
public import Proofs.NumberField.NumberFieldDerivationMvpolyEq10


@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

theorem derivation_matrix_ne_zero_of_intermediate_field_lem_2 (h_step_52251 : derivationSumDef_7) {k : Type} [Field k] [NumberField k] {r : ℕ}
    {h_step_17734 : Type} {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} {deg : h_step_17734 → ℕ}
    (h_step_9996 : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : AuxNs2798 ρ) (hω : ω.aux_sym_223) (Z : AuxNs455 k r)
    (h_step_3592 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω a (Z.D i)) I₀ ≠ 0)
    (hnot : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.aux_sym_177 ω I₀))) (Z.ξ l)) :
    ∃ (c d : ℕ) (R : Fin c → Fin Z.n → Fin ω.g) (C : Fin c ⊕ Fin d ≃ Fin Z.n), 0 < d ∧
      (Matrix.of fun i j => Z.D (C (.inl j)) (Z.aux_sym_177 ω I₀ (R i))).det ≠ 0 ∧
      (∀ δ : Derivation ℚ Z.K Z.K, (∀ i, δ (Z.aux_sym_177 ω I₀ (R i)) = 0) →
        ∀ I, δ (Z.aux_sym_177 ω I₀ I) = 0) ∧
      ∀ (P : Fin d → Fin ω.g) (V : Fin d → Derivation ℚ Z.K Z.K),
        (∀ j I, V j (Z.aux_sym_177 ω I₀ I) = 0) →
        (∀ i j, Z.aux_sym_198 ω (P i) (V j) = if i = j then 1 else 0) →
        (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.aux_sym_198 ω a (V j)) = 0 := by
  classical
  obtain ⟨δ, hδ, h_step_32471, h_step_7558⟩ := aux_lem_33423 Z.D (Z.derivationLinearMapRingHomDef_2 ω) I₀ hI₀
  have aux_sym_5513 : ∀ i p, Z.aux_sym_198 ω (I₀ i) (δ p) = if i = p then 1 else 0 := hδ
  have aux_sym_8683 : ∀ I, Z.aux_sym_177 ω I₀ I = (Matrix.of fun i p => Z.aux_sym_198 ω (I i) (δ p)).det := h_step_32471
  have aux_sym_1515 : ∀ a p, Z.aux_sym_198 ω a (δ p) = Z.aux_sym_177 ω I₀ (Function.update I₀ p a) :=
    fun a p => (h_step_7558 a p).trans (aux_sym_8683 _).symm
  set N := derivationSubmoduleFinsetDef_4 (fun p => δ p) fun aux_sym_6480 : Fin ω.g × Fin Z.n => Z.aux_sym_198 ω aux_sym_6480.1 (δ aux_sym_6480.2)
  have hmem : ∀ u, u ∈ N ↔ ∀ a q, ∑ p, u p * δ p (Z.aux_sym_198 ω a (δ q)) = 0 :=
    fun u => ⟨fun h a q => h (a, q), fun h aux_sym_6480 => h aux_sym_6480.1 aux_sym_6480.2⟩
  have hcomm : ∀ p q y, δ p (δ q y) = δ q (δ p y) := fun p q y => by
    have h := congrArg (fun D : Derivation ℚ Z.K Z.K => D y)
      (AuxNs455.eq_zero_of_derivation_aeval_lem_2 h_step_9996 hω h_step_3592 δ aux_sym_5513 p q)
    simpa [Derivation.commutator_apply, sub_eq_zero] using h
  have hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * δ l (u p)) ∈ N := by
    intro v aux_sym_6589 u hu
    rw [hmem] at aux_sym_6589 hu ⊢
    exact h_step_52251 Z.K Z.n ω.g (fun p => δ p) (fun t q => Z.aux_sym_198 ω t (δ q)) hcomm
      (fun t p q => AuxNs455.eq_of_derivation_aeval_lem_2 h_step_9996 hω h_step_3592 δ aux_sym_5513 t p q) v u aux_sym_6589 hu
  obtain ⟨m, e, σ, heN, h_step_42657, h_step_26873, h_step_12634⟩ := sum_eq_zero_of_derivation_submodule_lem_2 (fun p => δ p) N hN
  have h_step_27437 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.aux_sym_198 ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s :=
    fun u hu => h_step_26873 u ((hmem u).2 hu)
  have hfin := AuxNs455.finrank_linear_map_eq_of_derivation_lem δ aux_sym_8683 aux_sym_1515 e σ (fun s => (hmem _).1 (heN s)) h_step_42657 h_step_27437
  obtain ⟨c, R, h_step_34335, h_step_46201⟩ :=
    lin_indep_eq_zero_of_linear_map_lem fun I => derivationLinearMapDef_7 (Z.aux_sym_177 ω I₀ I)
  have aux_sym_5181 : (⨅ i, LinearMap.ker (derivationLinearMapDef_7 (Z.aux_sym_177 ω I₀ (R i)))) =
      ⨅ I, LinearMap.ker (derivationLinearMapDef_7 (Z.aux_sym_177 ω I₀ I)) := by
    apply le_antisymm <;> intro X hX <;>
      simp only [Submodule.mem_iInf, LinearMap.mem_ker, eq_of_derivation_lem_267] at hX ⊢
    · exact h_step_46201 X hX
    · exact fun i => hX (R i)
  obtain ⟨C, hC⟩ := matrix_det_ne_zero_of_finrank_lem Z.D
    (fun i => derivationLinearMapDef_7 (Z.aux_sym_177 ω I₀ (R i))) h_step_34335 (by rw [aux_sym_5181, hfin])
  refine ⟨c, m, R, C, ?_, hC, fun X hX I => h_step_46201 X hX I, fun P V hV h_step_9001 => ?_⟩
  ·
    refine Nat.pos_of_ne_zero fun hm => hnot fun l => ?_
    refine of_intermediate_field_derivation_lem_5 _ fun X hX => ?_
    have hX' : X ∈ ⨅ I, LinearMap.ker (derivationLinearMapDef_7 (Z.aux_sym_177 ω I₀ I)) := by
      simpa [Submodule.mem_iInf] using (AuxNs455.intermediate_field_iff_of_derivation_lem I₀ X).1 hX
    have : FiniteDimensional Z.K (Derivation ℚ Z.K Z.K) := Module.Finite.of_basis Z.D
    rw [Submodule.finrank_eq_zero.1 (hfin.trans hm), Submodule.mem_bot] at hX'
    rw [hX']
    rfl
  · exact AuxNs455.eq_zero_of_derivation_aeval_lem h_step_9996 hω h_step_3592 δ aux_sym_5513 e σ h_step_27437
      (fun u hu => h_step_12634 u ((hmem u).2 hu)) P V
      (fun j => (AuxNs455.iff_of_derivation_matrix_lem δ aux_sym_8683 aux_sym_1515 (V j)).1 (hV j)) h_step_9001

end AuxNs3019.AuxNs4389
