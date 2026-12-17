module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationNeZero2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Module MvPolynomial AuxNs4389

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {h_step_17734 : Type}
  {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs2798 ρ} {Z : AuxNs455 k r}

theorem eq_zero_of_derivation_lem_41
    (h_step_42392 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.aux_sym_198 ω a δ') - δ' (Z.aux_sym_198 ω a δ) = Z.aux_sym_198 ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.aux_sym_198 ω (I₀ i) (δ p) = if i = p then 1 else 0) (p q : Fin Z.n) :
    ⁅δ p, δ q⁆ = 0 := by
  rw [AuxNs455.sum_eq_of_derivation_lem_31 δ hδ ⁅δ p, δ q⁆]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← h_step_42392]
  simp only [hδ]
  split_ifs <;> simp

theorem eq_of_derivation_lem_366
    (h_step_42392 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.aux_sym_198 ω a δ') - δ' (Z.aux_sym_198 ω a δ) = Z.aux_sym_198 ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.aux_sym_198 ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (p q : Fin Z.n) : δ p (Z.aux_sym_198 ω a (δ q)) = δ q (Z.aux_sym_198 ω a (δ p)) := by
  have h := h_step_42392 a (δ p) (δ q)
  have h0 : Z.aux_sym_198 ω a 0 = 0 := by simp [AuxNs455.aux_sym_198]
  rw [eq_zero_of_derivation_lem_41 h_step_42392 δ hδ p q, h0] at h
  exact sub_eq_zero.mp h

private theorem sum_eq_lem_664 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.aux_sym_198 ω (I₀ i) (δ p) = if i = p then 1 else 0) (X : Derivation ℚ Z.K Z.K)
    (y : Z.K) : X y = ∑ p, Z.aux_sym_198 ω (I₀ p) X * δ p y := by
  simpa using congrArg (fun D : Derivation ℚ Z.K Z.K => D y) (AuxNs455.sum_eq_of_derivation_lem_31 δ hδ X)

private theorem sum_eq_lem_292 {I₀ : Fin Z.n → Fin ω.g}
    (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.aux_sym_198 ω (I₀ i) (δ p) = if i = p then 1 else 0) (a : Fin ω.g)
    (X : Derivation ℚ Z.K Z.K) :
    Z.aux_sym_198 ω a X = ∑ p, Z.aux_sym_198 ω (I₀ p) X * Z.aux_sym_198 ω a (δ p) := by
  have h := congrArg (Z.derivationLinearMapRingHomDef_2 ω a) (AuxNs455.sum_eq_of_derivation_lem_31 δ hδ X)
  rw [map_sum] at h
  simpa only [map_smul, smul_eq_mul, AuxNs455.eq_of_derivation_lem_705] using h

theorem eq_zero_of_derivation_sum_lem_5
    (h_step_42392 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.aux_sym_198 ω a δ') - δ' (Z.aux_sym_198 ω a δ) = Z.aux_sym_198 ω a ⁅δ, δ'⁆)
    {I₀ : Fin Z.n → Fin ω.g} (δ : Basis (Fin Z.n) Z.K (Derivation ℚ Z.K Z.K))
    (hδ : ∀ i p, Z.aux_sym_198 ω (I₀ i) (δ p) = if i = p then 1 else 0) {m : ℕ}
    (e : Fin m → Fin Z.n → Z.K) (σ : Fin m → Fin Z.n)
    (h_step_26873 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.aux_sym_198 ω a (δ q)) = 0) →
      u = ∑ s, u (σ s) • e s)
    (h_step_12634 : ∀ u : Fin Z.n → Z.K, (∀ a q, ∑ p, u p * δ p (Z.aux_sym_198 ω a (δ q)) = 0) →
      ∀ s p, ∑ l, u l * δ l (e s p) = 0)
    (P : Fin m → Fin ω.g) (V : Fin m → Derivation ℚ Z.K Z.K)
    (hV : ∀ j a q, V j (Z.aux_sym_198 ω a (δ q)) = 0)
    (h_step_9001 : ∀ i j, Z.aux_sym_198 ω (P i) (V j) = if i = j then 1 else 0) :
    (∀ i j, ⁅V i, V j⁆ = 0) ∧ ∀ i j a, V i (Z.aux_sym_198 ω a (V j)) = 0 := by
  have hu : ∀ j a q, ∑ p, Z.aux_sym_198 ω (I₀ p) (V j) * δ p (Z.aux_sym_198 ω a (δ q)) = 0 := fun j a q => by
    rw [← sum_eq_lem_664 δ hδ, hV]
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin m) (Fin m) Z.K, ∀ s j, γ s j = Z.aux_sym_198 ω (I₀ (σ s)) (V j) :=
    ⟨Matrix.of fun s j => Z.aux_sym_198 ω (I₀ (σ s)) (V j), fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ :
      ∃ H : Matrix (Fin m) (Fin m) Z.K, ∀ i s, H i s = ∑ p, e s p * Z.aux_sym_198 ω (P i) (δ p) :=
    ⟨Matrix.of fun i s => ∑ p, e s p * Z.aux_sym_198 ω (P i) (δ p), fun _ _ => rfl⟩
  have h_step_5348 : ∀ j p, Z.aux_sym_198 ω (I₀ p) (V j) = ∑ s, γ s j * e s p := fun j p => by
    have h := congrFun (h_step_26873 _ (hu j)) p
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simpa only [hγ] using h
  have h_step_27416 : H * γ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← h_step_9001 i j, sum_eq_lem_292 δ hδ (P i) (V j)]
    simp only [hH, h_step_5348, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h_step_44576 : ∀ c s p, V c (e s p) = 0 := fun c s p => by
    rw [sum_eq_lem_664 δ hδ]
    exact h_step_12634 _ (hu c) s p
  have h_step_37990 : ∀ c i s, V c (H i s) = 0 := fun c i s => by
    simp [hH, Derivation.leibniz, h_step_44576, hV]
  have h_step_23180 : ∀ c s j, V c (γ s j) = 0 :=
    fun c s j => eq_zero_of_derivation_matrix_lem (V c) (mul_eq_one_comm.mp h_step_27416) (h_step_37990 c) s j
  have h_step_35034 : ∀ i j a, V i (Z.aux_sym_198 ω a (V j)) = 0 := fun i j a => by
    rw [sum_eq_lem_292 δ hδ a (V j)]
    simp [h_step_5348, Finset.sum_mul, Derivation.leibniz, h_step_23180, h_step_44576, hV]
  refine ⟨fun i j => ?_, h_step_35034⟩
  rw [AuxNs455.sum_eq_of_derivation_lem_31 δ hδ ⁅V i, V j⁆]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← h_step_42392 (I₀ p) (V i) (V j), h_step_35034, h_step_35034, sub_zero, zero_smul]

theorem derivation_matrix_ne_zero_of_intermediate_field_lem_3 (h_step_52251 : derivationSumDef_7)
    (h_step_42392 : ∀ a (δ δ' : Derivation ℚ Z.K Z.K), δ (Z.aux_sym_198 ω a δ') - δ' (Z.aux_sym_198 ω a δ) = Z.aux_sym_198 ω a ⁅δ, δ'⁆)
    (I₀ : Fin Z.n → Fin ω.g) (hI₀ : Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω a (Z.D i)) I₀ ≠ 0)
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
      (eq_zero_of_derivation_lem_41 h_step_42392 δ aux_sym_5513 p q)
    simpa [Derivation.commutator_apply, sub_eq_zero] using h
  have hN : ∀ v ∈ N, ∀ u ∈ N, (fun p => ∑ l, v l * δ l (u p)) ∈ N := by
    intro v aux_sym_6589 u hu
    rw [hmem] at aux_sym_6589 hu ⊢
    exact h_step_52251 Z.K Z.n ω.g (fun p => δ p) (fun t q => Z.aux_sym_198 ω t (δ q)) hcomm
      (fun t p q => eq_of_derivation_lem_366 h_step_42392 δ aux_sym_5513 t p q) v u aux_sym_6589 hu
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
  · refine Nat.pos_of_ne_zero fun hm => hnot fun l => ?_
    refine of_intermediate_field_derivation_lem_5 _ fun X hX => ?_
    have hX' : X ∈ ⨅ I, LinearMap.ker (derivationLinearMapDef_7 (Z.aux_sym_177 ω I₀ I)) := by
      simpa [Submodule.mem_iInf] using (AuxNs455.intermediate_field_iff_of_derivation_lem I₀ X).1 hX
    have : FiniteDimensional Z.K (Derivation ℚ Z.K Z.K) := Module.Finite.of_basis Z.D
    rw [Submodule.finrank_eq_zero.1 (hfin.trans hm), Submodule.mem_bot] at hX'
    rw [hX']
    rfl
  · exact eq_zero_of_derivation_sum_lem_5 h_step_42392 δ aux_sym_5513 e σ h_step_27437
      (fun u hu => h_step_12634 u ((hmem u).2 hu)) P V
      (fun j => (AuxNs455.iff_of_derivation_matrix_lem δ aux_sym_8683 aux_sym_1515 (V j)).1 (hV j)) h_step_9001

end AuxNs3019.AuxNs3294
