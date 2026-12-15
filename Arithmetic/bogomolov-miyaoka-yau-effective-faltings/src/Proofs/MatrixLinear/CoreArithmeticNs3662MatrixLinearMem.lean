import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

private theorem matrix_linear_mem_of_submodule_lem_200 {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (φ : V →ₗ[k] V) {B : Submodule k V} (hB : ∀ v ∈ B, φ v ∈ B) (N : ℕ) :
    ∀ v ∈ B, (φ ^ N) v ∈ B := by
  induction N with
  | zero => exact fun v core_arithmetic_eq_lem_15176 => by simpa using core_arithmetic_eq_lem_15176
  | succ N ih =>
    intro v core_arithmetic_eq_lem_15176
    rw [pow_succ', Module.End.mul_apply]
    exact hB _ (ih v core_arithmetic_eq_lem_15176)

private theorem matrix_linear_eq_of_submodule_lem_72 {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (φ : V →ₗ[k] V) {A B : Submodule k V} [FiniteDimensional k A] (hBA : B ≤ A)
    (hA : ∀ v ∈ A, φ v ∈ A) (hB : ∀ v ∈ B, φ v ∈ B) (hAB : ∀ v ∈ A, φ v ∈ B) :
    LinearMap.trace k B (φ.restrict hB) = LinearMap.trace k A (φ.restrict hA) := by
  have : FiniteDimensional k B := Submodule.finiteDimensional_of_le hBA
  have hf : ∀ x : A, φ.restrict hA x ∈ B.comap A.subtype := fun x => hAB x x.2
  rw [← LinearMap.trace_restrict_eq_of_forall_mem _ (φ.restrict hA) hf,
    ← LinearMap.trace_conj' _ (Submodule.comapSubtypeEquivOfLe hBA)]
  congr 1

private theorem submodule_le_lem_90 {k V : Type} [Field k] [AddCommGroup V]
    [Module k V] (φ : V →ₗ[k] V) (N : ℕ) :
    ∀ {A B : Submodule k V} [FiniteDimensional k A], B ≤ A →
      ∀ (hA : ∀ v ∈ A, φ v ∈ A) (hB : ∀ v ∈ B, φ v ∈ B), (∀ v ∈ A, (φ ^ N) v ∈ B) →
      LinearMap.trace k B (φ.restrict hB) = LinearMap.trace k A (φ.restrict hA) := by
  induction N with
  | zero =>
    intro A B _ hBA hA hB hAB
    have hAB' : A = B := le_antisymm (fun v core_arithmetic_eq_lem_15176 => by simpa using hAB v core_arithmetic_eq_lem_15176) hBA
    subst hAB'
    rfl
  | succ N ih =>
    intro A B _ hBA hA hB hAB
    let C : Submodule k V := B ⊔ A.map φ
    have hCA : C ≤ A := sup_le hBA (by
      rintro _ ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
      exact hA v core_arithmetic_eq_lem_15176)
    have hBC : B ≤ C := le_sup_left
    have hC : ∀ v ∈ C, φ v ∈ C := fun v core_arithmetic_eq_lem_15176 => Submodule.mem_sup_right ⟨v, hCA core_arithmetic_eq_lem_15176, rfl⟩
    have hAC : ∀ v ∈ A, φ v ∈ C := fun v core_arithmetic_eq_lem_15176 => Submodule.mem_sup_right ⟨v, core_arithmetic_eq_lem_15176, rfl⟩
    have : FiniteDimensional k C := Submodule.finiteDimensional_of_le hCA
    have hCB : ∀ v ∈ C, (φ ^ N) v ∈ B := by
      intro v core_arithmetic_eq_lem_15176
      obtain ⟨b, hb, _, ⟨a, ha, rfl⟩, rfl⟩ := Submodule.mem_sup.mp core_arithmetic_eq_lem_15176
      rw [map_add]
      refine B.add_mem (matrix_linear_mem_of_submodule_lem_200 φ hB N b hb) ?_
      rw [← Module.End.mul_apply, ← pow_succ]
      exact hAB a ha
    rw [ih hBC hC hB hCB, matrix_linear_eq_of_submodule_lem_72 φ hCA hA hC hAC]

theorem matrix_linear_mem_lem_1010 : IsCoreArithmeticEqPred134 := by
  intro k V _ _ _ φ W n h hW hn
  have hR : ∀ m, ∀ v ∈ LinearMap.range (φ ^ m), φ v ∈ LinearMap.range (φ ^ m) := by
    rintro m _ ⟨y, rfl⟩
    exact ⟨φ y, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]⟩
  have h_step_hyp_32752 : LinearMap.range (φ ^ n) ≤ W := by
    rintro _ ⟨y, rfl⟩
    exact hn y
  have hfin : IsArtinGaloisExistsPred216 φ := ⟨n, Submodule.finiteDimensional_of_le h_step_hyp_32752⟩
  refine ⟨hfin, ?_⟩
  simp only [artinGaloisDef_1542, hfin, ↓reduceDIte]
  have : FiniteDimensional k (LinearMap.range (φ ^ Nat.find hfin)) := Nat.find_spec hfin
  have hB : ∀ v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin),
      φ v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin) :=
    fun v core_arithmetic_eq_lem_15176 => ⟨h v core_arithmetic_eq_lem_15176.1, hR _ v core_arithmetic_eq_lem_15176.2⟩
  have h_step_hyp_6948 : ∀ v ∈ LinearMap.range (φ ^ Nat.find hfin),
      (φ ^ n) v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨hn _, (φ ^ n) y, ?_⟩
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, add_comm]
  have h_step_hyp_11080 : ∀ v ∈ W, (φ ^ Nat.find hfin) v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin) :=
    fun v core_arithmetic_eq_lem_15176 => ⟨matrix_linear_mem_of_submodule_lem_200 φ h _ v core_arithmetic_eq_lem_15176, v, rfl⟩
  rw [← submodule_le_lem_90 φ n inf_le_right (hR _) hB h_step_hyp_6948,
    submodule_le_lem_90 φ _ inf_le_left h hB h_step_hyp_11080]

end Arithmetic2.CoreArithmeticNs3662
