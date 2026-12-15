module
public import Proofs.WittSubspace.Subspace2AbsStruct102

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2

section h_step_hyp_54884

variable {K : Type} [Field K] {k : ℕ}

private lemma core_arithmetic_eq_lem_24872 (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    sumDef_510 (γ * δ) n = sumDef_510 γ n * sumDef_510 δ n := by
  simp only [sumDef_510, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

private lemma core_arithmetic_eq_lem_15314 (i : Fin k) (μ : Kˣ) (n : Fin k → ℤ) :
    sumDef_510 (Pi.mulSingle i μ) n = μ ^ n i := by
  unfold sumDef_510
  rw [Fintype.prod_eq_single i fun l hl => by simp [Pi.mulSingle_eq_of_ne hl]]
  simp

private lemma core_arithmetic_eq_lem_20496 (n : Fin k → ℤ) : sumDef_510 (1 : Fin k → Kˣ) n = 1 := by
  simp [sumDef_510]

private lemma core_arithmetic_eq_lem_22140 (c : K) : IsCoreArithmeticExistsPred326 (fun _ : Fin k → ℤ => c) :=
  ⟨1, fun _ => c, fun _ => 1, fun n => by simp [multiTorusFourierSum, core_arithmetic_eq_lem_20496]⟩

private lemma core_arithmetic_eq_lem_1524 (i : Fin k) (μ : Kˣ) :
    IsCoreArithmeticExistsPred326 (fun n : Fin k → ℤ => ((μ ^ n i : Kˣ) : K)) :=
  ⟨1, fun _ => 1, fun _ => Pi.mulSingle i μ, fun n => by simp [multiTorusFourierSum, core_arithmetic_eq_lem_15314]⟩

private lemma core_arithmetic_prop_lem_340 {f g : (Fin k → ℤ) → K} (hf : IsCoreArithmeticExistsPred326 f)
    (hg : IsCoreArithmeticExistsPred326 g) : IsCoreArithmeticExistsPred326 (f + g) := by
  obtain ⟨r₁, a₁, β₁, h₁⟩ := hf
  obtain ⟨r₂, a₂, β₂, h₂⟩ := hg
  refine ⟨r₁ + r₂, Fin.append a₁ a₂, Fin.append β₁ β₂, fun n => ?_⟩
  simp [multiTorusFourierSum, Fin.sum_univ_add, h₁ n, h₂ n]

private lemma core_arithmetic_prop_lem_92 {f g : (Fin k → ℤ) → K} (hf : IsCoreArithmeticExistsPred326 f)
    (hg : IsCoreArithmeticExistsPred326 g) : IsCoreArithmeticExistsPred326 (f * g) := by
  obtain ⟨r₁, a₁, β₁, h₁⟩ := hf
  obtain ⟨r₂, a₂, β₂, h₂⟩ := hg
  refine ⟨r₁ * r₂, fun j => a₁ (finProdFinEquiv.symm j).1 * a₂ (finProdFinEquiv.symm j).2,
    fun j => β₁ (finProdFinEquiv.symm j).1 * β₂ (finProdFinEquiv.symm j).2, fun n => ?_⟩
  rw [Pi.mul_apply, h₁ n, h₂ n]
  unfold multiTorusFourierSum
  rw [← finProdFinEquiv.sum_comp, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  simp only [Equiv.symm_apply_apply, core_arithmetic_eq_lem_24872, Units.val_mul]
  ring

theorem core_arithmetic_eq_lem_24274 : WittSubspaceStruct274 := fun _ _ _ =>
  ⟨core_arithmetic_eq_lem_22140, core_arithmetic_eq_lem_1524, fun _ _ => core_arithmetic_prop_lem_340,
    fun _ _ => core_arithmetic_prop_lem_92⟩

end h_step_hyp_54884

end Arithmetic2.Roth.Subspace2
