module
public import Proofs.NumberField.NumberFieldPlaceMvpoly108

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

section h_step_48596

variable {K : Type} [Field K] {k : ℕ}

private lemma aux_eq_lem_16033 (γ δ : Fin k → Kˣ) (n : Fin k → ℤ) :
    auxDef_10911 (γ * δ) n = auxDef_10911 γ n * auxDef_10911 δ n := by
  simp only [auxDef_10911, Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]

private lemma aux_eq_lem_9877 (i : Fin k) (μ : Kˣ) (n : Fin k → ℤ) :
    auxDef_10911 (Pi.mulSingle i μ) n = μ ^ n i := by
  unfold auxDef_10911
  rw [Fintype.prod_eq_single i fun l hl => by simp [Pi.mulSingle_eq_of_ne hl]]
  simp

private lemma aux_eq_lem_13214 (n : Fin k → ℤ) : auxDef_10911 (1 : Fin k → Kˣ) n = 1 := by
  simp [auxDef_10911]

private lemma aux_lem_28588 (c : K) : auxDef_8814 (fun _ : Fin k → ℤ => c) :=
  ⟨1, fun _ => c, fun _ => 1, fun n => by simp [sumDef_82, aux_eq_lem_13214]⟩

private lemma aux_lem_2151 (i : Fin k) (μ : Kˣ) :
    auxDef_8814 (fun n : Fin k → ℤ => ((μ ^ n i : Kˣ) : K)) :=
  ⟨1, fun _ => 1, fun _ => Pi.mulSingle i μ, fun n => by simp [sumDef_82, aux_eq_lem_9877]⟩

private lemma aux_lem_2577 {f g : (Fin k → ℤ) → K} (hf : auxDef_8814 f)
    (hg : auxDef_8814 g) : auxDef_8814 (f + g) := by
  obtain ⟨r₁, a₁, β₁, h₁⟩ := hf
  obtain ⟨r₂, a₂, β₂, h₂⟩ := hg
  refine ⟨r₁ + r₂, Fin.append a₁ a₂, Fin.append β₁ β₂, fun n => ?_⟩
  simp [sumDef_82, Fin.sum_univ_add, h₁ n, h₂ n]

private lemma aux_lem_862 {f g : (Fin k → ℤ) → K} (hf : auxDef_8814 f)
    (hg : auxDef_8814 g) : auxDef_8814 (f * g) := by
  obtain ⟨r₁, a₁, β₁, h₁⟩ := hf
  obtain ⟨r₂, a₂, β₂, h₂⟩ := hg
  refine ⟨r₁ * r₂, fun j => a₁ (finProdFinEquiv.symm j).1 * a₂ (finProdFinEquiv.symm j).2,
    fun j => β₁ (finProdFinEquiv.symm j).1 * β₂ (finProdFinEquiv.symm j).2, fun n => ?_⟩
  rw [Pi.mul_apply, h₁ n, h₂ n]
  unfold sumDef_82
  rw [← finProdFinEquiv.sum_comp, Finset.sum_mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  simp only [Equiv.symm_apply_apply, aux_eq_lem_16033, Units.val_mul]
  ring

theorem aux_lem_31412 : auxDef_11334 := fun _ _ _ =>
  ⟨aux_lem_28588, aux_lem_2151, fun _ _ => aux_lem_2577,
    fun _ _ => aux_lem_862⟩

end h_step_48596

end aux_sym_5167.AuxNs191.AuxNs380
