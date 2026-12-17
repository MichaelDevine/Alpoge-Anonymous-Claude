module
public import Proofs.WittVector.WittMvpolySubmodule53

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2322.MvpolySubmoduleNs11
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243

theorem aux_eq_lem_14080 (p : ℕ) {ι : Type} {dep : ι → ℕ} (t : ℝ) (c : aux_sym_87 dep) :
    aux_sym_377 p (fun _ => t) c = t * aux_sym_377 p 1 c := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

end aux_sym_5167.aux_sym_10678.AuxNs2322.MvpolySubmoduleNs11

open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10678.AuxNs2322 in
theorem aux_sym_5167.aux_sym_10678.AuxNs2322.aux_lem_5324 : aux_sym_5167.aux_sym_10678.AuxNs2322.wittMvpolyLinearMapDef := by
  intro p _ K _ _ n α β _ _ den num T k θ a P hT hP
  classical
  have hgen : ∀ (τ : α ⊕ β → ℝ) (B : ℝ), T (P ^ (a + θ)) ∈ submoduleDef_45 p _ K τ B → (∀ l, 0 ≤ τ l) →
      submoduleLinearMapDef_8 p K n T θ a P ≤ submoduleDef_45 p _ K τ B := by
    intro τ B hB hτ
    refine Submodule.span_le.mpr ?_
    rintro x ⟨I, -, rfl⟩
    have h := aux_mem_lem_2196 I hB
    exact aux_sym_6919.2 fun c hc => le_trans (aux_sym_6919.1 h c hc) (by linarith [aux_le_lem_931 (p := p) hτ I])
  refine ⟨fun k' hk' => ?_, fun τ t₀ γ ht₀ hτ hγ h_step_14665 => ?_⟩
  · refine hgen 1 k' ?_ (fun _ => by simp)
    have h1 := hT.deg 1 1 _ _ zero_le_one (fun _ => ⟨by simp, by simp⟩) (aux_mem_lem_1507 hP (a + θ))
    refine aux_sym_6919.2 fun c hc => le_trans (aux_sym_6919.1 h1 c hc) ?_
    have hk : ((auxDef_7361 n k θ a : ℕ) : ℝ) ≤ k' := by exact_mod_cast hk'
    simp only [auxDef_7361] at hk
    push_cast at hk ⊢
    linarith
  · have h_step_31128 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
    have h_step_13890 : P ∈ submoduleDef_45 p _ K τ (t₀ * k) := aux_sym_6919.2 fun c hc => by
      have e1 := aux_lem_31732 (p := p) (ω' := fun _ => t₀) (fun l => (hτ l).2) c
      rw [MvpolySubmoduleNs11.aux_eq_lem_14080] at e1
      have e2 := aux_sym_6919.1 hP c hc
      linarith [mul_le_mul_of_nonneg_left e2 ht₀]
    have aux_sym_5406 : P ^ (a + θ) ∈ submoduleDef_45 p _ K τ (a * γ + θ * (t₀ * k)) := by
      rw [pow_add]
      exact aux_sym_3570 (aux_mem_lem_1507 h_step_14665 a) (aux_mem_lem_1507 h_step_13890 θ)
    have h1 := hT.deg τ t₀ _ _ ht₀ hτ aux_sym_5406
    refine hgen τ _ (aux_sym_6919.2 fun c hc => le_trans (aux_sym_6919.1 h1 c hc) (le_of_eq ?_)) h_step_31128
    push_cast
    ring
