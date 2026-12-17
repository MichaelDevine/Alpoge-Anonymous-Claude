module
public import Proofs.WittVector.WittMvpolyFinrankLt2
public import Foundations.MvPolynomial.MvpolyPolyPrimeLe2
import Proofs.WittVector.WittMvpolyRingHom49

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_9450
open MvPolynomial

theorem aux_lem_18866 (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (N θ : ℝ) (Q : AuxStruct4 K fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ submoduleDef_45 p _ K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → Q ∈ submoduleComapDef _ K (wittDef_21 p K ω) 1 θ) → Q = 0 :=
  AuxNs4345.aux_sym_7090 d n M

theorem aux_lem_3221 (d n M : ℕ) : ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime], B < p →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Ξ : ι → MvPolynomial (Fin d) ℤ) (e₀ : ℕ) (T : Finset ι) (N θ θ' : ℝ) (Q : AuxStruct4 K dep),
      (∀ l, dep l ≤ n) → (∀ l, (Ξ l).totalDegree ≤ e₀) → 0 < θ → e₀ * N ≤ M * θ → Q ∈ submoduleDef_45 p dep K 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
        Q ∈ submoduleComapDef dep K (wittDef_21 p K fun l => eval ω (Ξ l)) (aux_sym_5845 T) (θ' + θ)) →
      ∀ z : Fin d → ℤ, Q ∈ submoduleComapDef dep K (wittDef_21 p K fun l => eval z (Ξ l)) (aux_sym_5845 T) θ' := by
  obtain ⟨B, hB⟩ := AuxNs4345.aux_sym_7090 d n M
  refine ⟨B, fun p _ h_step_44554 K _ _ _ ι _ _ dep Ξ e₀ T N θ θ' Q hn h_step_53136 hθ hN hQ hω z =>
    aux_iff_lem_394.2 fun I hI => ?_⟩
  have hT : ∀ l, aux_sym_5845 T l ≤ (1 : ι → ℝ) l := fun l => by unfold aux_sym_5845; split_ifs <;> norm_num
  have hR : D p K I Q ∈ submoduleDef_45 p dep K 1 N := aux_sym_6919.2 fun a ha => by
    have := aux_sym_6919.1 (aux_mem_lem_2196 I hQ) a ha
    linarith [aux_le_lem_931 (p := p) (ω := (1 : ι → ℝ)) (fun _ => zero_le_one) I]
  have h_step_54800 : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) →
      D p K I Q ∈ submoduleComapDef dep K (wittDef_21 p K fun l => eval ω (Ξ l)) 1 θ := fun ω h => by
    refine aux_iff_lem_394.2 fun J aux_sym_5952 => ?_
    refine aux_iff_lem_394.1 (aux_mem_lem_270 I (hω ω h)) J ?_
    linarith [aux_lem_31732 (p := p) hT J]
  have h0 := hB p h_step_44554 K (e₀ * N) θ _ hθ hN (AuxNs4345.mem_of_mvpoly_lem_35 hn h_step_53136 hR)
    fun ω h => AuxNs4345.mem_of_eval_lem hn ω (h_step_54800 ω h)
  rw [← AuxNs4345.eval_lem_8 hn z, h0, map_zero]

end aux_sym_4249.AuxNs4096.aux_sym_9450
