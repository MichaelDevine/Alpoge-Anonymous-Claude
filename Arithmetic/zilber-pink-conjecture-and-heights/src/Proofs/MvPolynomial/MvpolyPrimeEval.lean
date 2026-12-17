import Proofs.WittVector.WittMvpolyPrime8
import Proofs.MvPolynomial.MvpolyPolyAlgHomNeZero

open MvPolynomial
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_10514

theorem of_prime_lem_6 (h₁ : AuxNs4269.wittMvpolyPrimeDef_11) (h₂ : AuxNs4269.wittMvpolyPrimeDef_54) (h₃ : AuxNs4269.wittMvpolyPrimeDef_12) {B : ℕ → ℕ → ℕ → ℕ}
    (aux_sym_7090 : ∀ (d n M p : ℕ) [Fact p.Prime], B d n M < p → ∀ (N θ : ℝ) (Q : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : Fin d => n),
      0 < θ → N ≤ M * θ → Q ∈ submoduleDef_45 p _ _ 1 N →
      (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) → Q ∈ submoduleComapDef _ _ (wittDef_21 p _ ω) 1 θ) → Q = 0) :
    mvpolyPrimeFinsetDef B := by
  intro d n M p _ hp ι _ _ dep Ξ e₀ T N θ θ' Q hn h_step_53136 hθ hN hQ hω z
  refine aux_iff_lem_394.2 fun I _ => ?_
  have aux_sym_8921 : D p (aux_sym_1256.aux_sym_7932 p) I Q ∈ submoduleDef_45 p dep (aux_sym_1256.aux_sym_7932 p) 1 N := aux_sym_6919.2 fun a ha =>
    (aux_sym_6919.1 (aux_mem_lem_2196 I hQ) a ha).trans (sub_le_self _ (aux_le_lem_931 (fun _ => zero_le_one) I))
  have hind : ∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B d n M) →
      D p (aux_sym_1256.aux_sym_7932 p) I Q ∈ submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p)
        (aux_sym_3628.aux_decl_111 (fun l => n - dep l) fun l => eval (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) ω) (Ξ l)) 1 θ :=
    fun ω h => aux_iff_lem_549.2 fun a ha => by
      have h1 := aux_iff_lem_549.1 (aux_mem_lem_270 I (hω ω h)) a ha
      have h2 : aux_sym_377 p (aux_sym_5845 T) a ≤ aux_sym_377 p 1 a := aux_lem_31732 (fun l => by unfold aux_sym_5845; split_ifs <;> simp) a
      linarith
  have h0 := aux_sym_7090 d n M p hp _ θ _ hθ hN (h₂ p _ ι dep d n e₀ Ξ N _ hn h_step_53136 aux_sym_8921)
    fun ω h => h₃ p _ ι dep d n Ξ (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) ω) θ _ hn (hind ω h)
  rw [← h₁ p _ ι dep d n Ξ z _ hn, h0, map_zero]

end aux_sym_5167.aux_sym_10058.AuxStruct12
