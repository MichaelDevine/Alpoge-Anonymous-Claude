import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank5
import Proofs.Submodule.TraceSubmoduleAlgHom2
import Proofs.Prime.AlgHomPrimeProd
import Proofs.Derivation.DerivationMvpolyMatrixEq10
import Proofs.MvPolynomial.MvpolySubmoduleFinsetEq4

set_option autoImplicit false
namespace aux_sym_9017.AuxNs5970
open Submodule Set aux_sym_9017.AuxNs4804
open scoped Pointwise

theorem val {Ω R κ : Type} [Field Ω] [Field R] [Algebra Ω R] [Fintype κ] {q : ℕ} {C C₁ : R →+ R} (lin : ∀ a b, C (a ^ (q + 1) * b) = a * C b) {u : κ → R} {φ : Ω → R}
    (aux_sym_4646 : ∀ (c : Ω) (α : κ → Fin (q + 1)), C (c • ∏ i, u i ^ (α i).1) = if ∀ i, (α i).1 + 1 = q + 1 then φ c else 0) (h_step_37025 : ∀ a b, C₁ (a ^ (q + 1) * b) = a * C₁ b) {ω : R}
    (aux_sym_2158 : ∀ g, C₁ (g * ω) = C g * ω) (aux_sym_6643 : ω ≠ 0) {P : MvPolynomial κ Ω} (l : P.totalDegree < q + 1) {β : κ →₀ ℕ} (m : β ∈ P.support) (f : R) (c : Ω) :
    C₁ (c • (P.coeff β)⁻¹ • ((f / ω) ^ (q + 1) * (MvPolynomial.aeval u P * (∏ b, u b ^ (q - β b)) * ω))) = φ c * f := by
  rw [smul_smul, ← mul_smul_comm, h_step_37025, ← smul_mul_assoc, aux_sym_2158, aux_sym_2579, map_sum, Finset.sum_eq_single_of_mem β m fun γ m' ne => ?_]
  · rw [Finset.prod_congr rfl fun b _ => congrArg (u b ^ ·) (Nat.add_sub_cancel' (aux_sym_5441 l m b)), top aux_sym_4646, inv_mul_cancel_right₀ (MvPolynomial.mem_support_iff.1 m),
      mul_left_comm, div_mul_cancel₀ _ aux_sym_6643]
  · obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 ne
    exact aux_sym_90 lin aux_sym_4646 _ (fun b => γ b + (q - β b)) b (aux_lem_11675 (aux_sym_5441 l m' b) (aux_sym_5441 l m b) hb)

theorem aux_sym_7855 : aux_sym_9017.mvpolyAevalProdDef := by
  intro p k Ω R τ κ _ _ _ _ _ _ _ _ _ _ _ _ _ t y D₀ D C hp f₀ fr hC M n b l N x s X e h θ d m c a q j J aux_sym_2072 tr d0 m0 ha hq aux_sym_5952 hl H
  obtain ⟨C₀, h₀⟩ := AuxNs5267.aux_sym_2504.aux_sym_646 p k Ω _ _ _ hp f₀
  have aux_sym_7737 := AuxNs5267.aux_sym_2504.aux_sym_7737 p k R _ _ _ hp fr C
  obtain ⟨Q, eq⟩ : ∃ Q, Q = m * (c * a + 1) * j := ⟨_, rfl⟩
  rw [← eq] at hq
  subst hq
  obtain ⟨-, ch, aux_sym_9136⟩ := aux_sym_2072
  have E : span Ω {θ ^ a} * aux_sym_251 Ω s * aux_sym_251 Ω x ^ a ≤ span Ω ({θ ^ a} * range s * range (X ^ (l + 2)) * ((aux_sym_251 Ω x ^ N :) : Set R)) := by
    rw [← span_mul_span, ← span_mul_span, ← span_mul_span, span_eq, mul_assoc (span Ω {θ ^ a} * span Ω (range s))]
    exact mul_le_mul' le_rfl (ha ▸ aux_sym_9136)
  have aux_sym_8863 : ∀ {z}, z ∈ range x → z ∈ aux_sym_251 Ω x := fun z => subset_span z
  have aux_sym_1141 : span Ω {θ} * aux_sym_251 Ω x ≤ aux_sym_251 Ω s ^ c := by
    rw [aux_sym_251, span_mul_span, span_le]
    rintro _ ⟨_, rfl, _, ⟨i, rfl⟩, rfl⟩
    exact tr i
  intro f hf
  refine lead hC.lin (fun f m₀ => ?_) f (E hf)
  obtain ⟨_, m₁, v, mv, rfl⟩ := Set.mem_mul.1 m₀
  obtain ⟨_, m₂, _, ⟨i, rfl⟩, rfl⟩ := Set.mem_mul.1 m₁
  obtain ⟨_, m₃, _, ⟨z, rfl⟩, rfl⟩ := Set.mem_mul.1 m₂
  rw [mem_singleton_iff.1 m₃]
  obtain ⟨-, aux_sym_1718, aux_sym_5495, o, s0, aux_sym_1403, aux_sym_5086⟩ := ch i
  obtain ⟨P, γ, A, B, mγ, lt, hB, hA, aux_sym_8069⟩ := H i
  have aux_sym_8790 : AuxNs5267.aux_sym_2504.aux_sym_211 D (Sum.elim (algebraMap Ω R ∘ t) (h i)) = (Matrix.of fun a c => D (.inr a) (h i c)).det :=
    det_lem_20 (Matrix.of fun a b => D a (Sum.elim (algebraMap Ω R ∘ t) (h i) b)) fun a b => fr.dual a (.inl b)
  have aux_sym_6643 := (div_ne_zero_iff.1 ((pow_ne_zero_iff m0.ne').1 (right_ne_zero_of_mul (aux_sym_5086.symm.trans_ne s0)))).1
  obtain ⟨C', hC', aux_sym_2158⟩ := aux_sym_7737 _ hC (aux_sym_8790.trans_ne aux_sym_6643)
  rw [aux_sym_8790] at aux_sym_2158
  have aux_sym_6829 : X i ^ l * ∏ j, e i j ∈ aux_sym_251 Ω x ^ l := by
    simpa [Finset.prod_mul_distrib] using pm Finset.univ (fun j => X i * e i j) (fun _ => 1) fun j => aux_sym_8863 (aux_sym_5495 j)
  have aux_sym_2954 : (∏ b, h i b ^ (Q - γ b)) * ∏ b, h i b ^ γ b = (∏ b, h i b) ^ Q := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun b _ => by rw [← pow_add, Nat.sub_add_cancel (aux_sym_5441 lt mγ b)]
  exact ⟨_, smul_mem _ (P.coeff γ)⁻¹ (aux_decl_730 aux_sym_1141 d0 m0 ha eq aux_sym_5952 hl hB hA (subset_span ⟨z, rfl⟩) (aux_sym_8863 aux_sym_1718) aux_sym_6829 (aux_sym_8863 (aux_sym_1403 z)) mv s0 aux_sym_5086 aux_sym_2954 aux_sym_8069), fun c =>
    (val hC'.lin (AuxNs5267.aux_sym_2504.aux_sym_4646 h₀ hC') hC.lin aux_sym_2158 aux_sym_6643 lt mγ _ c).trans (congrArg (· * _) (top (AuxNs5267.aux_sym_2504.aux_sym_4646 h₀ hC) c).symm)⟩
end aux_sym_9017.AuxNs5970
