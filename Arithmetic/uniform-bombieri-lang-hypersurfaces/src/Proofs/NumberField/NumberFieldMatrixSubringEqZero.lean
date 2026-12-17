module
public import Proofs.NumberField.NumberFieldMatrixAlgHom2
public import Proofs.Ideal.IdealAlgHomComplex

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private theorem aux_lem_12723 (p : ℕ) :
    AuxNs6266 p 0 (fun _ => (1 : ℂ)) fun n => if n = 0 then 1 else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
  · funext n
    split_ifs with hn <;> simp [hn]
  · simp

private theorem AuxNs6266.aux_lem_464 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : AuxNs6266 p B f φ) (c : ℂ) :
    AuxNs6266 p B (fun τ => f τ - c) fun n => φ n - if n = B then c else 0 := by
  refine ⟨hf.1.sub mdifferentiable_const, fun τ => ?_⟩
  have hc : HasSum (fun n => (if n = B then c else 0) * Function.Periodic.qParam p τ ^ n)
      (Function.Periodic.qParam p τ ^ B * c) := by
    convert hasSum_ite_eq B (c * Function.Periodic.qParam p τ ^ B) using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · ring
  convert (hf.2 τ).sub hc using 1
  · funext n
    ring
  · ring

private theorem AuxNs6266.mul {p a b : ℕ} {f g : ℍ → ℂ} {φ ψ : ℕ → ℂ}
    (hf : AuxNs6266 p a f φ) (hg : AuxNs6266 p b g ψ) :
    AuxNs6266 p (a + b) (fun τ => f τ * g τ)
      fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, φ x.1 * ψ x.2 := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  convert ModularForm.finset_sum_mem_of_complex_lem_8 (hf.2 τ) (hg.2 τ) using 1
  beta_reduce
  ring

private theorem complex_mem_of_subring_zmod_lem (h_step_25124 : zmodComplexDef_3) {p : ℕ} [Fact p.Prime]
    (A : Subring ℂ) (hA : (aux_sym_540 p : Set ℂ) ⊆ A) {v : Fin 2 → ZMod p}
    (aux_sym_6589 : v ≠ 0) {c : ℂ} (hc : c ∈ A) (μ : ℕ) :
    ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧
      AuxNs6266 p B (fun z => ((aux_sym_3180 0 p : ℂ) * zmodComplexDef_17 0 p v z - c) ^ μ) φ := by
  obtain ⟨β, hβ, aux_sym_4200⟩ := h_step_25124 0 p v aux_sym_6589
  have h1 := aux_sym_4200.aux_lem_464 c
  have h_step_32508 : ∀ n, (β n - if n = p then c else 0) ∈ A := fun n =>
    A.sub_mem (hA (hβ n)) (by split_ifs; exacts [hc, A.zero_mem])
  induction μ with
  | zero =>
    refine ⟨0, fun n => if n = 0 then 1 else 0, fun n => ?_, by simpa using aux_lem_12723 p⟩
    dsimp only
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  | succ k ih =>
    obtain ⟨B, φ, hφ, h⟩ := ih
    refine ⟨B + p, fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      φ x.1 * (β x.2 - if x.2 = p then c else 0),
      fun n => A.sum_mem fun x _ => A.mul_mem (hφ _) (h_step_32508 _), ?_⟩
    simpa only [pow_succ] using h.mul h1

theorem complex_prod_mem_of_subring_lem_2 (h_step_25124 : zmodComplexDef_3) {p : ℕ} [Fact p.Prime] (A : Subring ℂ)
    (hA : (aux_sym_540 p : Set ℂ) ⊆ A) {ι : Type} (s : Finset ι) (v : ι → Fin 2 → ZMod p)
    (aux_sym_6589 : ∀ i ∈ s, v i ≠ 0) (c : ι → ℂ) (hc : ∀ i ∈ s, c i ∈ A) (μ : ℕ) :
    ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧
      AuxNs6266 p B (fun z => ∏ i ∈ s, ((aux_sym_3180 0 p : ℂ) * zmodComplexDef_17 0 p (v i) z - c i) ^ μ) φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun n => if n = 0 then 1 else 0, fun n => ?_, by simpa using aux_lem_12723 p⟩
    dsimp only
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  | insert i s hi ih =>
    obtain ⟨B, φ, hφ, h⟩ := ih (fun j hj => aux_sym_6589 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    obtain ⟨B', ψ, hψ, h'⟩ := complex_mem_of_subring_zmod_lem h_step_25124 A hA
      (aux_sym_6589 i (Finset.mem_insert_self i s)) (hc i (Finset.mem_insert_self i s)) μ
    refine ⟨B' + B, fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, ψ x.1 * φ x.2,
      fun n => A.sum_mem fun x _ => A.mul_mem (hψ _) (hφ _), ?_⟩
    simpa only [Finset.prod_insert hi] using h'.mul h

end AuxNs3019
