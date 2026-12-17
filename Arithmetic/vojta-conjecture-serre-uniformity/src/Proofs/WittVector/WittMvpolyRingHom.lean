import Proofs.WittVector.WittMvpolySubmodule8
import Proofs.WittVector.WittMvpolyPrime9

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_5167.E.AuxNs5223.AuxNs6853

namespace AuxNs6797

theorem witt_ring_hom_of_prime_lem_2 {ι : Type} {s : ℕ} (p : ℕ) [Fact p.Prime] (n k : ℕ) (τ : ι → ℝ) (m : ℕ)
    (c : WittVector p (aux_sym_1256.aux_sym_7932 p)) :
    aux_sym_6310.aux_sym_3264 (aux_sym_3532 (ι := ι) (φ := Unit) (s := s) p (aux_sym_1256.aux_sym_7932 p) n k τ) 0 m
      (WittVector.map (C : aux_sym_1256.aux_sym_7932 p →+* AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : aux_sym_5167.E.AuxNs5223.auxDef_1121 ι Unit s => n)) c) := by
  have hk : ∀ x : aux_sym_1256.aux_sym_7932 p, algebraMap (aux_sym_1256.aux_sym_7932 p) (AuxStruct4 (aux_sym_1256.aux_sym_7932 p)
      (fun _ : aux_sym_5167.E.AuxNs5223.auxDef_1121 ι Unit s => n)) x ∈
      (aux_sym_3532 (ι := ι) (φ := Unit) (s := s) p (aux_sym_1256.aux_sym_7932 p) n k τ).F 0 := by
    intro x
    change _ ∈ weightedHomogeneousSubmodule _ _ _
    rw [mem_weightedHomogeneousSubmodule, MvPolynomial.algebraMap_eq]
    exact isWeightedHomogeneous_C _ _
  exact aux_sym_6310.aux_sym_3264.aux_sym_2745 hk c

end AuxNs6797

open AuxNs6797 in
theorem aux_lem_17234 : AuxNs6797 := by
  intro ι κ _ _ n s k τ u p _ ρ E hE i j _
  apply aux_mem_lem_454
  have key : aux_sym_6310.aux_sym_3264 (aux_sym_3532 (ι := ι) (φ := Unit) (s := s) p (aux_sym_1256.aux_sym_7932 p) n k τ) (E i : ℤ) j
      (wittMvpolyEvalDef_5 p n (auxDef_2074 (s := s) n k τ E ρ u) (Sum.inl i)) := by
    simp only [wittMvpolyEvalDef_5, auxDef_2074, aux_decl_569]
    rw [← coe_eval₂Hom, map_sum]
    refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun a ha => ?_
    rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod]
    refine ((witt_ring_hom_of_prime_lem_2 p n k τ j _).mul (prod_of_witt_lem_2 _ _ _ (fun v => (aux_sym_5167.E.AuxNs5223.aux_sym_6459 n k τ v : ℤ))
      fun v _ => aux_lem_10328 p _ n k τ v j)).aux_lem_439 ?_
    rw [zero_add, finsupp_sum_eq_lem_9, finsupp_eq_lem_48 (φ := Unit) (s := s) n k τ _ a (hE i a ha)]
  have h := key j le_rfl
  rw [Nat.cast_mul, Nat.cast_pow]
  exact h

end aux_sym_5167.aux_sym_10058.AuxNs5223
