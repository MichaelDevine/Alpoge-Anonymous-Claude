module
public import Proofs.Ideal.IdealAlgHomComplex
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

theorem AuxNs5314.finset_mem_of_ideal_complex_lem {ι : Type*} [Fintype ι] (I : Ideal A) {N b : ℕ}
    {F : ι → ℍ → ℂ} {c : ι → ℕ → A} (hc : ∀ i n, c i n ∈ I)
    (hF : ∀ i, AuxNs5314 N b (c i) (F i)) (k : ℕ) :
    ∃ e : ℕ → A, (∀ n, e n ∈ I ^ k) ∧
      AuxNs5314 N (k * b) e fun τ ↦ (Finset.univ.val.map fun i ↦ F i τ).esymm k := by
  classical
  choose e he hs using fun t : Finset ι ↦
    AuxNs5314.card_prod_mem_of_complex_lem I t (fun i _ n ↦ hc i n) (fun i _ ↦ hF i)
  refine ⟨fun n ↦ ∑ t ∈ Finset.univ.powersetCard k, e t n, fun n ↦ ?_, fun τ ↦ ?_⟩
  · refine Ideal.sum_mem _ fun t ht ↦ ?_
    rw [← (Finset.mem_powersetCard.1 ht).2]
    exact he t n
  · have h := hasSum_sum (s := Finset.univ.powersetCard k) fun t _ ↦ hs t τ
    dsimp only
    rw [Finset.esymm_map_val, Finset.mul_sum]
    convert h using 1
    · funext n
      simp only [map_sum, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [(Finset.mem_powersetCard.1 ht).2]

end ModularForm
