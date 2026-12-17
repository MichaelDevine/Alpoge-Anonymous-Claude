import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Matrix.MatrixComplexNorm6
import Proofs.MvPolynomial.MvpolyMatrixFinrank12

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K

variable {k k' : Type} [Field k] [Field k'] {g r D : ℕ} {N : ℕ∞} {ζ : k}
namespace aux_sym_7618

theorem eq_of_ring_hom_lem_5 (φ : k →+* k') {l : ℕ} (m : Fin l → aux_sym_6119 (Fin g) r) (M) :
    row m (φ ζ) M = φ (row m ζ M) := by
  simp only [row, map_sum, map_zpow₀]

theorem of_ring_hom_lem {κ I : Type} [Fintype κ] (φ : k →+* k') (P : I → Prop) (R : κ → I → k) (w : κ → k') :
    (∀ x : κ → k', (∀ i, P i → ∑ m, x m * φ (R m i) = 0) → ∑ m, x m * w m = 0) ↔
      ∀ x : κ → k, (∀ i, P i → ∑ m, x m * R m i = 0) → ∑ m, φ (x m) * w m = 0 := by
  classical
  refine ⟨fun h x a => h _ fun i p => ?_, fun h x a => ?_⟩
  · simpa only [map_sum, map_mul, map_zero] using congrArg φ (a i p)
  let _ := φ.toAlgebra
  let b := Basis.ofVectorSpace k k'
  let s := Finset.univ.biUnion fun m => (b.repr (x m)).support
  have e (m) : x m = ∑ j ∈ s, φ (b.repr (x m) j) * b j := by
    conv_lhs => rw [← b.linearCombination_repr (x m), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (s := s)
        (Finset.subset_biUnion_of_mem (fun m => (b.repr (x m)).support) (Finset.mem_univ m))
        (fun i a => a • b i)
        (fun _ _ => zero_smul _ _)]
    rfl
  have z (j) : ∑ m, φ (b.repr (x m) j) * w m = 0 := h _ fun i p => by
    have := congrArg (fun u => b.repr u j) (a i p)
    simp only [map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero,
      Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm (x m), show φ (R m i) * x m = R m i • x m from rfl, map_smul, Finsupp.smul_apply,
      smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun m _ => by rw [e m, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_zero (b j), ← z j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

end aux_sym_7618

open aux_sym_7618

theorem of_ring_hom_lem_135 (φ : k →+* k') {y : aux_sym_6119 (Fin g) r → k'} : AuxNs2290 (φ ζ) D N y ↔
    ∀ l ≤ D, ∀ x : (Fin l → aux_sym_6119 (Fin g) r) → k,
      (∀ M, ((∑ i, M i i).toNat : ℕ∞) ≤ N → ∑ m, x m * row m ζ M = 0) →
        ∑ m, φ (x m) * ∏ j, y (m j) = 0 := by
  simp only [AuxNs2290, eq_of_ring_hom_lem_5 φ]
  exact forall₂_congr fun l _ => of_ring_hom_lem φ _ (fun m M => row m ζ M) _

theorem AuxNs796.aux_sym_2835 {e : k →+* ℂ} (h : e ζ = ex (1 / r ^ 2)) (d : 8 ∣ r) (z : r ≠ 0)
    {y : aux_sym_6119 (Fin g) r → k} (u : AuxNs796 e y) (D : ℕ) : aux_sym_3755 (y · ≠ 0) ∧ AuxNs2290 ζ D ⊤ y := by
  obtain ⟨c, Ω, c0, s, u⟩ := u
  refine ⟨?_, fun l _ x a => ?_⟩
  · exact fun b => (aux_sym_2504.ne_zero_of_matrix_complex_lem_17 d z s b).imp fun b' k => ⟨k.1, fun o => k.2 (by rw [u, o, map_zero, mul_zero])⟩
  · have := (aux_sym_6674 z fun m => e (x m)).2 (fun M => by
      simpa only [map_sum, map_mul, map_zero, ← eq_of_ring_hom_lem_5 e, h] using congrArg e (a M le_top)) Ω s
    simp only [u, Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, ← map_prod, ← map_mul, ← map_sum] at this
    exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c0))

theorem ring_hom_complex_ne_zero_lem : ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : aux_sym_6119 (Fin g) r → k, aux_sym_3755 (y · ≠ 0) →
      AuxNs2290 ζ (D (g + r)) ⊤ y → AuxNs796 e y := aux_sym_2504.ring_hom_complex_ne_zero_lem

end aux_sym_4240.K

end
