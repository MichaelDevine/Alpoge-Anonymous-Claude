import Proofs.Galois.GaloisIntermediateFieldNumberField14
import Proofs.Galois.GaloisNumberFieldMatrixEq
set_option autoImplicit false

namespace aux_sym_4033
open NumberField Module aux_sym_4033.AuxNs4961

theorem AuxNs3905 : numberFieldIdealFinsetDef_2 → auxDef_13547 → AuxNs1765 → numberFieldTraceRingHomDef → AuxNs279 := by
  intro aux_sym_3428 aux_sym_3338 aux_sym_7125 ta n r
  obtain ⟨c, hc⟩ := aux_sym_3338 n r
  refine ⟨2 * c * r * r, fun K L _ _ _ _ _ aux_sym_7594 g b N B hr aux_sym_3389 aux_sym_3759 co hO => ?_⟩
  have := Module.Finite.of_restrictScalars_finite ℚ K L
  have := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨γ, hγ⟩ := hc K L g hr
  have k := fun z i j => hγ (fun l => Algebra.trace K L (z * (g⁻¹).val i l)) j
  simp only [aux_sym_10342, aux_sym_7983, Algebra.trace_trace] at k
  have aux_sym_3501 : ∀ O : ValuationSubring L, O.valuation (N : L) = 1 → ∀ l j, (discr K : L) * algebraMap K L (γ.val l j) ∈ O := fun O o l j => by
    obtain ⟨e, he⟩ := aux_sym_4795 fun m => (aux_sym_3428.1 L N (g.val l m) aux_sym_3759).1 fun O o => (hO O o l m).1
    have a := of_ring_hom_lem_13 (algebraMap K L) (aux_sym_7125 K ((N : K) ^ e * γ.val l j) fun w hw => by
      have q := (hγ (Pi.single l (w * (N : K) ^ e)) j).1 fun m => by
        rw [aux_sym_10830 (algebraMap K L) l _ fun l => g.val l m, map_mul, map_pow, map_natCast, mul_assoc]
        exact (of_ring_hom_lem_13 _ hw).mul (he m)
      exact q.imp fun t u => (congrArg _ ((mul_assoc _ _ _).symm.trans (aux_sym_10830 (RingHom.id K) l _ fun l => γ.val l j).symm)).trans u).1
    rw [map_mul, map_mul, map_pow, map_natCast, map_intCast, mul_left_comm] at a
    exact (aux_sym_3428.1 L N _ aux_sym_3759).2 ⟨e, a⟩ O o
  obtain ⟨γ', h'⟩ := aux_sym_5205 (L := L) γ (s := ((finrank ℚ L * N : ℕ) : K) * ((discr K : K) * b)) (mul_ne_zero (Nat.cast_ne_zero.2 (mul_pos finrank_pos aux_sym_3759).ne')
    (mul_ne_zero (Int.cast_ne_zero.2 (discr_ne_zero K)) (Nat.cast_ne_zero.2 aux_sym_3389.ne')))
  refine ⟨γ', fun i j => ?_⟩
  rw [h', map_mul, map_mul, map_natCast, map_natCast, map_intCast, mul_assoc ((finrank ℚ L * N : ℕ) : L), mul_assoc (discr K : L)]
  refine ⟨(aux_sym_7125 L _ fun z hz => ?_).2 N aux_sym_7594 fun O o => ?_, fun e => size e _ hr (ta L _ _ (fun z A hz => ?_) e)⟩
  · rw [← mul_assoc, ← mul_assoc]
    refine (k _ i j).1 fun m => IsIntegral.sum _ fun σ _ => of_ring_hom_lem_13 (σ : L →+* L) ?_
    rw [mul_assoc]
    exact (hz.mul (aux_lem_18018 _)).mul (co σ.symm i m).1
  · rw [mul_left_comm, Matrix.mul_apply, Finset.mul_sum]
    refine mul_mem (natCast_mem O b) (sum_mem fun l _ => ?_)
    rw [mul_left_comm]
    exact mul_mem (hO O o i l).2 (aux_sym_3501 O o l j)
  · exact ((k z i j).2 _ fun e m => aux_decl_198 hr hz (fun σ => (co σ.symm i m).2) e).trans_eq (by ring)
end aux_sym_4033
