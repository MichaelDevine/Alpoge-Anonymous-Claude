import Proofs.Complex.ComplexMod4
import Proofs.Polynomial.PolyMatrixTraceLe

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165.AuxNs3972
open Matrix aux_sym_6671.L aux_sym_4729.K
open aux_sym_6671.aux_sym_2902.aux_sym_5562 hiding AuxNs200

theorem aux_sym_6674 {n : ℕ} (T : Set (aux_sym_3583 n ℤ)) (h : ∀ b : aux_sym_3583 n ℚ, (∀ t ∈ T, b ⬝ᵥ aux_sym_7755 t = 0) → b = 0) : ∃ A : aux_sym_5046 n ℤ, (∀ i, A i ∈ T) ∧ A.det ≠ 0 := by
  obtain ⟨s, a, e, i⟩ := exists_linearIndependent ℚ (aux_sym_7755 '' T)
  have t : ⊤ ≤ Submodule.span ℚ (Set.range (Subtype.val : s → _)) := top_le_iff.2 (by_contra fun n => by
    obtain ⟨f, aux_sym_1305, l⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    rw [Subtype.range_val, e] at l
    refine aux_sym_1305 ((Pi.basisFun ℚ _).ext (congrFun (h _ fun t m => Eq.trans ?_ (l (Submodule.subset_span ⟨t, m, rfl⟩)))))
    rw [← congrArg f ((Pi.basisFun ℚ _).sum_repr (aux_sym_7755 t)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, mul_comm]; rfl)
  let ε := (Pi.basisFun ℚ (Fin n)).indexEquiv (Module.Basis.mk i t)
  choose A m k using fun j => a (ε j).2
  have u : IsUnit ((Int.castRingHom ℚ).mapMatrix (of A)) := linearIndependent_rows_iff_isUnit.1
    ((funext k : (fun j => aux_sym_7755 (A j)) = _) ▸ i.comp ε ε.injective : LinearIndependent ℚ fun j => aux_sym_7755 (A j))
  exact ⟨of A, m, fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero (by rw [← RingHom.map_det, z, map_zero])⟩
theorem aux_sym_3407 : aux_sym_4729.G.auxDef_6583 := fun D D' E e _ R aux_sym_8675 l G x s n => by
  obtain ⟨a, la, ha⟩ := aux_le_lem_1791 aux_sym_8675 l
  obtain ⟨S, s1, s2⟩ := ha.aux_sym_23 G x s
  have dt : ∀ u v t, aux_sym_2902.aux_sym_297 e u v ⬝ᵥ aux_sym_7755 t = u ⬝ᵥ aux_sym_7755 (t ∘ e ∘ .inl) + v ⬝ᵥ aux_sym_7755 (t ∘ e ∘ .inr) := fun u v t =>
    (comp_equiv_symm_dotProduct ..).trans (Fintype.sum_sum_type _)
  obtain ⟨A, a1, a2⟩ := aux_sym_6674 ((· ∘ e ∘ .inr) '' S) fun v h => n v ((s2 _).2 fun t m => by
    rw [dt, zero_dotProduct, zero_add]; exact h _ ⟨t, m, rfl⟩)
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 a2, ?_, fun u v m => ?_⟩
  · have d := det_le (A := A) (abv := AbsoluteValue.abs) (x := (((x + 2) ^ a : ℕ) : ℤ)) fun i j => by
      obtain ⟨t, m, r⟩ := a1 i
      rw [← r]
      exact s1 t m _
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at d
    have c := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at c
    have : aux_sym_2733 (aux_decl_436 0 (aux_lem_31975 aux_sym_8675)) D'.n 0 := ⟨le_trans (by omega) (lt_ack_right 6 R).le⟩
    have : aux_sym_2733 (aux_decl_436 0 (aux_lem_31975 aux_sym_8675)) a 0 := ⟨la⟩
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) ((aux_sym_5 _ (D'.n.factorial + a * D'.n) 99).trans (aux_le_lem_9874 aux_sym_8675)))
    rw [pow_add, pow_mul]
    exact le_trans (by exact_mod_cast d) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  choose r hr using fun i => show ∃ r : ℤ, v ⬝ᵥ aux_sym_7755 (A i) = r by
    obtain ⟨t, p, r⟩ := a1 i
    rw [← r]
    exact ⟨-(u ⬝ᵥ t ∘ e ∘ .inl), (eq_neg_of_add_eq_zero_right ((dt ..).symm.trans ((s2 _).1 m t p))).trans (by simp [dotProduct, aux_sym_7755])⟩
  have q := congrArg (fun B => (Int.castRingHom ℚ).mapMatrix B *ᵥ v) (adjugate_mul A)
  simp only [map_mul, map_zsmul, map_one, ← mulVec_mulVec, smul_mulVec, one_mulVec] at q
  rw [show (Int.castRingHom ℚ).mapMatrix A *ᵥ v = aux_sym_7755 r from funext fun i => (dotProduct_comm ..).trans (hr i)] at q
  refine ⟨A.det.sign • A.adjugate *ᵥ r, ?_⟩
  rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_smul_eq_zsmul, mul_smul, ← q]
  exact funext fun i => by simp [aux_sym_7755, mulVec, dotProduct]

end aux_sym_6671.AuxNs165.AuxNs3972
