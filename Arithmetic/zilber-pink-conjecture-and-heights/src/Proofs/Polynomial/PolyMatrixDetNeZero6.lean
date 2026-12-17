import Proofs.Scheme.SchemeMvpolyMatrix5
import Proofs.Polynomial.PolyMatrixDetLe6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165.AuxNs3579
open Matrix aux_sym_6671.L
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
open Polynomial in
theorem aux_sym_3407 : auxDef_6583 := fun D D' E e _ => by
  obtain ⟨a, ha⟩ := aux_sym_23 E.n
  obtain ⟨b, hb⟩ := aux_decl_255 D'.n
  obtain ⟨κ, hk⟩ := Finite.exists_le fun p : _ × _ => (aux_sym_9261 D'.L ℤ p.1 p.2).natAbs
  obtain ⟨c, hc⟩ := aux_decl_11 (C D'.n.factorial * ((X + C 2) ^ a + C D'.n * (C κ * ((X + C 2) ^ a + C 2) ^ b)) ^ D'.n)
  refine ⟨c, fun G x s n => ?_⟩
  obtain ⟨S, s1, s2⟩ := ha G x s
  have dt : ∀ u v t, aux_sym_2902.aux_sym_297 e u v ⬝ᵥ aux_sym_7755 t = u ⬝ᵥ aux_sym_7755 (t ∘ e ∘ .inl) + v ⬝ᵥ aux_sym_7755 (t ∘ e ∘ .inr) := fun u v t =>
    (comp_equiv_symm_dotProduct ..).trans (Fintype.sum_sum_type _)
  let K : aux_sym_5898 D'.n := ⨅ t ∈ S, LinearMap.ker ((dotProductBilin ℚ ℚ).flip (aux_sym_7755 (t ∘ e ∘ .inr)))
  have aux_sym_5270 : ∀ z, z ∈ K ↔ ∀ t ∈ S, z ⬝ᵥ aux_sym_7755 (t ∘ e ∘ .inr) = 0 := fun z => by simp only [K, Submodule.mem_iInf]; rfl
  have aux_sym_5336 : ∀ z, aux_sym_2902.aux_sym_297 e 0 z ∈ G ↔ z ∈ K := fun z => by simp only [s2, aux_sym_5270, dt, zero_dotProduct, zero_add]
  have aux_sym_5555 := hb K _ ⟨(· ∘ e ∘ .inr) '' S, Set.forall_mem_image.2 fun t m i => s1 t m _, fun z => (aux_sym_5270 z).trans
    ⟨fun h => Set.forall_mem_image.2 h, fun h t m => h _ ⟨t, m, rfl⟩⟩⟩
  have aux_sym_8706 : ∀ v z, v ⬝ᵥ aux_sym_7755 (aux_sym_9261 D'.L ℤ *ᵥ z) = aux_sym_2902.aux_decl_12 D' v (aux_sym_7755 z) := fun v z =>
    congrArg _ (funext fun i => (Int.castRingHom ℚ).map_mulVec _ z i)
  obtain ⟨A, a1, a2⟩ := aux_sym_6674 ((· ∘ e ∘ .inr) '' S ∪ (aux_sym_9261 D'.L ℤ *ᵥ ·) '' {z | aux_sym_7755 z ∈ K ∧ ∀ i, |z i| ≤ (((x + 2) ^ a + 2) ^ b : ℕ)}) fun v h =>
    have m := (aux_sym_5270 v).2 fun t m => h _ (.inl ⟨t, m, rfl⟩)
    n v ((aux_sym_5336 v).2 m) (aux_sym_294 (W := (aux_decl_262 v).comap (aux_sym_9261 D'.L ℚ).mulVecLin) aux_sym_5555 (fun z p q => (aux_sym_8706 v z).symm.trans (h _ (.inr ⟨z, ⟨p, q⟩, rfl⟩))) m)
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 a2, le_trans ?_ (hc x), fun u v m o => ?_⟩
  · have := det_le (A := A) (abv := AbsoluteValue.abs) (x := (((x + 2) ^ a + D'.n * (κ * ((x + 2) ^ a + 2) ^ b) : ℕ) : ℤ)) fun i j => by
      obtain ⟨t, m, r⟩ | ⟨z, m, r⟩ := a1 i <;> rw [← r]
      · exact (s1 t m _).trans (Int.ofNat_le.2 (Nat.le_add_right ..))
      · exact (aux_sym_2926 (fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hk (j, l)))) m.2).trans (Int.ofNat_le.2 (Nat.le_add_left ..))
    simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  choose r hr using fun i => show ∃ r : ℤ, v ⬝ᵥ aux_sym_7755 (A i) = r by
    obtain ⟨t, p, r⟩ | ⟨z, p, r⟩ := a1 i <;> rw [← r]
    · exact ⟨-(u ⬝ᵥ t ∘ e ∘ .inl), (eq_neg_of_add_eq_zero_right ((dt ..).symm.trans ((s2 _).1 m t p))).trans (by simp [dotProduct, aux_sym_7755])⟩
    · exact ⟨0, (aux_sym_8706 v z).trans (o _ ((aux_sym_5336 _).2 p.1))⟩
  have q := congrArg (fun B => (Int.castRingHom ℚ).mapMatrix B *ᵥ v) (adjugate_mul A)
  simp only [map_mul, map_zsmul, map_one, ← mulVec_mulVec, smul_mulVec, one_mulVec] at q
  rw [show (Int.castRingHom ℚ).mapMatrix A *ᵥ v = aux_sym_7755 r from funext fun i => (dotProduct_comm ..).trans (hr i)] at q
  refine ⟨A.det.sign • A.adjugate *ᵥ r, ?_⟩
  rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_smul_eq_zsmul, mul_smul, ← q]
  exact funext fun i => by simp [aux_sym_7755, mulVec, dotProduct]

end aux_sym_6671.AuxNs165.AuxNs3579
