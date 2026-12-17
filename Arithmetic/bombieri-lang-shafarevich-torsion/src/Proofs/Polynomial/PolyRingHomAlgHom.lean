import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation23
import Proofs.Topology.EventuallyFilterNnrealLe

open aux_sym_5167.AuxNs5459 in
theorem aux_sym_4033.aux_lem_7900 : mvpolyPolyLinIndepDef_2 → linIndepDef_3 → aux_sym_4033.aux_sym_309 → aux_sym_4033.AuxNs1162 := by
  intro ms sc aux_sym_5026 k E _ _ _ _ p Y ξ t Δ Z X w B p0 b c x0 x aux_sym_9569 l
  have : CharZero k := RingHom.charZero (algebraMap k ℂ)
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero p0.ne'
  obtain ⟨a, h⟩ := (sc k E _ Y ξ p0 b).2
  obtain ⟨τ, u, e, v⟩ := ms _ _ 1 1 Z (fun b => aux_sym_4501 (X b)) w 1 B p0 zero_le_one (by rw [pow_one, c.1]; exact (congrArg aux_sym_4501 x0).trans (Polynomial.map_C _)) aux_sym_9569
    (fun q m => by rw [Nat.cast_one, one_mul, one_mul]; exact l q m) (2 * 3 ^ p * a + 1 : ℕ)
  obtain ⟨m, ⟨r, S, n, i, d⟩, j, y, f, g, z⟩ := (v.and (aux_sym_4033.AuxNs5690.aux_decl_297 a p e u)).exists
  rw [f, g] at d
  obtain ⟨s, q, o⟩ := aux_sym_5026 k E _ _ _ _ r Y.x ξ t Δ Z X S c x i d
  exact ⟨j, by_contra fun w => (z r (h (j + 1) j y r s (fun t m => by_contra fun n => w ⟨t, n, m⟩) q o)).not_ge n⟩
