import Proofs.Polynomial.PolyMatrixAlgHomMem
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixIdeal2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_7689
open MvPowerSeries Matrix
variable {p : ℕ} {e : Loc p} (r : aux_sym_7723 e) {d j : ℕ} {y : r.O}
theorem aux_lem_1307 (wt : auxDef_6781) : coeffFinsuppDef_2 := fun _ => ⟨1, one_pos, fun p e _ _ r => ⟨fun y ⟨P, P0, h⟩ => by
  have le : r.ι.range ≤ aux_sym_7019 r := fun _ ⟨s, q⟩ => ⟨0, 0, by rw [pow_zero, one_mul, ← q]; exact aux_sym_6811 r 0 s⟩
  exact aux_sym_299 r wt _ (P.map (Subring.inclusion le)) (Nat.lt_succ_self _) ((Polynomial.map_ne_zero_iff (Subring.inclusion_injective le)).2 P0)
    ((Polynomial.eval₂_map _ _ y).trans h), fun s j y n ⟨s₀, q⟩ d l => by
  obtain ⟨i, l', v, s', u, rfl⟩ := aux_decl_339 (aux_sym_4892 wt) j s n
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le l'
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨w, k⟩ := aux_decl_215 r u (mul_mem (aux_sym_6289 r (i + a + b) (a + b)) (aux_sym_6811 r _ s'))
  have t : w⁻¹.1.1 * w.1.1 = 1 := congrArg Subtype.val w.inv_mul
  rw [map_natCast, map_add, map_mul, map_mul, map_pow, map_natCast, ← r.aux_sym_9569.2.2, ← up r (i + a + b)] at q
  exact (show r.τ.1 ^ a * w⁻¹.1.1 * r.ι s₀ = r.τ.1 ^ (i + a) * y by
    linear_combination r.τ.1 ^ a * w⁻¹.1.1 * q + r.τ.1 ^ (i + a) * y * t - r.τ.1 ^ (i + a) * y * w⁻¹.1.1 * k) ▸
      mul_mem (mul_mem (aux_sym_6289 r _ a) w⁻¹.1.2) (aux_sym_6811 r _ _)⟩⟩
end aux_sym_6671.aux_sym_4504.aux_sym_7689
