import Proofs.General.AuxLeLemmas211
import Proofs.Matrix.MatrixDetSubmodule43

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_7188.H.AuxNs2729
open Matrix W
theorem aux_le_lem_6669 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (jac : auxDef_6107) {n : ℕ} (aux_sym_8482 : ∃ c ≤ aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : auxDef_9567 => h n) c) :
    ∃ c ≤ aux_sym_4729.A 2 aux_sym_6930, aux_sym_4729.aux_sym_5247.aux_sym_2926 (fun h : detComplexLogDef => h n) c := by
  obtain ⟨c, s₀, H⟩ := aux_sym_8482
  replace H := fun D => H D
  refine ⟨3 * c + 1, aux_sym_4729.AuxNs4961.ad aux_sym_8675 (aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)) s₀) (aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide)), fun D D' r r' M M' w w' z z' Δ β β' lam h_step_53604 B N ν l m m' k k' b aux_sym_3759 h_step_5294 e e' a a' => ?_⟩
  by_cases l' : D'.n ≤ n
  swap
  · refine ⟨1, one_ne_zero, ⟨isIntegral_one, fun σ => ?_⟩, fun α h => (l' (h.2.1.trans_le l)).elim⟩
    rw [map_one, norm_one, ← Nat.cast_mul]
    exact Real.one_le_exp (by have := Real.log_natCast_nonneg (N * ν); positivity)
  have aux_sym_5270 : ∀ D : AuxStruct54, 0 < (aux_sym_9261 D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.det_ne_zero_lem_7 (R := ℚ) D.mem)))
  have aux_sym_1403 : ∀ {D : AuxStruct54} {r M w} {z : _ → Fin r → ℂ} {β lam}, aux_sym_2064 D M w z β lam ((Δ + 2) ^ (3 * c + 1)) B →
      aux_sym_2064 D M w z β lam ((Δ + 2) ^ c) B := fun ⟨a, b, S, s, t⟩ =>
    ⟨a, b, S, ⟨s.1, fun k q => s.2 k (q.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩, t⟩
  have L1 := mul_pos (pow_pos aux_sym_3759 2) (aux_sym_5270 D')
  have le := aux_lem_805 c b aux_sym_3759 h_step_5294 (aux_sym_5270 D) (aux_sym_5270 D') (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k))
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k'))
  obtain ⟨d, d0, hd, h⟩ := H D D' r r' M M' w w' z z' Δ β β' lam h_step_53604 B _ ν l l' m m' b L1 h_step_5294 e e' (aux_sym_1403 a) (aux_sym_1403 a')
  obtain ⟨d', h_step_42966, hd', h'⟩ := H D' D r' r M' M w' w z' z Δ β' β h_step_53604 lam B _ ν l' l m' m b (mul_pos (pow_pos L1 2) (aux_sym_5270 D)) h_step_5294 e' e
    (aux_sym_1403 a') (aux_sym_1403 a)
  refine ⟨d * d', mul_ne_zero d0 h_step_42966, aux_lem_24192 hd hd' le, fun α i aux_sym_9054 c1 c2 => ?_⟩
  obtain ⟨α', i', h_step_32349, aux_sym_7635, aux_sym_4725⟩ := aux_lem_26548 i aux_sym_9054 L1
  obtain ⟨J, t⟩ := det_exists_lem jac i aux_sym_9054 aux_sym_3759 a.1 a'.1
  obtain ⟨J', t'⟩ := det_exists_lem jac i' h_step_32349 L1 a'.1 a.1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (h_step_53604 ^ w / lam ^ w') e'.pos.2.2.2.1
  have aux_sym_10146 := of_complex_lem_390 c2 t'.on.1 t'.on.2
  simp only [aux_eq_lem_9037 aux_sym_7635] at aux_sym_10146
  obtain ⟨φ, f, g⟩ := t.aux_sym_5811.2.1
  exact ⟨fun y => ρ * J y ^ w, ⟨fun x => ρ * φ x ^ w, (f.pow w).const_mul ρ, fun y u => congrArg (ρ * · ^ w) (g y u)⟩,
    aux_lem_10245 (J' := fun y => J' (aux_sym_816 α y)) (h _ J t c1) (fun j => of_complex_lem_141 (h' _ J' t' aux_sym_10146 j) le_rfl t.on.1 fun y _ => by rw [aux_eq_lem_9037 aux_sym_4725])
      hd hd' le a.2.1 a'.2.1 hρ (aux_lem_6361 t t' (aux_eq_lem_9037 aux_sym_4725) e' a'.1)⟩
end aux_sym_6671.aux_sym_7188.H.AuxNs2729
