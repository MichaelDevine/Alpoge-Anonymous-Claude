import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.NumberField.NumberFieldFinrankIdealLe5

set_option autoImplicit false
open MvPolynomial
namespace aux_sym_7646.E

theorem aux_lem_23097 : AuxStruct3 → AuxStruct338 → auxDef_9437 → idealDef_57 → finrankCoeffDef → finrankCoeffDef_4 := by
  rintro o aux_sym_8995 aux_sym_1319 qs ⟨G, cG, hc⟩
  refine ⟨fun σ => G σ + (σ + 1) * (σ + 1) + 2, ((aux_sym_8995.fld_1204 _ _).2 ((aux_sym_8995.fld_1204 _ _).2 cG ((aux_sym_8995.fld_1204 _ _).2 Computable.succ Computable.succ).2.1).1 (Computable.const 2)).1, ?_⟩
  intro σ s N n d a b K _ _ F hσ a0 hF aux_sym_3389 M g H H1 fa hH
  obtain ⟨hF', e⟩ := ((o.fld_484 s N n d a b K F).1 hF).1 g
  obtain ⟨D, aux_sym_1531, hD, aux_sym_10648⟩ := hc σ s N n d a b K _ hσ a0 hF' H H1 hH
  obtain ⟨α, hα⟩ := ne_zero_iff.1 hF'.ne
  obtain ⟨m, y, m0, hm, hy, em⟩ := NumberFieldFinrankNs12.aux_sym_2804 hα (hH α).1 H1 (hH α).2 le_rfl
  refine ⟨D ^ (a * (n + 1) + b + 1) * m, by positivity, ?_, fun O hO => ?_⟩
  · have B := fun c c' k => aux_sym_8995.aux_sym_9467 c c' _ (Module.finrank ℚ K) k H H (Module.finrank_pos (R := ℚ) (M := K)) H1
    have H0 := zero_le_one.trans H1
    have l1 := (pow_le_pow_left₀ D.cast_nonneg hD (a * (n + 1) + b + 1)).trans (B _ 0 _).2.2.2.2.1
    have aux_sym_1247 := hm.trans ((pow_le_pow_left₀ H0 (B 0 0 0).1 _).trans (B 0 0 0).2.2.2.2.2.1)
    have n1 : a * (n + 1) ≤ σ * (σ + 1) := Nat.mul_le_mul (by omega) (by omega)
    have aux_sym_6544 : (σ + 1) * (σ + 1) = σ * (σ + 1) + (σ + 1) := Nat.succ_mul _ _
    have aux_sym_1186 : G σ + (a * (n + 1) + b + 1) + (0 + 1) + 1 ≤ G σ + (σ + 1) * (σ + 1) + 2 := by omega
    rw [Nat.cast_mul, Nat.cast_pow]
    exact ((mul_le_mul l1 aux_sym_1247 m.cast_nonneg (H0.trans (B _ 0 0).1)).trans (B _ _ 0).2.2.2.1).trans ((B _ _ 0).2.2.1 aux_sym_1186 le_rfl le_rfl)
  replace fa := fa O hO
  have aux_sym_5355 := ((o.sat N O _).2.2.2.2.2.2 K O.subtype).2.2.2.2 n d a b fa.2
  rw [(o.closure N K K O O (RingHom.id _) _ fun _ => rfl).1, aux_sym_407, (o.sat N K _).2.1] at aux_sym_5355
  obtain ⟨t, ht⟩ := qs N n d a b K O D (aux_sym_407 d F) g aux_sym_3389 (natCast_mem O D) aux_sym_5355 (aux_sym_1319 s N n d a b K O F fa) (e ▸ aux_sym_10648 O)
  have e0 := mul_ne_zero s.succ_ne_zero hF.pos.ne'
  have h1 := (o.aux_sym_6299 s N K F).2.2.2.2.2.2.2.2.1 O.toSubring ((t : K) • g.val) fa.1.1 (fun i j => (ht i j).1) α
  rw [((o.aux_sym_6299 s N K F).2.2.2.1 d hF.aux_sym_3079).2.1, coeff_C_mul] at h1
  have h2 : (t : K) * m ∈ O := NumberFieldFinrankNs12.low O e0 t.ne_zero (natCast_mem O m) (by
    rw [em, ← mul_assoc]
    exact mul_mem h1 (NumberFieldFinrankNs12.int O hy))
  obtain ⟨β, hβ⟩ := fa.1.2
  have h3 := (o.aux_sym_6299 s N K (aux_sym_6299 g.val F)).2.2.2.2.2.2.2.2.1 O.toSubring
    (((D : K) ^ (a * (n + 1) + b + 1) * (t : K)⁻¹) • (g⁻¹).val) (fun γ => NumberFieldFinrankNs12.int O (hH γ).1) (fun i j => (ht i j).2) β
  rw [((o.aux_sym_6299 s N K _).2.2.2.1 d hF'.aux_sym_3079).2.1, (o.aux_sym_6299 s N K F).2.1, g.mul_inv, (o.aux_sym_6299 s N K F).1, coeff_C_mul] at h3
  have h4 := NumberFieldFinrankNs12.aux_sym_196 O e0 hβ h3
  have t0 := t.ne_zero
  refine fun i j => ⟨?_, ?_⟩
  · convert mul_mem (natCast_mem O m) (mul_mem h4 (ht i j).1) using 1
    push_cast
    field_simp
  · convert mul_mem h2 (ht i j).2 using 1
    generalize (g⁻¹).val i j = w
    push_cast
    field_simp

end aux_sym_7646.E
