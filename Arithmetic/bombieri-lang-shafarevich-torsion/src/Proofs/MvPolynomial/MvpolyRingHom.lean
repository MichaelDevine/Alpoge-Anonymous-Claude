import Proofs.General.AuxDefs4
import Proofs.NumberField.NumberFieldFinrankIdealLe5

set_option autoImplicit false
open MvPolynomial
namespace aux_sym_7646

theorem aux_lem_5006 : AuxStruct3 → auxDef_9437 → idealDef_57 → numberFieldFinrankCoeffDef_2 → auxDef_3405 := by
  intro o aux_sym_1319 qs aux_sym_2003 s N n d a b r aux_sym_3389
  obtain ⟨c, hc⟩ := aux_sym_2003 s N n d a b r
  refine ⟨c ^ (a * (n + 1) + b + 1) + (c * (a * (n + 1) + b + 1) + r), fun K _ _ M F g H hr H1 hF fa hH => ?_⟩
  obtain ⟨hF', e⟩ := ((o.fld_484 s N n d a b K F).1 hF).1 g
  obtain ⟨D, aux_sym_1531, hD, aux_sym_10648⟩ := hc K _ H hr H1 hF' hH
  obtain ⟨α, hα⟩ := ne_zero_iff.1 hF'.ne
  obtain ⟨m, y, m0, hm, hy, em⟩ := NumberFieldFinrankNs12.aux_sym_2804 hα (hH α).1 H1 (hH α).2 hr
  refine ⟨D ^ (a * (n + 1) + b + 1) * m, by positivity, NumberFieldFinrankNs12.size H1 hD hm, fun O hO => ?_⟩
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

end aux_sym_7646
