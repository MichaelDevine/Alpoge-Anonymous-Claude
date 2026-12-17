module
public import Proofs.WittVector.WittRingHomPrimeEqZero

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.AuxNs2295
open Polynomial
variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

omit [Fact p.Prime] in
private theorem mem_of_subring_lem_30 {O : Subring R} {a b : R} (ha : a ∈ O) (hb : b ∈ O) : aux_decl_454 p a b ∈ O :=
  O.neg_mem (O.sum_mem fun _ _ => O.mul_mem (O.mul_mem (O.pow_mem ha _) (O.pow_mem hb _)) (natCast_mem O _))

variable (p) in
def subringDef_2 (O : Subring R) : Subring (AuxNs2295 p R) where
  carrier := {u | wittRingHomCoeffDef u ∈ O ∧ coeffDef_43 u ∈ O}
  mul_mem' := by
    intro u v hu aux_sym_6589
    change wittRingHomCoeffDef u ∈ O ∧ coeffDef_43 u ∈ O at hu
    change wittRingHomCoeffDef v ∈ O ∧ coeffDef_43 v ∈ O at aux_sym_6589
    change wittRingHomCoeffDef (u * v) ∈ O ∧ coeffDef_43 (u * v) ∈ O
    rw [map_mul, aux_lem_26237]
    exact ⟨O.mul_mem hu.1 aux_sym_6589.1, O.add_mem (O.add_mem (O.mul_mem (O.pow_mem hu.1 _) aux_sym_6589.2)
      (O.mul_mem (O.pow_mem aux_sym_6589.1 _) hu.2)) (O.mul_mem (natCast_mem O _) (O.mul_mem hu.2 aux_sym_6589.2))⟩
  one_mem' := by
    change wittRingHomCoeffDef (1 : AuxNs2295 p R) ∈ O ∧ coeffDef_43 (1 : AuxNs2295 p R) ∈ O
    rw [map_one, aux_eq_zero_lem_1333]
    exact ⟨O.one_mem, O.zero_mem⟩
  add_mem' := by
    intro u v hu aux_sym_6589
    change wittRingHomCoeffDef u ∈ O ∧ coeffDef_43 u ∈ O at hu
    change wittRingHomCoeffDef v ∈ O ∧ coeffDef_43 v ∈ O at aux_sym_6589
    change wittRingHomCoeffDef (u + v) ∈ O ∧ coeffDef_43 (u + v) ∈ O
    rw [map_add, aux_eq_lem_13689]
    exact ⟨O.add_mem hu.1 aux_sym_6589.1, O.add_mem (O.add_mem hu.2 aux_sym_6589.2) (mem_of_subring_lem_30 hu.1 aux_sym_6589.1)⟩
  zero_mem' := by
    change wittRingHomCoeffDef (0 : AuxNs2295 p R) ∈ O ∧ coeffDef_43 (0 : AuxNs2295 p R) ∈ O
    rw [map_zero, aux_eq_zero_lem_1013]
    exact ⟨O.zero_mem, O.zero_mem⟩
  neg_mem' := by
    intro u hu
    change wittRingHomCoeffDef u ∈ O ∧ coeffDef_43 u ∈ O at hu
    change wittRingHomCoeffDef (-u) ∈ O ∧ coeffDef_43 (-u) ∈ O
    rw [map_neg, aux_eq_lem_8385]
    exact ⟨O.neg_mem hu.1, O.sub_mem (O.neg_mem hu.2) (mem_of_subring_lem_30 hu.1 (O.neg_mem hu.1))⟩

theorem iff_of_subring_lem {O : Subring R} {u : AuxNs2295 p R} :
    u ∈ subringDef_2 p O ↔ wittRingHomCoeffDef u ∈ O ∧ coeffDef_43 u ∈ O := Iff.rfl

omit [Fact p.Prime] in
theorem aux_mem_lem_1764 {O : Subring R} {a b : R} (ha : a ∈ O) (hb : b ∈ O) : aux_decl_454 p a b ∈ O :=
  mem_of_subring_lem_30 ha hb

theorem mem_of_subring_lem_4 {O : Subring R} {a : R} (ha : a ∈ O) : aux_sym_8355 a ∈ subringDef_2 p O := by
  rw [iff_of_subring_lem, aux_eq_lem_15928, aux_eq_zero_lem_26]
  exact ⟨ha, O.zero_mem⟩

theorem mem_of_ring_hom_subring_lem_5 {O : Subring S} {f : R →+* S} (hf : ∀ a, f a ∈ O) (u : AuxNs2295 p R) :
    aux_decl_402 f u ∈ subringDef_2 p O := by
  rw [iff_of_subring_lem, eq_of_ring_hom_lem_121, eq_of_ring_hom_lem_40]
  exact ⟨hf _, hf _⟩

private theorem eval_mem_of_subring_coeff_lem {O : Subring R} {Q : (AuxNs2295 p R)[X]} (hQ : ∀ i, Q.coeff i ∈ subringDef_2 p O)
    {y : AuxNs2295 p R} (hy : y ∈ subringDef_2 p O) : Q.eval y ∈ subringDef_2 p O := by
  rw [eval_eq_sum_range]
  exact Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hQ i) (Subring.pow_mem _ hy _)

variable [CharP R p]

theorem mem_of_subring_lem_25 {O : Subring R} {u v : AuxNs2295 p R} (hu : u ∈ subringDef_2 p O) (h : u * v = 1)
    (aux_sym_6589 : wittRingHomCoeffDef v ∈ O) : v ∈ subringDef_2 p O := by
  have h0 := congrArg wittRingHomCoeffDef h
  rw [map_mul, map_one] at h0
  have h1 := congrArg coeffDef_43 h
  rw [aux_eq_lem_9828, aux_eq_zero_lem_1333] at h1
  have aux_sym_5406 : (wittRingHomCoeffDef u * wittRingHomCoeffDef v) ^ p = 1 := by rw [h0, one_pow]
  have hv1 : coeffDef_43 v = -(wittRingHomCoeffDef v ^ p * (wittRingHomCoeffDef v ^ p * coeffDef_43 u)) := by
    linear_combination wittRingHomCoeffDef v ^ p * h1 - coeffDef_43 v * aux_sym_5406
  rw [iff_of_subring_lem] at hu ⊢
  rw [hv1]
  exact ⟨aux_sym_6589, O.neg_mem (O.mul_mem (O.pow_mem aux_sym_6589 _) (O.mul_mem (O.pow_mem aux_sym_6589 _) hu.2))⟩

theorem eval_eq_lem_126 (Q : (AuxNs2295 p R)[X]) (y : AuxNs2295 p R) (b : R) :
    Q.eval (y + auxDef_455 b) = Q.eval y + auxDef_455 (wittRingHomCoeffDef ((derivative Q).eval y) ^ p * b) := by
  have h2 : (auxDef_455 b : AuxNs2295 p R) ^ 2 = 0 := by rw [sq, aux_eq_zero_lem_1732]
  rw [eval_add_of_sq_eq_zero Q y _ h2, aux_eq_lem_2983]

theorem mem_of_subring_coeff_lem {O : Subring R} {Q : (AuxNs2295 p R)[X]} (hQ : ∀ i, Q.coeff i ∈ subringDef_2 p O)
    {y : AuxNs2295 p R} (h0 : Q.eval y = 0) (hy : wittRingHomCoeffDef y ∈ O) {c : R} (hc : c ∈ O)
    (h1 : c * wittRingHomCoeffDef ((derivative Q).eval y) = 1) : y ∈ subringDef_2 p O := by
  have aux_sym_398 := eval_eq_lem_126 Q (aux_sym_8355 (wittRingHomCoeffDef y)) (coeffDef_43 y)
  rw [aux_eq_lem_13410, h0] at aux_sym_398
  have hd : wittRingHomCoeffDef ((derivative Q).eval (aux_sym_8355 (wittRingHomCoeffDef y))) = wittRingHomCoeffDef ((derivative Q).eval y) := by
    rw [← eval₂_at_apply, ← eval₂_at_apply, aux_eq_lem_15928]
  rw [hd] at aux_sym_398
  have he := congrArg coeffDef_43 aux_sym_398
  rw [aux_eq_zero_lem_1013, aux_eq_lem_5152] at he
  have hE := (iff_of_subring_lem.1 (eval_mem_of_subring_coeff_lem hQ (mem_of_subring_lem_4 (p := p) hy))).2
  have aux_sym_5406 : (c * wittRingHomCoeffDef ((derivative Q).eval y)) ^ p = 1 := by rw [h1, one_pow]
  have hy1 : coeffDef_43 y = -(c ^ p * coeffDef_43 (Q.eval (aux_sym_8355 (wittRingHomCoeffDef y)))) := by
    linear_combination (-c ^ p) * he - coeffDef_43 y * aux_sym_5406
  refine iff_of_subring_lem.2 ⟨hy, ?_⟩
  rw [hy1]
  exact O.neg_mem (O.mul_mem (O.pow_mem hc _) hE)

end aux_sym_5167.aux_sym_3096.AuxNs2295
