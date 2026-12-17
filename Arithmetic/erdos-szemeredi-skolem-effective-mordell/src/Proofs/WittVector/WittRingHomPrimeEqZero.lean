module
public import Proofs.WittVector.WittMvpolyRingHom26

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096.AuxNs2295
variable {p : ℕ} [Fact p.Prime] {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

@[simp] theorem aux_eq_zero_lem_100 : (auxDef_455 0 : AuxNs2295 p R) = 0 :=
  aux_eq_lem_8416 (by simp) (by simp)

theorem aux_eq_lem_2646 (a b : R) : (auxDef_455 (a + b) : AuxNs2295 p R) = auxDef_455 a + auxDef_455 b :=
  aux_eq_lem_8416 (by simp) (by rw [aux_eq_lem_13689]; simp)

theorem aux_eq_lem_9373 (a : R) : (auxDef_455 (-a) : AuxNs2295 p R) = -auxDef_455 a := by
  rw [eq_neg_iff_add_eq_zero, ← aux_eq_lem_2646, neg_add_cancel, aux_eq_zero_lem_100]

theorem aux_iff_lem_1580 {a : R} : (auxDef_455 a : AuxNs2295 p R) = 0 ↔ a = 0 :=
  ⟨fun h => by simpa using congrArg coeffDef_43 h, fun h => h ▸ aux_eq_zero_lem_100⟩

theorem aux_eq_lem_5152 (u : AuxNs2295 p R) (a : R) : coeffDef_43 (u + auxDef_455 a) = coeffDef_43 u + a := by
  rw [aux_eq_lem_13689]; simp

theorem aux_eq_lem_8385 (u : AuxNs2295 p R) :
    coeffDef_43 (-u) = -coeffDef_43 u - aux_decl_454 p (wittRingHomCoeffDef u) (-wittRingHomCoeffDef u) := by
  have h := aux_eq_lem_13689 u (-u)
  rw [add_neg_cancel, aux_eq_zero_lem_1013, map_neg] at h
  linear_combination -h

theorem aux_eq_lem_11128 {u : AuxNs2295 p R} (h : wittRingHomCoeffDef u = 0) : u = auxDef_455 (coeffDef_43 u) :=
  aux_eq_lem_8416 (by simp [h]) (by simp)

theorem aux_eq_lem_13410 (u : AuxNs2295 p R) : aux_sym_8355 (wittRingHomCoeffDef u) + auxDef_455 (coeffDef_43 u) = u :=
  aux_eq_lem_8416 (by simp) (by rw [aux_eq_lem_5152]; simp)

@[simp] theorem aux_eq_lem_1654 : (aux_sym_8355 1 : AuxNs2295 p R) = 1 :=
  aux_eq_lem_8416 (by simp) (by simp)

theorem aux_eq_lem_14588 (a b : R) : (aux_sym_8355 (a * b) : AuxNs2295 p R) = aux_sym_8355 a * aux_sym_8355 b :=
  aux_eq_lem_8416 (by simp) (by rw [aux_lem_26237]; simp)

theorem aux_eq_lem_15962 (a : R) (n : ℕ) : (aux_sym_8355 (a ^ n) : AuxNs2295 p R) = aux_sym_8355 a ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, aux_eq_lem_14588, ih, pow_succ]

theorem aux_eq_lem_3839 {u : AuxNs2295 p R} (h : coeffDef_43 u = 0) : u = aux_sym_8355 (wittRingHomCoeffDef u) :=
  aux_eq_lem_8416 (by simp) (by simp [h])

theorem witt_surjective_lem : Function.Surjective (trunc : WittVector p R → AuxNs2295 p R) :=
  WittVector.truncate_surjective p 2 R

section CharP
variable [CharP R p]

theorem aux_eq_lem_2983 (u : AuxNs2295 p R) (a : R) : u * auxDef_455 a = auxDef_455 (wittRingHomCoeffDef u ^ p * a) :=
  aux_eq_lem_8416 (by simp) (by simp [aux_eq_lem_9828, zero_pow (Fact.out : p.Prime).ne_zero])

theorem aux_eq_zero_lem_1732 (a b : R) : (auxDef_455 a * auxDef_455 b : AuxNs2295 p R) = 0 := by
  rw [aux_eq_lem_2983]; simp [zero_pow (Fact.out : p.Prime).ne_zero]

private theorem aux_eq_lem_14061 (c : R) :
    (1 + auxDef_455 c : AuxNs2295 p R) * (1 - auxDef_455 c) = 1 := by
  calc (1 + auxDef_455 c : AuxNs2295 p R) * (1 - auxDef_455 c) = 1 - auxDef_455 c * auxDef_455 c := by ring
    _ = 1 := by rw [aux_eq_zero_lem_1732, sub_zero]

theorem aux_iff_lem_14 {u : AuxNs2295 p R} : IsUnit u ↔ IsUnit (wittRingHomCoeffDef u) := by
  refine ⟨fun h => h.map wittRingHomCoeffDef, fun h => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b, wittRingHomCoeffDef u * b = 1 := ⟨_, h.mul_val_inv⟩
  have h0 : wittRingHomCoeffDef (u * aux_sym_8355 b) = 1 := by simp [hb]
  have key : IsUnit (u * aux_sym_8355 b) := by
    rw [← aux_eq_lem_13410 (u * aux_sym_8355 b), h0, aux_eq_lem_1654]
    exact IsUnit.of_mul_eq_one _ (aux_eq_lem_14061 _)
  exact isUnit_of_mul_isUnit_left key

end CharP

def aux_decl_402 (f : R →+* S) : AuxNs2295 p R →+* AuxNs2295 p S where
  toFun u := aux_sym_2525 (f (wittRingHomCoeffDef u)) (f (coeffDef_43 u))
  map_one' := by exact aux_eq_lem_8416 (by simp) (by simp)
  map_mul' := by exact fun x y => aux_eq_lem_8416 (by simp) (by simp [aux_lem_26237])
  map_zero' := by exact aux_eq_lem_8416 (by simp) (by simp)
  map_add' := by exact fun x y => aux_eq_lem_8416 (by simp) (by simp [aux_eq_lem_13689, aux_eq_lem_5860])

@[simp] theorem eq_of_ring_hom_lem_121 (f : R →+* S) (u : AuxNs2295 p R) : wittRingHomCoeffDef (aux_decl_402 f u) = f (wittRingHomCoeffDef u) :=
  aux_eq_lem_10936 _ _

@[simp] theorem eq_of_ring_hom_lem_40 (f : R →+* S) (u : AuxNs2295 p R) : coeffDef_43 (aux_decl_402 f u) = f (coeffDef_43 u) :=
  aux_eq_lem_5688 _ _

@[simp] theorem eq_of_ring_hom_lem_203 (f : R →+* S) (a : R) : aux_decl_402 f (aux_sym_8355 a : AuxNs2295 p R) = aux_sym_8355 (f a) :=
  aux_eq_lem_8416 (by simp) (by simp)

@[simp] theorem eq_of_ring_hom_lem_66 (f : R →+* S) (a : R) : aux_decl_402 f (auxDef_455 a : AuxNs2295 p R) = auxDef_455 (f a) :=
  aux_eq_lem_8416 (by simp) (by simp)

theorem witt_eq_of_ring_hom_lem_16 (f : R →+* S) (w : WittVector p R) : aux_decl_402 f (trunc w) = trunc (WittVector.map f w) :=
  aux_eq_lem_8416 (by simp) (by simp)

theorem ring_hom_eq_lem_31 (g : S →+* T) (f : R →+* S) :
    (aux_decl_402 g : AuxNs2295 p S →+* AuxNs2295 p T).comp (aux_decl_402 f) = aux_decl_402 (g.comp f) :=
  RingHom.ext fun u => aux_eq_lem_8416 (by simp) (by simp)

theorem ring_hom_eq_lem_43 (f : R →+* S) :
    (wittRingHomCoeffDef : AuxNs2295 p S →+* S).comp (aux_decl_402 f) = f.comp wittRingHomCoeffDef :=
  RingHom.ext fun u => by simp

end aux_sym_5167.aux_sym_3096.AuxNs2295
