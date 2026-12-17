module
public import Proofs.IntermediateField.IntermediateFieldPolyFinrankLe7
public import Proofs.Polynomial.PolyPrimeExpEqZero
public import Proofs.Polynomial.PolyIdealLocalizationEqZero2
public import Proofs.Valuation.ValuationPolySubmoduleDefs

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial aux_sym_5167.aux_sym_3096.AuxNs2295
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {p : ℕ} [Fact p.Prime] {k K A : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [aux_sym_6047 k K]
  [CharP K p] [CommRing A] [Algebra (AuxNs2295 p k) A] {σ : AuxNs38} {x : σ.AuxInd2 → AuxNs2295 p k}
  {M : AuxNs5611 p k K A} {z : A}

namespace AuxNs38

abbrev auxDef_5373 {ι : Type} (x : ι → AuxNs2295 p k) : ι → k := fun l => wittRingHomCoeffDef (x l)

def auxDef_2959 (x : σ.AuxInd2 → AuxNs2295 p k) (u z : A) (a : σ.Γ × Fin 3) : A :=
  aevalAeval u z (polyDef_198 x (σ.s a.1 a.2))

structure AuxNs5488 (x : σ.AuxInd2 → AuxNs2295 p k) (M : AuxNs5611 p k K A) (z : A) : Prop where
  core : Core x
  aeval_eq_zero : aevalAeval M.coord z (polyDef_45 x) = 0
  aux_sym_7173 : AuxNs5939 (auxDef_5373 x) M.aux_sym_363 (M.red z)

omit [IsAlgClosed k] in
theorem aux_eq_lem_3664 (x : σ.AuxInd2 → AuxNs2295 p k) (c : σ.Γ) :
    aux_decl_642 (aux_sym_4716 x c) = aux_sym_4716 (auxDef_5373 x) c := (eq_of_ring_hom_lem_14 wittRingHomCoeffDef x c).symm

omit [IsAlgClosed k] in
theorem aux_eq_lem_16564 (x : σ.AuxInd2 → AuxNs2295 p k) (c : σ.Γ) (s : σ.aux_sym_4509) :
    aux_decl_642 (aux_sym_1845 x c s) = aux_sym_1845 (auxDef_5373 x) c s := (eq_of_ring_hom_lem_207 wittRingHomCoeffDef x c s).symm

omit [IsAlgClosed k] [CharP K p] [aux_sym_6047 k K] in
private theorem aux_lem_1968 (c : σ.Γ) (j : Fin 3) :
    M.red (auxDef_2959 x M.coord z (c, j)) =
      aevalAeval M.aux_sym_363 (M.red z) (polyDef_198 (auxDef_5373 x) (σ.s c j)) := by
  rw [auxDef_2959, M.aux_eq_lem_15389, aux_eq_lem_16564]

omit [IsAlgClosed k] [CharP K p] [aux_sym_6047 k K] in
private theorem aux_lem_30391 (c : σ.Γ) :
    M.red (aevalAeval M.coord z (σ.polyDef_147 (aux_sym_4716 x) (polyDef_198 x) c)) =
      aevalAeval M.aux_sym_363 (M.red z) (σ.polyDef_147 (aux_sym_4716 (auxDef_5373 x)) (polyDef_198 (auxDef_5373 x)) c) := by
  have e1 : (fun c => (aux_sym_4716 x c).map (mapRingHom wittRingHomCoeffDef)) = aux_sym_4716 (auxDef_5373 x) :=
    funext fun c => (eq_of_ring_hom_lem_14 wittRingHomCoeffDef x c).symm
  have e2 : (fun s => (polyDef_198 x s).map (mapRingHom wittRingHomCoeffDef)) = polyDef_198 (auxDef_5373 x) :=
    funext fun s => (eq_of_ring_hom_lem_207 wittRingHomCoeffDef x σ.aux_decl_918 s).symm
  rw [M.aux_eq_lem_15389, aux_decl_642, ← of_poly_ring_hom_lem_34, e1, e2]

private theorem aux_eq_lem_2307 {R : Type} [CommRing R] {e s n n₀ u g t : R} (he : e = n * t)
    (hs : s = n₀ * t) (hu : n₀ * u = g) : e * g = n * u * s := by
  rw [he, hs, ← hu]
  ring

omit [IsAlgClosed k] [aux_sym_6047 k K] in
theorem Core.aux_eq_lem_14937 (h : Core x) {ξ υ : K} (hA : AuxNs5939 (auxDef_5373 x) ξ υ) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra (AuxNs2295 p k) A) (M : AuxNs5611 p k K A) (z : A),
      M.aux_sym_363 = ξ ∧ M.red z = υ ∧ AuxNs5488 x M z := by
  obtain ⟨aux_sym_7039, -, hy⟩ := hA.toAuxStruct20.aux_lem_30649.aux_ne_zero_lem_912
  have e := aux_eq_lem_3664 x σ.aux_decl_918
  obtain ⟨A, _, _, M, z, hb, hz, h0⟩ := aux_eq_zero_lem_953 (G := polyDef_45 x) (x := ξ) (y := υ)
    (by rw [e]; exact aux_sym_7039.aeval_eq_zero) (by rw [e]; exact hy)
  refine ⟨A, inferInstance, inferInstance, M, z, hb, hz, h, h0, ?_⟩
  rw [hb, hz]
  exact hA

namespace AuxNs5488

variable (h : AuxNs5488 x M z)
include h

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem aux_sym_4098 : auxDef_12956 k M.aux_sym_363 :=
  h.aux_sym_7173.toAuxStruct20.aux_lem_30649.aux_ne_zero_lem_912.2.1

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem aux_ne_zero_lem_98 (c : σ.Γ) : M.red (auxDef_2959 x M.coord z (c, 0)) ≠ 0 := by
  rw [aux_lem_1968]
  intro e
  apply h.aux_sym_7173.toAuxStruct20.aux_lem_30649.ne_zero c
  simp only [auxDef_6814, polyDef_167, aux_sym_10157, e, zero_div]

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem aux_lem_33275 (c : σ.Γ) : IsUnit (auxDef_2959 x M.coord z (c, 0)) :=
  M.fld_2841 _ (h.aux_ne_zero_lem_98 c)

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem aux_lem_19412 (c : σ.Γ) :
    IsUnit (aevalAeval M.coord z (σ.polyDef_147 (aux_sym_4716 x) (polyDef_198 x) c)) := by
  refine M.fld_2841 _ ?_
  rw [aux_lem_30391]
  intro e
  apply (h.aux_sym_7173.toAuxStruct20.aux_sym_7565 c).aux_ne_zero_lem_223
  rw [← h.aux_sym_7173.toAuxStruct20.aux_lem_30649.aux_lem_8403 c, polyDef_167, aux_sym_10157, map_mul, e, mul_zero, zero_div]

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem aux_eq_lem_10682 (c : σ.Γ) (j : Fin 3) :
    auxDef_2959 x M.coord z (c, j) * Ring.inverse (auxDef_2959 x M.coord z (c, 0)) *
      aevalAeval M.coord z (polyDef_198 x (σ.s c 0)) = aevalAeval M.coord z (polyDef_198 x (σ.s c j)) := by
  rw [mul_assoc, show aevalAeval M.coord z (polyDef_198 x (σ.s c 0)) = auxDef_2959 x M.coord z (c, 0) from rfl,
    Ring.inverse_mul_cancel _ (h.aux_lem_33275 c), mul_one]
  rfl

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem aux_lem_27021 (c : σ.Γ) (j : Fin 3) :
    M.red (auxDef_2959 x M.coord z (c, j) * Ring.inverse (auxDef_2959 x M.coord z (c, 0))) =
      σ.auxDef_6814 M.aux_sym_363 (M.red z) (aux_sym_4716 (auxDef_5373 x)) (polyDef_198 (auxDef_5373 x)) c j /
        σ.auxDef_6814 M.aux_sym_363 (M.red z) (aux_sym_4716 (auxDef_5373 x)) (polyDef_198 (auxDef_5373 x)) c 0 := by
  have hy := h.aux_sym_7173.toAuxStruct20.aux_lem_30649.aux_ne_zero_lem_912.2.2
  rw [map_mul, M.aux_eq_lem_13743, aux_lem_1968, aux_lem_1968, ← div_eq_mul_inv]
  simp only [auxDef_6814, polyDef_167, aux_sym_10157]
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ hy)]

def aux_sym_7565 (h : AuxNs5488 x M z) (c : σ.Γ) : AuxNs759 M (auxDef_2959 x M.coord z) where
  x := auxDef_2959 x M.coord z (c, 1) * Ring.inverse (auxDef_2959 x M.coord z (c, 0))
  y := auxDef_2959 x M.coord z (c, 2) * Ring.inverse (auxDef_2959 x M.coord z (c, 0))
  s := auxDef_2959 x M.coord z (c, 0)
  G := aux_sym_4716 x c
  Q a := aux_sym_1845 x c (σ.s a.1 a.2) * polyDef_17 x c
  N := 4 * σ.auxDef_1669 + 1
  monic := poly_lem_7 x c
  aeval_eq_zero := (h.core.aux_eq_zero_lem_1144 h.aeval_eq_zero (h.aux_eq_lem_10682 c 1) (h.aux_eq_lem_10682 c 2)
    (h.aux_lem_33275 c) (h.aux_lem_19412 c)).1
  aux_sym_10755 := Submodule.subset_span ⟨(c, 0), rfl⟩
  submodule_fld_3 := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ (h.aux_lem_33275 c), mul_one]
    exact Submodule.subset_span ⟨(c, 1), rfl⟩
  fld_2694 := h.aux_ne_zero_lem_98 c
  aux_sym_9804 := by
    obtain ⟨-, -, hU, κ, -, hκ⟩ := h.core.aux_eq_zero_lem_1144 h.aeval_eq_zero (h.aux_eq_lem_10682 c 1)
      (h.aux_eq_lem_10682 c 2) (h.aux_lem_33275 c) (h.aux_lem_19412 c)
    intro a
    have ha := hκ (σ.s a.1 a.2)
    have hs := hκ (σ.s c 0)
    rw [σ.aux_sym_8720] at ha hs
    rw [map_mul]
    exact aux_eq_lem_2307 ha hs hU
  aux_sym_5582 := by
    rw [h.aux_lem_27021 c 1, h.aux_lem_27021 c 2]
    exact (h.aux_sym_7173.toAuxStruct20.aux_lem_30649.aux_sym_3472 c).aux_sym_5582
  aux_sym_4098 := by
    rw [h.aux_lem_27021 c 1]
    exact h.aux_sym_7173.toAuxStruct20.aux_lem_30649.aux_sym_4098 c

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem aux_eq_lem_13757 (c : σ.Γ) : (h.aux_sym_7565 c).G = aux_sym_4716 x c := rfl

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem aux_lem_3608 (c : σ.Γ) : M.red (h.aux_sym_7565 c).x =
    σ.aux_sym_10431 M.aux_sym_363 (M.red z) (aux_sym_4716 (auxDef_5373 x)) (polyDef_198 (auxDef_5373 x)) c :=
  h.aux_lem_27021 c 1

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem aux_lem_4860 (c : σ.Γ) : M.red (h.aux_sym_7565 c).y =
    σ.aux_sym_2797 M.aux_sym_363 (M.red z) (aux_sym_4716 (auxDef_5373 x)) (polyDef_198 (auxDef_5373 x)) c :=
  h.aux_lem_27021 c 2

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem aux_eq_lem_11855 : (h.aux_sym_7565 σ.aux_decl_918).x = M.coord ∧ (h.aux_sym_7565 σ.aux_decl_918).y = z := by
  have ev : ∀ {B B' : (AuxNs2295 p k)[X][Y]}, polyDef_45 x ∣ B - B' →
      aevalAeval M.coord z B = aevalAeval M.coord z B' := fun ⟨r, hr⟩ => by
    rw [← sub_eq_zero, ← map_sub, hr, map_mul, h.aeval_eq_zero, zero_mul]
  have hu := h.aux_lem_33275 σ.aux_decl_918
  have e1 := ev h.core.aux_sym_5966
  have e2 := ev h.core.aux_sym_10859
  rw [map_mul, aevalAeval_C, aeval_X] at e1
  rw [map_mul, aevalAeval_Y] at e2
  constructor
  · show aevalAeval M.coord z (polyDef_198 x (σ.s σ.aux_decl_918 1)) *
      Ring.inverse (aevalAeval M.coord z (polyDef_198 x (σ.s σ.aux_decl_918 0))) = M.coord
    rw [e1, mul_assoc, Ring.mul_inverse_cancel (aevalAeval M.coord z (polyDef_198 x (σ.s σ.aux_decl_918 0))) hu, mul_one]
  · show aevalAeval M.coord z (polyDef_198 x (σ.s σ.aux_decl_918 2)) *
      Ring.inverse (aevalAeval M.coord z (polyDef_198 x (σ.s σ.aux_decl_918 0))) = z
    rw [e2, mul_assoc, Ring.mul_inverse_cancel (aevalAeval M.coord z (polyDef_198 x (σ.s σ.aux_decl_918 0))) hu, mul_one]

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem aux_iff_lem_1631 (c : σ.Γ) (P : aux_sym_360 k K) : (h.aux_sym_7565 c).aux_sym_8606 P ↔
    σ.auxDef_920 M.aux_sym_363 (M.red z) (aux_sym_4716 (auxDef_5373 x)) (polyDef_198 (auxDef_5373 x)) c P := by
  rw [AuxNs759.aux_sym_8606, h.aux_lem_3608, h.aux_lem_4860, h.aux_eq_lem_13757, aux_eq_lem_3664]

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem aux_lem_6728 (c : σ.Γ) : ∃ κ : A, IsUnit κ ∧ ∀ s, aevalAeval M.coord z (polyDef_198 x s) =
    aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c s) * κ ^ σ.wt s := by
  obtain ⟨-, -, -, κ, hκ, aux_sym_6589⟩ := h.core.aux_eq_zero_lem_1144 h.aeval_eq_zero (h.aux_eq_lem_10682 c 1)
    (h.aux_eq_lem_10682 c 2) (h.aux_lem_33275 c) (h.aux_lem_19412 c)
  exact ⟨κ, hκ, aux_sym_6589⟩

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem aux_lem_8924 (c c' : σ.Γ) :
    (h.aux_sym_7565 c').x * aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c (σ.s c' 0)) =
      aevalAeval (h.aux_sym_7565 c).x (h.aux_sym_7565 c).y (aux_sym_1845 x c (σ.s c' 1)) := by
  obtain ⟨κ, hκ, aux_sym_6589⟩ := h.aux_lem_6728 c
  have h0 := aux_sym_6589 (σ.s c' 0)
  have h1 := aux_sym_6589 (σ.s c' 1)
  rw [σ.aux_sym_8720] at h0 h1
  refine (hκ.pow 4).mul_right_cancel ?_
  rw [mul_assoc, ← h0, ← h1]
  exact h.aux_eq_lem_10682 c' 1

omit [CharP K p] [IsAlgClosed k] [aux_sym_6047 k K] in
theorem aux_sym_3478 (P : aux_sym_360 k K) : ∃ c, (h.aux_sym_7565 c).aux_sym_8606 P := by
  rcases h.aux_sym_7173.toAuxStruct20.cover P with hP | hP
  · exact ⟨_, (h.aux_iff_lem_1631 _ P).2 hP⟩
  · exact ⟨_, (h.aux_iff_lem_1631 _ P).2 hP⟩

theorem aux_lem_23916 (P : aux_sym_360 k K) : M.expDef_55 (auxDef_2959 x M.coord z) P := by
  obtain ⟨c, hc⟩ := h.aux_sym_3478 P
  exact hc.aux_lem_23916 h.aux_sym_4098

theorem aux_nonempty_lem_52 : Nonempty (AuxNs6282 M (auxDef_2959 x M.coord z)) :=
  aux_sym_5167.aux_sym_3096.aux_nonempty_lem_52 fun P => by
    obtain ⟨c, hc⟩ := h.aux_sym_3478 P
    exact hc.aux_exists_lem_2

end AuxNs5488

end AuxNs38

end aux_sym_5167.aux_sym_3096
