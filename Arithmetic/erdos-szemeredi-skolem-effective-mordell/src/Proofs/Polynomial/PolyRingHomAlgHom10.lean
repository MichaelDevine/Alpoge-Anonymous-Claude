module
public import Proofs.Polynomial.PolyRingHomSubringMem2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open Polynomial AuxNs2295
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def aux_decl_642 (Q : (AuxNs2295 p R)[X][Y]) : R[X][Y] := Q.map (mapRingHom wittRingHomCoeffDef)

def ringHomDef_71 (f : R →+* S) (Q : (AuxNs2295 p R)[X][Y]) : (AuxNs2295 p S)[X][Y] := Q.map (mapRingHom (aux_decl_402 f))

def polyRingHomDef_3 (Q : (AuxNs2295 p R)[X][Y]) : R[X][Y] :=
  coeffDef_43 ((ringHomDef_71 ((C : R[X] →+* R[X][Y]).comp C) Q).evalEval (aux_sym_8355 (C X)) (aux_sym_8355 Y))

theorem aux_eq_lem_3447 (Q : (AuxNs2295 p R)[X][Y]) : aux_decl_642 (derivative Q) = derivative (aux_decl_642 Q) := by
  exact (derivative_map Q _).symm

theorem eq_of_ring_hom_lem_382 (f : R →+* S) (Q : (AuxNs2295 p R)[X][Y]) :
    ringHomDef_71 f (derivative Q) = derivative (ringHomDef_71 f Q) := by
  exact (derivative_map Q _).symm

theorem poly_lem_53 {Q : (AuxNs2295 p R)[X][Y]} (hQ : Q.Monic) : (aux_decl_642 Q).Monic := hQ.map _

theorem eq_of_ring_hom_lem_374 (f : R →+* S) (Q : (AuxNs2295 p R)[X][Y]) :
    aux_decl_642 (ringHomDef_71 f Q) = (aux_decl_642 Q).map (mapRingHom f) := by
  simp only [aux_decl_642, ringHomDef_71, map_map, mapRingHom_comp, ring_hom_eq_lem_43]

theorem eq_of_ring_hom_lem_92 {T : Type} [CommRing T] (g : S →+* T) (f : R →+* S) (Q : (AuxNs2295 p R)[X][Y]) :
    ringHomDef_71 g (ringHomDef_71 f Q) = ringHomDef_71 (g.comp f) Q := by
  simp only [ringHomDef_71, map_map, mapRingHom_comp, ring_hom_eq_lem_31]

theorem eq_of_ring_hom_lem_235 (f : R →+* S) (Q : (AuxNs2295 p R)[X][Y]) (x y : AuxNs2295 p R) :
    aux_decl_402 f (Q.evalEval x y) = (ringHomDef_71 f Q).evalEval (aux_decl_402 f x) (aux_decl_402 f y) := by
  exact (map_mapRingHom_evalEval (aux_decl_402 f) Q x y).symm

theorem eq_of_ring_hom_lem_137 (f : R →+* S) (Q : (AuxNs2295 p R)[X][Y]) :
    polyRingHomDef_3 (ringHomDef_71 f Q) = (polyRingHomDef_3 Q).map (mapRingHom f) := by
  have h : ((C : S[X] →+* S[X][Y]).comp C).comp f =
      (mapRingHom (mapRingHom f)).comp ((C : R[X] →+* R[X][Y]).comp C) := by
    ext a; simp
  have key := eq_of_ring_hom_lem_235 (p := p) (mapRingHom (mapRingHom f)) (ringHomDef_71 ((C : R[X] →+* R[X][Y]).comp C) Q)
    (aux_sym_8355 (C X)) (aux_sym_8355 Y)
  simp only [eq_of_ring_hom_lem_203, coe_mapRingHom, map_C, map_X] at key
  rw [polyRingHomDef_3, polyRingHomDef_3, eq_of_ring_hom_lem_92, h, ← eq_of_ring_hom_lem_92, ← key, eq_of_ring_hom_lem_40, coe_mapRingHom]

variable [Algebra R S]

omit [Fact p.Prime] in
private theorem alg_hom_eq_of_poly_lem_3 (a b : S) (P : R[X][Y]) :
    aevalAeval a b P = (P.map (mapRingHom (algebraMap R S))).evalEval a b := by
  rw [← eval₂_eval₂RingHom_apply]
  change ((aevalAeval a b).toRingHom : R[X][Y] →+* S) P = eval₂RingHom (eval₂RingHom (algebraMap R S) a) b P
  congr 1
  ext <;> simp

theorem alg_hom_lem_64 (Q : (AuxNs2295 p R)[X][Y]) (x y : AuxNs2295 p S) :
    wittRingHomCoeffDef ((ringHomDef_71 (algebraMap R S) Q).evalEval x y) =
      aevalAeval (wittRingHomCoeffDef x) (wittRingHomCoeffDef y) (aux_decl_642 Q) := by
  rw [alg_hom_eq_of_poly_lem_3, ← eq_of_ring_hom_lem_374, aux_decl_642, map_mapRingHom_evalEval]

theorem alg_hom_eq_lem_289 (Q : (AuxNs2295 p R)[X][Y]) (x y : S) :
    coeffDef_43 ((ringHomDef_71 (algebraMap R S) Q).evalEval (aux_sym_8355 x) (aux_sym_8355 y)) = aevalAeval x y (polyRingHomDef_3 Q) := by
  have h : ((aevalAeval x y).toRingHom : R[X][Y] →+* S).comp ((C : R[X] →+* R[X][Y]).comp C) = algebraMap R S := by
    ext a; simp
  have key := eq_of_ring_hom_lem_235 (p := p) ((aevalAeval x y).toRingHom : R[X][Y] →+* S)
    (ringHomDef_71 ((C : R[X] →+* R[X][Y]).comp C) Q) (aux_sym_8355 (C X)) (aux_sym_8355 Y)
  have hx : ((aevalAeval x y).toRingHom : R[X][Y] →+* S) (C X) = x := by simp
  have hy : ((aevalAeval x y).toRingHom : R[X][Y] →+* S) Y = y := by simp
  rw [eq_of_ring_hom_lem_203, eq_of_ring_hom_lem_203, hx, hy] at key
  rw [polyRingHomDef_3, ← h, ← eq_of_ring_hom_lem_92, ← key, eq_of_ring_hom_lem_40]
  rfl

theorem alg_hom_eq_lem_383 [CharP S p] (Q : (AuxNs2295 p R)[X][Y]) (x : S) (y : AuxNs2295 p S) :
    coeffDef_43 ((ringHomDef_71 (algebraMap R S) Q).evalEval (aux_sym_8355 x) y) = aevalAeval x (wittRingHomCoeffDef y) (polyRingHomDef_3 Q) +
      aevalAeval x (wittRingHomCoeffDef y) (derivative (aux_decl_642 Q)) ^ p * coeffDef_43 y := by
  conv_lhs => rw [← aux_eq_lem_13410 y, ← map_evalRingHom_eval, eval_eq_lem_126, aux_eq_lem_5152,
    map_evalRingHom_eval, derivative_map, map_evalRingHom_eval, ← eq_of_ring_hom_lem_382,
    alg_hom_eq_lem_289, alg_hom_lem_64]
  simp only [aux_eq_lem_15928, aux_eq_lem_3447]

end aux_sym_5167.aux_sym_3096
