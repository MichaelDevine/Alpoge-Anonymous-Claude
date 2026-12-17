module
public import Proofs.Polynomial.PolyRingHomAlgHom10
public import Proofs.Polynomial.PolyCoeffSum

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open Polynomial AuxNs2295
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [CommRing S]

def polyDef_15 (G Q : (AuxNs2295 p R)[X][Y]) : R[X][Y] :=
  derivative (aux_decl_642 G) ^ p * polyRingHomDef_3 Q - derivative (aux_decl_642 Q) ^ p * polyRingHomDef_3 G

def aux_sym_3685 (G num den : (AuxNs2295 p R)[X][Y]) : R[X][Y] :=
  polyDef_15 G num * aux_decl_642 den ^ p - polyDef_15 G den * aux_decl_642 num ^ p

variable (p R) in
structure AuxNs580 where
  G : (AuxNs2295 p R)[X][Y]
  num : (AuxNs2295 p R)[X][Y]
  den : (AuxNs2295 p R)[X][Y]
  n : R[X]
  m : R[X]
  a : R[X]
  U : R[X][Y]

namespace AuxNs580

def aux_decl_402 (D : AuxNs580 p R) (f : R →+* S) : AuxNs580 p S where
  G := ringHomDef_71 f D.G
  num := ringHomDef_71 f D.num
  den := ringHomDef_71 f D.den
  n := D.n.map f
  m := D.m.map f
  a := D.a.map f
  U := D.U.map (mapRingHom f)

def aux_sym_4433 (D : AuxNs580 p R) (B : R[X][Y]) (r : ℕ) : R[X][Y] :=
  B * aux_sym_3685 D.G D.num D.den * D.U ^ p * C (D.a ^ (3 * p) * D.n ^ (2 * p - r))

def aux_sym_42 (D : AuxNs580 p R) (B : R[X][Y]) (r : ℕ) : R :=
  (((D.aux_sym_4433 B r * derivative (aux_decl_642 D.G)) %ₘ aux_decl_642 D.G).coeff ((aux_decl_642 D.G).natDegree - 1) %ₘ
    D.m ^ p).coeff ((D.m ^ p).natDegree - 1)

end AuxNs580

theorem eq_of_ring_hom_lem_425 (f : R →+* S) (G Q : (AuxNs2295 p R)[X][Y]) :
    polyDef_15 (ringHomDef_71 f G) (ringHomDef_71 f Q) = (polyDef_15 G Q).map (mapRingHom f) := by
  simp only [polyDef_15, eq_of_ring_hom_lem_374, eq_of_ring_hom_lem_137, derivative_map, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_sub]

theorem eq_of_ring_hom_lem_396 (f : R →+* S) (G num den : (AuxNs2295 p R)[X][Y]) :
    aux_sym_3685 (ringHomDef_71 f G) (ringHomDef_71 f num) (ringHomDef_71 f den) = (aux_sym_3685 G num den).map (mapRingHom f) := by
  simp only [aux_sym_3685, eq_of_ring_hom_lem_425, eq_of_ring_hom_lem_374, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub]

theorem AuxNs580.eq_of_ring_hom_lem_333 [Nontrivial S] (D : AuxNs580 p R) (hG : D.G.Monic) (hm : D.m.Monic) (f : R →+* S)
    (B : R[X][Y]) (r : ℕ) : f (D.aux_sym_42 B r) = (D.aux_decl_402 f).aux_sym_42 (B.map (mapRingHom f)) r := by
  have hnum : (D.aux_decl_402 f).aux_sym_4433 (B.map (mapRingHom f)) r = (D.aux_sym_4433 B r).map (mapRingHom f) := by
    simp only [AuxNs580.aux_sym_4433, AuxNs580.aux_decl_402, eq_of_ring_hom_lem_396, Polynomial.map_mul, Polynomial.map_pow,
      map_C, coe_mapRingHom]
  have h_step_44704 : aux_decl_642 (D.aux_decl_402 f).G = (aux_decl_642 D.G).map (mapRingHom f) := eq_of_ring_hom_lem_374 f D.G
  have h_step_40784 : (aux_decl_642 D.G).Monic := poly_lem_53 hG
  have hmp : (D.m ^ p).Monic := hm.pow p
  simp only [AuxNs580.aux_sym_42, hnum, h_step_44704, derivative_map, ← Polynomial.map_mul,
    ← Polynomial.map_modByMonic _ h_step_40784, coeff_map, h_step_40784.natDegree_map]
  simp only [AuxNs580.aux_decl_402, ← Polynomial.map_pow, coe_mapRingHom, ← Polynomial.map_modByMonic _ hmp, coeff_map,
    hmp.natDegree_map]

end aux_sym_5167.aux_sym_3096
