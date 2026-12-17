module
public import Proofs.Polynomial.PolyRingHomPrime
public import Proofs.Polynomial.PolyRingHomPrimeMem

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_3096
open Polynomial AuxNs2295
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {T : Type} [CommRing T] [CharP T p] {Φ : AuxNs6441 T} {d : ℕ}

theorem aux_mem_lem_2382 {G num den : (AuxNs2295 p T)[X][Y]} (hG : (Φ.aux_decl_826 p).AuxNs2282 d G)
    (hnum : (Φ.aux_decl_826 p).AuxNs2282 d num) (hden : (Φ.aux_decl_826 p).AuxNs2282 d den) :
    aux_sym_3685 G num den ∈ (Φ.aux_sym_3472 d).F (3 * p * (d * (d + 1) ^ 2)) 1 := by
  have h_step_23599 : ∀ {Q : (AuxNs2295 p T)[X][Y]}, (Φ.aux_decl_826 p).AuxNs2282 d Q →
      aux_decl_642 Q ^ p ∈ (Φ.aux_sym_3472 d).F (p * (d * (d + 1) ^ 2)) 0 := fun h =>
    (Φ.aux_sym_3472 d).aux_mem_lem_26 ((Φ.aux_sym_3472 d).aux_lem_26 h.aux_decl_642.mem_of_poly_lem_30 p) le_rfl (by simp)
  have aux_sym_2511 : ∀ {Q : (AuxNs2295 p T)[X][Y]}, (Φ.aux_decl_826 p).AuxNs2282 d Q →
      derivative (aux_decl_642 Q) ^ p ∈ (Φ.aux_sym_3472 d).F (p * (d * (d + 1) ^ 2)) 0 := fun h =>
    (Φ.aux_sym_3472 d).aux_mem_lem_26 ((Φ.aux_sym_3472 d).aux_lem_26 (AuxNs6441.mem_of_poly_lem_3 h.aux_decl_642.mem_of_poly_lem_30) p) le_rfl
      (by simp)
  have h_step_45035 : ∀ {Q : (AuxNs2295 p T)[X][Y]}, (Φ.aux_decl_826 p).AuxNs2282 d Q →
      polyDef_15 G Q ∈ (Φ.aux_sym_3472 d).F (2 * p * (d * (d + 1) ^ 2)) 1 := fun h => by
    unfold polyDef_15
    refine sub_mem ?_ ?_
    · exact (Φ.aux_sym_3472 d).aux_mem_lem_26 ((Φ.aux_sym_3472 d).mul_mem (aux_sym_2511 hG) (AuxNs6441.aux_mem_lem_1347 h.mem_of_poly_lem_30))
        (le_of_eq (by ring)) le_rfl
    · exact (Φ.aux_sym_3472 d).aux_mem_lem_26 ((Φ.aux_sym_3472 d).mul_mem (aux_sym_2511 h) (AuxNs6441.aux_mem_lem_1347 hG.mem_of_poly_lem_30))
        (le_of_eq (by ring)) le_rfl
  unfold aux_sym_3685
  refine sub_mem ?_ ?_
  · exact (Φ.aux_sym_3472 d).aux_mem_lem_26 ((Φ.aux_sym_3472 d).mul_mem (h_step_45035 hnum) (h_step_23599 hden)) (le_of_eq (by ring)) le_rfl
  · exact (Φ.aux_sym_3472 d).aux_mem_lem_26 ((Φ.aux_sym_3472 d).mul_mem (h_step_45035 hden) (h_step_23599 hnum)) (le_of_eq (by ring)) le_rfl

structure AuxNs580.AuxNs2282 (D : AuxNs580 p T) (Φ : AuxNs6441 T) (d : ℕ) : Prop where
  G : (Φ.aux_decl_826 p).AuxNs2282 d D.G
  num : (Φ.aux_decl_826 p).AuxNs2282 d D.num
  den : (Φ.aux_decl_826 p).AuxNs2282 d D.den
  n : Φ.AuxNs2282 d (C D.n)
  m : Φ.AuxNs2282 d (C D.m)
  a : Φ.AuxNs2282 d (C D.a)
  U : Φ.AuxNs2282 d D.U

theorem AuxNs580.aux_sym_1144 {D : AuxNs580 p T} (hD : D.AuxNs2282 Φ d) (hG : D.G.Monic) (hm : D.m.Monic) {c : ℤ}
    {B : T[X][Y]} (hB : B ∈ (Φ.aux_sym_3472 d).F c 0) (r : ℕ) :
    D.aux_sym_42 B r ∈ Φ.F (c + 10 * p * (d * (d + 1) ^ 2)) 1 := by
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have h_step_27763 : ((2 * p - r : ℕ) : ℤ) ≤ 2 * p := by omega
  have h_step_44704 := hD.G.aux_decl_642
  have hC : (C (D.a ^ (3 * p) * D.n ^ (2 * p - r)) : T[X][Y]) = C D.a ^ (3 * p) * C D.n ^ (2 * p - r) := by
    rw [map_mul, map_pow, map_pow]
  have hM : D.aux_sym_4433 B r * derivative (aux_decl_642 D.G) ∈ (Φ.aux_sym_3472 d).F (c + 10 * p * (d * (d + 1) ^ 2)) 1 := by
    have h := (Φ.aux_sym_3472 d).mul_mem ((Φ.aux_sym_3472 d).mul_mem ((Φ.aux_sym_3472 d).mul_mem
      ((Φ.aux_sym_3472 d).mul_mem hB (aux_mem_lem_2382 hD.G hD.num hD.den)) ((Φ.aux_sym_3472 d).aux_lem_26 hD.U.mem_of_poly_lem_30 p))
      ((Φ.aux_sym_3472 d).mul_mem ((Φ.aux_sym_3472 d).aux_lem_26 hD.a.mem_of_poly_lem_30 (3 * p))
        ((Φ.aux_sym_3472 d).aux_lem_26 hD.n.mem_of_poly_lem_30 (2 * p - r)))) (AuxNs6441.mem_of_poly_lem_3 h_step_44704.mem_of_poly_lem_30)
    rw [AuxNs580.aux_sym_4433, hC]
    refine (Φ.aux_sym_3472 d).aux_mem_lem_26 h ?_ (by simp)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h_step_27763 hD0, mul_le_mul_of_nonneg_right hp hD0]
  have h_step_1963 := h_step_44704.mem_of_poly_lem (poly_lem_53 hG) hM
  have h_step_36023 := (Φ.polyCoeffDef_37 d).coeff_mem_of_poly_lem_7 h_step_1963 ((aux_decl_642 D.G).natDegree - 1)
  obtain ⟨-, aux_sym_2239⟩ := hD.m
  have aux_sym_1617 : D.m ∈ (Φ.polyCoeffDef_37 d).F (d * D.m.natDegree) 0 :=
    Φ.poly_mem_of_coeff_lem d hm fun i _ => by simpa using (aux_sym_2239 0).2 i
  have hmp : D.m ^ p ∈ (Φ.polyCoeffDef_37 d).F (d * (D.m ^ p).natDegree) 0 := by
    rw [hm.natDegree_pow]
    exact (Φ.polyCoeffDef_37 d).aux_mem_lem_26 ((Φ.polyCoeffDef_37 d).aux_lem_26 aux_sym_1617 p) (le_of_eq (by push_cast; ring)) (by simp)
  exact Φ.coeff_mem_of_poly_lem_7 (Φ.mem_of_poly_lem_11 (hm.pow p) hmp h_step_36023) _

end aux_sym_5167.aux_sym_3096
