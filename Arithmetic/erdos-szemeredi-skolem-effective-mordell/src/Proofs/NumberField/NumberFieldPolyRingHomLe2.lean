module
public import Proofs.NumberField.NumberFieldPolyLe3
public import Proofs.NumberField.NumberFieldPolyRingHomNeZero2
public import Proofs.NumberField.NumberFieldPoly5
public import Proofs.General.TraceDefs
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq15
public import Proofs.Polynomial.PolyFinsetCoeff5
import all Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq15

@[expose] public section

noncomputable section

open NumberField Polynomial
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : aux_sym_8606 G)
  {i b : ℕ}
include hG

theorem AuxNs3029.AuxNs5898.aux_le_lem_9150 {κ : Type} {L : AuxNs3029 κ F} (hL : L.AuxNs5898 (auxDef_6454 F J) (G^[i] b))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h_step_45126 : L.AuxNs1637 n m) {x y : K} (hxy : AuxNs2547 x y L.G)
    {η : Frame F K} (hη : η.T = L.aux_sym_271 x) {u : K} (hu : AuxNs4991 F J x y (G^[i] b) u)
    (hreg : η.AuxNs19 u) : (auxDef_6454 F J).aux_decl_80.size (η.polyTraceDef u) ≤ G^[i + 120] b := by
  obtain ⟨P, Q, hP, hQ, h_step_17208, hPQ⟩ := hu
  have h_step_22317 : n ≤ G^[i] b := by
    rw [← h_step_45126.fld_362.poly_eq_lem_2]
    exact (auxDef_6454 F J).aux_decl_80.poly_le_lem_3 hG hL.aux_sym_4716
  have h_step_15801 : m ≤ G^[i] b := by
    rw [← h_step_45126.fld_672.poly_eq_lem_2]
    exact (auxDef_6454 F J).poly_le_lem_3 hG hL.poly
  obtain ⟨U, D, hU, hD, hdvd, hD0⟩ := (auxDef_6454 F J).aux_ne_zero_lem_630 hG hn hm h_step_45126.fld_362 h_step_45126.fld_672 h_step_45126.unit
    h_step_22317 h_step_15801 hL.aux_sym_4716 hQ hL.poly hL.centre hL.radius hL.aux_sym_8676
  have hxy' : AuxNs2547 x y (L.G.map (mapRingHom (RingHom.id F))) := by simpa using hxy
  have h_step_4788 : aevalAeval x y (Q.map (mapRingHom (RingHom.id F))) ≠ 0 := by simpa using h_step_17208
  have h_step_31870 : D ≠ 0 := by simpa using hD0 F K (RingHom.id F) x y hxy' h_step_4788
  have h_step_54591 : aevalAeval x y (U * Q) = aeval (L.aux_sym_271 x) D := by
    obtain ⟨W, hW⟩ := hdvd
    have h := congrArg (aevalAeval x y) hW
    rw [map_sub, map_mul, map_mul, hxy.aeval_eq_zero, zero_mul, aevalAeval_C, sub_eq_zero] at h
    rw [map_mul, h, AuxNs3029.aux_sym_271, AuxNs3029.aux_sym_4650, aeval_comp]
  have hmul : aeval η.T D * u = aevalAeval x y (P * U) := by
    rw [hη, ← h_step_54591, map_mul, map_mul, ← hPQ]
    ring
  have aux_sym_6778 := Frame.aeval_eq_of_poly_lem_8 hreg D
  rw [hmul, eq_of_poly_lem_296 h_step_45126 hn hm hxy _ hη] at aux_sym_6778
  have h_step_36880 : (auxDef_6454 F J).aux_sym_3472.size (P * U) ≤ G^[i + 51] b :=
    (auxDef_6454 F J).aux_sym_3472.aux_sym_351 hG (hG.up hP (by omega)) hU
  have hT : (auxDef_6454 F J).aux_decl_80.size (polyDef_28 n m L.G L.π (P * U)) ≤ G^[i + 77] b :=
    (auxDef_6454 F J).le_of_poly_lem_52 hG (hG.up h_step_22317 (by omega)) (hG.up h_step_15801 (by omega))
      (hG.up hL.aux_sym_4716 (by omega)) (hG.up hL.poly (by omega)) h_step_36880
  have aux_sym_8385 : (auxDef_6454 F J).aux_decl_80.size (C L.ρ * X + C L.b) ≤ G^[i + 3] b :=
    (auxDef_6454 F J).aux_decl_80.aux_sym_266 hG
      ((auxDef_6454 F J).aux_decl_80.aux_sym_351 hG (hG.up ((auxDef_6454 F J).aux_sym_7420 hG hL.radius) (by omega))
        ((auxDef_6454 F J).aux_le_lem_6656 hG))
      (hG.up ((auxDef_6454 F J).aux_sym_7420 hG hL.centre) (by omega))
  have hcomp : (auxDef_6454 F J).aux_decl_80.size ((polyDef_28 n m L.G L.π (P * U)).comp (C L.ρ * X + C L.b)) ≤
      G^[i + 81] b :=
    (auxDef_6454 F J).aux_lem_23831 hG hT (hG.up aux_sym_8385 (by omega))
  exact hG.up (le_of_poly_lem_55 hG h_step_31870 (by rw [mul_comm]; exact aux_sym_6778.symm) hcomp
    (hG.up hD (by omega))) (by omega)

end aux_sym_5167.aux_sym_3096
