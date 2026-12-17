module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe27
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly50
public import Proofs.NumberField.NumberFieldPolyCoeffLe
public import Proofs.NumberField.NumberFieldPolyFinsetMem
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLt

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} {C : AuxNs3311 la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}

private theorem le_of_poly_lem_104 {H : ℕ → ℕ} (hH : aux_sym_8606 H) {i : ℕ} {A : s.σ.Γ} {N : X.F[X][Y]} {u : X.K}
    (hE : (auxDef_6454 X.F J).aux_sym_3472.size (C.G A) ≤ H^[i] b) (hN : C.AuxNs1638 A N u)
    (hu : C.auxDef_11353 J A (H^[i] b) u) : (auxDef_6454 X.F J).aux_sym_3472.size N ≤ H^[i + 60] b := by
  have aux_sym_8921 : N.degree < (C.G A).natDegree := by
    rw [(C.aux_sym_4741 A).poly_eq_lem_2 s.σ.two_le]
    exact hN.degree_lt
  have hu' : AuxNs4991 X.F J (C.aux_sym_10431 A) (C.aux_sym_2797 A) (H^[i] b)
      (aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) N) := by
    rw [hN.eq]
    exact hu
  exact AuxNs2547.le_of_poly_lem_11 hH (C.aux_sym_4741 A).aux_lem_11925 hE aux_sym_8921 hu'

variable (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (h : C.AuxNs193 J b)
  {A B : s.σ.Γ} {P : AuxNs484 X.F} (hP : C.AuxNs3973 A B P)
include hG hs h

omit hs in
theorem AuxNs193.le_of_poly_lem_57 {N : X.F[X][Y]} {u : X.K} (hN : C.AuxNs1638 A N u) (hu : C.auxDef_11353 J A b u) :
    (auxDef_6454 X.F J).aux_sym_3472.size N ≤ aux_sym_1727 G b :=
  hG.aux_le_lem_498 (n := 0 + 60) (by norm_num) (le_of_poly_lem_104 hG (i := 0) (h.aux_sym_4716 A) hN hu)

include hP

omit hs in
theorem AuxNs193.aux_le_lem_1043 : (auxDef_6454 X.F J).aux_sym_3472.size P.num ≤ aux_sym_1727^[2] G b := by
  have hH := hG.aux_sym_9103 1
  have h1 : C.auxDef_11353 J A ((aux_sym_1727^[1] G)^[1] b) (C.aux_sym_382 A) := h.aux_sym_382 hG A A
  have h0 : C.auxDef_11353 J A ((aux_sym_1727^[1] G)^[1] b) (C.auxDef_13943 A B 1) := (h.ratio A B 1).mono (hH.aux_sym_224 1 le_rfl)
  have hE : (auxDef_6454 X.F J).aux_sym_3472.size (C.G A) ≤ (aux_sym_1727^[1] G)^[2] b := hH.aux_sym_224 2 (h.aux_sym_4716 A)
  exact hG.aux_le_lem_2422 (k := 1) (n := 2 + 60) (by norm_num)
    (le_of_poly_lem_104 hH hE hP.num (AuxNs4991.mul hH h0 h1))

omit hs in
theorem AuxNs193.aux_le_lem_7298 : (auxDef_6454 X.F J).aux_sym_3472.size P.den ≤ aux_sym_1727^[2] G b := by
  have hH := hG.aux_sym_9103 1
  have h1 : C.auxDef_11353 J A ((aux_sym_1727^[1] G)^[1] b) (C.aux_sym_382 A) := h.aux_sym_382 hG A A
  have h0 : C.auxDef_11353 J A ((aux_sym_1727^[1] G)^[1] b) (C.auxDef_13943 A B 0) := (h.ratio A B 0).mono (hH.aux_sym_224 1 le_rfl)
  have hE : (auxDef_6454 X.F J).aux_sym_3472.size (C.G A) ≤ (aux_sym_1727^[1] G)^[2] b := hH.aux_sym_224 2 (h.aux_sym_4716 A)
  exact hG.aux_le_lem_2422 (k := 1) (n := 2 + 60) (by norm_num)
    (le_of_poly_lem_104 hH hE hP.den (AuxNs4991.mul hH h0 h1))

theorem AuxNs193.aux_le_lem_356 : (auxDef_6454 X.F J).aux_decl_80.size P.n ≤ aux_sym_1727 G b := by
  rw [hP.n_eq]
  have hpd : s.σ.auxDef_1669 ≤ G^[0 + 3] b := hs.model.aux_le_lem_3215 (i := 0) hG
  have hE : (auxDef_6454 X.F J).aux_sym_3472.size (C.G A) ≤ G^[3] b := hG.aux_sym_224 3 (h.aux_sym_4716 A)
  have hd : (auxDef_6454 X.F J).aux_decl_80.size (C.aux_sym_8326 A) ≤ G^[3 + 9] b := (auxDef_6454 X.F J).le_of_poly_lem_47 hG hpd hE
  have hk : s.auxDef_6500 ≤ G^[3 + 9] b := hG.up (hs.aux_le_lem_8758 (i := 0) hG) (by norm_num)
  exact hG.aux_le_lem_498 (n := 3 + 9 + 1) (by norm_num) ((auxDef_6454 X.F J).aux_decl_80.aux_sym_32 hG hd hk)

theorem AuxNs193.aux_le_lem_2678 : (auxDef_6454 X.F J).aux_sym_3472.size P.fld_2484 ≤ aux_sym_1727^[2] G b := by
  have hH := hG.aux_sym_9103 1
  have hn : (auxDef_6454 X.F J).aux_decl_80.size P.n ≤ (aux_sym_1727^[1] G)^[1] b := h.aux_le_lem_356 hG hs hP
  have hx : C.auxDef_11353 J A ((aux_sym_1727^[1] G)^[0 + 1] b) (C.aux_sym_10431 A) := AuxNs4991.left hH
  have ha := AuxNs4991.aeval hH hx hn
  have hpd : s.σ.auxDef_1669 ≤ (aux_sym_1727^[1] G)^[1] b :=
    hG.aux_le_lem_498 (n := 0 + 3) (by norm_num) (hs.model.aux_le_lem_3215 (i := 0) hG)
  have h1 : C.auxDef_11353 J A ((aux_sym_1727^[1] G)^[1] b) (C.aux_sym_382 A) := h.aux_sym_382 hG A A
  have hp := AuxNs4991.pow hH h1 hpd
  have hq := AuxNs4991.aux_decl_448 hH ha (hp.up hH (by norm_num))
  have hE : (auxDef_6454 X.F J).aux_sym_3472.size (C.G A) ≤ (aux_sym_1727^[1] G)^[1 + 5 + 1] b := hH.aux_sym_224 _ (h.aux_sym_4716 A)
  exact hG.aux_le_lem_2422 (k := 1) (n := 1 + 5 + 1 + 60) (by norm_num) (le_of_poly_lem_104 hH hE hP.polar hq)

theorem AuxNs193.aux_le_lem_6422 : (auxDef_6454 X.F J).aux_sym_3472.size P.χ ≤ aux_sym_1727^[3] G b := by
  rw [hP.eqn]
  have hH := hG.aux_sym_9103 2
  have h_step_13812 : aux_sym_1727 G b ≤ (aux_sym_1727^[2] G)^[1] b := hG.aux_le_lem_8421 (k := 1) le_rfl (by norm_num)
  have hpd : s.σ.auxDef_1669 ≤ (aux_sym_1727^[2] G)^[1] b :=
    (hG.aux_le_lem_498 (n := 0 + 3) (by norm_num) (hs.model.aux_le_lem_3215 (i := 0) hG)).trans h_step_13812
  have h0 : C.auxDef_11353 J A ((aux_sym_1727^[2] G)^[1] b) (C.auxDef_13943 A B 0) := (h.ratio A B 0).mono (hH.aux_sym_224 1 le_rfl)
  have h1 : C.auxDef_11353 J A ((aux_sym_1727^[2] G)^[1 + 1] b) (C.aux_sym_382 B) := (h.aux_sym_382 hG A B).mono (h_step_13812.trans (hH.up le_rfl (by norm_num)))
  have hu : C.auxDef_11353 J A ((aux_sym_1727^[2] G)^[1 + 1 + 1] b) (C.aux_sym_2205 A B) :=
    AuxNs4991.mul hH (AuxNs4991.pow hH h0 hpd) h1
  have hb : b ≤ (aux_sym_1727^[2] G)^[3] b := hH.aux_sym_224 3 le_rfl
  have hc := AuxNs193.aux_le_lem_9891 hG (hs.mono hb) (h.mono hb) (.inl A) hu (C.aux_lem_31316 A B).1
  exact hG.aux_le_lem_2422 (k := 2) (n := 3 + 1) (by norm_num) (hG.aux_le_lem_10429 (k := 2) le_rfl hc)

theorem AuxNs193.aux_le_lem_3355 : (auxDef_6454 X.F J).aux_decl_80.size (P.polyCoeffDef_32 ^ s.auxDef_6500) ≤ aux_sym_1727^[4] G b := by
  have hH := hG.aux_sym_9103 3
  have hχ : (auxDef_6454 X.F J).aux_sym_3472.size P.χ ≤ (aux_sym_1727^[3] G)^[1] b := h.aux_le_lem_6422 hG hs hP
  have hc0 : (auxDef_6454 X.F J).aux_decl_80.size (P.χ.coeff 0) ≤ (aux_sym_1727^[3] G)^[1 + 1] b :=
    (auxDef_6454 X.F J).aux_decl_80.aux_le_lem_10105 hH hχ 0
  have hc : (auxDef_6454 X.F J).size P.lcInv ≤ (aux_sym_1727^[3] G)^[1 + 1 + 1] b := by
    rw [hP.lcInv, AuxNs3311.coeffDef_39, aux_eq_lem_3499, ← hP.eqn]
    exact (auxDef_6454 X.F J).aux_le_lem_10105 hH hc0 _
  have hm : (auxDef_6454 X.F J).aux_decl_80.size P.polyCoeffDef_32 ≤ (aux_sym_1727^[3] G)^[3 + 1] b :=
    (auxDef_6454 X.F J).aux_decl_80.aux_sym_351 hH ((auxDef_6454 X.F J).aux_sym_7420 hH hc) (hc0.trans (hH.up le_rfl (by norm_num)))
  have hk : s.auxDef_6500 ≤ (aux_sym_1727^[3] G)^[3 + 1] b :=
    hH.up (i := 1) (hG.aux_le_lem_8421 (k := 1)
      (hG.aux_le_lem_498 (n := 0 + 5) (by norm_num) (hs.aux_le_lem_8758 (i := 0) hG)) (by norm_num)) (by norm_num)
  exact hG.aux_le_lem_2422 (k := 3) (n := 3 + 1 + 1) (by norm_num) ((auxDef_6454 X.F J).aux_decl_80.aux_sym_32 hH hm hk)

end AuxNs3311

end aux_sym_5167.aux_sym_3096
