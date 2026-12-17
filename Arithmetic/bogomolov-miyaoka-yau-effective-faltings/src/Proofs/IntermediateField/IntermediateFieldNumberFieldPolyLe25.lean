module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe17
public import Proofs.NumberField.NumberFieldPolyLe3
public import Proofs.Polynomial.PolyTraceRingHom4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq13

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} {C : AuxNs3311 la X e} {J : ℝ} {G : ℕ → ℕ} {b : ℕ}
  (hG : aux_sym_8606 G) (hs : s.AuxNs5898 b) (h : C.AuxNs193 J b)
  {A B : s.σ.Γ} {P : AuxNs484 X.F} (hP : C.AuxNs3973 A B P)
include hG hs h

theorem AuxNs193.aux_le_lem_10501 {f : auxDef_13761 s.σ.g → X.K} {t : AuxNs1848 s X.F} (ht : C.AuxNs1843 f t)
    (hf : ∀ a, X.AuxNs5980 J e (la s.σ.aux_decl_918) a.1.1 b (f a)) (A : s.σ.Γ) (a : auxDef_13761 s.σ.g) :
    (auxDef_6454 X.F J).aux_sym_3472.size (t.aux_sym_1845 A (s.basis a) %ₘ t.aux_sym_4716 A) ≤ aux_sym_1727^[4] G b := by
  rw [ht.aux_sym_4716 A]
  set N := t.aux_sym_1845 A (s.basis a)
  have hu : aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) N = (C.aux_sym_288 (.inl A)).triv a.1.1 (f a) := by
    have h1 := ht.aux_sym_1845 A a
    obtain ⟨-, hinv⟩ := C.aux_ne_zero_lem_1107 (.inl A)
    change _ = f a * (C.aux_sym_382 A ^ s.σ.auxDef_1669 * aux_sym_1376 X.F (C.aux_sym_10431 A) X.x) ^ a.1.1
    change aux_sym_1376 X.F (C.aux_sym_10431 A) X.x * aux_sym_1376 X.F X.x (C.aux_sym_10431 A) = 1 at hinv
    calc aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) N
        = aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) N *
            (aux_sym_1376 X.F (C.aux_sym_10431 A) X.x * aux_sym_1376 X.F X.x (C.aux_sym_10431 A)) ^ a.1.1 := by
          rw [hinv, one_pow, mul_one]
      _ = (aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) N * aux_sym_1376 X.F X.x (C.aux_sym_10431 A) ^ a.1.1) *
            aux_sym_1376 X.F (C.aux_sym_10431 A) X.x ^ a.1.1 := by ring
      _ = f a * C.aux_sym_382 A ^ (a.1.1 * s.σ.auxDef_1669) * aux_sym_1376 X.F (C.aux_sym_10431 A) X.x ^ a.1.1 := by rw [h1]
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm s.σ.auxDef_1669]; ring
  have hk : a.1.1 ≤ G^[5] b := aux_le_lem_1310 hG (i := 0) hs.model.aux_sym_2928 a.1
  have h_step_53896 : b ≤ G^[5] b := hG.aux_sym_582 5 b
  have aux_sym_8846 := AuxNs193.triv hG (hs.mono h_step_53896) (h.mono h_step_53896) A (.inl A) hk ((hf a).mono h_step_53896)
  have hH := hG.aux_sym_9103 3
  have h5 : G^[5] b ≤ aux_sym_1727^[3] G b := hG.aux_le_lem_8421 (k := 1) (hG.aux_le_lem_498 (n := 5) (by norm_num) le_rfl) (by norm_num)
  have hmono : aux_sym_1727^[3] G (G^[5] b) ≤ (aux_sym_1727^[3] G)^[2] b := by
    exact hH.1 h5
  have h_step_41736 : C.auxDef_11353 J A ((aux_sym_1727^[3] G)^[2] b) (aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) N) := by
    rw [hu]
    exact aux_sym_8846.mono hmono
  have h_step_23599 := AuxNs193.le_of_poly_lem_57 hG (h.mono (hH.aux_sym_582 2 b)) (C.of_poly_lem_186 A N) h_step_41736
  exact hG.aux_le_lem_2422 (n := 3) (by norm_num) (hG.aux_le_lem_10429 (k := 1) (by norm_num) h_step_23599)

include hP

theorem AuxNs193.aux_le_lem_6264 : (auxDef_6454 X.F J).aux_sym_3472.size P.fld_918 ≤ aux_sym_1727^[5] G b := by
  have hH := hG.aux_sym_9103 4
  have hn : (auxDef_6454 X.F J).aux_decl_80.size P.n ≤ (aux_sym_1727^[4] G)^[1] b :=
    hG.aux_le_lem_8421 (k := 1) (AuxNs193.aux_le_lem_356 hG hs h hP) (by norm_num)
  have hpn : (auxDef_6454 X.F J).aux_decl_80.size (P.polyCoeffDef_32 ^ s.auxDef_6500) ≤ (aux_sym_1727^[4] G)^[1] b :=
    AuxNs193.aux_le_lem_3355 hG hs h hP
  have hden : (auxDef_6454 X.F J).aux_sym_3472.size P.den ≤ (aux_sym_1727^[4] G)^[1] b :=
    hG.aux_le_lem_8421 (k := 2) (AuxNs193.aux_le_lem_7298 hG h hP) (by norm_num)
  have hnum : (auxDef_6454 X.F J).aux_sym_3472.size P.num ≤ (aux_sym_1727^[4] G)^[1] b :=
    hG.aux_le_lem_8421 (k := 2) (AuxNs193.aux_le_lem_1043 hG h hP) (by norm_num)
  have hE : (auxDef_6454 X.F J).aux_sym_3472.size (C.G A) ≤ (aux_sym_1727^[4] G)^[1] b := hG.aux_le_lem_1728 4 (h.aux_sym_4716 A)
  have hW := (auxDef_6454 X.F J).aux_le_lem_3561 hH hE hden hnum
  have hp := (auxDef_6454 X.F J).aux_decl_80.aux_sym_351 hH hn hpn
  have hx : AuxNs4991 X.F J (C.aux_sym_10431 A) (C.aux_sym_2797 A) ((aux_sym_1727^[4] G)^[1 + 1] b) (C.aux_sym_10431 A) :=
    AuxNs4991.left hH
  have ha := AuxNs4991.aeval hH hx hp
  have hw : AuxNs4991 X.F J (C.aux_sym_10431 A) (C.aux_sym_2797 A) ((aux_sym_1727^[4] G)^[1 + 20] b)
      (aevalAeval (C.aux_sym_10431 A) (C.aux_sym_2797 A) (aux_decl_533 (C.G A) P.den P.num)) :=
    AuxNs4991.eval hW
  have hd := AuxNs4991.aux_decl_448 hH (AuxNs4991.up hH ha (by norm_num : 1 + 1 + 5 ≤ 1 + 20)) hw
  have h_step_23599 := AuxNs193.le_of_poly_lem_57 hG (h.mono (hH.aux_sym_582 _ b)) hP.wronskian hd
  exact hG.aux_le_lem_2422 (n := 1 + 20 + 1 + 1) (by norm_num) (hG.aux_le_lem_10429 (k := 1) (by norm_num) h_step_23599)

theorem AuxNs193.le_of_poly_lem_134 (hm : (C.aux_sym_8730 A B).Monic) : (auxDef_6454 X.F J).aux_decl_80.size P.a ≤ aux_sym_1727^[5] G b := by
  have hH := hG.aux_sym_9103 4
  have h_step_16576 : (P.polyCoeffDef_32 ^ s.auxDef_6500).Monic := by
    rw [hP.aux_eq_lem_11981]
    exact hm.pow _
  have hn : (auxDef_6454 X.F J).aux_decl_80.size P.n ≤ (aux_sym_1727^[4] G)^[1] b :=
    hG.aux_le_lem_8421 (k := 1) (AuxNs193.aux_le_lem_356 hG hs h hP) (by norm_num)
  have hpn : (auxDef_6454 X.F J).aux_decl_80.size (P.polyCoeffDef_32 ^ s.auxDef_6500) ≤ (aux_sym_1727^[4] G)^[1] b :=
    AuxNs193.aux_le_lem_3355 hG hs h hP
  exact hG.aux_le_lem_2422 (n := 1 + 16) (by norm_num) (le_of_poly_lem_128 hH h_step_16576 hP.degree_lt hP.aux_sym_1393 hpn hn)

end AuxNs3311

end aux_sym_5167.aux_sym_3096
