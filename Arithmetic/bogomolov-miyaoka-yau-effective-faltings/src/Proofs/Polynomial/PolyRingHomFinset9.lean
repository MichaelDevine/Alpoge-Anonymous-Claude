module
public import Proofs.Polynomial.PolyLe2
public import Proofs.MvPolynomial.MvpolyPolyIdeal29
public import Proofs.Polynomial.PolyRingHomSubringEq

@[expose] public section

noncomputable section

open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

private theorem of_poly_lem_299 {T : Type} [CommRing T] {n : ℕ} {q : T[X]} (h : AuxNs5820 n q) (e : ℕ) :
    AuxNs5820 (n * e) (q ^ e) := by
  refine ⟨?_, ?_⟩
  · rw [mul_comm, coeff_pow_of_natDegree_le h.2, h.1, one_pow]
  · exact natDegree_pow_le.trans ((Nat.mul_le_mul_left e h.2).trans_eq (mul_comm e n))

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : AuxStruct2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {s : AuxNs1294}
include hG

theorem AuxNs3129.aux_lem_19223 (h : AuxNs3129 ν (G^[i + 60] b) π ρ) (hs : s.AuxNs5898 (G^[i] b)) {u : AuxNs1848 s R}
    (hu : u.AuxNs5898 ν (G^[i] b)) {P : AuxNs484 R} (hP : P.AuxNs5898 ν (G^[i] b)) {c c' : s.σ.Γ} {e : ℕ}
    (he : e ≤ G^[i] b) (H : (P.ringHomDef_94 ρ).AuxNs5487 (u.ringHomDef_94 ρ) c c' e) :
    (P.ringHomDef_94 π).AuxNs5487 (u.ringHomDef_94 π) c c' e := by
  have hpd : s.σ.auxDef_1669 ≤ G^[i + 3] b := hs.model.aux_le_lem_3215 hG
  have hE (d : s.σ.Γ) : ν.aux_sym_3472.size (u.aux_sym_4716 d) ≤ G^[i + 10] b := hu.aux_le_lem_1197 hG hs d
  have hN (t : s.σ.aux_sym_4509) : ν.aux_sym_3472.size (u.aux_sym_1845 c t) ≤ G^[i + 10] b := hu.aux_le_lem_2444 hG hs c t
  have hnorm : ν.aux_decl_80.size P.polyCoeffDef_32 ≤ G^[i + 2] b := hP.aux_le_lem_363 hG
  have hm : (u.aux_sym_4716 c).Monic := AuxNs38.poly_lem_7 u.core c
  have h_step_12015 {T : Type} [CommRing T] (f : R →+* T) :
      (u.ringHomDef_94 f).aux_sym_4716 = fun d => (u.aux_sym_4716 d).map (mapRingHom f) :=
    funext (AuxNs1848.aux_eq_lem_865 u f)
  have h_step_48168 {T : Type} [CommRing T] (f : R →+* T) :
      (u.ringHomDef_94 f).aux_sym_1845 c = fun t => (u.aux_sym_1845 c t).map (mapRingHom f) :=
    funext (AuxNs1848.aux_eq_lem_6479 u f c)
  have hD {x : R[X][Y]} (hx : ν.aux_sym_3472.size x ≤ G^[i + 40] b)
      (hd : (u.aux_sym_4716 c).map (mapRingHom ρ) ∣ x.map (mapRingHom ρ)) :
      (u.aux_sym_4716 c).map (mapRingHom π) ∣ x.map (mapRingHom π) :=
    (h.aux_decl_44 hG (i := i + 50) (by omega)).of_poly_lem_42 hG (i := i + 40) hm (hG.up (hE c) (by omega)) hx hd
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j => ?_, ?_, ?_, ?_⟩
  ·
    have hx : ν.aux_sym_3472.size (u.aux_sym_1845 c (s.σ.s c' 1) * P.den - u.aux_sym_1845 c (s.σ.s c' 0) * P.num) ≤
        G^[i + 12] b :=
      ν.aux_sym_3472.aux_lem_490 hG (ν.aux_sym_3472.aux_sym_351 hG (hN _) (hG.up hP.den (by omega)))
        (ν.aux_sym_3472.aux_sym_351 hG (hN _) (hG.up hP.num (by omega)))
    have h1 := H.fraction
    rw [h_step_12015, h_step_48168] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [AuxNs484.ringHomDef_94] using h1)
    rw [h_step_12015, h_step_48168]
    simpa [AuxNs484.ringHomDef_94] using h2
  ·
    have h2 := (h.aux_decl_44 hG (i := i + 3) (by omega)).of_poly_lem_214 hG hP.fld_1584 hP.poly
      (by simpa [AuxNs484.ringHomDef_94] using H.nonzero)
    simpa [AuxNs484.ringHomDef_94] using h2
  ·
    have aux_sym_2511 : ν.aux_sym_3472.size (derivative (u.aux_sym_4716 c)) ≤ G^[i + 14] b := ν.aux_decl_80.aux_sym_3250 hG (hE c)
    have hx : ν.aux_sym_3472.size (derivative (u.aux_sym_4716 c) ^ s.σ.auxDef_1669 * P.fld_2484 - C P.n) ≤
        G^[i + 17] b :=
      ν.aux_sym_3472.aux_lem_490 hG (ν.aux_sym_3472.aux_sym_351 hG (ν.aux_sym_3472.aux_sym_32 hG aux_sym_2511 (hG.up hpd (by omega)))
        (hG.up hP.fld_2484 (by omega))) (ν.aux_decl_80.aux_sym_7420 hG (hG.up hP.poly (by omega)))
    have h1 := H.polar
    rw [h_step_12015] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [AuxNs484.ringHomDef_94, derivative_map] using h1)
    rw [h_step_12015]
    simpa [AuxNs484.ringHomDef_94, derivative_map] using h2
  ·
    have hw : ν.aux_sym_3472.size (aux_decl_533 (u.aux_sym_4716 c) P.den P.num) ≤ G^[i + 30] b :=
      ν.aux_le_lem_3561 hG (hE c) (hG.up hP.den (by omega)) (hG.up hP.num (by omega))
    have hp : ν.aux_decl_80.size (P.n * P.polyCoeffDef_32 ^ e) ≤ G^[i + 4] b :=
      ν.aux_decl_80.aux_sym_351 hG (hG.up hP.poly (by omega)) (ν.aux_decl_80.aux_sym_32 hG hnorm (hG.up he (by omega)))
    have hx : ν.aux_sym_3472.size (aux_decl_533 (u.aux_sym_4716 c) P.den P.num * P.fld_918 -
        C (P.n * P.polyCoeffDef_32 ^ e)) ≤ G^[i + 32] b :=
      ν.aux_sym_3472.aux_lem_490 hG (ν.aux_sym_3472.aux_sym_351 hG hw (hG.up hP.fld_918 (by omega)))
        (ν.aux_decl_80.aux_sym_7420 hG (hG.up hp (by omega)))
    have h1 := H.wronskian
    rw [h_step_12015, AuxNs484.eq_of_ring_hom_lem_337] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [AuxNs484.ringHomDef_94, of_poly_ring_hom_lem_12] using h1)
    rw [h_step_12015, AuxNs484.eq_of_ring_hom_lem_337]
    simpa [AuxNs484.ringHomDef_94, of_poly_ring_hom_lem_12] using h2
  ·
    have h2 := ((h.aux_decl_44 hG (i := i + 3) (by omega)).aux_decl_80 hG (i := i + 2)).of_poly_lem_288 hG (i := i) hP.eqn
      (by simpa [AuxNs484.ringHomDef_94] using H.fld_2830)
    simpa [AuxNs484.ringHomDef_94] using h2
  ·
    have h2 := (h.aux_decl_44 hG (i := i + 2) (by omega)).poly_le_lem_3 hG (i := i + 1) (ν.aux_decl_80.aux_le_lem_10105 hG hP.eqn j)
      (by simpa [AuxNs484.ringHomDef_94, coeff_map] using H.poly_coeff_fld j)
    simpa [AuxNs484.ringHomDef_94, coeff_map] using h2
  ·
    have aux_sym_10215 : ν.aux_sym_3472.size (s.σ.polyDef_147 u.aux_sym_4716 (u.aux_sym_1845 c) c') ≤ G^[i + 24] b :=
      (hs.model.mono (hG.aux_sym_3857 (by omega) le_rfl)).le_of_poly_lem_80 hG hE hN c'
    have hx : ν.aux_sym_3472.size (∑ j ∈ Finset.range (s.σ.auxDef_1669 + 1), C (P.χ.coeff j) *
        (u.aux_sym_1845 c (s.σ.s c' 0) * s.σ.polyDef_147 u.aux_sym_4716 (u.aux_sym_1845 c) c') ^ j *
          u.aux_sym_1845 c (s.σ.s c 0) ^ (s.σ.auxDef_1669 * (s.σ.auxDef_1669 - j))) ≤ G^[i + 29] b := by
      refine ν.aux_sym_3472.aux_lem_504 hG (hG.finset_card_le_lem_3 (hG.up (hG.aux_le_lem_105 hpd) (by omega))) fun j hj => ?_
      have hj' : j ≤ G^[i + 25] b := hG.up (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj) |>.trans hpd) (by omega)
      have hk : s.σ.auxDef_1669 * (s.σ.auxDef_1669 - j) ≤ G^[i + 10] b :=
        hG.up ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (hG.aux_sym_351 hpd hpd)) (by omega)
      have hC : ν.aux_sym_3472.size (C (P.χ.coeff j)) ≤ G^[i + 26] b :=
        hG.up (ν.aux_decl_80.aux_sym_7420 hG (ν.aux_decl_80.aux_le_lem_10105 hG hP.eqn j)) (by omega)
      have h_step_38512 := ν.aux_sym_3472.aux_sym_32 hG (ν.aux_sym_3472.aux_sym_351 hG (hG.up (hN (s.σ.s c' 0)) (by omega)) aux_sym_10215) hj'
      have h_step_253 := ν.aux_sym_3472.aux_sym_32 hG (hN (s.σ.s c 0)) hk
      exact ν.aux_sym_3472.aux_sym_351 hG (ν.aux_sym_3472.aux_sym_351 hG hC h_step_38512) (hG.up h_step_253 (by omega))
    have h1 := H.eqn
    rw [h_step_12015, h_step_48168] at h1
    have h2 := hD (hG.up hx (by omega))
      (by simpa [AuxNs484.ringHomDef_94, Polynomial.map_sum, AuxNs38.of_poly_ring_hom_lem_34] using h1)
    rw [h_step_12015, h_step_48168]
    simpa [AuxNs484.ringHomDef_94, Polynomial.map_sum, AuxNs38.of_poly_ring_hom_lem_34] using h2
  ·
    have h1 := H.aux_sym_9797
    rw [AuxNs484.eq_of_ring_hom_lem_337] at h1
    rw [AuxNs484.eq_of_ring_hom_lem_337]
    exact (h.aux_decl_44 hG (i := i + 4) (by omega)).of_poly_lem_288 hG (i := i + 2) hnorm h1
  ·
    have h1 := H.aux_sym_1393
    have hmn := H.aux_sym_9797
    rw [AuxNs484.eq_of_ring_hom_lem_337] at h1 hmn
    have hn : s.σ.auxDef_1669 * s.σ.auxDef_1669 * e ≤ G^[i + 5] b :=
      hG.aux_sym_351 (hG.aux_sym_351 hpd hpd) (hG.up he (by omega))
    have hq : ν.aux_decl_80.size (P.polyCoeffDef_32 ^ e) ≤ G^[i + 5] b :=
      hG.up (ν.aux_decl_80.aux_sym_32 hG hnorm (hG.up he (by omega))) (by omega)
    have hr : ν.aux_decl_80.size (1 - P.a * P.n) ≤ G^[i + 5] b :=
      hG.up (ν.aux_decl_80.aux_lem_490 hG (ν.aux_decl_80.aux_sym_95 hG) (ν.aux_decl_80.aux_sym_351 hG hP.inverse hP.poly)) (by omega)
    have h2 := (h.aux_decl_44 hG (i := i + 19) (by omega)).of_poly_lem_168 hG (i := i + 5)
      (by rw [Polynomial.map_pow]; exact of_poly_lem_299 hmn e) hn hq hr
      (by simpa [AuxNs484.ringHomDef_94] using h1)
    rw [AuxNs484.eq_of_ring_hom_lem_337]
    simpa [AuxNs484.ringHomDef_94] using h2

end aux_sym_5167.aux_sym_3096
