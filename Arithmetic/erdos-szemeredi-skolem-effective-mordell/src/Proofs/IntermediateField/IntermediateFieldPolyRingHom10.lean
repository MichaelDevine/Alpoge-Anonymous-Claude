module
public import Proofs.WittVector.WittIntermediateFieldPoly
public import Proofs.IntermediateField.IntermediateFieldValuationPolyLe23
public import Proofs.Polynomial.PolyRingHomSubringEq
public import Proofs.IntermediateField.IntermediateFieldValuationPolyDefs6

@[expose] public section

noncomputable section

open aux_sym_4249 aux_sym_6463.V AuxNs4718 Polynomial IntermediateField Module aux_sym_5167.aux_sym_3096.AuxNs2295
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {s : AuxNs1294} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

def AuxNs484.ringHomDef_7 (P : AuxNs484 A) (b : AuxNs1848 s A) (c : s.σ.Γ) (e : ℕ) {T : Type} [CommRing T]
    (g : A →+* AuxNs2295 p T) : AuxNs580 p T where
  G := (b.aux_sym_4716 c).map (mapRingHom g)
  num := P.num.map (mapRingHom g)
  den := P.den.map (mapRingHom g)
  n := P.n.map (wittRingHomCoeffDef.comp g)
  m := (P.polyCoeffDef_32 ^ e).map (wittRingHomCoeffDef.comp g)
  a := P.a.map (wittRingHomCoeffDef.comp g)
  U := P.fld_918.map (mapRingHom (wittRingHomCoeffDef.comp g))

def AuxNs484.polyDef_16 (P : AuxNs484 A) (b : AuxNs1848 s A) (c : s.σ.Γ) (i j : auxDef_13761 s.σ.g) (m r : ℕ) :
    A[X][Y] :=
  (b.aux_sym_1845 c (s.basis i) %ₘ b.aux_sym_4716 c) ^ m * (b.aux_sym_1845 c (s.basis j) %ₘ b.aux_sym_4716 c) * P.fld_2484 ^ r

variable {b : AuxNs1848 s A} {P : AuxNs484 A} {c c' : s.σ.Γ} {e : ℕ} {x : AuxNs2342 p A}

private theorem eq_of_poly_lem_139 (x : AuxNs2342 p A) (Q : A[X][Y]) :
    aux_decl_642 (Q.map (mapRingHom x.auxDef_48)) = Q.map (mapRingHom x.aux_sym_269) := by
  rw [aux_decl_642, Polynomial.map_map, mapRingHom_comp, x.aux_eq_lem_15469]

namespace AuxNs4184

variable (C : AuxNs4184 b x) (c : s.σ.Γ)

private theorem aux_eq_lem_3797 : C.M.red (C.fld_1831.aux_sym_7565 c).x = (b.ringHomDef_94 x.aux_sym_269).aux_sym_6969 C.aux_sym_5632 c := by
  rw [C.fld_1831.aux_lem_3608, AuxNs4184.aux_eq_lem_2902, C.aux_sym_1131, C.aux_sym_4429]

private theorem aux_eq_lem_13322 : C.M.red (C.fld_1831.aux_sym_7565 c).y = (b.ringHomDef_94 x.aux_sym_269).auxDef_3203 C.aux_sym_5632 c := by
  rw [C.fld_1831.aux_lem_4860, AuxNs4184.aux_eq_lem_2902, C.aux_sym_1131, C.aux_sym_4429]

private theorem aux_eq_lem_8143 : aux_decl_642 (C.fld_1831.aux_sym_7565 c).G = (b.ringHomDef_94 x.aux_sym_269).aux_sym_4716 c := by
  rw [C.fld_1831.aux_eq_lem_13757, AuxNs38.aux_eq_lem_3664, AuxNs4184.aux_eq_lem_2902]

end AuxNs4184

private theorem AuxNs4184.aux_lem_23912 (C : AuxNs4184 b x) (c c' : s.σ.Γ) :
    IsUnit (aevalAeval (C.fld_1831.aux_sym_7565 c).x (C.fld_1831.aux_sym_7565 c).y ((b.ringHomDef_94 x.auxDef_48).aux_sym_1845 c (s.σ.s c' 0))) := by
  obtain ⟨κ, -, aux_sym_6589⟩ := C.fld_1831.aux_lem_6728 c
  have hu := C.fld_1831.aux_lem_33275 c'
  rw [show AuxNs38.auxDef_2959 (b.ringHomDef_94 x.auxDef_48).core C.M.coord C.z (c', 0) =
    aevalAeval C.M.coord C.z (AuxNs38.polyDef_198 (b.ringHomDef_94 x.auxDef_48).core (s.σ.s c' 0)) from rfl, aux_sym_6589] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem AuxNs484.AuxNs5487.aux_lem_32757 (h : P.AuxNs5487 b c c' e) (he : 0 < e) (C : AuxNs4184 b x) :
    (P.ringHomDef_7 b c e x.auxDef_48).AuxNs545 (C.fld_1831.aux_sym_7565 c) (C.fld_1831.aux_sym_7565 c') := by
  have hn : (P.ringHomDef_7 b c e x.auxDef_48).n = (P.ringHomDef_94 x.aux_sym_269).n := by
    show P.n.map (wittRingHomCoeffDef.comp x.auxDef_48) = P.n.map x.aux_sym_269
    rw [x.aux_eq_lem_15469]
  have hr := h.map x.aux_sym_269
  refine ⟨(AuxNs1848.aux_eq_lem_865 b _ c).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [C.aux_eq_lem_3797, C.aux_eq_lem_13322, C.aux_eq_lem_8143]
    exact (b.ringHomDef_94 x.aux_sym_269).aux_lem_24313 C.aux_sym_5632 c
  · set u := (C.fld_1831.aux_sym_7565 c).x
    set v := (C.fld_1831.aux_sym_7565 c).y
    obtain ⟨q, hq⟩ := (h.map x.auxDef_48).fraction
    have hz : aevalAeval u v ((b.ringHomDef_94 x.auxDef_48).aux_sym_4716 c) = 0 := (C.fld_1831.aux_sym_7565 c).aeval_eq_zero
    have e1 := congrArg (aevalAeval u v) hq
    rw [map_mul, hz, zero_mul, map_sub, map_mul, map_mul, sub_eq_zero] at e1
    have hx := C.fld_1831.aux_lem_8924 c c'
    refine (C.aux_lem_23912 c c').mul_left_cancel ?_
    show _ * (_ * aevalAeval u v (P.ringHomDef_94 x.auxDef_48).den) = _ * aevalAeval u v (P.ringHomDef_94 x.auxDef_48).num
    rw [← e1, ← mul_assoc, mul_comm (aevalAeval u v _) (C.fld_1831.aux_sym_7565 c').x]
    exact congrArg (· * _) hx
  · exact (h.aux_sym_9797.aux_decl_332.pow e).map _
  · rw [hn]
    exact hr.nonzero.aux_sym_356
  · simpa [AuxNs484.ringHomDef_7] using Polynomial.map_dvd (wittRingHomCoeffDef.comp x.auxDef_48) h.aux_sym_1393
  · intro Q hQx h_step_22423
    rw [C.aux_eq_lem_3797] at hQx h_step_22423
    rw [hn] at h_step_22423
    unfold AuxNs759.aux_sym_8606
    rw [C.aux_eq_lem_3797, C.aux_eq_lem_13322, C.aux_eq_lem_8143]
    exact hr.of_aeval_lem_17 C.aux_sym_5632 hQx h_step_22423
  · intro Q hQ
    rw [C.aux_eq_lem_3797, hn] at hQ
    unfold AuxNs759.aux_sym_8606
    rw [C.aux_eq_lem_3797, C.aux_eq_lem_13322, C.aux_eq_lem_8143]
    exact hr.of_aeval_lem_14 C.aux_sym_5632 he hQ
  · rw [C.aux_eq_lem_3797, C.aux_eq_lem_13322]
    obtain ⟨q, hq⟩ := hr.wronskian
    have hz := ((b.ringHomDef_94 x.aux_sym_269).aux_lem_24313 C.aux_sym_5632 c).aeval_eq_zero
    have e1 := congrArg (aevalAeval ((b.ringHomDef_94 x.aux_sym_269).aux_sym_6969 C.aux_sym_5632 c)
      ((b.ringHomDef_94 x.aux_sym_269).auxDef_3203 C.aux_sym_5632 c)) hq
    simp only [map_sub, map_mul, hz, zero_mul, sub_eq_zero, aevalAeval_C] at e1
    dsimp only [AuxNs484.ringHomDef_7]
    rw [eq_of_poly_lem_139, eq_of_poly_lem_139, eq_of_poly_lem_139, x.aux_eq_lem_15469,
      ← AuxNs1848.aux_eq_lem_865]
    rw [AuxNs484.eq_of_ring_hom_lem_337] at e1
    simpa [AuxNs484.ringHomDef_94, Polynomial.map_pow, map_mul, aevalAeval_C] using e1

private theorem aux_eq_lem_11597 {K : Type} [Field K] {aux_sym_2891 sj aux_sym_7974 aux_sym_9867 d gy u aux_sym_8270 : K} {wi aux_sym_7763 m r k : ℕ}
    (hd : d ≠ 0) (ha : aux_sym_7974 * d ^ wi = aux_sym_2891 * gy ^ (wi * k)) (hb : aux_sym_9867 * d ^ aux_sym_7763 = sj * gy ^ (aux_sym_7763 * k))
    (aux_sym_10215 : gy ^ k * u = aux_sym_8270) (hm : wi * m + aux_sym_7763 = r) :
    aux_sym_2891 ^ m * sj / d ^ r * aux_sym_8270 ^ r = aux_sym_7974 ^ m * aux_sym_9867 * u ^ r := by
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hd), ← aux_sym_10215]
  calc aux_sym_2891 ^ m * sj * (gy ^ k * u) ^ r = (aux_sym_2891 * gy ^ (wi * k)) ^ m * (sj * gy ^ (aux_sym_7763 * k)) * u ^ r := by
        rw [← hm]; ring
    _ = (aux_sym_7974 * d ^ wi) ^ m * (aux_sym_9867 * d ^ aux_sym_7763) * u ^ r := by rw [ha, hb]
    _ = aux_sym_7974 ^ m * aux_sym_9867 * u ^ r * d ^ r := by rw [← hm]; ring

theorem AuxNs484.AuxNs5487.aux_eq_lem_10362 (h : P.AuxNs5487 b c c' e) (he : 0 < e) (C : AuxNs4184 b x)
    {i j : auxDef_13761 s.σ.g} {m : ℕ} (hm : i.1.1 * m + j.1.1 = p + 1) :
    C.auxDef_4657 i j m = (P.ringHomDef_7 b c e x.auxDef_48).aux_sym_42
      ((P.polyDef_16 b c i j m (p + 1)).map (mapRingHom x.aux_sym_269)) (p + 1) := by
  classical
  have hG : (b.aux_sym_4716 c).Monic := AuxNs38.poly_lem_7 b.core c
  have hB : (P.polyDef_16 b c i j m (p + 1)).map (mapRingHom x.aux_sym_269) =
      ((b.ringHomDef_94 x.aux_sym_269).aux_sym_1845 c (s.basis i) %ₘ (b.ringHomDef_94 x.aux_sym_269).aux_sym_4716 c) ^ m *
        ((b.ringHomDef_94 x.aux_sym_269).aux_sym_1845 c (s.basis j) %ₘ (b.ringHomDef_94 x.aux_sym_269).aux_sym_4716 c) *
          (P.ringHomDef_94 x.aux_sym_269).fld_2484 ^ (p + 1) := by
    simp only [AuxNs484.polyDef_16, Polynomial.map_mul, Polynomial.map_pow, map_modByMonic _ hG,
      AuxNs1848.aux_eq_lem_6479, AuxNs1848.aux_eq_lem_865]
    rfl
  have hn : ∀ t : C.aux_sym_5632.K, aeval t (P.ringHomDef_7 b c e x.auxDef_48).n = aeval t (P.ringHomDef_94 x.aux_sym_269).n := by
    intro t
    show aeval t (P.n.map (wittRingHomCoeffDef.comp x.auxDef_48)) = aeval t (P.n.map x.aux_sym_269)
    rw [x.aux_eq_lem_15469]
  have hp2 := (Fact.out : p.Prime).two_le
  unfold AuxNs4184.auxDef_4657
  refine C.family.eq_of_poly_aeval_lem_8 C.fld_1831.aux_sym_4098 (h.aux_lem_32757 he C) ?_ (by omega) ?_
  · rw [C.aux_sym_1131]
    exact C.aux_mem_lem hm
  rw [C.aux_eq_lem_3797, C.aux_eq_lem_13322, C.aux_sym_1131, hB, hn]
  obtain ⟨q, hq⟩ := (h.map x.aux_sym_269).polar
  have hsep := (b.ringHomDef_94 x.aux_sym_269).aux_lem_20657 C.aux_sym_5632
  have hd := (aux_iff_lem_1412 hsep).1 (C.aux_sym_5632.aux_sym_7173.aux_sym_7565 c).aux_sym_4098
  have ha := (b.ringHomDef_94 x.aux_sym_269).aux_lem_3678 C.aux_sym_5632 c i
  have hb := (b.ringHomDef_94 x.aux_sym_269).aux_lem_3678 C.aux_sym_5632 c j
  have hz := ((b.ringHomDef_94 x.aux_sym_269).aux_lem_24313 C.aux_sym_5632 c).aeval_eq_zero
  have aux_sym_3024 : ∀ N : (aux_sym_1256.aux_sym_7932 p)[X][Y],
      aevalAeval ((b.ringHomDef_94 x.aux_sym_269).aux_sym_6969 C.aux_sym_5632 c) ((b.ringHomDef_94 x.aux_sym_269).auxDef_3203 C.aux_sym_5632 c)
        (N %ₘ (b.ringHomDef_94 x.aux_sym_269).aux_sym_4716 c) =
      aevalAeval ((b.ringHomDef_94 x.aux_sym_269).aux_sym_6969 C.aux_sym_5632 c) ((b.ringHomDef_94 x.aux_sym_269).auxDef_3203 C.aux_sym_5632 c) N := by
    intro N
    rw [modByMonic_eq_sub_mul_div N ((b.ringHomDef_94 x.aux_sym_269).aux_sym_4716 c), map_sub, map_mul, hz, zero_mul, sub_zero]
  have aux_sym_10215 := congrArg
    (aevalAeval ((b.ringHomDef_94 x.aux_sym_269).aux_sym_6969 C.aux_sym_5632 c) ((b.ringHomDef_94 x.aux_sym_269).auxDef_3203 C.aux_sym_5632 c)) hq
  simp only [map_sub, map_mul, map_pow, hz, zero_mul, sub_eq_zero, aevalAeval_C] at aux_sym_10215
  simp only [map_mul, map_pow, aux_sym_3024]
  exact aux_eq_lem_11597 hd ha hb aux_sym_10215 hm

end aux_sym_5167.aux_sym_3096
