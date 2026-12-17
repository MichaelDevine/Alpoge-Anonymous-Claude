module
public import Proofs.Polynomial.PolyRingHomFinset6
public import Proofs.Polynomial.PolyRingHomFinset3
public import Proofs.Polynomial.PolyLe2
public import Proofs.Polynomial.PolyRingHomSubringLt
import all Proofs.Polynomial.PolyRingHomSubringLt

@[expose] public section

noncomputable section

open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : AuxStruct2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {s : AuxNs1294}
include hG

private theorem AuxNs3129.aux_sym_303 (h : AuxNs3129 ν (G^[i + 2] b) π ρ) {u v : R} (hu : ν.size u ≤ G^[i] b)
    (aux_sym_6589 : ν.size v ≤ G^[i] b) (H : ρ u * ρ v = 1) : π u * π v = 1 := by
  have hk := h.eq hG (i := i + 1) (ν.aux_sym_351 hG hu aux_sym_6589) (ν.aux_sym_95 hG) (by rw [map_mul, map_one]; exact H)
  rwa [map_mul, map_one] at hk

theorem AuxNs3129.aux_lem_19222 (h : AuxNs3129 ν (G^[i + 60] b) π ρ) (hs : s.AuxNs5898 (G^[i] b)) {t : AuxNs1848 s R}
    (ht : t.AuxNs5898 ν (G^[i] b)) (H : (t.ringHomDef_94 ρ).AuxNs5487) : (t.ringHomDef_94 π).AuxNs5487 := by
  have hp := hs.model.aux_le_lem_3215 hG
  have hp2 : s.σ.auxDef_1669 ^ 2 ≤ G^[i + 4] b := by
    rw [pow_two]
    exact hG.aux_sym_351 hp hp
  refine ⟨h.aux_sym_216 hG hs.model ht.core H.core,
    (h.aux_decl_44 hG (i := i + 40) (by omega)).aux_decl_107 hG hs.model hs.branch ht.core ht.branch H.branch, fun k => ?_,
    (h.aux_decl_44 hG (by omega)).aux_sym_303 hG ht.U ht.aux_sym_7085 H.fld_1939, (h.aux_decl_44 hG (by omega)).aux_sym_303 hG ht.q ht.aux_sym_4614 H.fld_2027,
    fun η => (h.aux_decl_44 hG (i := i + 3) (by omega)).of_poly_lem_214 hG (ht.fld_1956 η) (ht.denom η) (H.nonzero η),
    fun η => ?_⟩
  · have hd : k.1 * s.σ.auxDef_1669 ^ 2 ≤ G^[i + 6] b :=
      hG.aux_sym_351 (hG.up (aux_le_lem_1310 hG hs.model.aux_sym_2928 k) (by omega)) (hG.up hp2 (by omega))
    exact (h.aux_decl_44 hG (i := i + 6 + 30) (by omega)).aux_lem_282 hG (hs.model.mono (hG.aux_sym_3857 (by omega) le_rfl))
      (fun l => hG.up (ht.core l) (by omega)) hd (fun a q => hG.up (ht.left k a q) (by omega)) (H.independent k)
  · have hm := AuxNs38.poly_lem_7 t.core (s.auxDef_10157 η)
    have hP : ν.aux_sym_3472.size (t.aux_sym_4716 (s.auxDef_10157 η)) ≤ G^[i + 19] b := hG.up (ht.aux_le_lem_1197 hG hs _) (by omega)
    have hE : ν.aux_sym_3472.size (t.aux_sym_9082 η * (derivative (t.aux_sym_4716 (s.auxDef_10157 η)) ^ s.σ.auxDef_1669 *
        C (derivative (t.auxDef_6200 η))) - C (C (t.aux_sym_91 η)) * t.aux_sym_6956 η * C ((t.denom η).comp (t.aux_sym_4650 η))) ≤
        G^[i + 19] b := by
      have hD := ν.aux_decl_80.aux_sym_3250 hG (ht.aux_le_lem_1197 hG hs (s.auxDef_10157 η))
      have hL := ν.aux_decl_80.aux_sym_7420 hG (ν.aux_sym_3250 hG (ht.aux_le_lem_9013 hG hs η))
      have hK := ν.aux_decl_80.aux_sym_7420 hG (ν.aux_lem_23831 hG (hG.up (ht.denom η) (by omega)) (ht.aux_le_lem_2031 hG hs η))
      have hR := ν.aux_decl_80.aux_sym_7420 hG (ν.aux_sym_7420 hG (ht.aux_le_lem_5911 hG η))
      refine ν.aux_sym_3472.aux_lem_490 hG (hG.up (ν.aux_sym_3472.aux_sym_351 hG (hG.up (ht.aux_sym_9082 η) (by omega))
        (ν.aux_sym_3472.aux_sym_351 hG (ν.aux_sym_3472.aux_sym_32 hG hD (hG.up hp (by omega))) (hG.up hL (by omega)))) (by omega))
        (ν.aux_sym_3472.aux_sym_351 hG (ν.aux_sym_3472.aux_sym_351 hG (hG.up hR (by omega)) (ht.aux_le_lem_2993 hG hs η)) (hG.up hK (by omega)))
    have hc := H.aux_sym_9082 η
    rw [← AuxNs1848.aux_lem_11786, AuxNs1848.aux_eq_lem_865] at hc
    have hd := (h.aux_decl_44 hG (i := i + 19 + 10) (by omega)).of_poly_lem_42 hG hm hP hE hc
    rwa [AuxNs1848.aux_lem_11786, ← AuxNs1848.aux_eq_lem_865] at hd

end aux_sym_5167.aux_sym_3096
