module
public import Proofs.Polynomial.PolyLe2
public import Proofs.MvPolynomial.MvpolyPolyIdeal29
public import Proofs.Polynomial.PolyRingHomSubringEq2
import all Proofs.Polynomial.PolyTraceRingHomEq2

@[expose] public section

noncomputable section

open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

private theorem sum_prod_of_poly_lem {R S κ : Type} [CommRing R] [CommRing S] [Fintype κ] {N n m : ℕ}
    {L : AuxNs3029 κ R} (hm : 0 < m) (h_step_22934 : L.G.Monic) (h_step_22783 : AuxNs5820 m L.π) (t : AuxNs1363 κ N R)
    (f : R →+* S) (γ : κ → Fin N) :
    (t.τ γ * L.D ^ (∑ c, L.wt c * γ c)).map f =
      (t.ringHomDef_94 f).τ γ * (L.ringHomDef_94 f).D ^ (∑ c, (L.ringHomDef_94 f).wt c * γ c) ∧
    ((polyDef_28 n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)).map f =
      (polyDef_28 n m (L.ringHomDef_94 f).G (L.ringHomDef_94 f).π (∏ c, (L.ringHomDef_94 f).num c ^ (γ c : ℕ))).comp
        (C (L.ringHomDef_94 f).ρ * X + C (L.ringHomDef_94 f).b) := by
  refine ⟨by simp only [Polynomial.map_mul, Polynomial.map_pow, AuxNs1363.ringHomDef_94, AuxNs3029.ringHomDef_94], ?_⟩
  have hP : (∏ c, (L.ringHomDef_94 f).num c ^ (γ c : ℕ)) = (∏ c, L.num c ^ (γ c : ℕ)).map (mapRingHom f) := by
    simp only [Polynomial.map_prod, Polynomial.map_pow, AuxNs3029.ringHomDef_94]
  rw [hP, show (L.ringHomDef_94 f).G = L.G.map (mapRingHom f) from rfl, show (L.ringHomDef_94 f).π = L.π.map f from rfl,
    eq_of_poly_ring_hom_lem_44 f hm h_step_22934 h_step_22783, Polynomial.map_comp]
  simp [AuxNs3029.ringHomDef_94]


variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : AuxStruct2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ}
include hG

theorem AuxNs3129.of_poly_card_lem (h : AuxNs3129 ν (G^[i + 50] b) π ρ) {κ : Type} [Fintype κ] {N n m : ℕ}
    (hκ : Nat.card κ ≤ G^[i] b) (hN : N ≤ G^[i] b) (hn : n ≤ G^[i] b) (hm : m ≤ G^[i] b) (hm₀ : 0 < m)
    {L : AuxNs3029 κ R} (hL : L.AuxNs5898 ν (G^[i] b)) (h_step_22934 : L.G.Monic) (h_step_22783 : AuxNs5820 m L.π)
    {t : AuxNs1363 κ N R} (ht : t.AuxNs5898 ν (G^[i] b)) (H : (t.ringHomDef_94 ρ).AuxNs545 (L.ringHomDef_94 ρ) n m) :
    (t.ringHomDef_94 π).AuxNs545 (L.ringHomDef_94 π) n m := by
  have hnm : n * m ≤ G^[i + 1] b := hG.aux_sym_351 hn hm
  have hcp : ν.aux_decl_80.size L.aux_sym_4650 ≤ G^[i + 2] b := hL.aux_le_lem_2031 hG
  have hcard : (Finset.univ : Finset κ).card ≤ G^[i] b := hG.finset_card_le_lem_81 hκ
  refine ⟨fun c => ?_, fun c => ?_, fun γ => ?_⟩
  · exact ((h.aux_decl_44 hG (i := i + 3) (by omega)).aux_decl_80 hG (i := i + 2)).of_poly_lem_288 hG (ht.eqn c) (H.monic c)
  · have hE : ν.aux_sym_3472.size (∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.aux_sym_4650) *
        L.num c ^ j * C (L.D.comp L.aux_sym_4650) ^ (L.wt c * (n * m - j))) ≤ G^[i + 10] b := by
      refine ν.aux_sym_3472.aux_lem_504 hG (i := i + 9) (hG.finset_card_le_lem_3 (hG.up (hG.aux_le_lem_105 hnm) (by omega))) fun j hj => ?_
      have hj : j ≤ G^[i + 1] b := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hnm
      have h1 : ν.aux_sym_3472.size (C (((t.χ c).coeff j).comp L.aux_sym_4650)) ≤ G^[i + 6] b :=
        ν.aux_decl_80.aux_sym_7420 hG (ν.aux_lem_23831 hG (hG.up (ν.aux_decl_80.aux_le_lem_10105 hG (ht.eqn c) j) (by omega)) hcp)
      have h2 : ν.aux_sym_3472.size (L.num c ^ j) ≤ G^[i + 2] b := ν.aux_sym_3472.aux_sym_32 hG (hG.up (hL.num c) (by omega)) hj
      have h3 : ν.aux_sym_3472.size (C (L.D.comp L.aux_sym_4650)) ≤ G^[i + 6] b :=
        ν.aux_decl_80.aux_sym_7420 hG (ν.aux_lem_23831 hG (hG.up hL.denom (by omega)) hcp)
      have hw : L.wt c * (n * m - j) ≤ G^[i + 6] b :=
        hG.up (hG.aux_sym_351 (hG.up (hL.weight c) (by omega)) (hG.aux_lem_490 hnm)) (by omega)
      have h4 := ν.aux_sym_3472.aux_sym_32 hG h3 hw
      have h5 := ν.aux_sym_3472.aux_sym_351 hG (i := i + 7) (hG.up h1 (by omega)) (hG.up h2 (by omega))
      exact ν.aux_sym_3472.aux_sym_351 hG (i := i + 8) (hG.up h5 (by omega)) (hG.up h4 (by omega))
    have hd := H.eqn c
    rw [← finset_coeff_mem_of_ring_hom_lem] at hd
    rw [← finset_coeff_mem_of_ring_hom_lem]
    exact (h.aux_decl_44 hG (i := i + 20) (by omega)).of_poly_lem_42 hG (i := i + 10) h_step_22934 (hG.up hL.aux_sym_4716 (by omega)) hE hd
  · obtain ⟨h1, h2⟩ := sum_prod_of_poly_lem (n := n) hm₀ h_step_22934 h_step_22783 t ρ γ
    obtain ⟨h3, h4⟩ := sum_prod_of_poly_lem (n := n) hm₀ h_step_22934 h_step_22783 t π γ
    rw [← h3, ← h4]
    refine (h.aux_decl_44 hG (i := i + 34) (by omega)).aux_lem_9633 hG (i := i + 32) ?_ ?_ (by rw [h1, h2]; exact H.trace γ)
    · have he : ∑ c, L.wt c * (γ c : ℕ) ≤ G^[i + 2] b :=
        hG.aux_lem_504 (i := i + 1) (hG.up hcard (by omega)) fun c _ =>
          hG.aux_sym_351 (hL.weight c) ((γ c).2.le.trans hN)
      have hD := ν.aux_decl_80.aux_sym_32 hG (hG.up hL.denom (by omega)) he
      exact hG.up (ν.aux_decl_80.aux_sym_351 hG (hG.up (ht.trace γ) (by omega)) hD) (by omega)
    · have hP : ν.aux_sym_3472.size (∏ c, L.num c ^ (γ c : ℕ)) ≤ G^[i + 2] b :=
        ν.aux_sym_3472.aux_le_lem_9 hG (i := i + 1) (hG.up hcard (by omega)) fun c _ =>
          ν.aux_sym_3472.aux_sym_32 hG (hL.num c) ((γ c).2.le.trans hN)
      have hT := ν.le_of_poly_lem_52 hG (i := i + 2) (hG.up hn (by omega)) (hG.up hm (by omega))
        (hG.up hL.aux_sym_4716 (by omega)) (hG.up hL.poly (by omega)) hP
      have aux_sym_8385 : ν.aux_decl_80.size (C L.ρ * X + C L.b) ≤ G^[i + 28] b :=
        hG.up (ν.aux_decl_80.aux_sym_266 hG (ν.aux_decl_80.aux_sym_351 hG (ν.aux_sym_7420 hG (hG.up hL.radius (by omega))) (ν.aux_le_lem_6656 hG (i := i)))
          (ν.aux_sym_7420 hG (hG.up hL.centre (by omega)))) (by omega)
      exact ν.aux_lem_23831 hG hT aux_sym_8385

theorem AuxNs3129.aux_lem_17309 (h : AuxNs3129 ν (G^[i + 80] b) π ρ) {s : AuxNs1294} (hs : s.AuxNs5898 (G^[i] b)) {φ : Type}
    {c : AuxStruct161 s φ} {u : AuxNs1848 s R} (hu : u.AuxNs5898 ν (G^[i] b)) {t : aux_sym_10522 s φ R}
    (ht : t.AuxNs5898 ν (G^[i] b)) (H : (t.ringHomDef_94 ρ).AuxNs5487 c (u.ringHomDef_94 ρ)) :
    (t.ringHomDef_94 π).AuxNs5487 c (u.ringHomDef_94 π) := by
  intro f η hη
  have hH := H f η hη
  have aux_sym_9897 : ∀ c, ν.size (t.scale f c) ≤ G^[i] b := ht.scale f
  change ((t.table f η).ringHomDef_94 ρ).AuxNs545 ((u.ringHomDef_94 ρ).aux_sym_288 (fun c => ρ (t.scale f c)) η) _ _ at hH
  change ((t.table f η).ringHomDef_94 π).AuxNs545 ((u.ringHomDef_94 π).aux_sym_288 (fun c => π (t.scale f c)) η) _ _
  rw [AuxNs1848.aux_eq_lem_13408] at hH ⊢
  exact (h.aux_decl_44 hG (i := i + 80) le_rfl).of_poly_card_lem hG (i := i + 30)
    (hG.up (card_le_lem_273 hG hs.model.aux_sym_2928) (by omega)) (hG.up (hs.aux_le_lem_9500 hG) (by omega))
    (hG.up (hs.model.aux_le_lem_3215 hG) (by omega)) (hG.up (hs.aux_lem_12650 hG η) (by omega)) (s.aux_lt_lem_867 η)
    ((hu.aux_sym_288 hG hs aux_sym_9897 η).mono (hG.aux_sym_3857 (by omega) le_rfl)) (u.aux_lem_31578 _).aux_decl_332
    (u.aux_lem_20263 η) ((ht.table f η).mono (hG.aux_sym_3857 (by omega) le_rfl)) hH

end aux_sym_5167.aux_sym_3096
