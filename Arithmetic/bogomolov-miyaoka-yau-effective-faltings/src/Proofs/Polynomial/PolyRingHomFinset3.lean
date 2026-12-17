module
public import Proofs.Polynomial.PolyFinsetCardLe2
public import Proofs.MvPolynomial.MvpolyPolyIdeal29
public import Proofs.MvPolynomial.MvpolyPolyRingHomLe8

@[expose] public section

noncomputable section

open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : AuxStruct2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {σ : AuxNs38}

private theorem of_ring_hom_lem_65 {S : Type} [CommRing S] (f : R →+* S) (x : σ.AuxInd2 → R) (t : σ.aux_sym_4509) :
    AuxNs38.polyDef_198 (fun l => f (x l)) t %ₘ AuxNs38.polyDef_45 (fun l => f (x l)) =
      (AuxNs38.polyDef_198 x t %ₘ AuxNs38.polyDef_45 x).map (mapRingHom f) := by
  simp only [AuxNs38.polyDef_198, AuxNs38.polyDef_45]
  rw [AuxNs38.eq_of_ring_hom_lem_207, AuxNs38.eq_of_ring_hom_lem_14, map_modByMonic _ (AuxNs38.poly_lem_7 x _)]

include hG

theorem AuxNs3129.aux_lem_282 (h : AuxNs3129 ν (G^[i + 30] b) π ρ) (hσ : σ.AuxNs5898 (G^[i] b)) {x : σ.AuxInd2 → R}
    (hx : ∀ l, ν.size (x l) ≤ G^[i] b) {α : Type} [DecidableEq α] {d : ℕ} (hd : d ≤ G^[i] b) {e : α → σ.aux_sym_4509}
    {L : α → auxDef_43 d → R} (hL : ∀ a q, ν.size (L a q) ≤ G^[i] b)
    (H : AuxNs38.AuxNs348 (fun l => ρ (x l)) e fun a q => ρ (L a q)) :
    AuxNs38.AuxNs348 (fun l => π (x l)) e fun a q => π (L a q) := by
  have aux_sym_6589 : ∀ a, ν.aux_sym_3472.size (AuxNs38.polyDef_198 x (e a) %ₘ AuxNs38.polyDef_45 x) ≤ G^[i + 18] b := fun a =>
    ν.aux_decl_80.aux_le_lem_7101 hG (hσ.aux_le_lem_2444 hG hx _ _) (hσ.aux_le_lem_1197 hG hx _)
  have H' := (h.aux_decl_44 hG (i := i + 18 + 6) (by omega)).aux_lem_441 hG (hG.up hd (by omega))
    (fun a q => hG.up (hL a q) (by omega)) aux_sym_6589 (by simpa only [AuxNs38.AuxNs348, of_ring_hom_lem_65] using H)
  simpa only [AuxNs38.AuxNs348, of_ring_hom_lem_65] using H'

theorem AuxNs3129.aux_decl_107 (h : AuxNs3129 ν (G^[i + 40] b) π ρ) (hσ : σ.AuxNs5898 (G^[i] b)) {β : AuxNs4401 σ}
    (hβ : β.AuxNs5898 (G^[i] b)) {x : σ.AuxInd2 → R} (hx : ∀ l, ν.size (x l) ≤ G^[i] b) {y : β.CoeffInd → R}
    (hy : ∀ l, ν.size (y l) ≤ G^[i] b) (H : AuxNs4401.AuxNs364 (fun l => ρ (y l)) fun l => ρ (x l)) :
    AuxNs4401.AuxNs364 (fun l => π (y l)) fun l => π (x l) := by
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := H
  have hm := AuxNs38.poly_lem_7 x σ.aux_decl_918
  have hP : ν.aux_sym_3472.size (AuxNs38.polyDef_45 x) ≤ G^[i + 10] b := hσ.aux_le_lem_1197 hG hx _
  have hN : ∀ t, ν.aux_sym_3472.size (AuxNs38.polyDef_198 x t) ≤ G^[i + 10] b := hσ.aux_le_lem_2444 hG hx _
  have hp := hβ.aux_le_lem_9714 hG hy
  have hF : ∀ k, ν.aux_sym_3472.size (C (AuxNs4401.polyCoeffSumDef_2 y - C (AuxNs4401.auxDef_7728 y k))) ≤ G^[i + 6] b :=
    fun k => ν.aux_decl_80.aux_sym_7420 hG (ν.aux_decl_80.aux_lem_490 hG hp (ν.aux_sym_7420 hG (hG.up (hy _) (by omega))))
  have hr : (Finset.univ : Finset (Fin β.r)).card ≤ G^[i + 6] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up hβ.values (by omega)
  have hde : β.d ≤ G^[i + 3] b := hG.up hβ.degree (by omega)
  have hpd : σ.auxDef_1669 * β.d ≤ G^[i + 4] b := hG.aux_sym_351 (hσ.aux_le_lem_3215 hG) hde
  refine ⟨⟨?_, fun k e => ?_, fun k => ?_⟩, fun k l aux_sym_8910 => ?_⟩
  · have hE : ν.aux_sym_3472.size ((∏ k, C (AuxNs4401.polyCoeffSumDef_2 y - C (AuxNs4401.auxDef_7728 y k))) *
        AuxNs38.polyDef_198 x (σ.s σ.aux_decl_918 0) ^ β.m - AuxNs38.polyDef_198 x β.eta *
        (C (derivative (AuxNs4401.polyCoeffSumDef_2 y)) * derivative (AuxNs38.polyDef_45 x) ^ σ.auxDef_1669)) ≤
        G^[i + 18] b := by
      refine ν.aux_sym_3472.aux_lem_490 hG (hG.up (ν.aux_sym_3472.aux_sym_351 hG (hG.up (ν.aux_sym_3472.aux_le_lem_9 hG hr fun k _ => hF k) (by omega))
        (ν.aux_sym_3472.aux_sym_32 hG (hN _) (hG.up hβ.eta (by omega)))) (by omega)) (ν.aux_sym_3472.aux_sym_351 hG
        (hG.up (hN _) (by omega)) (ν.aux_sym_3472.aux_sym_351 hG (hG.up (ν.aux_decl_80.aux_sym_7420 hG (ν.aux_sym_3250 hG hp)) (by omega))
        (ν.aux_sym_3472.aux_sym_32 hG (ν.aux_decl_80.aux_sym_3250 hG hP) (hG.up (hσ.aux_le_lem_3215 hG) (by omega)))))
    have hd := (h.aux_decl_44 hG (i := i + 18 + 10) (by omega)).of_poly_lem_42 hG hm (hG.up hP (by omega)) hE
      (by simpa only [AuxNs38.polyDef_45, AuxNs38.polyDef_198, AuxNs38.eq_of_ring_hom_lem_14, AuxNs38.eq_of_ring_hom_lem_207,
        AuxNs4401.eq_of_ring_hom_lem_428, AuxNs4401.auxDef_7728, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h1)
    simpa only [AuxNs38.polyDef_45, AuxNs38.polyDef_198, AuxNs38.eq_of_ring_hom_lem_14, AuxNs38.eq_of_ring_hom_lem_207,
        AuxNs4401.eq_of_ring_hom_lem_428, AuxNs4401.auxDef_7728, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have he : e.val + 1 ≤ G^[i + 4] b := by have := e.isLt; omega
    have hE : ν.aux_sym_3472.size (C (AuxNs4401.polyCoeffSumDef_2 y - C (AuxNs4401.auxDef_7728 y k)) *
        AuxNs38.polyDef_198 x (β.bot k e) - AuxNs38.polyDef_198 x (β.top k e) * AuxNs38.polyDef_198 x β.eta ^ (e.val + 1)) ≤
        G^[i + 13] b := by
      refine ν.aux_sym_3472.aux_lem_490 hG (hG.up (ν.aux_sym_3472.aux_sym_351 hG (hG.up (hF k) (by omega)) (hN _)) (by omega))
        (ν.aux_sym_3472.aux_sym_351 hG (hG.up (hN _) (by omega)) (ν.aux_sym_3472.aux_sym_32 hG (hN _) (hG.up he (by omega))))
    have hd := (h.aux_decl_44 hG (i := i + 13 + 10) (by omega)).of_poly_lem_42 hG hm (hG.up hP (by omega)) hE
      (by simpa only [AuxNs38.polyDef_45, AuxNs38.polyDef_198, AuxNs38.eq_of_ring_hom_lem_14, AuxNs38.eq_of_ring_hom_lem_207,
        AuxNs4401.eq_of_ring_hom_lem_428, AuxNs4401.auxDef_7728,    Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h2 k e)
    simpa only [AuxNs38.polyDef_45, AuxNs38.polyDef_198, AuxNs38.eq_of_ring_hom_lem_14, AuxNs38.eq_of_ring_hom_lem_207,
        AuxNs4401.eq_of_ring_hom_lem_428, AuxNs4401.auxDef_7728,    Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have hc : (Finset.univ : Finset (Fin (σ.auxDef_1669 * β.d))).card ≤ G^[i + 12] b := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact hG.up hpd (by omega)
    have hE : ν.aux_sym_3472.size (AuxNs38.polyDef_198 x (σ.s σ.aux_decl_918 0) ^ β.M -
        (C (AuxNs4401.polyCoeffSumDef_2 y - C (AuxNs4401.auxDef_7728 y k)) * AuxNs38.polyDef_198 x (β.fld_1839 k) +
          ∑ e, AuxNs38.polyDef_198 x (β.fld_410 k e) * (AuxNs38.polyDef_198 x (β.top k e) * AuxNs38.polyDef_198 x (β.bot k e)))) ≤
        G^[i + 15] b := by
      refine ν.aux_sym_3472.aux_lem_490 hG (hG.up (ν.aux_sym_3472.aux_sym_32 hG (hN _) (hG.up hβ.aux_sym_1393 (by omega))) (by omega))
        (ν.aux_sym_3472.aux_sym_266 hG (hG.up (ν.aux_sym_3472.aux_sym_351 hG (hG.up (hF k) (by omega)) (hN _)) (by omega))
        (ν.aux_sym_3472.aux_lem_504 hG hc fun e _ => ν.aux_sym_3472.aux_sym_351 hG (hG.up (hN _) (by omega))
          (ν.aux_sym_3472.aux_sym_351 hG (hN _) (hN _))))
    have hd := (h.aux_decl_44 hG (i := i + 15 + 10) (by omega)).of_poly_lem_42 hG hm (hG.up hP (by omega)) hE
      (by simpa only [AuxNs38.polyDef_45, AuxNs38.polyDef_198, AuxNs38.eq_of_ring_hom_lem_14, AuxNs38.eq_of_ring_hom_lem_207,
        AuxNs4401.eq_of_ring_hom_lem_428, AuxNs4401.auxDef_7728, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using h3 k)
    simpa only [AuxNs38.polyDef_45, AuxNs38.polyDef_198, AuxNs38.eq_of_ring_hom_lem_14, AuxNs38.eq_of_ring_hom_lem_207,
        AuxNs4401.eq_of_ring_hom_lem_428, AuxNs4401.auxDef_7728, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_prod, Polynomial.map_sum, Polynomial.map_add, Polynomial.map_C,
        coe_mapRingHom, derivative_map] using hd
  · have hz : ν.size ((y (.value k) - y (.value l)) * y (.inverse k l)) ≤ G^[i + 2] b :=
      ν.aux_sym_351 hG (ν.aux_lem_490 hG (hy _) (hy _)) (hG.up (hy _) (by omega))
    have hk := (h.aux_decl_44 hG (i := i + 2 + 1) (by omega)).eq hG hz (ν.aux_sym_95 hG)
      (by rw [map_mul, map_sub, map_one]; exact h4 k l aux_sym_8910)
    rw [map_mul, map_sub, map_one] at hk
    exact hk

end aux_sym_5167.aux_sym_3096
