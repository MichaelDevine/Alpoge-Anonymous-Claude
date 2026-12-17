module
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.Polynomial.PolyFinsetCoeff5

@[expose] public section

noncomputable section

open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {R : Type} [CommRing R] {ν : AuxStruct2 R} {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {σ : AuxNs38}
include hG

namespace AuxNs38.AuxNs5898

section Point
variable (h : σ.AuxNs5898 (G^[i] b)) {x : σ.AuxInd2 → R} (hx : ∀ l, ν.size (x l) ≤ G^[i] b)
include h hx

theorem aux_le_lem_1197 (c : σ.Γ) : ν.aux_sym_3472.size (AuxNs38.aux_sym_4716 x c) ≤ G^[i + 10] b :=
  hG.up (ν.aux_le_lem_1474 hG (h.aux_le_lem_3215 hG) fun _ => hG.up (hx _) (by omega)) (by omega)

theorem aux_le_lem_2444 (c : σ.Γ) (t : σ.aux_sym_4509) : ν.aux_sym_3472.size (AuxNs38.aux_sym_1845 x c t) ≤ G^[i + 10] b :=
  hG.up (ν.aux_le_lem_9397 hG (h.aux_le_lem_10364 hG t) fun _ => hG.up (hx _) (by omega)) (by omega)

theorem aux_le_lem_5618 (c : σ.Γ) : ν.aux_sym_3472.size (AuxNs38.polyDef_17 x c) ≤ G^[i + 10] b :=
  hG.up (ν.aux_le_lem_9397 hG (hG.aux_sym_266 (h.aux_le_lem_3215 hG) (hG.aux_le_lem_107 (i := i + 1) (by norm_num)))
    fun _ => hG.up (hx _) (by omega)) (by omega)

theorem aux_le_lem_5076 (k : Fin 2) (j : Fin 3) (k' : Fin 2) :
    ν.aux_sym_3472.size (AuxNs38.polyDef_74 x k j k') ≤ G^[i + 10] b :=
  hG.up (ν.aux_le_lem_9397 hG (hG.aux_le_lem_105 (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 1) (by norm_num)) (h.aux_le_lem_3215 hG)))
    fun _ => hG.up (hx _) (by omega)) (by omega)

end Point

end AuxNs38.AuxNs5898

theorem AuxNs38.le_of_poly_lem_34 {N : σ.aux_sym_4509 → R[X][Y]} (hN : ∀ t, ν.aux_sym_3472.size (N t) ≤ G^[i] b) (c : σ.Γ) {d : ℕ}
    (hd : d ≤ G^[i] b) {q : R[X][Y]} (hq : ν.aux_sym_3472.size q ≤ G^[i] b) :
    ν.aux_sym_3472.size (σ.auxDef_9070 N c d q) ≤ G^[i + 8] b :=
  ν.aux_le_lem_2558 hG hd hq (hN _) (hN _) (hN _)

theorem AuxNs38.AuxNs5898.le_of_poly_lem_80 (h : σ.AuxNs5898 (G^[i] b)) {E : σ.Γ → R[X][Y]} {N : σ.aux_sym_4509 → R[X][Y]}
    (hE : ∀ c, ν.aux_sym_3472.size (E c) ≤ G^[i] b) (hN : ∀ t, ν.aux_sym_3472.size (N t) ≤ G^[i] b) (c : σ.Γ) :
    ν.aux_sym_3472.size (σ.polyDef_147 E N c) ≤ G^[i + 14] b :=
  hG.up (AuxNs38.le_of_poly_lem_34 (i := i + 4) hG (fun t => hG.up (hN t) (by omega)) c
    (hG.aux_lem_490 (hG.up (h.aux_le_lem_3215 hG) (by omega))) (ν.aux_decl_80.aux_sym_3250 hG (hE c))) (by omega)

theorem AuxNs38.le_of_poly_lem_70 {E : σ.Γ → R[X][Y]} {N : σ.aux_sym_4509 → R[X][Y]}
    (hE : ∀ c, ν.aux_sym_3472.size (E c) ≤ G^[i] b) (hN : ∀ t, ν.aux_sym_3472.size (N t) ≤ G^[i] b) (c : σ.Γ) :
    ν.aux_sym_3472.size (σ.polyDef_168 E N c) ≤ G^[i + 20] b :=
  ν.aux_le_lem_3561 hG (hE _) (hN _) (hN _)

theorem AuxNs4401.AuxNs5898.aux_le_lem_9714 {β : AuxNs4401 σ} (h : β.AuxNs5898 (G^[i] b)) {y : β.CoeffInd → R}
    (hy : ∀ l, ν.size (y l) ≤ G^[i] b) : ν.aux_decl_80.size (AuxNs4401.polyCoeffSumDef_2 y) ≤ G^[i + 5] b := by
  unfold AuxNs4401.polyCoeffSumDef_2
  have hd : (Finset.univ : Finset (Fin β.d)).card ≤ G^[i + 1] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up h.degree (by omega)
  have hs := ν.aux_decl_80.aux_lem_504 hG hd fun j _ =>
    ν.aux_sym_8920 hG (hG.up (i := i) (j.isLt.le.trans h.degree) le_rfl) (hy (.coeff j))
  have hp := ν.aux_decl_80.aux_sym_32 hG (ν.aux_le_lem_6656 hG (i := i)) (hG.up h.degree (by omega))
  exact hG.up (ν.aux_decl_80.aux_sym_266 hG hp (hG.up hs (by omega))) (by omega)

end aux_sym_5167.aux_sym_3096
