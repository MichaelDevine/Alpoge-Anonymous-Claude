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
  {G : ℕ → ℕ} {i b : ℕ} {σ : AuxNs38}

private theorem aux_lem_7213 (c : σ.Γ) : AuxNs5742 (ι := σ.AuxInd2) fun _ _ x => AuxNs38.aux_sym_4716 x c :=
  fun _ _ _ _ f x => AuxNs38.eq_of_ring_hom_lem_14 f x c

private theorem aux_lem_32214 (c : σ.Γ) (t : σ.aux_sym_4509) : AuxNs5742 (ι := σ.AuxInd2) fun _ _ x => AuxNs38.aux_sym_1845 x c t :=
  fun _ _ _ _ f x => AuxNs38.eq_of_ring_hom_lem_207 f x c t

private theorem aux_lem_9906 (c : σ.Γ) :
    AuxNs5742 (ι := σ.AuxInd2) fun _ _ x => σ.polyDef_147 (AuxNs38.aux_sym_4716 x) (AuxNs38.polyDef_198 x) c :=
  AuxNs38.aux_lem_10501 aux_lem_7213 (fun t => aux_lem_32214 σ.aux_decl_918 t) c

private theorem of_poly_ring_hom_lem_6 {S : Type} [CommRing S] (f : R →+* S) (E : σ.Γ → R[X][Y]) (N : σ.aux_sym_4509 → R[X][Y])
    (c : σ.Γ) (k : ℕ) (u u' : R[X][Y]) :
    σ.AuxNs260 (fun c => (E c).map (mapRingHom f)) (fun t => (N t).map (mapRingHom f)) c k
        (u.map (mapRingHom f)) (u'.map (mapRingHom f)) ↔
      (E σ.aux_decl_918).map (mapRingHom f) ∣ (u * (N (σ.s c 0) ^ (σ.auxDef_1669 + 2) * σ.polyDef_147 E N c ^ σ.auxDef_1669) ^ k -
        σ.auxDef_9070 N c (k * σ.auxDef_1669 ^ 2) u' *
          (σ.polyDef_168 E N c * derivative (E σ.aux_decl_918) ^ (σ.auxDef_1669 - 1)) ^ k).map (mapRingHom f) := by
  simp only [AuxNs38.AuxNs260]
  rw [AuxNs38.of_poly_ring_hom_lem_34, AuxNs38.of_poly_ring_hom_lem_7, AuxNs38.of_poly_ring_hom_lem_16, derivative_map]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow]

variable (hG : aux_sym_8606 G)
include hG

private theorem of_poly_lem_103 (h : AuxNs3129 ν (G^[i + 10] b) π ρ) {x : σ.AuxInd2 → R} {P E : polyDef_54 σ.AuxInd2}
    (hP : AuxNs5742 P) (hE : AuxNs5742 E) (hm : (P R x).Monic) (hPs : ν.aux_sym_3472.size (P R x) ≤ G^[i] b)
    (h_step_47734 : ν.aux_sym_3472.size (E R x) ≤ G^[i] b) (hd : P B (fun l => ρ (x l)) ∣ E B fun l => ρ (x l)) :
    P A (fun l => π (x l)) ∣ E A fun l => π (x l) := by
  rw [hP R B ρ x, hE R B ρ x] at hd
  rw [hP R A π x, hE R A π x]
  exact h.of_poly_lem_42 hG hm hPs h_step_47734 hd

private theorem aux_lem_16283 (h : AuxNs3129 ν (G^[i + 6] b) π ρ) {x : σ.AuxInd2 → R} {α : Type} [DecidableEq α]
    {d : ℕ} {l : α → auxDef_43 d → σ.AuxInd2} {v : α → polyDef_54 σ.AuxInd2} (aux_sym_6589 : ∀ a, AuxNs5742 (v a))
    (hd : d ≤ G^[i] b) (hx : ∀ w, ν.size (x w) ≤ G^[i] b) (hvs : ∀ a, ν.aux_sym_3472.size (v a R x) ≤ G^[i] b)
    (H : AuxNs4957 (fun a q => ρ (x (l a q))) fun a => v a B fun w => ρ (x w)) :
    AuxNs4957 (fun a q => π (x (l a q))) fun a => v a A fun w => π (x w) := by
  have h_step_54755 : (fun a => v a B fun w => ρ (x w)) = fun a => (v a R x).map (mapRingHom ρ) :=
    funext fun a => aux_sym_6589 a R B ρ x
  have h_step_3313 : (fun a => v a A fun w => π (x w)) = fun a => (v a R x).map (mapRingHom π) :=
    funext fun a => aux_sym_6589 a R A π x
  rw [h_step_54755] at H
  rw [h_step_3313]
  exact h.aux_lem_441 hG hd (fun a q => hx (l a q)) hvs H

theorem AuxNs3129.aux_sym_275 (h : AuxNs3129 ν (G^[i + 40] b) π ρ) (hσ : σ.AuxNs5898 (G^[i] b)) {E : σ.Γ → R[X][Y]}
    {N : σ.aux_sym_4509 → R[X][Y]} (hm : (E σ.aux_decl_918).Monic) (hE : ∀ c, ν.aux_sym_3472.size (E c) ≤ G^[i] b)
    (hN : ∀ t, ν.aux_sym_3472.size (N t) ≤ G^[i] b) {c : σ.Γ} {k : ℕ} (hk : k ≤ G^[i] b) {u u' : R[X][Y]}
    (hu : ν.aux_sym_3472.size u ≤ G^[i] b) (hu' : ν.aux_sym_3472.size u' ≤ G^[i] b)
    (H : σ.AuxNs260 (fun c => (E c).map (mapRingHom ρ)) (fun t => (N t).map (mapRingHom ρ)) c k
      (u.map (mapRingHom ρ)) (u'.map (mapRingHom ρ))) :
    σ.AuxNs260 (fun c => (E c).map (mapRingHom π)) (fun t => (N t).map (mapRingHom π)) c k
      (u.map (mapRingHom π)) (u'.map (mapRingHom π)) := by
  have hp : σ.auxDef_1669 ≤ G^[i + 3] b := hσ.aux_le_lem_3215 hG
  have aux_sym_10215 : ν.aux_sym_3472.size (σ.polyDef_147 E N c) ≤ G^[i + 14] b := hσ.le_of_poly_lem_80 hG hE hN c
  have hwr : ν.aux_sym_3472.size (σ.polyDef_168 E N c) ≤ G^[i + 20] b := AuxNs38.le_of_poly_lem_70 hG hE hN c
  have hA : ν.aux_sym_3472.size (N (σ.s c 0) ^ (σ.auxDef_1669 + 2) * σ.polyDef_147 E N c ^ σ.auxDef_1669) ≤ G^[i + 16] b :=
    ν.aux_sym_3472.aux_sym_351 hG
      (hG.up (ν.aux_sym_3472.aux_sym_32 hG (hG.up (hN _) (by omega)) (hG.aux_le_lem_105 (hG.aux_le_lem_105 hp))) (by omega))
      (ν.aux_sym_3472.aux_sym_32 hG aux_sym_10215 (hG.up hp (by omega)))
  have hB : ν.aux_sym_3472.size (u * (N (σ.s c 0) ^ (σ.auxDef_1669 + 2) * σ.polyDef_147 E N c ^ σ.auxDef_1669) ^ k) ≤
      G^[i + 18] b :=
    ν.aux_sym_3472.aux_sym_351 hG (hG.up hu (by omega)) (ν.aux_sym_3472.aux_sym_32 hG hA (hG.up hk (by omega)))
  have hd : k * σ.auxDef_1669 ^ 2 ≤ G^[i + 5] b :=
    hG.aux_sym_351 (hG.up hk (by omega)) (hG.aux_sym_32 hp (hG.aux_le_lem_107 (by norm_num)))
  have hC : ν.aux_sym_3472.size (σ.auxDef_9070 N c (k * σ.auxDef_1669 ^ 2) u') ≤ G^[i + 13] b :=
    AuxNs38.le_of_poly_lem_34 hG (i := i + 5) (fun t => hG.up (hN t) (by omega)) c hd (hG.up hu' (by omega))
  have hD : ν.aux_sym_3472.size (σ.polyDef_168 E N c * derivative (E σ.aux_decl_918) ^ (σ.auxDef_1669 - 1)) ≤ G^[i + 21] b :=
    ν.aux_sym_3472.aux_sym_351 hG hwr (hG.up (ν.aux_sym_3472.aux_sym_32 hG (ν.aux_decl_80.aux_sym_3250 hG (hE _))
      (hG.up (hG.aux_lem_490 hp) (by omega))) (by omega))
  have hF : ν.aux_sym_3472.size (u * (N (σ.s c 0) ^ (σ.auxDef_1669 + 2) * σ.polyDef_147 E N c ^ σ.auxDef_1669) ^ k -
      σ.auxDef_9070 N c (k * σ.auxDef_1669 ^ 2) u' *
        (σ.polyDef_168 E N c * derivative (E σ.aux_decl_918) ^ (σ.auxDef_1669 - 1)) ^ k) ≤ G^[i + 30] b :=
    hG.up (ν.aux_sym_3472.aux_lem_490 hG (hG.up hB (by omega))
      (ν.aux_sym_3472.aux_sym_351 hG (hG.up hC (by omega)) (ν.aux_sym_3472.aux_sym_32 hG hD (hG.up hk (by omega))))) (by omega)
  exact (of_poly_ring_hom_lem_6 π E N c k u u').2
    (h.of_poly_lem_42 hG (i := i + 30) hm (hG.up (hE _) (by omega)) hF ((of_poly_ring_hom_lem_6 ρ E N c k u u').1 H))

section Core

variable (h : AuxNs3129 ν (G^[i + 60] b) π ρ) (hσ : σ.AuxNs5898 (G^[i] b)) {x : σ.AuxInd2 → R}
  (hx : ∀ l, ν.size (x l) ≤ G^[i] b) (H : AuxNs38.Core fun l => ρ (x l))
include h hσ hx H

private theorem aux_lem_17136 (c : σ.Γ) :
    AuxNs4957 (fun a q => π (x (.irred c a q))) fun a => aux_decl_533 (AuxNs38.aux_sym_4716 (fun l => π (x l)) c)
      (derivative (AuxNs38.aux_sym_4716 (fun l => π (x l)) c)) (aux_decl_703 A σ.auxDef_1669 a) %ₘ
        AuxNs38.aux_sym_4716 (fun l => π (x l)) c := by
  have hE : ν.aux_sym_3472.size (AuxNs38.aux_sym_4716 x c) ≤ G^[i + 10] b := hσ.aux_le_lem_1197 hG hx c
  have hp : σ.auxDef_1669 ≤ G^[i + 3] b := hσ.aux_le_lem_3215 hG
  refine aux_lem_16283 hG (i := i + 42) (h.aux_decl_44 hG (by omega)) (l := fun a q => .irred c a q)
    (fun a => ((aux_lem_7213 c).aux_decl_533 (aux_lem_7213 c).aux_lem_224 (AuxNs5742.aux_decl_703 _ a)).of_poly_lem_4
      (aux_lem_7213 c) fun _ _ y => AuxNs38.poly_lem_7 y c)
    (hG.up (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 1) (by norm_num)) hp) (by omega)) (fun w => hG.up (hx w) (by omega))
    (fun a => ?_) (H.irred c)
  exact ν.aux_decl_80.aux_le_lem_7101 hG (i := i + 34)
    (ν.aux_le_lem_3561 hG (hG.up hE (by omega)) (ν.aux_decl_80.aux_sym_3250 hG hE)
      (ν.aux_le_lem_9665 hG (hG.up hp (by omega)) a))
    (hG.up hE (by omega))

private theorem aux_lem_30578 (c : σ.Γ) :
    AuxNs38.aux_sym_4716 (fun l => π (x l)) c ∣
      AuxNs38.aux_sym_1845 (fun l => π (x l)) c (σ.s c 0) * AuxNs38.polyDef_17 (fun l => π (x l)) c -
      derivative (AuxNs38.aux_sym_4716 (fun l => π (x l)) c) ^ (4 * σ.auxDef_1669 + 1) := by
  have hE : ν.aux_sym_3472.size (AuxNs38.aux_sym_4716 x c) ≤ G^[i + 10] b := hσ.aux_le_lem_1197 hG hx c
  have hp : σ.auxDef_1669 ≤ G^[i + 3] b := hσ.aux_le_lem_3215 hG
  refine of_poly_lem_103 hG (i := i + 16) (h.aux_decl_44 hG (by omega)) (aux_lem_7213 c)
    (((aux_lem_32214 c (σ.s c 0)).mul (AuxNs5742.aux_decl_762 fun q => .unit c q)).aux_sym_60
      ((aux_lem_7213 c).aux_lem_224.pow (4 * σ.auxDef_1669 + 1))) (AuxNs38.poly_lem_7 x c) (hG.up hE (by omega)) ?_
    (H.unit c)
  exact ν.aux_sym_3472.aux_lem_490 hG
    (hG.up (ν.aux_sym_3472.aux_sym_351 hG (hσ.aux_le_lem_2444 hG hx c _) (hσ.aux_le_lem_5618 hG hx c)) (by omega))
    (ν.aux_sym_3472.aux_sym_32 hG (hG.up (ν.aux_decl_80.aux_sym_3250 hG hE) (by omega))
      (hG.up (hG.aux_le_lem_105 (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 1) (by norm_num)) hp)) (by omega)))

private theorem aux_lem_8434 (c : σ.Γ) :
    AuxNs4957 (fun (_ : Unit) q => π (x (.nonzero c q))) fun _ =>
      (AuxNs38.polyDef_198 (fun l => π (x l)) (σ.s c 0) *
          σ.polyDef_147 (AuxNs38.aux_sym_4716 (fun l => π (x l))) (AuxNs38.polyDef_198 (fun l => π (x l))) c) %ₘ
        AuxNs38.polyDef_45 (fun l => π (x l)) := by
  have hE : ∀ c, ν.aux_sym_3472.size (AuxNs38.aux_sym_4716 x c) ≤ G^[i + 10] b := hσ.aux_le_lem_1197 hG hx
  have hN : ∀ t, ν.aux_sym_3472.size (AuxNs38.polyDef_198 x t) ≤ G^[i + 10] b := hσ.aux_le_lem_2444 hG hx σ.aux_decl_918
  have hp : σ.auxDef_1669 ≤ G^[i + 3] b := hσ.aux_le_lem_3215 hG
  have aux_sym_10215 : ν.aux_sym_3472.size (σ.polyDef_147 (AuxNs38.aux_sym_4716 x) (AuxNs38.polyDef_198 x) c) ≤ G^[i + 24] b :=
    (hσ.mono (hG.aux_sym_3857 (by omega) le_rfl)).le_of_poly_lem_80 hG hE hN c
  refine aux_lem_16283 hG (i := i + 33) (h.aux_decl_44 hG (by omega)) (α := Unit) (l := fun _ q => .nonzero c q)
    (fun _ => ((aux_lem_32214 σ.aux_decl_918 (σ.s c 0)).mul (aux_lem_9906 c)).of_poly_lem_4
      (aux_lem_7213 σ.aux_decl_918) fun _ _ y => AuxNs38.poly_lem_7 y σ.aux_decl_918)
    (hG.up (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 2) (by norm_num)) (hG.aux_sym_32 hp (hG.aux_le_lem_107 (i := i + 1) (by norm_num))))
      (by omega))
    (fun w => hG.up (hx w) (by omega)) (fun _ => ?_) (H.nonzero c)
  exact ν.aux_decl_80.aux_le_lem_7101 hG (i := i + 25)
    (ν.aux_sym_3472.aux_sym_351 hG (hG.up (hN _) (by omega)) aux_sym_10215) (hG.up (hE _) (by omega))

private theorem aux_lem_12303 :
    AuxNs38.polyDef_45 (fun l => π (x l)) ∣
        AuxNs38.polyDef_198 (fun l => π (x l)) (σ.s σ.aux_decl_918 1) -
          C X * AuxNs38.polyDef_198 (fun l => π (x l)) (σ.s σ.aux_decl_918 0) ∧
      AuxNs38.polyDef_45 (fun l => π (x l)) ∣
        AuxNs38.polyDef_198 (fun l => π (x l)) (σ.s σ.aux_decl_918 2) -
          Y * AuxNs38.polyDef_198 (fun l => π (x l)) (σ.s σ.aux_decl_918 0) := by
  have hE : ν.aux_sym_3472.size (AuxNs38.polyDef_45 x) ≤ G^[i + 10] b := hσ.aux_le_lem_1197 hG hx _
  have hN : ∀ t, ν.aux_sym_3472.size (AuxNs38.polyDef_198 x t) ≤ G^[i + 10] b := hσ.aux_le_lem_2444 hG hx σ.aux_decl_918
  constructor
  · refine of_poly_lem_103 hG (i := i + 12) (h.aux_decl_44 hG (by omega)) (aux_lem_7213 σ.aux_decl_918)
      ((aux_lem_32214 _ (σ.s σ.aux_decl_918 1)).aux_sym_60 (AuxNs5742.poly_lem_141.mul (aux_lem_32214 _ (σ.s σ.aux_decl_918 0))))
      (AuxNs38.poly_lem_7 x _) (hG.up hE (by omega)) ?_ H.aux_sym_5966
    exact ν.aux_sym_3472.aux_lem_490 hG (hG.up (hN _) (by omega))
      (ν.aux_sym_3472.aux_sym_351 hG (ν.aux_decl_80.aux_sym_7420 hG (ν.aux_le_lem_6656 hG (i := i + 9))) (hN _))
  · refine of_poly_lem_103 hG (i := i + 12) (h.aux_decl_44 hG (by omega)) (aux_lem_7213 σ.aux_decl_918)
      ((aux_lem_32214 _ (σ.s σ.aux_decl_918 2)).aux_sym_60 (AuxNs5742.poly_lem_15.mul (aux_lem_32214 _ (σ.s σ.aux_decl_918 0))))
      (AuxNs38.poly_lem_7 x _) (hG.up hE (by omega)) ?_ H.aux_sym_10859
    exact ν.aux_sym_3472.aux_lem_490 hG (hG.up (hN _) (by omega))
      (ν.aux_sym_3472.aux_sym_351 hG (ν.aux_decl_80.aux_le_lem_6656 hG (i := i + 9)) (hN _))

private theorem aux_lem_3625 (c : σ.Γ) :
    AuxNs38.polyDef_45 (fun l => π (x l)) ∣
      σ.auxDef_9070 (AuxNs38.polyDef_198 (fun l => π (x l))) c σ.auxDef_1669 (AuxNs38.aux_sym_4716 (fun l => π (x l)) c) := by
  have hE : ∀ c, ν.aux_sym_3472.size (AuxNs38.aux_sym_4716 x c) ≤ G^[i + 10] b := hσ.aux_le_lem_1197 hG hx
  refine of_poly_lem_103 hG (i := i + 18) (h.aux_decl_44 hG (by omega)) (aux_lem_7213 σ.aux_decl_918)
    (AuxNs38.aux_lem_21840 (fun t => aux_lem_32214 σ.aux_decl_918 t) (aux_lem_7213 c) c σ.auxDef_1669)
    (AuxNs38.poly_lem_7 x _) (hG.up (hE _) (by omega)) ?_ (H.eqn c)
  exact AuxNs38.le_of_poly_lem_34 hG (hσ.aux_le_lem_2444 hG hx σ.aux_decl_918) c (hG.up (hσ.aux_le_lem_3215 hG) (by omega)) (hE c)

private theorem aux_lem_10497 (c : σ.Γ) (t : σ.aux_sym_4509) :
    σ.AuxNs260 (AuxNs38.aux_sym_4716 (fun l => π (x l))) (AuxNs38.polyDef_198 (fun l => π (x l))) c (σ.wt t)
      (AuxNs38.polyDef_198 (fun l => π (x l)) t) (AuxNs38.aux_sym_1845 (fun l => π (x l)) c t) := by
  have h_step_54755 : AuxNs38.aux_sym_4716 (fun l => ρ (x l)) = fun c => (AuxNs38.aux_sym_4716 x c).map (mapRingHom ρ) :=
    funext fun c => AuxNs38.eq_of_ring_hom_lem_14 ρ x c
  have h_step_19978 : AuxNs38.polyDef_198 (fun l => ρ (x l)) = fun t => (AuxNs38.polyDef_198 x t).map (mapRingHom ρ) :=
    funext fun t => AuxNs38.eq_of_ring_hom_lem_207 ρ x _ t
  have h_step_3313 : AuxNs38.aux_sym_4716 (fun l => π (x l)) = fun c => (AuxNs38.aux_sym_4716 x c).map (mapRingHom π) :=
    funext fun c => AuxNs38.eq_of_ring_hom_lem_14 π x c
  have h_step_8156 : AuxNs38.polyDef_198 (fun l => π (x l)) = fun t => (AuxNs38.polyDef_198 x t).map (mapRingHom π) :=
    funext fun t => AuxNs38.eq_of_ring_hom_lem_207 π x _ t
  have H' := H.transition c t
  rw [h_step_54755, h_step_19978, AuxNs38.eq_of_ring_hom_lem_207] at H'
  rw [h_step_3313, h_step_8156, AuxNs38.eq_of_ring_hom_lem_207]
  exact (h.aux_decl_44 hG (i := i + 50) (by omega)).aux_sym_275 hG (i := i + 10) (hσ.mono (hG.aux_sym_3857 (by omega) le_rfl))
    (AuxNs38.poly_lem_7 x _) (hσ.aux_le_lem_1197 hG hx) (hσ.aux_le_lem_2444 hG hx _) (hG.up (hσ.weight t) (by omega))
    (hσ.aux_le_lem_2444 hG hx _ t) (hσ.aux_le_lem_2444 hG hx c t) H'

private theorem sum_lem_31 (k : Fin 2) (j : Fin 3) :
    AuxNs38.polyDef_45 (fun l => π (x l)) ∣
      AuxNs38.polyDef_198 (fun l => π (x l)) (σ.s (σ.base k) j) ^ (4 * σ.auxDef_1669 + 1) -
      ∑ k', σ.auxDef_9070 (AuxNs38.polyDef_198 (fun l => π (x l))) (σ.base k') (3 * σ.auxDef_1669 + 1)
          (AuxNs38.polyDef_74 (fun l => π (x l)) k j k') *
        (AuxNs38.polyDef_198 (fun l => π (x l)) (σ.s (σ.base k') 0) *
          σ.polyDef_147 (AuxNs38.aux_sym_4716 (fun l => π (x l))) (AuxNs38.polyDef_198 (fun l => π (x l))) (σ.base k')) := by
  have hE : ∀ c, ν.aux_sym_3472.size (AuxNs38.aux_sym_4716 x c) ≤ G^[i + 10] b := hσ.aux_le_lem_1197 hG hx
  have hN : ∀ t, ν.aux_sym_3472.size (AuxNs38.polyDef_198 x t) ≤ G^[i + 10] b := hσ.aux_le_lem_2444 hG hx σ.aux_decl_918
  have hp : σ.auxDef_1669 ≤ G^[i + 3] b := hσ.aux_le_lem_3215 hG
  have aux_sym_10215 : ∀ c, ν.aux_sym_3472.size (σ.polyDef_147 (AuxNs38.aux_sym_4716 x) (AuxNs38.polyDef_198 x) c) ≤ G^[i + 24] b :=
    (hσ.mono (hG.aux_sym_3857 (by omega) le_rfl)).le_of_poly_lem_80 hG hE hN
  have h3 : 3 * σ.auxDef_1669 + 1 ≤ G^[i + 10] b :=
    hG.up (hG.aux_le_lem_105 (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 1) (by norm_num)) hp)) (by omega)
  refine of_poly_lem_103 hG (i := i + 28) (h.aux_decl_44 hG (by omega)) (aux_lem_7213 σ.aux_decl_918)
    (((aux_lem_32214 _ (σ.s (σ.base k) j)).pow (4 * σ.auxDef_1669 + 1)).aux_sym_60 (AuxNs5742.aux_sym_39 Finset.univ fun k' _ =>
      (AuxNs38.aux_lem_21840 (fun t => aux_lem_32214 σ.aux_decl_918 t) (AuxNs5742.aux_decl_762 fun q => .cover k j k' q)
        (σ.base k') (3 * σ.auxDef_1669 + 1)).mul ((aux_lem_32214 _ (σ.s (σ.base k') 0)).mul (aux_lem_9906 (σ.base k')))))
    (AuxNs38.poly_lem_7 x _) (hG.up (hE _) (by omega)) ?_ (H.cover k j)
  have hcard : (Finset.univ : Finset (Fin 2)).card ≤ G^[i + 26] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.aux_le_lem_107 (by norm_num)
  refine ν.aux_sym_3472.aux_lem_490 hG (hG.up (ν.aux_sym_3472.aux_sym_32 hG (hN _)
    (hG.up (hG.aux_le_lem_105 (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 1) (by norm_num)) hp)) (by omega))) (by omega))
    (ν.aux_sym_3472.aux_lem_504 hG hcard fun k' _ => ?_)
  exact ν.aux_sym_3472.aux_sym_351 hG
    (hG.up (AuxNs38.le_of_poly_lem_34 hG hN (σ.base k') h3 (hσ.aux_le_lem_5076 hG hx k j k')) (by omega))
    (ν.aux_sym_3472.aux_sym_351 hG (hG.up (hN _) (by omega)) (aux_sym_10215 _))

private theorem aux_lem_22653 : σ.auxDef_10965 (AuxNs38.aux_sym_4716 (fun l => π (x l))) (AuxNs38.polyDef_198 (fun l => π (x l))) := by
  have hN : ∀ t, ν.aux_sym_3472.size (AuxNs38.polyDef_198 x t) ≤ G^[i + 10] b := hσ.aux_le_lem_2444 hG hx σ.aux_decl_918
  have hE : ν.aux_sym_3472.size (AuxNs38.polyDef_45 x) ≤ G^[i + 10] b := hσ.aux_le_lem_1197 hG hx _
  have hp : σ.auxDef_1669 ≤ G^[i + 3] b := hσ.aux_le_lem_3215 hG
  have hn : ∀ {e : ℕ}, e ≤ 1000 → e ≤ G^[i + 10] b := fun he => hG.aux_le_lem_107 (i := i + 8) he
  refine of_poly_lem_103 hG (i := i + 19) (h.aux_decl_44 hG (by omega)) (aux_lem_7213 σ.aux_decl_918)
    (((aux_lem_32214 _ (σ.s (σ.base 1) 0)).pow 19).aux_sym_60
      (((aux_lem_32214 _ (σ.inf 0)).mul ((aux_lem_32214 _ (σ.s σ.aux_decl_918 0)).pow 9)).add
        ((aux_lem_32214 _ (σ.inf 1)).mul (((aux_lem_32214 _ (σ.s σ.aux_decl_918 0)).pow 8).mul
          ((aux_lem_7213 σ.aux_decl_918).aux_lem_224.pow (4 * σ.auxDef_1669))))))
    (AuxNs38.poly_lem_7 x _) (hG.up hE (by omega)) ?_ H.inf
  exact ν.aux_sym_3472.aux_lem_490 hG (hG.up (ν.aux_sym_3472.aux_sym_32 hG (hN _) (hn (by norm_num))) (by omega))
    (hG.up (ν.aux_sym_3472.aux_sym_266 hG
      (hG.up (ν.aux_sym_3472.aux_sym_351 hG (hG.up (hN _) (by omega)) (ν.aux_sym_3472.aux_sym_32 hG (hN _) (hn (by norm_num))))
        (by omega))
      (ν.aux_sym_3472.aux_sym_351 hG (hG.up (hN _) (by omega)) (ν.aux_sym_3472.aux_sym_351 hG
        (hG.up (ν.aux_sym_3472.aux_sym_32 hG (hN _) (hn (by norm_num))) (by omega))
        (ν.aux_sym_3472.aux_sym_32 hG (ν.aux_decl_80.aux_sym_3250 hG hE)
          (hG.up (hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 1) (by norm_num)) hp) (by omega))))))
      (by omega))

end Core

theorem AuxNs3129.aux_sym_216 (h : AuxNs3129 ν (G^[i + 60] b) π ρ) (hσ : σ.AuxNs5898 (G^[i] b)) {x : σ.AuxInd2 → R}
    (hx : ∀ l, ν.size (x l) ≤ G^[i] b) (H : AuxNs38.Core fun l => ρ (x l)) : AuxNs38.Core fun l => π (x l) :=
  ⟨aux_lem_17136 hG h hσ hx H, aux_lem_30578 hG h hσ hx H, aux_lem_8434 hG h hσ hx H, (aux_lem_12303 hG h hσ hx H).1,
    (aux_lem_12303 hG h hσ hx H).2, aux_lem_3625 hG h hσ hx H, aux_lem_10497 hG h hσ hx H, sum_lem_31 hG h hσ hx H,
    aux_lem_22653 hG h hσ hx H⟩

end aux_sym_5167.aux_sym_3096
