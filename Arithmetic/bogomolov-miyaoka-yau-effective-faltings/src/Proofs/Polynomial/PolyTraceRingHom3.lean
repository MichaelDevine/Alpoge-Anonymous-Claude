module
public import Proofs.Polynomial.PolyRingHomEq2
public import Proofs.Polynomial.PolyTraceRingHom
public import Proofs.Polynomial.PolyRingHomFinset9
public import Proofs.Polynomial.PolyTraceLe
public import Proofs.Polynomial.PolyRingHomSubringEq3

@[expose] public section

noncomputable section

open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : AuxStruct2 R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {s : AuxNs1294} {ψ φ : Type}
include hG

theorem AuxNs3129.aux_lem_20283 (h : AuxNs3129 ν (G^[i + 80] b) π ρ) (hs : s.AuxNs5898 (G^[i] b)) {c : AuxNs6733 s φ}
    (hc : c.AuxNs5898 (G^[i] b)) {t : AuxNs1784 s φ R} (ht : t.AuxNs5898 ν (G^[i] b))
    (H : (t.ringHomDef_94 ρ).AuxNs5487 c) : (t.ringHomDef_94 π).AuxNs5487 c := by
  have key : ∀ x y : R, ν.size x ≤ G^[i + 79] b → ν.size y ≤ G^[i + 79] b → ρ x = ρ y → π x = π y :=
    fun x y hx hy hxy => h.eq hG hx hy hxy
  have hε : ∀ f, 8 * c.ε f ≤ G^[i + 2] b := fun f => hG.aux_le_lem_107 (by have := c.aux_sym_4997 f; omega)
  have hq : ∀ f, ν.size (t.base.aux_sym_4614 ^ (8 * c.ε f)) ≤ G^[i + 3] b := fun f =>
    ν.aux_sym_32 hG (hG.up ht.base.aux_sym_4614 (by omega)) (hε f)
  refine ⟨(h.aux_decl_44 hG (i := i + 60) (by omega)).aux_lem_19222 hG hs ht.base H.base,
    h.aux_lem_17309 hG hs ht.base ht.classes H.classes, fun f => ?_, fun f a => ?_, fun f k hk hk' => ?_,
    fun f a => ?_⟩
  · show π _ = 1
    rw [← map_one π]
    exact key _ _ (hG.up (ht.classes.scale f _) (by omega)) (ν.aux_sym_95 hG) (by rw [map_one]; exact H.fld_1469 f)
  · show π _ * π _ = π _ ^ _
    rw [← map_mul, ← map_pow]
    refine key _ _ (hG.up (ν.aux_sym_351 hG (ht.quotient f a) (ht.classes.scale f _)) (by omega))
      (hG.up (hq f) (by omega)) ?_
    rw [map_mul, map_pow]
    exact H.fld_1056 f a
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hA : c.A * c.ε f ≤ G^[i] b :=
      (Nat.mul_le_mul_left c.A (c.aux_sym_4997 f)).trans (by rw [mul_one]; exact hc.aux_sym_930)
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.aux_sym_32 hG ht.base.aux_sym_4614 hA) (by omega)) ?_
    rw [map_pow]
    exact H.fld_1550 f k hk hk'
  · have hcard : (Finset.univ : Finset (Fin (auxDef_6044 s.σ.g 4))).card ≤ G^[i + 6] b := by
      rw [Finset.card_univ, Fintype.card_fin]
      exact aux_le_lem_10246 hG (i := i + 2) (hG.up hs.model.aux_sym_2928 (by omega)) (hG.aux_le_lem_107 (by norm_num))
    have hx : ν.size (∑ l, t.M f l * ((t.classes.table f (c.line f l)).τ (c.aux_sym_9169 f l a)).coeff (c.index f l)) ≤
        G^[i + 7] b :=
      ν.aux_lem_504 hG hcard fun l _ => hG.up (ν.aux_sym_351 hG (hG.up (ht.matrix f l) (by omega))
        (ν.aux_le_lem_10105 hG ((ht.classes.table f _).trace _) _)) (by omega)
    have hy : ν.size (if a = c.pivot then t.base.U * t.base.q ^ (8 * c.ε f) * t.classes.scale f (s.auxDef_2542 a)
        else 0) ≤ G^[i + 5] b :=
      ν.aux_le_lem_6902 hG (ν.aux_sym_351 hG (ν.aux_sym_351 hG (hG.up ht.base.U (by omega))
        (ν.aux_sym_32 hG (hG.up ht.base.q (by omega)) (hε f))) (hG.up (ht.classes.scale f _) (by omega)))
        (ν.aux_le_lem_111 hG)
    have hxy := key _ _ (hG.up hx (by omega)) (hG.up hy (by omega)) (by
      have := H.dual f a
      simp only [AuxNs1784.ringHomDef_94, aux_sym_10522.ringHomDef_94, AuxNs1848.ringHomDef_94, AuxNs1363.ringHomDef_94, coeff_map] at this
      simp only [map_sum, map_mul, map_pow, apply_ite ρ, map_zero]
      exact this)
    simp only [map_sum, map_mul, map_pow, apply_ite π, map_zero] at hxy
    simp only [AuxNs1784.ringHomDef_94, aux_sym_10522.ringHomDef_94, AuxNs1848.ringHomDef_94, AuxNs1363.ringHomDef_94, coeff_map]
    exact hxy

theorem AuxNs3129.aux_lem_8014 (h : AuxNs3129 ν (G^[i + 80] b) π ρ) (hs : s.AuxNs5898 (G^[i] b)) {c : AuxNs4972 s ψ φ}
    (hc : c.AuxNs5898 (G^[i] b)) {t : AuxNs4206 s ψ φ R} (ht : t.AuxNs5898 ν (G^[i] b))
    (H : (t.ringHomDef_94 ρ).AuxNs5487 c) : (t.ringHomDef_94 π).AuxNs5487 c := by
  have key : ∀ x y : R, ν.size x ≤ G^[i + 79] b → ν.size y ≤ G^[i + 79] b → ρ x = ρ y → π x = π y :=
    fun x y hx hy hxy => h.eq hG hx hy hxy
  have aux_sym_4595 : ∀ f, ν.size (t.small c f) ≤ G^[i] b := fun f => ht.aux_le_lem_6633 hG c f
  have aux_sym_1515 : ∀ k, ν.size (t.base.aux_sym_42 k) ≤ G^[i] b := fun k => ht.base.branch _
  refine ⟨(h.aux_decl_44 hG (i := i + 60) (by omega)).aux_lem_19222 hG hs ht.base H.base,
    h.aux_lem_17309 hG hs ht.base ht.classes H.classes,
    fun f => (h.aux_decl_44 hG (i := i + 60) (by omega)).aux_lem_19223 hG hs ht.base (ht.pair f) hc.power (H.pair f),
    fun f => ?_, fun f k hk => ?_, fun f j k hjk => ?_, fun f j k hjk => ?_⟩
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hE : 8 * (8 * s.σ.g - 8) * c.ε f ≤ G^[i + 4] b :=
      (Nat.mul_le_mul_left _ (c.aux_sym_4997 f)).trans (by
        rw [mul_one]
        exact hG.aux_sym_351 (hG.aux_le_lem_107 (i := i + 1) (by norm_num)) (aux_le_lem_5056 hG hs.model.aux_sym_2928))
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.aux_sym_32 hG (hG.up ht.base.q (by omega)) hE) (by omega)) ?_
    rw [map_pow]
    exact H.aux_sym_2450 f
  · show π _ = π _ ^ _
    rw [← map_pow]
    have hA : c.A * c.ε f ≤ G^[i] b :=
      (Nat.mul_le_mul_left c.A (c.aux_sym_4997 f)).trans (by rw [mul_one]; exact hc.aux_sym_930)
    refine key _ _ (hG.up (ht.classes.scale f _) (by omega))
      (hG.up (ν.aux_sym_32 hG ht.base.aux_sym_4614 hA) (by omega)) ?_
    rw [map_pow]
    exact H.fld_1550 f k hk
  · have := H.part f j k hjk
    rw [AuxNs4206.eq_of_ring_hom_lem_274, show (t.ringHomDef_94 ρ).base = t.base.ringHomDef_94 ρ from rfl, AuxNs1848.aux_eq_lem_16441,
      AuxNs1848.aux_eq_lem_16441] at this
    rw [AuxNs4206.eq_of_ring_hom_lem_274, show (t.ringHomDef_94 π).base = t.base.ringHomDef_94 π from rfl, AuxNs1848.aux_eq_lem_16441,
      AuxNs1848.aux_eq_lem_16441]
    change (π _ - π _) * π _ ^ _ = π _ ^ _ * π _
    change (ρ _ - ρ _) * ρ _ ^ _ = ρ _ ^ _ * ρ _ at this
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    rw [← map_sub, ← map_pow, ← map_pow, ← map_mul, ← map_mul] at this
    exact key _ _ (hG.up (ν.aux_sym_351 hG (ν.aux_lem_490 hG (aux_sym_1515 k) (aux_sym_1515 j)) (ν.aux_sym_32 hG (hG.up (aux_sym_4595 f) (by omega))
        (hG.up (hc.raise f j k) (by omega)))) (by omega))
      (hG.up (ν.aux_sym_351 hG (ν.aux_sym_32 hG (aux_sym_4595 f) (hc.lower f j k)) (hG.up (ht.part f j k) (by omega))) (by omega)) this
  · have := H.fld_1917 f j k hjk
    rw [AuxNs4206.eq_of_ring_hom_lem_274] at this
    rw [AuxNs4206.eq_of_ring_hom_lem_274]
    change π _ * π _ = _
    change ρ _ * ρ _ = _ at this
    rw [← map_mul]
    rw [← map_mul] at this
    exact key _ _ (hG.up (ν.aux_sym_351 hG (ht.part f j k) (ht.fld_1917 f j k)) (by omega)) (hG.up (aux_sym_4595 f) (by omega)) this

end aux_sym_5167.aux_sym_3096
