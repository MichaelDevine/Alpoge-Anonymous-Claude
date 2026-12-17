module
public import Proofs.MvPolynomial.MvpolyPolyRingHomEq20
public import Proofs.MvPolynomial.MvpolyAlgHomFinsetLe6

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs1276

theorem aux_exists_lem_284 {G : ℕ → ℕ} (hG : AuxNs32.aux_sym_309 G) (hG' : aux_sym_8606 G) (S : AuxNs1802) {g : ℕ} {θ : S.k}
    (hS : S.AuxNs3915 g θ) {L : Type} [Field L] [CharZero L] [Algebra S.k L] {τ : Type} [Fintype τ] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {η : S.G.AuxStruct13 L} {x : Fin (S.r + 1) → L} (hx : η.AuxNs346 x)
    (hs : ∀ l, aux_sym_9536 g y (x l)) {a : ℤ} (ha : a.natAbs ≤ g) :
    ∃ o z, S.ω.auxDef_5983 o z ∧ (a • η).AuxNs346 z ∧ ∀ l, aux_sym_9536 (G^[3 * g + 2] g) y (z l) := by
  rcases lt_trichotomy a 0 with h | h | h
  · obtain ⟨-, z, -, hz, hzs⟩ := S.aux_exists_lem_224 hG hG' hS hy (m := a.natAbs) (Int.natAbs_pos.2 h.ne) hx hs
    obtain ⟨o, w, hw, h_step_5868, hws⟩ := S.aux_exists_lem_381 hG hG' (hS.mono (hG'.aux_sym_582 _ g)) hy hz hzs
    have e : a = -((a.natAbs : ℕ) : ℤ) := by
      rw [← Int.natAbs_neg, Int.natAbs_of_nonneg (by linarith : 0 ≤ -a), neg_neg]
    refine ⟨o, w, hw, ?_, fun l => (hws l).mono ?_⟩
    · rw [e, neg_zsmul, natCast_zsmul]; exact h_step_5868
    · rw [← Function.iterate_add_apply]; exact hG'.aux_sym_3857 (by omega) le_rfl
  · subst h
    obtain ⟨o, z, hz, hPz, hzs⟩ := S.aux_exists_lem_463 hG hS hy hx hx hs hs
    refine ⟨o, z, hz, by simpa using hPz, fun l => (hzs l).mono ?_⟩
    exact hG'.aux_sym_3857 (i := 1) (by omega) le_rfl
  · obtain ⟨o, z, hz, hPz, hzs⟩ := S.aux_exists_lem_224 hG hG' hS hy (m := a.natAbs) (Int.natAbs_pos.2 h.ne') hx hs
    refine ⟨o, z, hz, ?_, fun l => (hzs l).mono (hG'.aux_sym_3857 (by omega) le_rfl)⟩
    have e : a = ((a.natAbs : ℕ) : ℤ) := (Int.natAbs_of_nonneg h.le).symm
    rw [e, natCast_zsmul]
    exact hPz

end AuxNs1276

open AuxNs1276 in
theorem aux_lem_18518 : auxDef_2154 := by
  intro G G' aux_sym_5952 hT S g θ hS Ω _ _ _ _ τ _ v n η b a hcard aux_sym_6589 hη
  have hG' : aux_sym_8606 G := aux_sym_5952.1
  have hR : AuxNs32.aux_sym_309 G := hT.1.2.1
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.E Ω).injective
  have hy : AlgebraicIndependent ℚ v := (S.aux_iff_lem_1309 v).1 aux_sym_6589
  have h_step_12338 : ∀ i, ∃ o z, S.ω.auxDef_5983 o z ∧ (a i • η i).AuxNs346 z ∧ ∀ l, aux_sym_9536 (G^[3 * g + 2] g) v (z l) :=
    fun i => aux_exists_lem_284 hR hG' S hS hy (hη i).1 (hη i).2.2 (hη i).2.1
  choose o z hz hPz hzs using h_step_12338
  have hM : g ≤ G^[3 * g + 2] g := hG'.aux_sym_582 _ g
  obtain ⟨o', y, hy', h_step_33559, aux_sym_3988⟩ :=
    S.sum_exists_lem_3 hR hG' (hS.mono hM) hy (Nat.succ_pos n) (fun i => a i • η i) z hPz hzs
  refine ⟨o', y, hy', h_step_33559, fun l => (aux_sym_3988 l).mono ?_⟩
  have hn : n ≤ g := by omega
  have aux_sym_10106 : 6 * (g + 1) ≤ G^[2 + 1] g :=
    hG'.aux_sym_351 (by have := hG'.aux_le_lem_4309 g; omega) (by have := hG'.aux_le_lem_9459 2 g; omega)
  have hle : 3 * (n + 1) + (3 * g + 2) ≤ G^[99] g := by
    have := hG'.up aux_sym_10106 (j := 99) (by norm_num); omega
  rw [← Function.iterate_add_apply]
  exact (hG'.aux_le_lem_5661 hle).trans (by simpa using aux_sym_5952.2 g)

end AuxNs3019.AuxNs3294
