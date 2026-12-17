import Proofs.General.Card32
import Proofs.General.AuxLeLemmas198
import Proofs.MvPolynomial.MvpolySubmoduleLe2
import Proofs.MvPolynomial.MvpolyMatrixSubmodule18
import Proofs.MvPolynomial.MvpolyMatrixTrace5

set_option autoImplicit false
namespace aux_sym_4729.AuxNs619
open aux_sym_9078 aux_sym_3620

theorem aux_sym_6135 {x : ℕ} : ack 5 (x + 999) ≤ A 2 x ∨ x < 999 := (lt_or_ge x 999).symm.imp_left fun h => by
  have : x + 999 ≤ ack 6 x := le_trans (by nlinarith [Nat.pow_le_pow_right (show 0 < x by omega) (show 2 ≤ x by omega)]) (AuxNs4961.aux_sym_212 x)
  exact ack_le_ack (by decide) this
theorem aux_sym_253 {x : ℕ} (B : aux_sym_6058 x) {k : ℕ} (h : k ≤ 400 := by decide) : E k x ≤ A 2 x :=
  ((aux_le_lem_7764 (lt_ack_right 5 x).le k).trans (ack_le_ack le_rfl (by omega))).trans (aux_sym_6135.resolve_right (not_lt.2 (le_trans (by decide) B)))
theorem aux_sym_807 (aux_sym_6055 : ∀ g M, 0 < M → ∀ T, T ∈ aux_sym_1465 g M ↔ aux_sym_9078.aux_sym_6091.finsetCardDef_52 T) (good : auxDef_1748) (aux_sym_6827 : auxDef_13752) (eqn : auxDef_9641) (aux_sym_1982 : auxDef_9219) (aux_sym_8875 : auxDef_1058)
    (aux_sym_407 : submoduleDef_53) (n1 : matrixCardDef_2) (aux_sym_9071 : auxDef_3717) (aux_sym_9878 : matrixTraceSubmoduleDef_2) : auxDef_2420 := fun g R B h => by
  have hM : 0 < 3 * aux_sym_3620.aux_sym_5807 g := mul_pos three_pos (Nat.factorial_pos _)
  have m : 3 * aux_sym_3620.aux_sym_5807 g ≤ A 4 R := AuxNs4961.aux_sym_255 B (AuxNs4961.aux_sym_2745 B (by decide)) (AuxNs4961.aux_sym_3081 B ((ack_le_ack le_rfl (by omega)).trans
    (aux_sym_6135.resolve_right (not_lt.2 (le_trans (by decide) B)))))
  have d3 : 3 ∣ 3 * aux_sym_3620.aux_sym_5807 g := dvd_mul_right _ _
  have aux_sym_1573 := good g _ hM (dvd_mul_left _ _)
  generalize 3 * aux_sym_3620.aux_sym_5807 g = M at *
  have aux_sym_3389 : E 20 M ≤ A 6 R := ((aux_le_lem_7464 20 m).trans (aux_sym_253 (AuxNs4961.aux_sym_7269 B))).trans_eq AuxNs4961.aux_eq_lem_6854
  generalize E 20 M = b at aux_sym_1573 aux_sym_3389
  have aux_sym_8675 := aux_sym_1573.aux_sym_7269
  have u : ∀ {a k}, a ≤ E k b → k ≤ 400 → a ≤ A 9 R := fun p q =>
    AuxNs4961.up ((p.trans ((aux_le_lem_7464 _ aux_sym_3389).trans (aux_sym_253 (AuxNs4961.aux_sym_7269 B) q))).trans_eq AuxNs4961.aux_eq_lem_6854)
  obtain ⟨e1, e2⟩ := aux_sym_6827 g M b aux_sym_1573
  have lv : aux_sym_9078.aux_sym_6091.AuxNs34 g M := ⟨dvd_trans ⟨4, rfl⟩ aux_sym_1573.dvd, ⟨_, aux_sym_1573.aux_sym_5190, aux_sym_6055 g M hM⟩, aux_sym_1573.aux_sym_7594, _, e1⟩
  have t := aux_sym_1982 g M _ lv ⟨aux_sym_1573.mono (aux_le_lem_6896 30 b), e1, (eqn g M b aux_sym_1573 lv).mono (up le_rfl)⟩
  rw [aux_eq_lem_9873] at t
  have c := aux_sym_8875 g M _ (aux_sym_8675.E _) (aux_sym_8093 _ aux_sym_1573.aux_sym_1786) hM (aux_sym_8093 _ aux_sym_1573.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) t
  rw [aux_eq_lem_9873] at c
  have io : Fintype.card (aux_sym_6975 g) ≤ E 1 b := by
    rw [Fintype.card_sum, Fintype.card_fin]; exact aux_sym_10407 aux_sym_8675 (.add (.aux_decl_256 aux_sym_1573.aux_sym_1786) (.aux_decl_256 aux_sym_1573.aux_sym_1786))
  have aux_sym_5381 : (0 : ℝ) < 1 / aux_sym_9078.N.aux_sym_27 g := one_div_pos.2 (by exact_mod_cast aux_sym_9078.N.aux_lt_lem_743 g)
  obtain ⟨c₁, p1, aux_sym_9858⟩ := aux_sym_9071 g _ aux_sym_5381 b aux_sym_8675 aux_sym_1573.aux_sym_1786 (by rw [one_div, inv_inv]; exact_mod_cast aux_sym_1573.red.2.2)
  obtain ⟨c₂, p2, s1⟩ := n1 (aux_sym_6975 g) c₁ aux_sym_9858.1 _ (aux_sym_8675.E 2) (up io) p1
  rw [aux_eq_lem_9873] at p2
  have aux_sym_10146 := lt_min aux_sym_9858.1 s1.1
  obtain ⟨C, aux_sym_838, aux_sym_4813⟩ := aux_sym_9878 (aux_sym_6975 g × aux_sym_6975 g) _ (pow_pos aux_sym_10146 2) _ (aux_sym_8675.E 4) (by
    rw [Fintype.card_prod]; exact aux_sym_302 aux_sym_8675 (.mul (.aux_decl_256 (up io)) (.aux_decl_256 (up io)))) (by
    rw [← inv_pow]
    refine aux_decl_526 aux_sym_8675 (.pow (.aux_decl_256 (inv_pos.2 aux_sym_10146).le ?_) .aux_sym_373)
    rcases min_choice c₁ c₂ with e | e <;> rw [e]
    exacts [aux_le_lem_10282 p1, p2])
  rw [aux_eq_lem_9873] at aux_sym_838
  exact ⟨u io (by decide), ⟨M, AuxNs4961.up m, hM, (Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 3) (n := 4) (by decide) d3
    (dvd_trans ⟨16, rfl⟩ aux_sym_1573.dvd) :), ⟨_, _, aux_sym_1573.base⟩, aux_sym_1573.aux_sym_7594, _, u le_rfl (by decide), _, u le_rfl (by decide), c⟩,
    (aux_sym_407 g b aux_sym_8675 aux_sym_1573.aux_sym_1786).imp fun _ p => ⟨u p.1 (by decide), p.2⟩, _, c₁, c₂, C,
    ⟨aux_sym_5381, fun τ m => (aux_sym_1573.red.1 τ m).imp fun _ => aux_sym_1573.red.2.1 _⟩, aux_sym_9858, s1, aux_sym_4813, aux_sym_838.trans (Nat.cast_le.2 (u le_rfl (by decide)))⟩
end aux_sym_4729.AuxNs619
