import Proofs.General.AuxLemmas450
import Proofs.General.AuxLemmas125
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq4
import Proofs.MvPolynomial.MvpolyMatrixDetLe9
import Proofs.MvPolynomial.MvpolySubmoduleIdeal17
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq25
import Proofs.General.Det7
set_option autoImplicit false

namespace AuxNs3345.Z
open AuxNs6005 AuxNs6005.Z AuxNs3482 AuxNs3482.C Function Matrix
attribute [local irreducible] aux_sym_8248
theorem aux_sym_106 {k b c d w m G ω : ℝ} (aux_sym_5336 : 1 ≤ k) (x0 : 0 ≤ b * c) (d1 : 1 ≤ d) (m1 : 1 ≤ m) (aux_sym_6643 : 0 ≤ w) (aux_sym_3848 : 0 ≤ ω) (c1 : 4 * (k * k * (b * c) * d) ≤ m)
    (c2 : m * (w + 1) ≤ G) : b * (c * ((d * (k * (G * ω)) + w * ω) / m + ω)) ≤ G * ω / k := by
  have m0 := one_pos.trans_le m1
  have aux_sym_5270 := one_pos.trans_le aux_sym_5336
  have aux_sym_4746 : 0 ≤ G := le_trans (by positivity) c2
  have a0 := mul_nonneg aux_sym_5270.le x0
  have a1 : k * (b * c) ≤ k * (b * c) * (k * d) := le_mul_of_one_le_right a0 (one_le_mul_of_one_le_of_one_le aux_sym_5336 d1)
  have a2 : w + m ≤ G := le_trans (by linarith [le_mul_of_one_le_left aux_sym_6643 m1]) c2
  have a3 : k * (b * c) * (d * (k * G) + w + m) ≤ G * m := by
    linarith [mul_le_mul_of_nonneg_right c1 aux_sym_4746, mul_le_mul a1 a2 (add_nonneg aux_sym_6643 m0.le) (a0.trans a1), mul_nonneg aux_sym_4746 m0.le]
  rw [le_div_iff₀ aux_sym_5270, div_add' _ _ _ m0.ne', ← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ m0]
  linarith [mul_le_mul_of_nonneg_right a3 aux_sym_3848]
theorem aux_eq_lem_7231 (f : ℕ → ℕ) (x : ℕ) : f^[3] x = f (f (f x)) := rfl
theorem aux_eq_lem_2602 (f : ℕ → ℕ) (x : ℕ) : f^[4] x = f (f (f (f x))) := rfl
theorem aux_decl_503 [AuxNs51] (aux_sym_8571 : auxDef_13442) (aux_sym_838 : aux_sym_7320) (cr : aux_sym_10572) (en : auxDef_11421) {M κ δ k G : ℕ} {D : aux_sym_9860 M κ δ} (o : D.AuxNs149 k G) (aux_sym_4537 : D.aux_sym_9930) (a : W (aux_sym_5807 k) ≤ G)
    (lo : D.AuxNs1402 1 (k * (G * AuxNs51.ω))) : ∃ g, g.det ≠ 0 ∧ D.AuxNs1402 g (G * AuxNs51.ω / k) := by
  obtain ⟨J, aux_sym_5952⟩ : ∃ x, x = W^[3 * T 42 k] k := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = W (W (W (W J))) := ⟨_, rfl⟩
  have a2 : k ≤ J := aux_sym_5952 ▸ aux_le_lem_3138 (Nat.zero_le _) le_rfl
  have a3 : J ≤ u := ((aux_le_lem_6157 J).trans ((aux_le_lem_6157 _).trans ((aux_le_lem_6157 _).trans (aux_le_lem_6157 _)))).trans_eq hu.symm
  have aux_sym_6438 := aux_le_lem_6157 u
  have a0 : u ≤ aux_sym_5807 k := by
    rw [hu, aux_sym_5952]
    exact ((iterate_add_apply W 4 (3 * T 42 k) k).trans (aux_eq_lem_2602 W _)).ge.trans (aux_le_lem_3138 (aux_decl_769 2 42 (Le.add Le.aux_sym_373 (Le.mul Le.aux_sym_373 (Le.aux_decl_256 le_rfl)))) le_rfl)
  have aux_sym_6135 := (aux_lem_19003 a0).trans a
  have aux_sym_3055 := AuxNs51.one
  have aux_sym_6643 := one_pos.trans_le aux_sym_3055
  have aux_sym_5555 : 1 ≤ k := by have := o.le; have := D.two; omega
  have aux_sym_5336 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 aux_sym_5555
  have aux_sym_4540 : (1 : ℝ) ≤ k * (G * AuxNs51.ω) := one_le_mul_of_one_le_of_one_le aux_sym_5336 (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (by omega)) aux_sym_3055)
  obtain ⟨j, aux_sym_7167, aux_sym_4350, ⟨aux_sym_2765⟩⟩ := aux_sym_8571 _ _ _ D _ _ o ((AuxNs915 40 (a2.trans a3)).trans aux_sym_6135) _ (fun x => W (W (T 95 x))) aux_sym_4540 lo
    (fun _ _ h => aux_lem_19003 (aux_lem_19003 (aux_le_lem_5015 le_rfl h))) fun x => (aux_le_lem_5015 (by omega) le_rfl).trans ((aux_le_lem_6157 _).trans (aux_le_lem_6157 _))
  replace aux_sym_4350 := (aux_sym_4350.trans (aux_lem_28344 (c := 3) aux_lem_19003 (fun x => (aux_lem_19003 (aux_lem_19003 (AuxNs915 95 (le_refl x)))).trans_eq (aux_eq_lem_7231 W x).symm) _ _)).trans aux_sym_5952.ge
  have aux_sym_8407 : W (W (W (T 95 j))) ≤ u := hu ▸ aux_lem_19003 (aux_lem_19003 (aux_lem_19003 (AuxNs915 95 aux_sym_4350)))
  have aux_sym_6691 := (aux_le_lem_6157 _).trans (aux_le_lem_6157 (W (T 95 j)))
  have aux_sym_5404 := aux_le_lem_6157 (W (W (T 95 j)))
  have aux_sym_9087 : T 50 j ≤ T 95 j := aux_le_lem_5015 (by omega) le_rfl
  have aux_sym_7089 := aux_le_lem_4708 40 k
  have aux_sym_4226 := aux_le_lem_4708 50 j
  have aux_sym_3940 : 65536 ≤ T 95 j := aux_lem_30024 _ _
  obtain ⟨aux_sym_8905⟩ := aux_sym_838 _ _ _ D _ _ o _ j _ _ _ aux_sym_7089 aux_sym_7167 aux_sym_9087 le_rfl (by omega) aux_sym_4540 lo aux_sym_2765
  have c1 : 4 * (k * k * (T 40 (T 50 j) * T 20 (T 50 j)) * T 7 (T 40 k)) ≤ T 95 j := aux_decl_769 4 91 (Le.mul Le.aux_sym_373
    ((((Le.aux_decl_256 (aux_sym_8093 91 (aux_sym_7089.trans aux_sym_7167))).mul (Le.aux_decl_256 (aux_sym_8093 91 (aux_sym_7089.trans aux_sym_7167)))).mul ((Le.aux_decl_256 (aux_sym_2321 91 le_rfl)).mul (Le.aux_decl_256 (aux_sym_2321 91 le_rfl)))).mul
      (Le.aux_decl_256 (aux_le_lem_5015 (by omega) aux_sym_7167))))
  have c2 : T 95 j * (W (W (T 95 j)) + 1) ≤ G :=
    (((aux_decl_769 2 0 ((Le.aux_decl_256 (aux_sym_8093 0 aux_sym_6691)).mul ((Le.aux_decl_256 (aux_le_lem_4708 0 _)).add Le.aux_sym_373)) le_rfl).trans (AuxNs915 _ le_rfl)).trans aux_sym_8407).trans (aux_sym_6438.trans aux_sym_6135)
  obtain ⟨A, B, Y, aux_sym_2778, y2, h_step_28263, aux_sym_9215, h_step_20990⟩ := cr _ _ _ D _ _ o _ _ _ _ (by omega) (by omega) ((aux_sym_2321 33 (aux_decl_769 2 0 (((Le.aux_decl_256 (aux_sym_8093 (x := u) 0)).add
    (Le.aux_decl_256 (aux_sym_8093 0))).add (Le.aux_decl_256 (aux_sym_8093 0 aux_sym_8407))) le_rfl)).trans ((AuxNs915 33 le_rfl).trans aux_sym_6135)) (by positivity) aux_sym_8905
  have p : ∀ a x, (1 : ℝ) ≤ (T a x : ℕ) := fun a x => Nat.one_le_cast.2 (le_trans (by norm_num) (aux_lem_30024 a x))
  replace c1 := (Nat.cast_le (α := ℝ)).2 c1
  replace c2 := (Nat.cast_le (α := ℝ)).2 c2
  push_cast at c1 c2
  obtain ⟨g, g1, g2⟩ := en _ _ _ D _ _ o (T 50 j) _ (by omega) ((le_add_of_nonneg_left (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) (p 20 (T 50 j)))) aux_sym_4537 ⟨A, B, Y, aux_sym_2778, y2, h_step_28263, aux_sym_9215, fun x h => ⟨(h_step_20990 x h).1, fun a z t =>
      ((h_step_20990 x h).2 a z t).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl aux_sym_3055) (Nat.cast_nonneg _))⟩⟩
  exact ⟨g, g1, fun z hz => (g2 z hz).trans (aux_sym_106 aux_sym_5336 (by positivity) (p _ _) (p _ _) (Nat.cast_nonneg _) aux_sym_6643.le c1 c2)⟩
end AuxNs3345.Z
