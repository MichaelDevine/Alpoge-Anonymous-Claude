module
public import Proofs.NumberField.NumberFieldPlaceMvpoly90
public import Proofs.General.AuxLeLemmas21
public import Proofs.NumberField.NumberFieldPlacePoly23

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890

open NumberField Height Module aux_sym_5167.V.aux_sym_7037

namespace AuxNs2620

theorem le_of_number_field_lem_70 {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (y : Fin (n + 1) → F) (hy : y 0 = 1) (i : Fin (n + 1)) : logHeight₁ (y i) ≤ logHeight y := by
  rw [logHeight₁_eq_logHeight]
  have h : (![y i, 1] : Fin 2 → F) = y ∘ ![i, 0] := by
    ext j
    fin_cases j <;> simp [hy]
  rw [h]
  exact logHeight_comp_le _ _

theorem aux_le_lem_1692 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g d b M : ℕ} (hd : d ≤ g) (hb : b ≤ g)
    (hM : M ≤ g) :
    (3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d) ^ (M + 1) ≤ G^[99] g := by
  obtain ⟨-, -, -, hmono, aux_sym_446, h_step_256, -⟩ := aux_lem_6251 G hG
  have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun h hij =>
    h.trans (hmono _ _ g g hij le_rfl)
  have base : ∀ {x}, x ≤ g → x ≤ G^[3] g := fun h => up (i := 0) h (by norm_num)
  have const : ∀ {x}, x ≤ 10 ^ 9 → x ≤ G^[3] g := fun h => h.trans (h_step_256 g)
  have h_step_13057 : 3 ^ b ≤ G^[4] g := (aux_sym_446 3 g 3 b (const (by norm_num)) (base hb)).2.2.1
  have h_step_38452 : 2 ^ d ≤ G^[4] g := (aux_sym_446 3 g d d (base hd) (base hd)).2.2.2.1
  have aux_sym_7917 : b * d ≤ G^[4] g := (aux_sym_446 3 g b d (base hb) (base hd)).2.1
  have h_step_13486 : 9 ^ (b * d) ≤ G^[5] g :=
    (aux_sym_446 4 g 9 (b * d) (up (const (by norm_num)) (by norm_num)) aux_sym_7917).2.2.1
  have aux_sym_8200 : 2 ^ d * 9 ^ (b * d) ≤ G^[6] g := (aux_sym_446 5 g _ _ (up h_step_38452 (by norm_num)) h_step_13486).2.1
  have htwo : 2 * (2 ^ d * 9 ^ (b * d)) ≤ G^[7] g :=
    (aux_sym_446 6 g 2 _ (up (const (by norm_num)) (by norm_num)) aux_sym_8200).2.1
  have aux_sym_3753 : 2 * (2 ^ d * 9 ^ (b * d)) + 1 ≤ G^[8] g :=
    (aux_sym_446 7 g _ 1 htwo (up (const (by norm_num)) (by norm_num))).1
  have aux_sym_1538 : d + 1 ≤ G^[8] g := up (aux_sym_446 3 g d 1 (base hd) (const (by norm_num))).1 (by norm_num)
  have aux_sym_5406 : (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) ≤ G^[9] g := (aux_sym_446 8 g _ _ aux_sym_3753 aux_sym_1538).2.2.1
  have hmul : 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) ≤ G^[10] g :=
    (aux_sym_446 9 g _ _ (up h_step_13057 (by norm_num)) aux_sym_5406).2.1
  have hN : 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d ≤ G^[11] g :=
    (aux_sym_446 10 g _ _ hmul (up (base hd) (by norm_num))).2.1
  have hM1 : M + 1 ≤ G^[11] g := up (aux_sym_446 3 g M 1 (base hM) (const (by norm_num))).1 (by norm_num)
  exact up (aux_sym_446 11 g _ _ hN hM1).2.2.1 (by norm_num)

end AuxNs2620

open AuxNs2620 in
theorem aux_lem_28194 : AuxNs2620 := by
  intro G G' hGG' g M F _ _ h_step_33150
  classical
  obtain ⟨T, hT, hcard⟩ := finrank_finset_le_of_number_field_lem F g
  have hsub : {y : Fin (M + 1) → F | y 0 = 1 ∧ logHeight y ≤ g} ⊆
      ↑(Fintype.piFinset fun _ : Fin (M + 1) => T) :=
    fun y hy => Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun i =>
      hT ((le_of_number_field_lem_70 y hy.1 i).trans hy.2)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hle := (Nat.pow_le_pow_left hcard (M + 1)).trans
    ((aux_le_lem_1692 hGG'.1 (by omega) le_rfl (by omega)).trans (hGG'.2 g))
  exact_mod_cast hle

end aux_sym_5167.AuxNs890
