module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom26
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs1790
open MvPolynomial aux_sym_5167.V.aux_sym_7037

theorem aux_sym_5639 {G G' : ℕ → ℕ} (h : AuxNs156 1 G G') (g : ℕ) :
    g ≤ G g ∧ G (G g) ≤ auxDef_79 G g ∧ 1 ≤ auxDef_79 G g ∧ g ≤ aux_sym_389 G g * g + auxDef_79 G g ∧
      G (G g) ≤ aux_sym_389 G g * g + auxDef_79 G g ∧ aux_sym_389 G g * g + auxDef_79 G g ≤ auxDef_2130 G g ∧
      auxDef_2130 G g ≤ aux_sym_6873 G g ∧ aux_sym_389 G g ≤ auxDef_398 G g ∧ 2 * aux_sym_6873 G g ≤ auxDef_398 G g ∧
      G (G g) ≤ auxDef_398 G g ∧ auxDef_6457 G g ≤ G' g ∧ 2 * auxDef_398 G g ≤ G' g ∧
      (aux_sym_389 G g + 1) ^ g * (2 * auxDef_398 G g + 1) ^ g + 1 ≤ G' g := by
  have hG := h.1
  have hL : Lift G G' := AuxNs156.lift (i := 0) h
  have k : 1000 ≤ G^[2] g := hG.aux_le_lem_4309 g
  have c : ∀ {n i : ℕ}, n ≤ 1000 → 2 ≤ i → n ≤ G^[i] g := fun hn hi =>
    (hn.trans k).trans (hG.aux_sym_3857 hi le_rfl)
  have l1 : g < G g := hG.aux_sym_117 g
  have aux_sym_1247 : G g < G (G g) := hG.aux_sym_117 _
  have aux_sym_2187 : G (G g) < auxDef_79 G g := hG.aux_sym_117 _
  have aux_sym_3490 : aux_sym_389 G g * g + auxDef_79 G g < auxDef_2130 G g := hG.aux_sym_117 _
  have aux_sym_10256 : auxDef_2130 G g < aux_sym_6873 G g := hG.aux_sym_117 _
  have aux_sym_6523 : 2 * aux_sym_6873 G g + 1 ≤ (2 * aux_sym_6873 G g + 1) ^ (aux_sym_6873 G g + 1) :=
    Nat.le_self_pow (by omega) _
  have aux_sym_2344 : (2 * aux_sym_6873 G g + 1) ^ (aux_sym_6873 G g + 1) < auxDef_398 G g := by
    unfold auxDef_398 auxDef_5010
    exact lt_of_le_of_lt (Nat.le_add_left _ _) (hG.aux_sym_117 _)
  have h_step_23250 : aux_sym_389 G g ≤ aux_sym_389 G g * g + auxDef_79 G g := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · simp only [aux_sym_389, pow_zero, mul_zero, zero_add]
      omega
    · have := Nat.le_mul_of_pos_right (aux_sym_389 G g) hg
      omega
  have d3 : auxDef_79 G g ≤ G^[3] g := le_rfl
  have aux_sym_9858 : aux_sym_389 G g ≤ G^[4] g := hG.aux_sym_32 d3 (hG.aux_sym_582 3 g)
  have aux_sym_4813 : aux_sym_389 G g * g ≤ G^[5] g := hG.aux_sym_351 aux_sym_9858 (hG.aux_sym_582 4 g)
  have aux_sym_2697 : aux_sym_389 G g * g + auxDef_79 G g ≤ G^[6] g := hG.aux_sym_266 aux_sym_4813 (hG.up d3 (by norm_num))
  have aux_sym_6272 : auxDef_2130 G g ≤ G^[7] g := hG.aux_le_lem_6 aux_sym_2697
  have aux_sym_9427 : aux_sym_6873 G g ≤ G^[8] g := hG.aux_le_lem_6 aux_sym_6272
  have aux_sym_6807 : 2 * aux_sym_6873 G g ≤ G^[9] g := hG.aux_sym_351 (c (n := 2) (i := 8) (by norm_num) (by norm_num)) aux_sym_9427
  have h_step_28555 : 2 * aux_sym_6873 G g + 1 ≤ G^[10] g := hG.aux_sym_266 aux_sym_6807 (c (n := 1) (i := 9) (by norm_num) (by norm_num))
  have h_step_54903 : aux_sym_6873 G g + 1 ≤ G^[10] g :=
    hG.up (hG.aux_sym_266 aux_sym_9427 (c (n := 1) (i := 8) (by norm_num) (by norm_num))) (by norm_num)
  have p11 : (2 * aux_sym_6873 G g + 1) ^ (aux_sym_6873 G g + 1) ≤ G^[11] g := hG.aux_sym_32 h_step_28555 h_step_54903
  have h_step_13209 : 2 * (2 * aux_sym_6873 G g + 1) ^ (aux_sym_6873 G g + 1) ≤ G^[12] g :=
    hG.aux_sym_351 (c (n := 2) (i := 11) (by norm_num) (by norm_num)) p11
  have h_step_44721 : 2 * (2 * aux_sym_6873 G g + 1) ^ (aux_sym_6873 G g + 1) + 2 ≤ G^[13] g :=
    hG.aux_sym_266 h_step_13209 (c (n := 2) (i := 12) (by norm_num) (by norm_num))
  have h_step_44486 : G (2 * (2 * aux_sym_6873 G g + 1) ^ (aux_sym_6873 G g + 1) + 2) +
      (2 * aux_sym_6873 G g + 1) ^ (aux_sym_6873 G g + 1) ≤ G^[15] g :=
    hG.aux_sym_266 (hG.aux_le_lem_6 h_step_44721) (hG.up p11 (by norm_num))
  have h_step_41614 : auxDef_398 G g ≤ G^[16] g := hG.aux_le_lem_6 h_step_44486
  have h_step_37892 : auxDef_398 G g + 2 ≤ G^[17] g := hG.aux_sym_266 h_step_41614 (c (n := 2) (i := 16) (by norm_num) (by norm_num))
  have h_step_42970 : auxDef_398 G g + 4 ≤ G^[17] g := hG.aux_sym_266 h_step_41614 (c (n := 4) (i := 16) (by norm_num) (by norm_num))
  have h_step_29929 : auxDef_6457 G g ≤ G^[19] g := hG.aux_le_lem_6 (hG.aux_sym_32 h_step_37892 h_step_42970)
  have h_step_11612 : 2 * auxDef_398 G g ≤ G^[17] g := hG.aux_sym_351 (c (n := 2) (i := 16) (by norm_num) (by norm_num)) h_step_41614
  have h_step_52027 : 2 * auxDef_398 G g + 1 ≤ G^[18] g := hG.aux_sym_266 h_step_11612 (c (n := 1) (i := 17) (by norm_num) (by norm_num))
  have h_step_483 : aux_sym_389 G g + 1 ≤ G^[17] g :=
    hG.up (hG.aux_sym_266 aux_sym_9858 (c (n := 1) (i := 4) (by norm_num) (by norm_num))) (by norm_num)
  have h_step_23425 : (aux_sym_389 G g + 1) ^ g ≤ G^[19] g := hG.up (hG.aux_sym_32 h_step_483 (hG.aux_sym_582 17 g)) (by norm_num)
  have h_step_46048 : (2 * auxDef_398 G g + 1) ^ g ≤ G^[19] g := hG.aux_sym_32 h_step_52027 (hG.aux_sym_582 18 g)
  have h_step_39529 : (aux_sym_389 G g + 1) ^ g * (2 * auxDef_398 G g + 1) ^ g + 1 ≤ G^[21] g :=
    hG.aux_sym_266 (hG.aux_sym_351 h_step_23425 h_step_46048) (c (n := 1) (i := 20) (by norm_num) (by norm_num))
  refine ⟨l1.le, aux_sym_2187.le, by omega, by omega, by omega, aux_sym_3490.le, aux_sym_10256.le, by omega, by omega, by omega,
    hL.le h_step_29929 (by norm_num), hL.le h_step_11612 (by norm_num), hL.le h_step_39529 (by norm_num)⟩

end AuxNs1790
end AuxNs3019.AuxNs3294
