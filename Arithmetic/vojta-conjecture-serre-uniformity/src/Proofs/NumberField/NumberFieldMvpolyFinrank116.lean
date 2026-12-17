import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace12

noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
open NumberField Height MvPolynomial Module aux_sym_5167.V
open aux_sym_4157 (ht)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_8606 Lift aux_sym_388 aux_sym_6190 numberFieldSumDef_3 mvpolyCardDef_13 matrixDetDef_2)
open Fintype (card)

private theorem aux_sym_6714 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e') (hH : aux_sym_388 e H) :
    aux_sym_388 e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : aux_sym_6190 e t) : aux_sym_6190 e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, aux_sym_6714 h hb, hz⟩

private theorem aux_le_lem_1033 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact le_trans (by omega) (h1.trans (hG.2 b))

private theorem aux_sym_3857 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (aux_le_lem_1033 hG) hij b

private theorem aux_le_lem_15 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * (g + 1) ^ g * G (G g) * G g ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hL
  set A := G (G g) with hA
  have hg2 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h_step_5078 : G g ≤ A := aux_le_lem_1033 hG _
  have h4 : 4 ≤ (g + 2) ^ (g + 2) :=
    calc 4 ≤ (g + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega : 2 ≤ g + 2) (by omega : 2 ≤ g + 2)
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hgg : (g + 1) ^ g ≤ A := by
    calc (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ A := hg2.trans h_step_5078
  have aux_sym_8200 : 2 * (g + 1) ^ g * A * G g ≤ (A + 2) ^ 4 := by
    calc 2 * (g + 1) ^ g * A * G g ≤ (A + 2) * (A + 2) * (A + 2) * (A + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      _ = (A + 2) ^ 4 := by ring
  calc 2 * (g + 1) ^ g * A * G g ≤ (A + 2) ^ 4 := aux_sym_8200
    _ ≤ (A + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G A := hG.2 A
    _ = G^[3] g := by simp [hA, Function.iterate_succ_apply']
    _ ≤ G^[99] g := aux_sym_3857 hG (by norm_num) g
    _ ≤ G' g := hG' g

theorem aux_lem_8846 : auxDef_4750 := by
  intro hT hle G G' hL hq aux_sym_8012 h_step_48919 g σ ν _ _ _ _ ρ hcard hρ F _ _ x v htan
  have hGG' : G g ≤ G' g := (aux_sym_3857 hL.1 (by norm_num : 1 ≤ 99) g).trans (hL.2 g)
  obtain ⟨-, hmono, aux_sym_6294, -, hmul⟩ := hT F
  set d := finrank ℚ F with hd
  have aux_sym_6653 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set T : ℝ := auxDef_26 (G g) F with h_step_53689
  have aux_sym_4939 : (1 : ℝ) ≤ G g := by
    have : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hL.1.2 g)
    exact_mod_cast this
  have aux_sym_9572 : 1 ≤ T := aux_sym_4939.trans (aux_sym_6294 (G g))
  set S : ℝ := ∑ l, ht (x l)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) aux_sym_6653.le
  have h_step_1239 : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  have h_step_41466 : (0 : ℝ) ≤ d * auxDef_26 (G' g) F :=
    mul_nonneg aux_sym_6653.le ((Nat.cast_nonneg _).trans (aux_sym_6294 (G' g)))
  by_cases aux_sym_6589 : aux_sym_7037.numberFieldDef_210 g x v
  · by_cases h_step_34892 : T ≤ S
    · exact .inl (aux_lem_7501 hGG' (h_step_48919 g σ ν ρ hcard hρ F x v htan aux_sym_6589 h_step_34892))
    · right
      intro a b _ _
      push Not at h_step_34892
      have hquot := (aux_sym_8012 g σ ν F ρ x v hcard hρ htan).2.2
      have aux_sym_5952 : ∀ I : σ → σ ⊕ ν, logHeight₁ (matrixDetDef_2 x v I) ≤ d * (G (G g) * (1 + S)) := by
        intro I
        have h := hq (G g) F (σ ⊕ ν) x (matrixDetDef_2 x v I) (hquot I)
        have : logHeight₁ (matrixDetDef_2 x v I) = d * ht (matrixDetDef_2 x v I) := by
          simp only [ht, ← hd]; field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left h aux_sym_6653.le
      have aux_sym_6822 := hle F (σ → σ ⊕ ν) σ (matrixDetDef_2 x v) (fun I s => x (I s)) a b
      have h_step_21567 : (card (σ → σ ⊕ ν) : ℝ) ≤ ((g + 1) ^ g : ℕ) := by
        rw [Fintype.card_fun]
        have h1 : card σ ≤ g := le_trans (by rw [Fintype.card_sum]; omega) hcard
        have h2 : card (σ ⊕ ν) ≤ g + 1 := by omega
        exact_mod_cast (Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) h1)
      have hc : ((2 * (g + 1) ^ g * G (G g) : ℕ) : ℝ) * T ≤ auxDef_26 (G' g) F :=
        (hmul (G g) (2 * (g + 1) ^ g * G (G g))).trans (hmono _ _ (aux_le_lem_15 hL g))
      have h_step_38091 : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
      calc aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b
          ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (matrixDetDef_2 x v I) := aux_sym_6822
        _ ≤ ∑ _I : σ → σ ⊕ ν, d * (G (G g) * (1 + S)) := Finset.sum_le_sum fun I _ => aux_sym_5952 I
        _ = card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + S))) := by simp
        _ ≤ ((g + 1) ^ g : ℕ) * (d * (G (G g) * (2 * T))) := by
          gcongr
          linarith
        _ = d * (((2 * (g + 1) ^ g * G (G g) : ℕ) : ℝ) * T) := by push_cast; ring
        _ ≤ d * auxDef_26 (G' g) F := mul_le_mul_of_nonneg_left hc aux_sym_6653.le
        _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + d * auxDef_26 (G' g) F := by linarith
  · right
    intro a b ha hb
    have hnot : ¬ ((1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b) := fun h => aux_sym_6589 ⟨a, b, ha, hb, h⟩
    push Not at hnot
    linarith

end aux_sym_5167.aux_sym_10058.aux_sym_5681.AuxNs3439
