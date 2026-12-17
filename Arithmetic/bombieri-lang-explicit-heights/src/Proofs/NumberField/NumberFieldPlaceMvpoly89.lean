module
public import Proofs.NumberField.NumberFieldPlaceDerivation

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_340
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934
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

private theorem aux_le_lem_15 {G G' : ℕ → ℕ} (hL : Lift G G') {g d : ℕ} (aux_sym_4448 : d ≤ g) :
    (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hL
  set A := G (G g) with hA
  have hg2 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h_step_5078 : G g ≤ A := aux_le_lem_1033 hG _
  have hgg : (g + 1) ^ g ≤ A := by
    calc (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ A := hg2.trans h_step_5078
  have hd : d ≤ A := by
    have : g ≤ (g + 2) ^ (g + 2) := le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2))
    exact le_trans aux_sym_4448 (this.trans (hg2.trans h_step_5078))
  have h4 : 4 ≤ (g + 2) ^ (g + 2) :=
    calc 4 ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have aux_sym_8200 : (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ (A + 2) ^ 4 := by
    calc (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ (A + 2) * (A + 2) * (A + 2) * (A + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      _ = (A + 2) ^ 4 := by ring
  calc (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ (A + 2) ^ 4 := aux_sym_8200
    _ ≤ (A + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G A := hG.2 A
    _ = G^[3] g := by simp [hA, Function.iterate_succ_apply']
    _ ≤ G^[99] g := aux_sym_3857 hG (by norm_num) g
    _ ≤ G' g := hG' g

private theorem log_le_lem_509 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact Real.log_nonneg h

theorem aux_lem_20415 : auxDef_9418 := by
  intro hle G G' hL hq aux_sym_8012 h_step_48919 g σ ν _ _ _ _ ρ hcard hρ F _ _ aux_sym_8921 x v htan
  have hGG' : G g ≤ G' g := (aux_sym_3857 hL.1 (by norm_num : 1 ≤ 99) g).trans (hL.2 g)
  have hD := log_le_lem_509 F
  set d := finrank ℚ F with hd
  have aux_sym_6653 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set S : ℝ := ∑ l, ht (x l)
  have h_step_1239 : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  by_cases h_step_34892 : (G g : ℝ) ≤ S
  · by_cases aux_sym_6589 : ∃ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDetDef_2 x v (a w) ≠ 0) ∧ (∀ w, matrixDetDef_2 x v (b w) ≠ 0) ∧
        (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
          aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b
    · obtain ⟨a, b, ha, hb, hlt⟩ := aux_sym_6589
      exact .inl (aux_lem_7501 hGG' (h_step_48919 g σ ν ρ hcard hρ F aux_sym_8921 x v a b htan h_step_34892 ha hb hlt))
    · right
      intro a b ha hb
      have hnot : ¬ ((1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
          aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b) := fun h => aux_sym_6589 ⟨a, b, ha, hb, h⟩
      push Not at hnot
      have : (0 : ℝ) ≤ G' g := Nat.cast_nonneg _
      linarith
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
    have hc := aux_le_lem_15 hL aux_sym_8921
    calc aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b
        ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (matrixDetDef_2 x v I) := aux_sym_6822
      _ ≤ ∑ _I : σ → σ ⊕ ν, d * (G (G g) * (1 + S)) := Finset.sum_le_sum fun I _ => aux_sym_5952 I
      _ = card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + S))) := by simp
      _ ≤ ((g + 1) ^ g : ℕ) * (d * (G (G g) * (1 + G g))) := by
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) aux_sym_6653.le
        gcongr
      _ = (((g + 1) ^ g * d * G (G g) * (1 + G g) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast hc
      _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| + G' g := by linarith

end aux_sym_5167.V.AuxNs1934.aux_sym_340
