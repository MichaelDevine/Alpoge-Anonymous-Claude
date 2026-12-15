import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceExists

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open NumberField Height MvPolynomial Module Arithmetic2.V
open AbcStatement (ht)
open Arithmetic2.V.EffectiveForm (CoreArithmeticNs3170 Lift Bounded2 Exceptional IsSumLePred28 IsMvpolyPolyCardLePred28 matrixDetDef_4)
open Fintype (card)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {e e' : ℕ} {H : MvPolynomial σ ℤ} (h : e ≤ e') (hH : Bounded2 e H) :
    Bounded2 e' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem abelian_heights_prop_lem_178 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

private theorem witt_subspace_le_lem_110 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact le_trans (by omega) (h1.trans (hG.2 b))

private theorem core_arithmetic_le_lem_2330 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (witt_subspace_le_lem_110 hG) hij b

private theorem abelian_heights_le_lem_6 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    2 * (g + 1) ^ g * G (G g) * G g ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hL
  set A := G (G g) with hA
  have hg2 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h_mem_hyp_440 : G g ≤ A := witt_subspace_le_lem_110 hG _
  have h4 : 4 ≤ (g + 2) ^ (g + 2) :=
    calc 4 ≤ (g + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega : 2 ≤ g + 2) (by omega : 2 ≤ g + 2)
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hgg : (g + 1) ^ g ≤ A := by
    calc (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ A := hg2.trans h_mem_hyp_440
  have mvpoly_poly_tot_deg_le_lem_206 : 2 * (g + 1) ^ g * A * G g ≤ (A + 2) ^ 4 := by
    calc 2 * (g + 1) ^ g * A * G g ≤ (A + 2) * (A + 2) * (A + 2) * (A + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      _ = (A + 2) ^ 4 := by ring
  calc 2 * (g + 1) ^ g * A * G g ≤ (A + 2) ^ 4 := mvpoly_poly_tot_deg_le_lem_206
    _ ≤ (A + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G A := hG.2 A
    _ = G^[3] g := by simp [hA, Function.iterate_succ_apply']
    _ ≤ G^[99] g := core_arithmetic_le_lem_2330 hG (by norm_num) g
    _ ≤ G' g := hG' g

theorem abelian_heights_eq_lem_878 : IsWittSubspaceEqPred562 := by
  intro hT hle G G' hL hq polynomial_rings_le_lem_1402 h_eq_hyp_8556 g σ ν _ _ _ _ ρ hcard hρ F _ _ x v htan
  have hGG' : G g ≤ G' g := (core_arithmetic_le_lem_2330 hL.1 (by norm_num : 1 ≤ 99) g).trans (hL.2 g)
  obtain ⟨-, hmono, ideal_mem_lem_130, -, hmul⟩ := hT F
  set d := finrank ℚ F with hd
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set T : ℝ := artinGaloisDef_10 (G g) F with h_step_hyp_60652
  have val_fld_2938 : (1 : ℝ) ≤ G g := by
    have : 1 ≤ G g := le_trans (Nat.one_le_pow _ _ (by omega)) (hL.1.2 g)
    exact_mod_cast this
  have val_fld_5822 : 1 ≤ T := val_fld_2938.trans (ideal_mem_lem_130 (G g))
  set S : ℝ := ∑ l, ht (x l)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) core_arithmetic_exists_lem_828.le
  have h_step_hyp_1454 : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  have h_lt_hyp_1728 : (0 : ℝ) ≤ d * artinGaloisDef_10 (G' g) F :=
    mul_nonneg core_arithmetic_exists_lem_828.le ((Nat.cast_nonneg _).trans (ideal_mem_lem_130 (G' g)))
  by_cases core_arithmetic_eq_lem_15176 : EffectiveForm.IsMvpolyPolyLogHeightExistsPred58 g x v
  · by_cases h_eq_hyp_6070 : T ≤ S
    · exact .inl (abelian_heights_prop_lem_178 hGG' (h_eq_hyp_8556 g σ ν ρ hcard hρ F x v htan core_arithmetic_eq_lem_15176 h_eq_hyp_6070))
    · right
      intro a b _ _
      push Not at h_eq_hyp_6070
      have hquot := (polynomial_rings_le_lem_1402 g σ ν F ρ x v hcard hρ htan).2.2
      have matrix_eq_zero_lem_168 : ∀ I : σ → σ ⊕ ν, logHeight₁ (matrixDetDef_4 x v I) ≤ d * (G (G g) * (1 + S)) := by
        intro I
        have h := hq (G g) F (σ ⊕ ν) x (matrixDetDef_4 x v I) (hquot I)
        have : logHeight₁ (matrixDetDef_4 x v I) = d * ht (matrixDetDef_4 x v I) := by
          simp only [ht, ← hd]; field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left h core_arithmetic_exists_lem_828.le
      have matrix_eq_lem_1888 := hle F (σ → σ ⊕ ν) σ (matrixDetDef_4 x v) (fun I s => x (I s)) a b
      have h_step_hyp_24332 : (card (σ → σ ⊕ ν) : ℝ) ≤ ((g + 1) ^ g : ℕ) := by
        rw [Fintype.card_fun]
        have h1 : card σ ≤ g := le_trans (by rw [Fintype.card_sum]; omega) hcard
        have h2 : card (σ ⊕ ν) ≤ g + 1 := by omega
        exact_mod_cast (Nat.pow_le_pow_left h2 _).trans (Nat.pow_le_pow_right (by omega) h1)
      have hc : ((2 * (g + 1) ^ g * G (G g) : ℕ) : ℝ) * T ≤ artinGaloisDef_10 (G' g) F :=
        (hmul (G g) (2 * (g + 1) ^ g * G (G g))).trans (hmono _ _ (abelian_heights_le_lem_6 hL g))
      have h_le_hyp_10660 : (0 : ℝ) ≤ G (G g) := Nat.cast_nonneg _
      calc infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b
          ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (matrixDetDef_4 x v I) := matrix_eq_lem_1888
        _ ≤ ∑ _I : σ → σ ⊕ ν, d * (G (G g) * (1 + S)) := Finset.sum_le_sum fun I _ => matrix_eq_zero_lem_168 I
        _ = card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + S))) := by simp
        _ ≤ ((g + 1) ^ g : ℕ) * (d * (G (G g) * (2 * T))) := by
          gcongr
          linarith
        _ = d * (((2 * (g + 1) ^ g * G (G g) : ℕ) : ℝ) * T) := by push_cast; ring
        _ ≤ d * artinGaloisDef_10 (G' g) F := mul_le_mul_of_nonneg_left hc core_arithmetic_exists_lem_828.le
        _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + d * artinGaloisDef_10 (G' g) F := by linarith
  · right
    intro a b ha hb
    have hnot : ¬ ((1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) <
        infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b) := fun h => core_arithmetic_eq_lem_15176 ⟨a, b, ha, hb, h⟩
    push Not at hnot
    linarith

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
