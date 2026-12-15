module
public import Proofs.WittSubspace.TensorLiouvilleTellNsFinrankCoeffStruct

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768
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

private theorem abelian_heights_le_lem_6 {G G' : ℕ → ℕ} (hL : Lift G G') {g d : ℕ} (matrix_linear_eq_lem_5466 : d ≤ g) :
    (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hL
  set A := G (G g) with hA
  have hg2 : (g + 2) ^ (g + 2) ≤ G g := hG.2 g
  have h_mem_hyp_440 : G g ≤ A := witt_subspace_le_lem_110 hG _
  have hgg : (g + 1) ^ g ≤ A := by
    calc (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ A := hg2.trans h_mem_hyp_440
  have hd : d ≤ A := by
    have : g ≤ (g + 2) ^ (g + 2) := le_trans (by omega) (Nat.le_self_pow (by omega) (g + 2))
    exact le_trans matrix_linear_eq_lem_5466 (this.trans (hg2.trans h_mem_hyp_440))
  have h4 : 4 ≤ (g + 2) ^ (g + 2) :=
    calc 4 ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have mvpoly_poly_tot_deg_le_lem_206 : (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ (A + 2) ^ 4 := by
    calc (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ (A + 2) * (A + 2) * (A + 2) * (A + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
      _ = (A + 2) ^ 4 := by ring
  calc (g + 1) ^ g * d * G (G g) * (1 + G g) ≤ (A + 2) ^ 4 := mvpoly_poly_tot_deg_le_lem_206
    _ ≤ (A + 2) ^ (A + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G A := hG.2 A
    _ = G^[3] g := by simp [hA, Function.iterate_succ_apply']
    _ ≤ G^[99] g := core_arithmetic_le_lem_2330 hG (by norm_num) g
    _ ≤ G' g := hG' g

private theorem discr_log_abs_le_lem_36 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact Real.log_nonneg h

theorem witt_subspace_le_lem_834 : IsWittSubspaceEqPred1066 := by
  intro hle G G' hL hq polynomial_rings_le_lem_1402 h_eq_hyp_8556 g σ ν _ _ _ _ ρ hcard hρ F _ _ IsPolyCoeffNatDegLePred6 x v htan
  have hGG' : G g ≤ G' g := (core_arithmetic_le_lem_2330 hL.1 (by norm_num : 1 ≤ 99) g).trans (hL.2 g)
  have hD := discr_log_abs_le_lem_36 F
  set d := finrank ℚ F with hd
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set S : ℝ := ∑ l, ht (x l)
  have h_step_hyp_1454 : 0 ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _)
  by_cases h_eq_hyp_6070 : (G g : ℝ) ≤ S
  · by_cases core_arithmetic_eq_lem_15176 : ∃ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, matrixDetDef_4 x v (a w) ≠ 0) ∧ (∀ w, matrixDetDef_4 x v (b w) ≠ 0) ∧
        (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
          infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b
    · obtain ⟨a, b, ha, hb, hlt⟩ := core_arithmetic_eq_lem_15176
      exact .inl (abelian_heights_prop_lem_178 hGG' (h_eq_hyp_8556 g σ ν ρ hcard hρ F IsPolyCoeffNatDegLePred6 x v a b htan h_eq_hyp_6070 ha hb hlt))
    · right
      intro a b ha hb
      have hnot : ¬ ((1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| <
          infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b) := fun h => core_arithmetic_eq_lem_15176 ⟨a, b, ha, hb, h⟩
      push Not at hnot
      have : (0 : ℝ) ≤ G' g := Nat.cast_nonneg _
      linarith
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
    have hc := abelian_heights_le_lem_6 hL IsPolyCoeffNatDegLePred6
    calc infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b
        ≤ ∑ I : σ → σ ⊕ ν, logHeight₁ (matrixDetDef_4 x v I) := matrix_eq_lem_1888
      _ ≤ ∑ _I : σ → σ ⊕ ν, d * (G (G g) * (1 + S)) := Finset.sum_le_sum fun I _ => matrix_eq_zero_lem_168 I
      _ = card (σ → σ ⊕ ν) * (d * (G (G g) * (1 + S))) := by simp
      _ ≤ ((g + 1) ^ g : ℕ) * (d * (G (G g) * (1 + G g))) := by
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun l _ => div_nonneg (zero_le_logHeight₁ _) core_arithmetic_exists_lem_828.le
        gcongr
      _ = (((g + 1) ^ g * d * G (G g) * (1 + G g) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ G' g := by exact_mod_cast hc
      _ ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + Real.log |(discr F : ℝ)| + G' g := by linarith

end Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
