module
public import Proofs.ArtinGalois.CurvesSumStruct178

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128

section ConvexMeasureNs2232
variable {F : Type} [Field F] [NumberField F]

private theorem log_height_le_lem_16 (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem log_height_log_eq_zero_lem : ht (0 : F) = 0 := by
  unfold ht
  rw [Height.logHeight₁_zero, zero_div]

private theorem log_height_le_lem_106 (x : F) : ht (-x) = ht x := by
  unfold ht
  rw [Height.logHeight₁_neg]

private def IsCoeffNatDegLePred14 (N : ℕ) (H : ℝ) (p : F[X]) : Prop :=
  p.natDegree ≤ N ∧ ∀ j, ht (p.coeff j) ≤ N * (1 + H)

private theorem coeff_eq_lem_450 {N : ℕ} {H : ℝ} (hH : 0 ≤ H) : IsCoeffNatDegLePred14 N H (0 : F[X]) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_zero, log_height_log_eq_zero_lem]
  positivity

private theorem artin_galois_prop_lem_1066 {N : ℕ} {H : ℝ} {p : F[X]} (hp : IsCoeffNatDegLePred14 N H p) :
    IsCoeffNatDegLePred14 N H (-p) := by
  refine ⟨by rw [natDegree_neg]; exact hp.1, fun j => ?_⟩
  rw [coeff_neg, log_height_le_lem_106]
  exact hp.2 j

private theorem coeff_nat_deg_le_lem_34 {p : F[X]} {a k : ℕ} {h : ℝ} (hh : 0 ≤ h) (hd : p.natDegree ≤ a)
    (hc : ∀ j, ht (p.coeff j) ≤ h) :
    (X ^ k * p).natDegree ≤ k + a ∧ ∀ j, ht ((X ^ k * p).coeff j) ≤ h := by
  refine ⟨(natDegree_mul_le).trans (by have := natDegree_X_pow_le (R := F) k; omega), fun j => ?_⟩
  rw [coeff_X_pow_mul']
  split_ifs
  · exact hc _
  · rw [log_height_log_eq_zero_lem]; exact hh

end ConvexMeasureNs2232

private theorem artin_galois_le_lem_3714 {G : ℕ → ℕ} (h_step_hyp_30772 : IsPolynomialRingsLePred138) (hG : CoreArithmeticNs3170 G) (g : ℕ) :
    (g + 2) ^ 50 ≤ G^[3] g := by
  obtain ⟨hlt, -, -, -, h_mem_hyp_2968, -⟩ := h_step_hyp_30772 G hG
  have h2 : G^[2] g = G (G g) := by simp [Function.iterate_succ_apply']
  have h_le_hyp_724 : 2 ≤ G g := by
    have := hG.2 g
    have : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  have hA : g + 2 ≤ G^[2] g := by
    rw [h2]; have := hlt g; have := hlt (G g); omega
  have hB : 50 ≤ G^[2] g := by
    rw [h2]
    have h1 := hG.2 (G g)
    have : 4 ^ 4 ≤ (G g + 2) ^ (G g + 2) :=
      (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  exact ((h_mem_hyp_2968 2 g (g + 2) 50 hA hB).2.2.1)


private theorem artin_galois_prop_of_coeff_nat_deg_lem_12 {F : Type} [Field F] [NumberField F] (hMul : CoeffNatDegStruct8)
    {g M : ℕ}
    (hM : (g + 2) ^ 50 ≤ M) {H : ℝ} (hH : 0 ≤ H) {p p' : F[X]} (hpd : p.natDegree ≤ (g + 2) ^ 12)
    (hph : ∀ j, ht (p.coeff j) ≤ ((g + 2) ^ 12 : ℕ) * (1 + H))
    (h_eq_hyp_2734 : p'.natDegree ≤ g + (g + 2) ^ 12)
    (h_step_hyp_17718 : ∀ j, ht (p'.coeff j) ≤ ((g + 2) ^ 12 : ℕ) * (1 + H)) : IsCoeffNatDegLePred14 M H (p * p') := by
  obtain ⟨B, h_step_hyp_21066⟩ : ∃ B, B = (g + 2) ^ 12 := ⟨_, rfl⟩
  rw [← h_step_hyp_21066] at hpd hph h_eq_hyp_2734 h_step_hyp_17718
  have hgB : g + 2 ≤ B := h_step_hyp_21066 ▸ Nat.le_self_pow (by norm_num) _
  have h_le_hyp_8610 : 27 * B ^ 3 ≤ M := by
    have h_le_hyp_7904 : (g + 2) ^ 50 = B ^ 3 * (g + 2) ^ 14 := by rw [h_step_hyp_21066, ← pow_mul, ← pow_add]
    have h_step_hyp_27294 : 27 ≤ (g + 2) ^ 14 :=
      le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 14)
    calc 27 * B ^ 3 ≤ (g + 2) ^ 14 * B ^ 3 := Nat.mul_le_mul_right _ h_step_hyp_27294
      _ = (g + 2) ^ 50 := by rw [h_le_hyp_7904, mul_comm]
      _ ≤ M := hM
  refine ⟨(natDegree_mul_le).trans ?_, fun j => ?_⟩
  · have : 3 * B ≤ 27 * B ^ 3 := by
      have hB1 : 1 ≤ B := by omega
      have : B ≤ B ^ 3 := Nat.le_self_pow (by norm_num) B
      omega
    omega
  · have h_lt_hyp_1598 : (0 : ℝ) ≤ (B : ℝ) * (1 + H) := by positivity
    refine (hMul F p p' B (g + B) _ _ h_lt_hyp_1598 h_lt_hyp_1598 hpd h_eq_hyp_2734 hph h_step_hyp_17718 j).trans ?_
    have h_le_hyp_5900 : ((g : ℝ) + 2) ≤ B := by exact_mod_cast hgB
    have hB1 : (1 : ℝ) ≤ B := by linarith
    have hM' : (27 : ℝ) * (B : ℝ) ^ 3 ≤ M := by exact_mod_cast h_le_hyp_8610
    have e1 : ((B : ℝ) + ((g + B : ℕ) : ℝ) + 2) ^     2 ≤ 9 * (B : ℝ) ^ 2 := by
      push_cast
      nlinarith
    have e2 : 1 + (B : ℝ) * (1 + H) + (B : ℝ) * (1    + H) ≤ 3 * B * (1 + H) := by nlinarith
    calc ((B : ℝ) + ((g + B : ℕ) : ℝ) + 2) ^ 2 * (1   + (B : ℝ) * (1 + H) + (B : ℝ) * (1 + H))
        ≤ (9 * (B : ℝ) ^ 2) * (3 * B * (1 + H)) :=    by
          apply mul_le_mul e1 e2 (by positivity) (by  positivity)
      _ = (27 * (B : ℝ) ^ 3) * (1 + H) := by ring
      _ ≤ M * (1 + H) := by apply mul_le_mul_of_nonneg_right hM' (by linarith)

section Span
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem artin_galois_eq_of_sum_lem_30 (𝓑 : CombinatoricsGraphNs10 F K) {M : ℕ} {H : ℝ} {f : K} (c : Fin (𝓑.m + 1) → F[X])
    (hc : ∀ l, IsCoeffNatDegLePred14 M H (c l)) (hf : f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) :
    𝓑.IsMvpolyPolyPrimeLePred4 M (M * (1 + H)) (fun _ : Unit => (1 : K)) f :=
  ⟨fun l _ => c l, fun l _ => hc l, by simp [hf]⟩

private theorem artin_galois_eq_of_sum_lem_44 (𝓑 : CombinatoricsGraphNs10 F K) {M : ℕ} {H : ℝ} {f : K}
    (c : Fin (𝓑.m + 1) → F[X]) (hc : ∀ l, IsCoeffNatDegLePred14 M H (c l))
    (hf : f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    𝓑.IsCoeffNatDegSumExistsPred M (M * (1 + H)) (fun _ : Unit => (1 : K)) f :=
  ⟨fun l _ => c l, fun l _ => hc l, by simp [hf]⟩

end Span

theorem artin_galois_eq_lem_2846 : IsArtinGaloisEqPred1854 := by
  intro hL hT h_step_hyp_27950 hMul h_step_hyp_280 h_step_hyp_54640 convexMeasureDef_844 h_step_hyp_30772 G hG F K _ _ _ _ 𝓑 P y g H hS
  have h_step_hyp_4118 := h_step_hyp_280 hL h_step_hyp_27950
  have h_step_hyp_15350 := h_step_hyp_54640 hT h_step_hyp_27950
  have hH : 0 ≤ H := le_trans (by
    unfold height_2
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_16 _) hS.height_le
  have hm : 𝓑.m ≤ g := by
    have h1 := hS.model.natDegree_eq
    have h2 := Module.finrank_eq_card_basis 𝓑.ω
    have h3 := hS.degree.1
    simp only [Fintype.card_fin] at h2
    omega
  obtain ⟨witt_subspace_eq_lem_336, c1, polynomial_rings_eq_lem_774, h_step_hyp_38960, h_step_hyp_57746, hc1, h_step_hyp_3658⟩ := h_step_hyp_4118 F K 𝓑 g H hH hm hS.card_le_lem_162 hS.table
  obtain ⟨core_arithmetic_exists_lem_182, c2, norm_le_lem_540, h_nat_deg_hyp_84, h_step_hyp_15480, norm_le_lem_26, h_step_hyp_58896⟩ := h_step_hyp_15350 F K 𝓑 g H hH hm hS.card_le_lem_162 hS.table
  obtain ⟨h_step_hyp_29208, e, ht', h_step_hyp_25444, hd', hD', h_step_hyp_7068, h_step_hyp_59004⟩ := convexMeasureDef_844 F K 𝓑
  have hm' : h_step_hyp_29208.m ≤ g := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    omega
  have h_eq_hyp_8226 : ∀ l, h_step_hyp_29208.d l ≤ g := fun l => (hd' l).symm ▸ hS.card_le_lem_162 _
  have h_step_hyp_13918 : ∀ l l' a j, ht ((h_step_hyp_29208.table l l' a).coeff j) ≤ H := by
    intro l l' a j
    obtain ⟨j', hj'⟩ := h_step_hyp_59004 l l' a j
    rw [hj']
    exact hS.table _ _ _ _
  obtain ⟨r1, d1, hr1, h_step_hyp_35346, h_step_hyp_20328, core_arithmetic_eq_lem_3242, h_step_hyp_36524⟩ := h_step_hyp_4118 F K h_step_hyp_29208 g H hH hm' h_eq_hyp_8226 h_step_hyp_13918
  obtain ⟨r2, d2, norm_le_lem_480, h_step_hyp_43234, h_step_hyp_33648, has_deriv_eq_lem_62, h_step_hyp_59020⟩ := h_step_hyp_15350 F K h_step_hyp_29208 g H hH hm' h_eq_hyp_8226 h_step_hyp_13918
  simp only [artinGaloisDef_424] at h_step_hyp_38960 h_step_hyp_57746 hc1 h_nat_deg_hyp_84 h_step_hyp_15480 norm_le_lem_26 h_step_hyp_35346 h_step_hyp_20328 core_arithmetic_eq_lem_3242 h_step_hyp_43234 h_step_hyp_33648 has_deriv_eq_lem_62
  have hM := artin_galois_le_lem_3714 h_step_hyp_30772 hG g
  have h_lt_hyp_1598 : (0 : ℝ) ≤ (((g + 2) ^ 12 : ℕ) : ℝ) * (1 + H) := by positivity
  have matrix_linear_exists_lem_1318 : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have Q : IsCoeffNatDegLePred14 (G^[3] g) H (witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) := artin_galois_prop_of_coeff_nat_deg_lem_12 hMul hM hH h_step_hyp_38960 h_step_hyp_57746 (by omega) h_step_hyp_15480
  have R : IsCoeffNatDegLePred14 (G^[3] g) H (r1 * r2) := artin_galois_prop_of_coeff_nat_deg_lem_12 hMul hM hH h_step_hyp_35346 h_step_hyp_20328 (by omega) h_step_hyp_33648
  refine ⟨witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182, r1 * r2, mul_ne_zero polynomial_rings_eq_lem_774 norm_le_lem_540, mul_ne_zero hr1 norm_le_lem_480, Q.1, R.1,
    fun j => ⟨Q.2 j, R.2 j⟩, ?_, ?_⟩
  · intro i
    cases i with
    | none =>
      refine ⟨artin_galois_eq_of_sum_lem_30 𝓑 (fun l => if l = 0 then witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182 else 0)
        (fun l => by split_ifs; exacts [Q, coeff_eq_lem_450 hH]) ?_,
        artin_galois_eq_of_sum_lem_44 𝓑 (fun l => if l = 0 then r1 * r2 else 0)
        (fun l => by split_ifs; exacts [R, coeff_eq_lem_450 hH]) ?_⟩
      · rw [Fintype.sum_eq_single 0 (fun l hl => by simp [hl])]
        simp [CombinatoricsGraphNs10.artinGaloisDef_1298, 𝓑.prop_fld_1652]
      · rw [Fintype.sum_eq_single 0 (fun l hl => by simp [hl])]
        simp [CombinatoricsGraphNs10.artinGaloisDef_300, 𝓑.prop_fld_1652, 𝓑.d_zero]
    | some l =>
      refine ⟨artin_galois_eq_of_sum_lem_30 𝓑 (fun b => core_arithmetic_exists_lem_182 * c1 l b)
        (fun b => artin_galois_prop_of_coeff_nat_deg_lem_12 hMul hM hH h_nat_deg_hyp_84 h_step_hyp_15480 (by have := (hc1 l b).1; omega)
          (hc1 l b).2) ?_,
        artin_galois_eq_of_sum_lem_44 𝓑 (fun a => -(r2 * d1 (e.symm l) (e.symm a)))
        (fun a => artin_galois_prop_lem_1066 (artin_galois_prop_of_coeff_nat_deg_lem_12 hMul hM hH h_step_hyp_43234 h_step_hyp_33648
          (by have := (core_arithmetic_eq_lem_3242 (e.symm l) (e.symm a)).1; omega) (core_arithmetic_eq_lem_3242 _ _).2)) ?_⟩
      · change aeval 𝓑.t (witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) * 𝓑.D (𝓑.ω l) = _
        rw [map_mul, mul_comm (aeval 𝓑.t witt_subspace_eq_lem_336), mul_assoc, h_step_hyp_3658 l, Finset.mul_sum]
        simp only [map_mul, mul_assoc]
      · have h_step_hyp_30160 : h_step_hyp_29208.ω (e.symm l) = 𝓑.ω l / 𝓑.t ^ 𝓑.d l := by rw [h_step_hyp_25444, e.apply_symm_apply]
        have key : 𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l) = -h_step_hyp_29208.D (h_step_hyp_29208.ω (e.symm l)) := by
          rw [hD', h_step_hyp_30160, neg_neg]
        change aeval 𝓑.t⁻¹ (r1 * r2) * (𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t       ^ 𝓑.d l)) = _
        rw [key, ← ht', map_mul, mul_neg, mul_comm (aeval h_step_hyp_29208.t r1), mul_assoc, h_step_hyp_36524 (e.symm l),
          Finset.mul_sum, ← Finset.sum_neg_distrib, ← e.sum_comp]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [e.symm_apply_apply, h_step_hyp_25444 b]
        simp only [map_neg, map_mul]
        ring
  · intro a
    obtain ⟨l, j⟩ := a
    have hj : (j : ℕ) + 2 ≤ 𝓑.d l := by have := j.2; omega
    have h_mem_hyp_4124 : (j : ℕ) ≤ g := by have := hS.card_le_lem_162 l; omega
    have h_lt_hyp_224 : 𝓑.d l - ((j : ℕ) + 2) ≤ g := by have := hS.card_le_lem_162 l; omega
    refine ⟨artin_galois_eq_of_sum_lem_30 𝓑 (fun b => witt_subspace_eq_lem_336 * (X ^ (j : ℕ) * c2 l b))
      (fun b => artin_galois_prop_of_coeff_nat_deg_lem_12 hMul hM hH h_step_hyp_38960 h_step_hyp_57746
        (by have := (coeff_nat_deg_le_lem_34 (k := (j : ℕ)) h_lt_hyp_1598 (norm_le_lem_26 l b).1 (norm_le_lem_26 l b).2).1; omega)
        (coeff_nat_deg_le_lem_34 h_lt_hyp_1598 (norm_le_lem_26 l b).1 (norm_le_lem_26 l b).2).2) ?_,
      artin_galois_eq_of_sum_lem_44 𝓑 (fun a => r1 * (X ^ (𝓑.d l - ((j : ℕ) + 2)) * d2 (e.symm l) (e.symm a)))
      (fun a => artin_galois_prop_of_coeff_nat_deg_lem_12 hMul hM hH h_step_hyp_35346 h_step_hyp_20328
        (by
          have := (coeff_nat_deg_le_lem_34 (k := 𝓑.d l - ((j : ℕ) + 2)) h_lt_hyp_1598 (has_deriv_eq_lem_62 (e.symm l) (e.symm a)).1
            (has_deriv_eq_lem_62 _ _).2).1
          omega)
        (coeff_nat_deg_le_lem_34 h_lt_hyp_1598 (has_deriv_eq_lem_62 _ _).1 (has_deriv_eq_lem_62 _ _).2).2) ?_⟩
    · change aeval 𝓑.t (witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) = _
      rw [show aeval 𝓑.t (witt_subspace_eq_lem_336 * core_arithmetic_exists_lem_182) * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) =
          aeval 𝓑.t witt_subspace_eq_lem_336 * 𝓑.t ^ (j : ℕ) * (aeval 𝓑.t core_arithmetic_exists_lem_182 * 𝓑.dual l) by rw [map_mul]; ring,
        h_step_hyp_58896 l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_mul, map_pow, aeval_X]
      ring
    · have h_step_hyp_44926 : h_step_hyp_29208.dual (e.symm l) = 𝓑.t ^ 𝓑.d l * 𝓑.dual l := by
        rw [h_step_hyp_7068, e.apply_symm_apply]
      have key : 𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) =
          h_step_hyp_29208.t ^ (𝓑.d l - ((j : ℕ) + 2)) * h_step_hyp_29208.dual (e.symm l) := by
        obtain ⟨k, hk⟩ : ∃ k, 𝓑.d l = (j : ℕ) + 2 + k := ⟨_, (Nat.add_sub_of_le hj).symm⟩
        rw [h_step_hyp_44926, ht', show 𝓑.d l - ((j : ℕ) + 2) = k by omega,
          show 𝓑.t ^ 𝓑.d l = 𝓑.t ^ ((j : ℕ) + 2 + k) by rw [← hk], pow_add, inv_pow, pow_add]
        field_simp
      change aeval 𝓑.t⁻¹ (r1 * r2) * (𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l)) = _
      rw [key, ← ht', show aeval h_step_hyp_29208.t (r1 * r2) *
            (h_step_hyp_29208.t ^ (𝓑.d l - ((j : ℕ) + 2)) * h_step_hyp_29208.dual (e.symm l)) =
          aeval h_step_hyp_29208.t r1 * h_step_hyp_29208.t ^ (𝓑.d l - ((j : ℕ) + 2)) *
            (aeval h_step_hyp_29208.t r2 * h_step_hyp_29208.dual (e.symm l)) by rw [map_mul]; ring,
        h_step_hyp_59020 (e.symm l), Finset.mul_sum, ← e.sum_comp]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e.symm_apply_apply, h_step_hyp_25444 b]
      simp only [map_mul, map_pow, aeval_X]
      ring

end Corollaries.Curves
