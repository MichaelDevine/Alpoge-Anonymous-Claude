module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly52

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

section AuxNs6858
variable {F : Type} [Field F] [NumberField F]

private theorem aux_le_lem_684 (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_sym_5522 : ht (0 : F) = 0 := by
  unfold ht
  rw [Height.logHeight₁_zero, zero_div]

private theorem aux_eq_lem_10952 (x : F) : ht (-x) = ht x := by
  unfold ht
  rw [Height.logHeight₁_neg]

private def polyCoeffDef_54 (N : ℕ) (H : ℝ) (p : F[X]) : Prop :=
  p.natDegree ≤ N ∧ ∀ j, ht (p.coeff j) ≤ N * (1 + H)

private theorem poly_lem_70 {N : ℕ} {H : ℝ} (hH : 0 ≤ H) : polyCoeffDef_54 N H (0 : F[X]) := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_zero, aux_sym_5522]
  positivity

private theorem of_poly_lem_100 {N : ℕ} {H : ℝ} {p : F[X]} (hp : polyCoeffDef_54 N H p) :
    polyCoeffDef_54 N H (-p) := by
  refine ⟨by rw [natDegree_neg]; exact hp.1, fun j => ?_⟩
  rw [coeff_neg, aux_eq_lem_10952]
  exact hp.2 j

private theorem poly_coeff_le_lem_17 {p : F[X]} {a k : ℕ} {h : ℝ} (hh : 0 ≤ h) (hd : p.natDegree ≤ a)
    (hc : ∀ j, ht (p.coeff j) ≤ h) :
    (X ^ k * p).natDegree ≤ k + a ∧ ∀ j, ht ((X ^ k * p).coeff j) ≤ h := by
  refine ⟨(natDegree_mul_le).trans (by have := natDegree_X_pow_le (R := F) k; omega), fun j => ?_⟩
  rw [coeff_X_pow_mul']
  split_ifs
  · exact hc _
  · rw [aux_sym_5522]; exact hh

end AuxNs6858

private theorem aux_le_lem_10482 {G : ℕ → ℕ} (h_step_27164 : auxDef_9374) (hG : aux_sym_8606 G) (g : ℕ) :
    (g + 2) ^ 50 ≤ G^[3] g := by
  obtain ⟨hlt, -, -, -, h_step_38448, -⟩ := h_step_27164 G hG
  have h2 : G^[2] g = G (G g) := by simp [Function.iterate_succ_apply']
  have h_step_2695 : 2 ≤ G g := by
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
  exact ((h_step_38448 2 g (g + 2) 50 hA hB).2.2.1)


private theorem of_number_field_poly_lem_5 {F : Type} [Field F] [NumberField F] (hMul : numberFieldPolyCoeffDef_14)
    {g M : ℕ}
    (hM : (g + 2) ^ 50 ≤ M) {H : ℝ} (hH : 0 ≤ H) {p p' : F[X]} (hpd : p.natDegree ≤ (g + 2) ^ 12)
    (hph : ∀ j, ht (p.coeff j) ≤ ((g + 2) ^ 12 : ℕ) * (1 + H))
    (h_step_15704 : p'.natDegree ≤ g + (g + 2) ^ 12)
    (h_step_15620 : ∀ j, ht (p'.coeff j) ≤ ((g + 2) ^ 12 : ℕ) * (1 + H)) : polyCoeffDef_54 M H (p * p') := by
  obtain ⟨B, h_step_18648⟩ : ∃ B, B = (g + 2) ^ 12 := ⟨_, rfl⟩
  rw [← h_step_18648] at hpd hph h_step_15704 h_step_15620
  have hgB : g + 2 ≤ B := h_step_18648 ▸ Nat.le_self_pow (by norm_num) _
  have h_step_30841 : 27 * B ^ 3 ≤ M := by
    have h_step_28278 : (g + 2) ^ 50 = B ^ 3 * (g + 2) ^ 14 := by rw [h_step_18648, ← pow_mul, ← pow_add]
    have h_step_24143 : 27 ≤ (g + 2) ^ 14 :=
      le_trans (by norm_num) (Nat.pow_le_pow_left (show 2 ≤ g + 2 by omega) 14)
    calc 27 * B ^ 3 ≤ (g + 2) ^ 14 * B ^ 3 := Nat.mul_le_mul_right _ h_step_24143
      _ = (g + 2) ^ 50 := by rw [h_step_28278, mul_comm]
      _ ≤ M := hM
  refine ⟨(natDegree_mul_le).trans ?_, fun j => ?_⟩
  · have : 3 * B ≤ 27 * B ^ 3 := by
      have hB1 : 1 ≤ B := by omega
      have : B ≤ B ^ 3 := Nat.le_self_pow (by norm_num) B
      omega
    omega
  · have h_step_38876 : (0 : ℝ) ≤ (B : ℝ) * (1 + H) := by positivity
    refine (hMul F p p' B (g + B) _ _ h_step_38876 h_step_38876 hpd h_step_15704 hph h_step_15620 j).trans ?_
    have h_step_21228 : ((g : ℝ) + 2) ≤ B := by exact_mod_cast hgB
    have hB1 : (1 : ℝ) ≤ B := by linarith
    have hM' : (27 : ℝ) * (B : ℝ) ^ 3 ≤ M := by exact_mod_cast h_step_30841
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

private theorem of_poly_aeval_lem_18 (𝓑 : AuxNs143 F K) {M : ℕ} {H : ℝ} {f : K} (c : Fin (𝓑.m + 1) → F[X])
    (hc : ∀ l, polyCoeffDef_54 M H (c l)) (hf : f = ∑ l, aeval 𝓑.t (c l) * 𝓑.ω l) :
    𝓑.auxDef_2544 M (M * (1 + H)) (fun _ : Unit => (1 : K)) f :=
  ⟨fun l _ => c l, fun l _ => hc l, by simp [hf]⟩

private theorem of_poly_aeval_lem_24 (𝓑 : AuxNs143 F K) {M : ℕ} {H : ℝ} {f : K}
    (c : Fin (𝓑.m + 1) → F[X]) (hc : ∀ l, polyCoeffDef_54 M H (c l))
    (hf : f = ∑ l, aeval 𝓑.t⁻¹ (c l) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l)) :
    𝓑.polyCoeffAevalDef_2 M (M * (1 + H)) (fun _ : Unit => (1 : K)) f :=
  ⟨fun l _ => c l, fun l _ => hc l, by simp [hf]⟩

end Span

theorem aux_lem_9264 : auxDef_11773 := by
  intro hL hT h_step_24698 hMul h_step_220 h_step_48392 aux_sym_10283 h_step_27164 G hG F K _ _ _ _ 𝓑 P y g H hS
  have h_step_3627 := h_step_220 hL h_step_24698
  have h_step_13557 := h_step_48392 hT h_step_24698
  have hH : 0 ≤ H := le_trans (by
    unfold aux_decl_136
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_le_lem_684 _) hS.height_le
  have hm : 𝓑.m ≤ g := by
    have h1 := hS.model.natDegree_eq
    have h2 := Module.finrank_eq_card_basis 𝓑.ω
    have h3 := hS.degree.1
    simp only [Fintype.card_fin] at h2
    omega
  obtain ⟨aux_sym_1323, c1, aux_sym_1386, h_step_34426, h_step_51112, hc1, h_step_3212⟩ := h_step_3627 F K 𝓑 g H hH hm hS.aux_sym_1636 hS.table
  obtain ⟨aux_sym_1492, c2, aux_sym_5010, h_step_54934, h_step_13663, aux_sym_514, h_step_52131⟩ := h_step_13557 F K 𝓑 g H hH hm hS.aux_sym_1636 hS.table
  obtain ⟨h_step_25804, e, ht', h_step_22505, hd', hD', h_step_6190, h_step_52217⟩ := aux_sym_10283 F K 𝓑
  have hm' : h_step_25804.m ≤ g := by
    have := Fintype.card_congr e
    simp only [Fintype.card_fin] at this
    omega
  have h_step_47154 : ∀ l, h_step_25804.d l ≤ g := fun l => (hd' l).symm ▸ hS.aux_sym_1636 _
  have h_step_12275 : ∀ l l' a j, ht ((h_step_25804.table l l' a).coeff j) ≤ H := by
    intro l l' a j
    obtain ⟨j', hj'⟩ := h_step_52217 l l' a j
    rw [hj']
    exact hS.table _ _ _ _
  obtain ⟨r1, d1, hr1, h_step_31161, h_step_17986, aux_sym_1538, h_step_32235⟩ := h_step_3627 F K h_step_25804 g H hH hm' h_step_47154 h_step_12275
  obtain ⟨r2, d2, aux_sym_4352, h_step_38179, h_step_29636, aux_sym_5488, h_step_52237⟩ := h_step_13557 F K h_step_25804 g H hH hm' h_step_47154 h_step_12275
  simp only [auxDef_3440] at h_step_34426 h_step_51112 hc1 h_step_54934 h_step_13663 aux_sym_514 h_step_31161 h_step_17986 aux_sym_1538 h_step_38179 h_step_29636 aux_sym_5488
  have hM := aux_le_lem_10482 h_step_27164 hG g
  have h_step_38876 : (0 : ℝ) ≤ (((g + 2) ^ 12 : ℕ) : ℝ) * (1 + H) := by positivity
  have aux_sym_9449 : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  have Q : polyCoeffDef_54 (G^[3] g) H (aux_sym_1323 * aux_sym_1492) := of_number_field_poly_lem_5 hMul hM hH h_step_34426 h_step_51112 (by omega) h_step_13663
  have R : polyCoeffDef_54 (G^[3] g) H (r1 * r2) := of_number_field_poly_lem_5 hMul hM hH h_step_31161 h_step_17986 (by omega) h_step_29636
  refine ⟨aux_sym_1323 * aux_sym_1492, r1 * r2, mul_ne_zero aux_sym_1386 aux_sym_5010, mul_ne_zero hr1 aux_sym_4352, Q.1, R.1,
    fun j => ⟨Q.2 j, R.2 j⟩, ?_, ?_⟩
  · intro i
    cases i with
    | none =>
      refine ⟨of_poly_aeval_lem_18 𝓑 (fun l => if l = 0 then aux_sym_1323 * aux_sym_1492 else 0)
        (fun l => by split_ifs; exacts [Q, poly_lem_70 hH]) ?_,
        of_poly_aeval_lem_24 𝓑 (fun l => if l = 0 then r1 * r2 else 0)
        (fun l => by split_ifs; exacts [R, poly_lem_70 hH]) ?_⟩
      · rw [Fintype.sum_eq_single 0 (fun l hl => by simp [hl])]
        simp [AuxNs143.optionDef_123, 𝓑.fld_2087]
      · rw [Fintype.sum_eq_single 0 (fun l hl => by simp [hl])]
        simp [AuxNs143.optionDef_23, 𝓑.fld_2087, 𝓑.d_zero]
    | some l =>
      refine ⟨of_poly_aeval_lem_18 𝓑 (fun b => aux_sym_1492 * c1 l b)
        (fun b => of_number_field_poly_lem_5 hMul hM hH h_step_54934 h_step_13663 (by have := (hc1 l b).1; omega)
          (hc1 l b).2) ?_,
        of_poly_aeval_lem_24 𝓑 (fun a => -(r2 * d1 (e.symm l) (e.symm a)))
        (fun a => of_poly_lem_100 (of_number_field_poly_lem_5 hMul hM hH h_step_38179 h_step_29636
          (by have := (aux_sym_1538 (e.symm l) (e.symm a)).1; omega) (aux_sym_1538 _ _).2)) ?_⟩
      · change aeval 𝓑.t (aux_sym_1323 * aux_sym_1492) * 𝓑.D (𝓑.ω l) = _
        rw [map_mul, mul_comm (aeval 𝓑.t aux_sym_1323), mul_assoc, h_step_3212 l, Finset.mul_sum]
        simp only [map_mul, mul_assoc]
      · have h_step_26627 : h_step_25804.ω (e.symm l) = 𝓑.ω l / 𝓑.t ^ 𝓑.d l := by rw [h_step_22505, e.apply_symm_apply]
        have key : 𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l) = -h_step_25804.D (h_step_25804.ω (e.symm l)) := by
          rw [hD', h_step_26627, neg_neg]
        change aeval 𝓑.t⁻¹ (r1 * r2) * (𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t       ^ 𝓑.d l)) = _
        rw [key, ← ht', map_mul, mul_neg, mul_comm (aeval h_step_25804.t r1), mul_assoc, h_step_32235 (e.symm l),
          Finset.mul_sum, ← Finset.sum_neg_distrib, ← e.sum_comp]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [e.symm_apply_apply, h_step_22505 b]
        simp only [map_neg, map_mul]
        ring
  · intro a
    obtain ⟨l, j⟩ := a
    have hj : (j : ℕ) + 2 ≤ 𝓑.d l := by have := j.2; omega
    have h_step_52986 : (j : ℕ) ≤ g := by have := hS.aux_sym_1636 l; omega
    have h_step_5822 : 𝓑.d l - ((j : ℕ) + 2) ≤ g := by have := hS.aux_sym_1636 l; omega
    refine ⟨of_poly_aeval_lem_18 𝓑 (fun b => aux_sym_1323 * (X ^ (j : ℕ) * c2 l b))
      (fun b => of_number_field_poly_lem_5 hMul hM hH h_step_34426 h_step_51112
        (by have := (poly_coeff_le_lem_17 (k := (j : ℕ)) h_step_38876 (aux_sym_514 l b).1 (aux_sym_514 l b).2).1; omega)
        (poly_coeff_le_lem_17 h_step_38876 (aux_sym_514 l b).1 (aux_sym_514 l b).2).2) ?_,
      of_poly_aeval_lem_24 𝓑 (fun a => r1 * (X ^ (𝓑.d l - ((j : ℕ) + 2)) * d2 (e.symm l) (e.symm a)))
      (fun a => of_number_field_poly_lem_5 hMul hM hH h_step_31161 h_step_17986
        (by
          have := (poly_coeff_le_lem_17 (k := 𝓑.d l - ((j : ℕ) + 2)) h_step_38876 (aux_sym_5488 (e.symm l) (e.symm a)).1
            (aux_sym_5488 _ _).2).1
          omega)
        (poly_coeff_le_lem_17 h_step_38876 (aux_sym_5488 _ _).1 (aux_sym_5488 _ _).2).2) ?_⟩
    · change aeval 𝓑.t (aux_sym_1323 * aux_sym_1492) * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) = _
      rw [show aeval 𝓑.t (aux_sym_1323 * aux_sym_1492) * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) =
          aeval 𝓑.t aux_sym_1323 * 𝓑.t ^ (j : ℕ) * (aeval 𝓑.t aux_sym_1492 * 𝓑.dual l) by rw [map_mul]; ring,
        h_step_52131 l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [map_mul, map_pow, aeval_X]
      ring
    · have h_step_39661 : h_step_25804.dual (e.symm l) = 𝓑.t ^ 𝓑.d l * 𝓑.dual l := by
        rw [h_step_6190, e.apply_symm_apply]
      have key : 𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l) =
          h_step_25804.t ^ (𝓑.d l - ((j : ℕ) + 2)) * h_step_25804.dual (e.symm l) := by
        obtain ⟨k, hk⟩ : ∃ k, 𝓑.d l = (j : ℕ) + 2 + k := ⟨_, (Nat.add_sub_of_le hj).symm⟩
        rw [h_step_39661, ht', show 𝓑.d l - ((j : ℕ) + 2) = k by omega,
          show 𝓑.t ^ 𝓑.d l = 𝓑.t ^ ((j : ℕ) + 2 + k) by rw [← hk], pow_add, inv_pow, pow_add]
        field_simp
      change aeval 𝓑.t⁻¹ (r1 * r2) * (𝓑.t ^ 2 * (𝓑.t ^ (j : ℕ) * 𝓑.dual l)) = _
      rw [key, ← ht', show aeval h_step_25804.t (r1 * r2) *
            (h_step_25804.t ^ (𝓑.d l - ((j : ℕ) + 2)) * h_step_25804.dual (e.symm l)) =
          aeval h_step_25804.t r1 * h_step_25804.t ^ (𝓑.d l - ((j : ℕ) + 2)) *
            (aeval h_step_25804.t r2 * h_step_25804.dual (e.symm l)) by rw [map_mul]; ring,
        h_step_52237 (e.symm l), Finset.mul_sum, ← e.sum_comp]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e.symm_apply_apply, h_step_22505 b]
      simp only [map_mul, map_pow, aeval_X]
      ring

end AuxNs3019.AuxNs6255
