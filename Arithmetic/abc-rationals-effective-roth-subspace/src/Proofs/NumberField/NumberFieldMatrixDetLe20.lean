import Proofs.WittVector.WittNumberFieldMvpoly46
import Proofs.NumberField.NumberFieldPolyMatrix33

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open aux_sym_5167 NumberField Module
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)
private theorem le_of_number_field_finrank_lem_15 (d : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (x : 𝓞 F) (m : ℤ) (hm : m ≠ 0) :
    ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
      aux_sym_2211 y ≤ aux_sym_5167.aux_sym_17 m + (2 * (d : ℝ) * (AuxNs4956.auxDef_2466 d : ℝ) + d) * aux_sym_7133
          F := by
  obtain ⟨θ, f, Δ, co, hT⟩ := aux_sym_5681.aux_sym_309.poly_exists_of_number_field_finrank_lem_2 F d hd
  have hD : 1 ≤ aux_sym_7133 F := aux_sym_5681.aux_sym_309.aux_le_lem_4573
  have hK : aux_sym_2211 θ ≤ (AuxNs4956.auxDef_2466 d : ℝ) * aux_sym_7133 F := hT.aux_sym_2870
  have hΔ : aux_sym_5167.aux_sym_17 Δ ≤ (AuxNs4956.auxDef_2466 d : ℝ) * aux_sym_7133 F := hT.fld_2940
  have h_step_50283 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) -
          ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.aux_sym_684 x, e2, hy]
    ring
  have h_step_36501 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne_zero
  have h1 := AuxNs3872.finrank_le_lem_19 y _ h_step_36501
  rw [hd, AuxNs3872.aux_sym_3995] at h1
  have h_step_12338 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      aux_sym_2211 ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ aux_sym_5167.aux_sym_17 Δ + aux_sym_5167.aux_sym_17 m + d * aux_sym_2211 θ := by
    intro a _
    have r1 := aux_sym_5681.aux_sym_309.aux_le_lem_1212 (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : aux_sym_5167.aux_sym_17 (co x a % (Δ * m)) ≤ aux_sym_5167.aux_sym_17 (Δ * m) := by
      apply aux_sym_5681.aux_sym_309.aux_le_lem_1073
      have hn := Int.emod_nonneg (co x a) h_step_50283
      have hl := Int.emod_lt (co x a) h_step_50283
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by
        rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have aux_sym_1252 := aux_sym_5681.aux_sym_309.aux_le_lem_3195 Δ m
    have aux_sym_8663 := AuxNs3872.aux_le_lem_2234 θ a
    have aux_sym_1726 : (a : ℝ) * aux_sym_2211 θ ≤ d * aux_sym_2211 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (aux_sym_5681.aux_sym_309.aux_le_lem_8466 θ)
    linarith
  have hB : 0 ≤ aux_sym_5167.aux_sym_17 Δ + aux_sym_5167.aux_sym_17 m + d * aux_sym_2211 θ := by
    have := aux_sym_5681.aux_sym_309.aux_le_lem_8631 Δ; have := aux_sym_5681.aux_sym_309.aux_le_lem_8631 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (aux_sym_5681.aux_sym_309.aux_le_lem_8466 θ)
    linarith
  have h2 := aux_sym_5681.aux_sym_309.card_sum_le_lem_12 Finset.univ _ hB h_step_12338
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have aux_sym_1538 : ((d : ℝ) - 1) * aux_sym_5167.aux_sym_17 Δ ≤ d * aux_sym_5167.aux_sym_17 Δ := by nlinarith [aux_sym_5681.aux_sym_309.aux_le_lem_8631 Δ]
  have h_step_2288 : (d : ℝ) * aux_sym_5167.aux_sym_17 Δ ≤ d * ((AuxNs4956.auxDef_2466 d : ℝ) * aux_sym_7133 F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_step_36284 : (d : ℝ) * aux_sym_2211 θ ≤ d * ((AuxNs4956.auxDef_2466 d : ℝ) * aux_sym_7133 F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_step_45764 : (d : ℝ) ≤ d * aux_sym_7133 F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

private theorem aux_le_lem_5545 (d k : ℕ) :
    ((d : ℝ) + 1) * (AuxNs4956.auxDef_2466 d : ℝ) + 2 * d + (k * d : ℕ) + 2 + d *
        (AuxNs4956.auxDef_2466 d : ℝ) + 3 * (k * d : ℕ) +
      2 * d + max (2 * (d : ℝ) * (AuxNs4956.auxDef_2466 d : ℝ) + d) 0 + 3 ≤ 81 *
          (((d + k : ℕ) : ℝ) + 1) ^ 4 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [max_eq_left (by positivity)]
  simp only [AuxNs4956.auxDef_2466]
  push_cast
  have h1 : ((d : ℝ) + 1) ^ 4 + 4 * ((d : ℝ) + 1) ^ 3 * k ≤ ((d : ℝ) + k + 1) ^ 4 := by
    nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4, mul_nonneg hd hk,
      mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 2) (pow_nonneg hk 2),
      mul_nonneg hd (pow_nonneg hk 2), mul_nonneg hd (pow_nonneg hk 3)]
  nlinarith [pow_nonneg hd 2, pow_nonneg hd 3, pow_nonneg hd 4, mul_nonneg hd hk,
    mul_nonneg (pow_nonneg hd 2) hk, mul_nonneg (pow_nonneg hd 3) hk]

private theorem number_field_matrix_ne_zero_lem_7 (indep : matrixDetCardDef) (d : ℕ)
    (μ : Type) [Fintype μ] [DecidableEq μ] : ∃ C : ℝ, C ≤ 81 * (((d + card μ : ℕ) : ℝ) + 1) ^ 4 ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ),
    0 ≤ L → (∀ i, aux_sym_2211 (y i) ≤ Y) → L + Y + C * aux_sym_7133 F ≤ Real.log w →
    (∀ c : μ → 𝓞 F, (∀ i, aux_sym_2211 (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
      ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F),
        (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧
        ∀ b i, aux_sym_2211 (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * aux_sym_7133 F ∧
          aux_sym_2211 (t b) ≤ 2 * Real.log w ∧ aux_sym_2211 (v b i) ≤ 2 * Real.log w := by
  classical
  set aux_sym_2857 : ℝ := 2 * (d : ℝ) * (AuxNs4956.auxDef_2466 d : ℝ) + d with h_step_26258
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (AuxNs4956.auxDef_2466 d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with aux_sym_9197
  set h_step_4882 : ℝ := max aux_sym_2857 0 with h_step_3423
  refine ⟨C1 + d * K + 3 * M + 2 * d + h_step_4882 + 3, ?_, ?_⟩
  · have hMk : M = card μ * d := by rw [hM, Fintype.card_prod, Fintype.card_fin]
    rw [aux_sym_9197, hMk]
    exact aux_le_lem_5545 d (card            μ)
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + h_step_4882 + 3 with hC
  set D : ℝ := aux_sym_7133 F with h_step_7547
  have hD : 1 ≤ D := aux_sym_5681.aux_sym_309.aux_le_lem_4573
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have aux_sym_7333 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_step_48201 : 0 ≤ h_step_4882 := le_max_right _ _
  have h_step_16826 : aux_sym_2857 ≤ h_step_4882 := le_max_left _ _
  have h_step_49659 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [aux_sym_9197]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D - 1 by linarith)]
  have h_step_44364 : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0)
      (show (0 : ℝ) ≤ D by linarith)
    linarith
  have h_step_15272 : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + h_step_4882 * D + 3 * D := by
    rw [hC]; ring
  have h_step_38491 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right aux_sym_7333 hD
  have h_step_45764 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right aux_sym_6653 hD
  have h_step_6551 : 0 ≤ d * K * D := mul_nonneg (mul_nonneg aux_sym_6653 hK0) (by linarith)
  have h_step_25580 : aux_sym_2857 * D ≤ h_step_4882 * D := mul_le_mul_of_nonneg_right h_step_16826 (by linarith)
  have h_step_15202 : 0 ≤ h_step_4882 * D := mul_nonneg h_step_48201 (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have h_step_33655 : 0 ≤ Y := (aux_sym_5681.aux_sym_309.aux_le_lem_8466 (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have h_step_25227 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have h_step_40886 : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_step_45958 : aux_sym_2211 (w : 𝓞 F) = Real.log w := by
    have := AuxNs3872.aux_sym_3995 (F := F) (w : ℤ)
    rwa [Int.cast_natCast, aux_sym_5681.aux_sym_309.log_eq_lem_24 hw1] at this
  have h_step_46413 : 0 ≤ Real.log w := Real.log_nonneg h_step_25227
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with h_step_18648
  rcases Nat.eq_zero_or_pos B with hB0 | h_step_35682
  ·
    have h_step_15425 : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag :
          (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases aux_sym_6026 : b = i
        · simp [aux_sym_6026]
        · simp [aux_sym_6026]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases aux_sym_6026 : b = i
        · rw [ite_eq_left aux_sym_6026, zero_mul, zero_add, mul_one, h_step_45958]
          linarith
        · rw [ite_eq_right aux_sym_6026, zero_mul, zero_add, mul_zero, aux_sym_5681.aux_sym_309.aux_eq_zero_lem_513]
          linarith
      · rw [aux_sym_5681.aux_sym_309.aux_eq_zero_lem_513]
        linarith
      · by_cases aux_sym_6026 : b = i
        · rw [ite_eq_left aux_sym_6026, AuxNs3872.aux_lem_30658]
          linarith
        · rw [ite_eq_right aux_sym_6026, aux_sym_5681.aux_sym_309.aux_eq_zero_lem_513]
          linarith
  have hB1 : 1 ≤ B := h_step_35682
  have h_step_49886 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have h_step_50523 : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have h_step_6695 : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have h_step_47213 : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr h_step_50523
  obtain ⟨θ, f, Δ, co, hT⟩ := aux_sym_5681.aux_sym_309.poly_exists_of_number_field_finrank_lem_2 F d hd
  have hθ : aux_sym_2211 θ ≤ K * D := hT.aux_sym_2870
  have h_step_54337 := aux_sym_5681.aux_sym_309.aux_le_lem_8466 θ
  have hind := AuxNs6657.lin_indep_lem_3 d θ hT.linearIndependent
  have h_step_41736 : Real.log B + (d + 1) * AuxNs4956.auxDef_2466 d * aux_sym_7133 F + 2 * d ≤
      L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize :
      (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) *
          AuxNs4956.auxDef_2466 d * aux_sym_7133 F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 h_step_50523 (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) *
        AuxNs4956.auxDef_2466 d * aux_sym_7133 F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := h_step_40886
  have h_step_36899 := aux_sym_5681.aux_sym_309.comap_of_poly_exp_lem hT y w B hB1 hY hsize h_step_41736 hrel
  have hU : ∀ m : μ × Fin d → ℤ,
      (w : ℤ) • m ∈ (aux_sym_5681.aux_sym_309.auxDef_7205 y w).comap (aux_sym_5681.aux_sym_309.auxDef_6349 (d := d)
          θ) := by
    intro m
    rw [AddSubgroup.mem_comap, aux_sym_5681.aux_sym_309.aux_iff_lem_1140]
    refine ⟨0, aux_sym_5681.aux_sym_309.auxDef_6349 θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, aux_sym_5681.aux_sym_309.sum_eq_lem_735, aux_sym_5681.aux_sym_309.sum_eq_lem_735,
        Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, h_step_54734, aux_sym_6395, h_step_8084⟩ :=
    indep (μ × Fin d) ((aux_sym_5681.aux_sym_309.auxDef_7205 y w).comap (aux_sym_5681.aux_sym_309.auxDef_6349 (d := d)
        θ)) w B
    (by omega) (by omega) hU h_step_36899
  rw [← hM] at h_step_8084
  obtain ⟨e, he⟩ := aux_sym_5681.aux_sym_309.det_ne_zero_lem_39 hind hd v aux_sym_6395
  have h_step_44394 : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F,
      ∀ i, t * y i + (w : 𝓞 F) * u i = aux_sym_5681.aux_sym_309.auxDef_6349 θ (v (e k)) i := by
    intro k
    have := h_step_54734 (e k)
    rwa [AddSubgroup.mem_comap, aux_sym_5681.aux_sym_309.aux_iff_lem_1140] at this
  choose P U hP using h_step_44394
  have hres : ∀ k : μ, ∃ t : 𝓞 F,
      ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ aux_sym_2211 t ≤ aux_sym_5167.aux_sym_17 (w : ℤ) + aux_sym_2857 * D :=
    fun k => le_of_number_field_finrank_lem_15 d F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T h_step_18768 h_step_43149 using hres
  choose Q hQ using h_step_18768
  have hentry : ∀ k i,
      T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = aux_sym_5681.aux_sym_309.auxDef_6349 θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have h_step_20144 : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (h_step_8084 (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have aux_sym_7858 : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by
        linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have h_step_50676 : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have h_step_47032 := mul_le_mul_of_nonneg_right h_step_50676 hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have aux_sym_10106 : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right aux_sym_7333 h5
      have h_step_21241 : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right aux_sym_7858 h_step_21241
      have aux_sym_755 : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have aux_sym_6595 : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [aux_sym_6595]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [h_step_40886]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have h_step_44342 : ∀ k i, aux_sym_2211 (aux_sym_5681.aux_sym_309.auxDef_6349 θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) *
      D := by
    intro k i
    have h_step_4308 : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := aux_sym_5681.aux_sym_309.le_of_exp_lem_2 θ (v (e k)) i h_step_4308 (fun a => h_step_20144 k (i, a))
    have h2 : (d : ℝ) * aux_sym_2211 θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ aux_sym_6653
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have h_step_47478 : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => aux_sym_5681.aux_sym_309.auxDef_6349 θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [h_step_47478]
    exact he
  · intro k i
    have aux_sym_9572 : aux_sym_2211 (T k) ≤ Real.log w + aux_sym_2857 * D := by
      have := h_step_43149 k
      rwa [aux_sym_5681.aux_sym_309.log_eq_lem_24 hw1] at this
    have h_step_4636 : aux_sym_2211 (T k * y i) ≤ Real.log w + aux_sym_2857 * D + Y := by
      linarith [AuxNs3872.aux_le_lem_1580 (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := h_step_44342 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := aux_sym_5681.aux_sym_309.aux_le_lem_6202 hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = aux_sym_5681.aux_sym_309.auxDef_6349 θ (v (e k)) i + -(T k *
          y i) := by
        rw [← hentry]
        ring
      have h1 := AuxNs3872.aux_le_lem_6634 (aux_sym_5681.aux_sym_309.auxDef_6349 θ (v (e k)) i) (-(T k * y i))
      rw [AuxNs3872.aux_eq_lem_4033] at h1
      have h2 := h_step_44342 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (aux_sym_2211 (aux_sym_5681.aux_sym_309.auxDef_6349 θ (v (e k)) i)) (aux_sym_2211 (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + aux_sym_2857 * D + Y) := max_le_max h2 h_step_4636
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + aux_sym_2857 * D + Y) + 1 ≤
          2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + aux_sym_2857 * D + Y) with
          ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

private theorem aux_le_lem_11 {G : ℕ → ℕ} (hG : ∀ x, x ≤ G x) (j x : ℕ) : x ≤ G^[j] x := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hG _)

private theorem aux_le_lem_6399 {a : ℕ} {G G' : ℕ → ℕ} (h : AuxNs57 a G G') (n : ℕ) :
    81 * (n + 1) ^ 4 ≤ G' n := by
  have h_step_19720 : ∀ b, (b + 2) ^ 4 * 2 ^ 96 ≤ G b := by
    intro b
    have h1 : (b + 2) ^ 100 ≤ aux_sym_6031 a b := by
      unfold aux_sym_6031
      calc (b + 2) ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) _
        _ ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
          Nat.pow_le_pow_right (by omega)
            (by simpa using Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
    have h2 : (b + 2) ^ 4 * 2 ^ 96 ≤ (b + 2) ^ 100 := by
      rw [show 100 = 4 + 96 from rfl, pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact h2.trans (h1.trans (h.1.2 b))
  have aux_sym_8526 : ∀ x, x ≤ G x := by
    intro x
    have h1 : x ≤ (x + 2) ^ 4 * 2 ^ 96 :=
      (Nat.le_add_right x 2).trans ((Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_right _
        (by positivity)))
    exact h1.trans (h_step_19720 x)
  have h3 : G n ≤ G^[9] n := by
    rw [show 9 = 8 + 1 from rfl, Function.iterate_add_apply]
    exact aux_le_lem_11 aux_sym_8526 8 _
  have h4 : 81 * (n + 1) ^ 4 ≤ (n + 2) ^ 4 * 2 ^ 96 := by
    have : (n + 1) ^ 4 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_left (by omega) _
    calc 81 * (n + 1) ^ 4 ≤ 2 ^ 96 * (n + 2) ^ 4 := Nat.mul_le_mul (by norm_num) this
      _ = (n + 2) ^ 4 * 2 ^ 96 := by ring
  exact h4.trans ((h_step_19720 n).trans (h3.trans (h.2 n)))

theorem AuxNs4522.aux_lem_19691 : AuxNs3273 AuxNs508.numberFieldMatrixDetDef_23 := by
  intro a G G' h d μ _ _
  obtain ⟨C, hC, hP⟩ :=
    number_field_matrix_ne_zero_lem_7 (aux_lem_17018 aux_lem_11671) d μ
  exact ⟨C, hC.trans (by exact_mod_cast aux_le_lem_6399 h _), hP⟩

end aux_sym_4781.aux_sym_9190.AuxNs896
