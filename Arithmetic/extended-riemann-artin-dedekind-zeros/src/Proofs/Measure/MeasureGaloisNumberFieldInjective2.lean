module
public import Proofs.Measure.MeasureGaloisNumberField141
public import Proofs.Measure.MeasureGaloisNumberFieldEq13
public import Proofs.Measure.MeasureGaloisNumberFieldEq26
public import Proofs.Measure.MeasureGaloisNumberFieldEq33
public import Proofs.Galois.GaloisNumberFieldPolyLe3
public import Proofs.Galois.GaloisNumberFieldMatrixLe12
public import Proofs.NumberField.NumberFieldMatrixAlgHomEq3
public import Proofs.NumberField.NumberFieldRingHomAlgHomLe3

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace aux_sym_10207.AuxNs214.aux_sym_7961

open aux_sym_4249 aux_sym_9833 aux_sym_9833.Field aux_sym_10020

namespace AuxNs1136

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem matrix_injective_lem_6 {κ ι : Type} [Fintype ι] {t : Matrix κ ι (𝓞 L)}
    (ht : Function.Injective (toF t : Matrix κ ι L).mulVec) : Function.Injective t.mulVec := by
  intro x y hxy
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := FaithfulSMul.algebraMap_injective (𝓞 L) L
  have key : ∀ w : ι → 𝓞 L, (toF t : Matrix κ ι L).mulVec (fun i => algebraMap (𝓞 L) L (w i)) =
      fun j => algebraMap (𝓞 L) L (t.mulVec w j) := by
    intro w
    funext j
    exact (RingHom.map_mulVec (algebraMap (𝓞 L) L) t w j).symm
  have h2 : (fun j => algebraMap (𝓞 L) L (t.mulVec x j)) = fun j => algebraMap (𝓞 L) L (t.mulVec y j) := by
    rw [hxy]
  have h1 := ht ((key x).trans (h2.trans (key y).symm))
  funext i
  exact hinj (congrFun h1 i)

theorem number_field_matrix_le_lem_5 : ∃ A : ℝ, 1 ≤ A ∧ ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (g : Matrix κ' κ (𝓞 L))
    (X : ℝ), (∀ i j, NumberField.house ((g i j : 𝓞 L) : L) ≤ X) → matrixDef_16 (aux_sym_9362 ℚ (aux_decl_305 h.ω g)) (A * X) := by
  obtain ⟨c0, hc0, h_step_40667⟩ := aux_le_lem_1289 h.ω
  set S : ℝ := ∑ d, NumberField.house ((h.ω d : 𝓞 L) : L) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun d _ => NumberField.house_nonneg _
  refine ⟨c0 * S + 1, by nlinarith [mul_nonneg hc0 hS0], ?_⟩
  intro κ κ' _ _ g X hX p q
  show |(((h.ω.repr (g p.1 q.1 * h.ω q.2) p.2 : ℤ) : ℚ) : ℝ)| ≤ _
  rw [Rat.cast_intCast]
  refine (h_step_40667 _ _).trans ?_
  have h_step_54353 : 0 ≤ X := (NumberField.house_nonneg _).trans (hX p.1 q.1)
  have hw : NumberField.house ((h.ω q.2 : 𝓞 L) : L) ≤ S :=
    Finset.single_le_sum (f := fun d => NumberField.house ((h.ω d : 𝓞 L) : L))
      (fun d _ => NumberField.house_nonneg _) (Finset.mem_univ q.2)
  have hm : NumberField.house (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ X * S := by
    have hmul : (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) = ((g p.1 q.1 : 𝓞 L) : L) * ((h.ω q.2 : 𝓞 L) : L) := by
      push_cast; rfl
    rw [hmul]
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul (hX p.1 q.1) hw (NumberField.house_nonneg _) h_step_54353)
  calc c0 * NumberField.house (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ c0 * (X * S) :=
        mul_le_mul_of_nonneg_left hm hc0
    _ ≤ (c0 * S + 1) * X := by nlinarith [mul_nonneg hc0 hS0]

theorem of_matrix_lem_367 {κ κ' : Type} {t : Matrix κ' κ ℚ} {N N' : ℝ} (ht : matrixDef_16 t N) (hN : N ≤ N') :
    matrixDef_16 t N' := fun i j => (ht i j).trans hN

theorem log_le_lem_768 {A K : ℝ} (hA : 1 ≤ A) (hK : 1 ≤ K) (k b : ℕ) (hb : 1 ≤ b) :
    1 ≤ ⌈A * K ^ aux_sym_8738 k b⌉₊ ∧
      Real.log (⌈A * K ^ aux_sym_8738 k b⌉₊ : ℝ) ≤ (Real.log (2 * A) + 2 * k * Real.log K) * b := by
  have h_step_19372 : 1 ≤ K ^ aux_sym_8738 k b := one_le_pow₀ hK
  have hY : 1 ≤ A * K ^ aux_sym_8738 k b := by nlinarith
  have hc : A * K ^ aux_sym_8738 k b ≤ (⌈A * K ^ aux_sym_8738 k b⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨Nat.one_le_cast.mp (hY.trans hc), ?_⟩
  have hlt : (⌈A * K ^ aux_sym_8738 k b⌉₊ : ℝ) < A * K ^ aux_sym_8738 k b + 1 := Nat.ceil_lt_add_one (by linarith)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : Real.log (⌈A * K ^ aux_sym_8738 k b⌉₊ : ℝ) ≤ Real.log (2 * A * K ^ aux_sym_8738 k b) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
  have h_step_42796 : ((aux_sym_8738 k b : ℕ) : ℝ) = 2 * k * b := by simp [aux_sym_8738]
  rw [h_step_42796] at h1
  have h_step_22731 : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have h_step_10913 : 0 ≤ Real.log K := Real.log_nonneg hK
  have h3 := mul_le_mul_of_nonneg_left hb' h_step_22731
  nlinarith

theorem log_le_lem_430 {k b n1 aux_sym_6544 d : ℕ} (hn : n1 + 2 * aux_sym_6544 = 6 * k * b) (hd : 1 ≤ d) (hb : 1 ≤ b) :
    3 * aux_sym_9945 (n1 + 2 * aux_sym_6544) + 3 * ((n1 : ℝ) + 2 * (aux_sym_6544 : ℝ)) * Real.log d ≤
      18 * k * (1 + (Real.log (6 * (k + 1)) + Real.log d) / Real.log 2) * b * Real.log (2 * b) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_step_55013 : Real.log 2 ≤ Real.log (2 * b) := Real.log_le_log (by norm_num) (by linarith)
  have h_step_42921 : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hlk : 0 ≤ Real.log (6 * (k + 1)) := Real.log_nonneg (by linarith)
  have hnR : ((n1 : ℝ) + 2 * (aux_sym_6544 : ℝ)) = 6 * k * b := by exact_mod_cast hn
  set S := Real.log (6 * (k + 1)) + Real.log d with h_step_38171
  have hS : 0 ≤ S := add_nonneg hlk h_step_42921
  have h0 : (0 : ℝ) ≤ 6 * k * b := by positivity
  have aux_sym_6613 : aux_sym_9945 (n1 + 2 * aux_sym_6544) ≤ 6 * k * b * (Real.log (2 * b) + Real.log (6 * (k + 1))) := by
    unfold aux_sym_9945
    rw [hn]
    push_cast
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : Real.log (2 * (6 * k    * b)) ≤ Real.log (2 * b) + Real.log (6 * (k + 1)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left   h1 h0
  have h_step_43002 : S ≤ S / Real.log 2 * Real.log (2 * b) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ aux_sym_7560]
    exact mul_le_mul_of_nonneg_left h_step_55013 hS
  calc 3 * aux_sym_9945 (n1 + 2 * aux_sym_6544) + 3 * ((n1 : ℝ) + 2 * (aux_sym_6544 : ℝ)) * Real.log d
      ≤ 3 * (6 * k * b * (Real.log (2 * b) + Real.log (6 * (k + 1)))) + 3 * (6 * k * b) * Real.log d := by
        rw [hnR]; linarith
    _ = 18 * k * b * (Real.log (2 * b) + S) := by rw [h_step_38171]; ring
    _ ≤ 18 * k * b * (Real.log (2 * b) + S / Real.log 2 * Real.log (2 * b)) := by
        have : (0 : ℝ) ≤ 18 * k * b := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
    _ = _ := by ring

theorem aux_eq_lem_256 {ι κ : Type} [Fintype ι] [Fintype κ] {c : L} (hc : c ≠ 0) (t : Matrix κ ι L)
    (X : h.W.M.Sub ι) : AuxStruct26.Sub.map (c • t) X = AuxStruct26.Sub.map t X := by
  apply Subtype.ext
  ext y
  rw [AuxStruct26.Sub.aux_sym_206, AuxStruct26.Sub.aux_sym_206]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, X.1.smul_mem c hx, by rw [aux_sym_4249.aux_eq_lem_12521, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ • x, X.1.smul_mem _ hx, ?_⟩
    rw [aux_sym_4249.aux_eq_lem_12521, map_smul, _root_.smul_smul, mul_inv_cancel₀ hc, _root_.one_smul]

end AuxNs1136

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem log_le_lem_228 (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.AuxNs4061 k), E.H ≤ H → E.aux_sym_10349 (0, 1) → ∀ b : ℕ, 1 ≤ b →
    ∀ z u : Fin k → h.W.M.F, h.W.AuxNs457 (aux_decl_228 h z b) → h.W.AuxNs457 (aux_decl_228 h u b) →
      aux_decl_102 h E u b - C * b * ((aux_sym_3844.aux_sym_6360 (aux_decl_228 h z b) - aux_sym_3844.aux_sym_6360 (aux_decl_228 h z b ⊓ aux_decl_228 h u b)) +
          (aux_sym_3844.aux_sym_6360 (aux_decl_228 h u b) - aux_sym_3844.aux_sym_6360 (aux_decl_228 h z b ⊓ aux_decl_228 h u b))) - C * b * Real.log (2 * b) ≤
        aux_decl_102 h E z b := by
  classical
  obtain ⟨aux_sym_2031, h_step_4739, hpp⟩ := number_field_matrix_le_lem_3 (h := h) k H
  obtain ⟨Cb, h_step_8670, h_step_51704⟩ := GaloisNumberFieldNs32.number_field_le_lem_4 h k H
  obtain ⟨A, hA, hnorm⟩ := AuxNs1136.number_field_matrix_le_lem_5 h
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h_step_8519 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hK2 : 1 ≤ 2 * (2 * (H : ℝ) + 1) * Cb := by nlinarith
  obtain ⟨c1, hc1, aux_sym_2961⟩ : ∃ c1 : ℝ, 0 ≤ c1 ∧ ∀ b : ℕ, 1 ≤ b →
      1 ≤ ⌈A * aux_sym_2031 ^ aux_sym_8738 k b⌉₊ ∧ Real.log (⌈A * aux_sym_2031 ^ aux_sym_8738 k b⌉₊ : ℝ) ≤ c1 * b :=
    ⟨Real.log (2 * A) + 2 * k * Real.log aux_sym_2031,
      add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (Real.log_nonneg h_step_4739)),
      fun b hb => AuxNs1136.log_le_lem_768 hA h_step_4739 k b hb⟩
  obtain ⟨c2, aux_sym_514, aux_sym_7560⟩ : ∃ c2 : ℝ, 0 ≤ c2 ∧ ∀ b : ℕ, 1 ≤ b →
      1 ≤ ⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ aux_sym_8738 k b⌉₊ ∧
        Real.log (⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ aux_sym_8738 k b⌉₊ : ℝ) ≤ c2 * b :=
    ⟨Real.log (2 * A) + 2 * k * Real.log (2 * (2 * (H : ℝ) + 1) * Cb),
      add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (Real.log_nonneg hK2)),
      fun b hb => AuxNs1136.log_le_lem_768 hA hK2 k b hb⟩
  have hd : 1 ≤ Fintype.card h.D := by
    have aux_sym_8036 : Nonempty h.D := h.ω.index_nonempty
    exact Fintype.card_pos
  obtain ⟨aux_sym_1951, aux_sym_10051, hm⟩ : ∃ aux_sym_1951 : ℝ, 0 ≤ aux_sym_1951 ∧ ∀ b n1 aux_sym_6544 : ℕ, n1 + 2 * aux_sym_6544 = 6 * k * b → 1 ≤ b →
      3 * aux_sym_9945 (n1 + 2 * aux_sym_6544) + 3 * ((n1 : ℝ) + 2 * (aux_sym_6544 : ℝ)) * Real.log (Fintype.card h.D) ≤
        aux_sym_1951 * b * Real.log (2 * b) := by
    have aux_sym_7560 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hS : 0 ≤ (Real.log (6 * (k + 1)) + Real.log (Fintype.card h.D)) / Real.log 2 :=
      div_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by exact_mod_cast hd))) aux_sym_7560.le
    exact ⟨18 * k * (1 + (Real.log (6 * (k + 1)) + Real.log (Fintype.card h.D)) / Real.log 2),
      by positivity, fun b n1 aux_sym_6544 hn hb => AuxNs1136.log_le_lem_430 hn hd hb⟩
  refine ⟨c1 + c2 + 2 * aux_sym_1951, by positivity, ?_⟩
  intro E h_step_15213 h₀ b hb z u hz hu
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have aux_sym_989 : (0 : ℝ) ≤ b := by linarith
  obtain ⟨Q, hQ, h_step_14648⟩ := hpp E h_step_15213 h₀ b
  have hc : ((((aux_sym_3665 E).coeff 0 : 𝓞 L) : L) ^ aux_sym_8738 k b) ≠ 0 := pow_ne_zero _ (MeasureGaloisNs108.alg_hom_coeff_ne_zero_lem E h₀)
  have h_step_13802 : Function.Injective (Matrix.mulVec (((toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) * (toF (aux_decl_11 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) L))) := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact MeasureGaloisNs108.matrix_det_ne_zero_lem E b
  have h_step_26033 : (toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) * (toF (aux_sym_1749 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin (aux_sym_8738 k b)) L) * (toF Q : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) =
      ((((aux_sym_3665 E).coeff 0 : 𝓞 L) : L) ^ aux_sym_8738 k b) • ((toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) *
        (toF (aux_decl_11 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L)) := by
    rw [Matrix.mul_assoc, show (toF (aux_sym_1749 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin (aux_sym_8738 k b)) L) *
        (toF Q : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) =
        ((((aux_sym_3665 E).coeff 0 : 𝓞 L) : L) ^ aux_sym_8738 k b) • (toF (aux_decl_11 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) from hQ,
      Matrix.mul_smul]
  have h_step_41937 : Function.Injective (toF Q : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L).mulVec := by
    intro x y hxy
    apply h_step_13802
    have h1 := congrArg (fun w => Matrix.mulVec (((toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) * (toF (aux_sym_1749 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin (aux_sym_8738 k b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L)) w) hxy
    simp only [Matrix.mulVec_mulVec, h_step_26033, Matrix.smul_mulVec] at h1
    exact smul_right_injective _ hc h1
  have h_step_5431 : Function.Injective (Matrix.mulVec (((toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) * (toF (aux_sym_1749 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin (aux_sym_8738 k b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L))) := by
    intro x y hxy
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
    exact matrix_injective_lem_12 (h := h) E h₀ b (matrix_injective_lem_11 (h := h) E b hxy)
  have h_step_54649 : (toF (aux_decl_19 E b * aux_sym_1749 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) =
      (toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) * (toF (aux_sym_1749 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin (aux_sym_8738 k b)) L) := Matrix.map_mul
  have h_step_3390 := matrix_injective_lem_8 h.ω (AuxNs1136.matrix_injective_lem_6 h_step_41937)
  have h_step_36169 := matrix_injective_lem_8 h.ω
    (AuxNs1136.matrix_injective_lem_6 (t := aux_decl_19 E b * aux_sym_1749 E b) (by rw [h_step_54649]; exact h_step_5431))
  obtain ⟨hN1, h_step_28299⟩ := aux_sym_2961 b hb
  have h_step_47510 : matrixDef_16 (aux_sym_9362 ℚ (aux_decl_305 h.ω Q)) ((⌈A * aux_sym_2031 ^ aux_sym_8738 k b⌉₊ : ℕ) : ℝ) :=
    AuxNs1136.of_matrix_lem_367 (hnorm Q (aux_sym_2031 ^ aux_sym_8738 k b) h_step_14648) (Nat.le_ceil _)
  have h_step_2055 : ∀ i j, NumberField.house (((aux_decl_19 E b * aux_sym_1749 E b) i j : 𝓞 L) : L) ≤
      (2 * (2 * (H : ℝ) + 1) * Cb) ^ aux_sym_8738 k b := by
    intro i j
    rw [Matrix.mul_apply]
    push_cast
    refine (NumberField.house_sum_le_sum_house _ _).trans ?_
    have h_step_12338 : ∀ m, NumberField.house (((aux_decl_19 E b i m : 𝓞 L) : L) * ((aux_sym_1749 E b m j : 𝓞 L) : L)) ≤
        (2 * (H : ℝ) + 1) ^ aux_sym_8738 k b * Cb ^ aux_sym_8738 k b := by
      intro m
      refine (NumberField.house_mul_le _ _).trans (mul_le_mul ?_ (h_step_51704 E h_step_15213 b m j) (NumberField.house_nonneg _)
        (by positivity))
      refine (number_field_le_lem_9 (h := h) E b i m).trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : (E.H : ℝ) ≤ H := by exact_mod_cast h_step_15213
      linarith
    refine (Finset.sum_le_sum fun m _ => h_step_12338 m).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ((aux_sym_8738 k b : ℕ) : ℝ) ≤ 2 ^ aux_sym_8738 k b := by exact_mod_cast (Nat.lt_two_pow_self (n := aux_sym_8738 k b)).le
    have h_step_23374 : 0 ≤ Cb ^ aux_sym_8738 k b := pow_nonneg (by linarith) _
    calc ((aux_sym_8738 k b : ℕ) : ℝ) * ((2 * (H : ℝ) + 1) ^ aux_sym_8738 k b * Cb ^ aux_sym_8738 k b)
        ≤ 2 ^ aux_sym_8738 k b * ((2 * (H : ℝ) + 1) ^ aux_sym_8738 k b * Cb ^ aux_sym_8738 k b) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (by positivity) h_step_23374)
      _ = (2 * (2 * (H : ℝ) + 1) * Cb) ^ aux_sym_8738 k b := by rw [mul_pow, mul_pow]; ring
  obtain ⟨hN2, h_step_11388⟩ := aux_sym_7560 b hb
  have h_step_50746 : matrixDef_16 (aux_sym_9362 ℚ (aux_decl_305 h.ω (aux_decl_19 E b * aux_sym_1749 E b)))
      ((⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ aux_sym_8738 k b⌉₊ : ℕ) : ℝ) :=
    AuxNs1136.of_matrix_lem_367 (hnorm _ _ h_step_2055) (Nat.le_ceil _)
  have h_step_49038 : h.W.AuxNs457 (aux_decl_228 h z b ⊓ aux_decl_228 h u b) := AuxStruct26.AuxNs457.inf hz hu
  have h_step_47594 := eq_of_matrix_lem_229 (h := h) E h₀ z b Q hc hQ
  have h_step_19650 := eq_of_matrix_lem_229 (h := h) E h₀ u b Q hc hQ
  have h_step_38913 : h.W.AuxNs457 (auxDef_7742 h E u b) := by rw [← h_step_19650]; exact AuxStruct26.AuxNs457.map _ hu
  have h_step_10494 : h.W.AuxNs457 (AuxStruct26.Sub.map (toF Q) (aux_decl_228 h z b ⊓ aux_decl_228 h u b)) := AuxStruct26.AuxNs457.map _ h_step_49038
  have h_step_22545 : AuxStruct26.Sub.map (toF Q) (aux_decl_228 h z b ⊓ aux_decl_228 h u b) ≤ auxDef_7742 h E u b := by
    rw [← h_step_19650]; exact AuxStruct26.Sub.aux_lem_91 _ inf_le_right
  have s1 := Ext.log_card_le_of_matrix_lem_15 h.toExt hz h_step_49038 inf_le_left Q h_step_3390 hN1 h_step_47510
  have s2 := Ext.log_card_le_of_matrix_lem_15 h.toExt h_step_38913 h_step_10494 h_step_22545 (aux_decl_19 E b * aux_sym_1749 E b) h_step_36169 hN2 h_step_50746
  have h_step_2030 : ∀ X : h.W.M.Sub (Fin k × Fin (2 * b)),
      AuxStruct26.Sub.map ((toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) *
        (toF (aux_decl_11 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L)) X ≤ X →
      (AuxStruct26.Sub.map (toF Q) X).map (toF (aux_decl_19 E b * aux_sym_1749 E b)) = X := by
    intro X hX
    rw [AuxStruct26.Sub.aux_eq_lem_195, h_step_54649, h_step_26033, AuxNs1136.aux_eq_lem_256 h hc]
    exact MeasureGaloisNs108.eq_of_matrix_det_lem_79 (MeasureGaloisNs108.matrix_det_ne_zero_lem E b) hX
  have h_step_24684 : AuxStruct26.Sub.map ((toF (aux_decl_19 E b) : Matrix (Fin k × Fin (2 * b)) (Fin (aux_sym_8738 k b)) L) *
      (toF (aux_decl_11 E b) : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L)) (aux_decl_228 h z b ⊓ aux_decl_228 h u b) ≤
        aux_decl_228 h z b ⊓ aux_decl_228 h u b :=
    le_inf ((AuxStruct26.Sub.aux_lem_91 _ inf_le_left).trans (MeasureGaloisNs108.matrix_le_lem_17 E z b))
      ((AuxStruct26.Sub.aux_lem_91 _ inf_le_right).trans (MeasureGaloisNs108.matrix_le_lem_17 E u b))
  rw [← h_step_19650, h_step_2030 _ (MeasureGaloisNs108.matrix_le_lem_17 E u b), h_step_2030 _ h_step_24684] at s2
  have hmono := (aux_sym_3844.aux_sym_4351 (M := h.W.M) (ι := Fin k × Fin (2 * b))).monotone
  have aux_sym_4153 : 0 ≤ aux_sym_3844.aux_sym_6360 (aux_decl_228 h z b) - aux_sym_3844.aux_sym_6360 (aux_decl_228 h z b ⊓ aux_decl_228 h u b) := sub_nonneg.2 (hmono inf_le_left)
  have aux_sym_2090 : 0 ≤ aux_sym_3844.aux_sym_6360 (aux_decl_228 h u b) - aux_sym_3844.aux_sym_6360 (aux_decl_228 h z b ⊓ aux_decl_228 h u b) := sub_nonneg.2 (hmono inf_le_right)
  have h_step_13090 := (aux_sym_3844.aux_sym_4351 (M := h.W.M) (ι := Fin (aux_sym_8738 k b))).monotone
  have h_step_56034 : 0 ≤ aux_sym_3844.aux_sym_6360 (AuxStruct26.Sub.map (toF Q) (aux_decl_228 h u b)) - aux_sym_3844.aux_sym_6360 (AuxStruct26.Sub.map (toF Q) (aux_decl_228 h z b ⊓ aux_decl_228 h u b)) :=
    sub_nonneg.2 (h_step_13090 (AuxStruct26.Sub.aux_lem_91 _ inf_le_right))
  have h_step_41951 : aux_sym_3844.aux_sym_6360 (AuxStruct26.Sub.map (toF Q) (aux_decl_228 h u b)) - aux_sym_3844.aux_sym_6360 (AuxStruct26.Sub.map (toF Q) (aux_decl_228 h z b ⊓ aux_decl_228 h u b)) ≤
      aux_sym_3844.aux_sym_6360 (aux_decl_228 h u b) - aux_sym_3844.aux_sym_6360 (aux_decl_228 h z b ⊓ aux_decl_228 h u b) := by
    have e1 := aux_sym_3844.eq_of_matrix_lem_354 (toF Q : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) (aux_decl_228 h u b)
    have e2 := aux_sym_3844.eq_of_matrix_lem_354 (toF Q : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) (aux_decl_228 h z b ⊓ aux_decl_228 h u b)
    have aux_sym_7858 := hmono (inf_le_inf_right (AuxStruct26.Sub.aux_sym_254 (toF Q : Matrix (Fin (aux_sym_8738 k b)) (Fin k × Fin (2 * b)) L) ⊥)
      (inf_le_right : aux_decl_228 h z b ⊓ aux_decl_228 h u b ≤ aux_decl_228 h u b))
    linarith
  have hn1 : Fintype.card (Fin k × Fin (2 * b)) + 2 * Fintype.card (Fin (aux_sym_8738 k b)) = 6 * k * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, aux_sym_8738]; ring
  have hn2 : Fintype.card (Fin (aux_sym_8738 k b)) + 2 * Fintype.card (Fin k × Fin (2 * b)) = 6 * k * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, aux_sym_8738]; ring
  have m1 := hm b _ _ hn1 hb
  have aux_sym_1112 := hm b _ _ hn2 hb
  have hL : 0 ≤ Real.log (2 * b) := Real.log_nonneg (by linarith)
  have h_step_21462 : 0 ≤ Real.log (⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ aux_sym_8738 k b⌉₊ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN2)
  have p1 := mul_le_mul_of_nonneg_left h_step_28299 aux_sym_4153
  have p2 := mul_le_mul_of_nonneg_right h_step_41951 h_step_21462
  have aux_sym_838 := mul_le_mul_of_nonneg_left h_step_11388 aux_sym_2090
  have aux_sym_1323 := mul_nonneg (mul_nonneg hc1 aux_sym_989) aux_sym_2090
  have aux_sym_1492 := mul_nonneg (mul_nonneg aux_sym_514 aux_sym_989) aux_sym_4153
  have aux_sym_4257 := mul_nonneg (mul_nonneg aux_sym_10051 aux_sym_989) aux_sym_4153
  have aux_sym_9620 := mul_nonneg (mul_nonneg aux_sym_10051 aux_sym_989) aux_sym_2090
  have aux_sym_4065 := mul_nonneg (mul_nonneg hc1 aux_sym_989) hL
  have aux_sym_3922 := mul_nonneg (mul_nonneg aux_sym_514 aux_sym_989) hL
  unfold aux_decl_102
  rw [← h_step_47594, ← h_step_19650]
  linarith

end aux_sym_10207.AuxNs214.aux_sym_7961
