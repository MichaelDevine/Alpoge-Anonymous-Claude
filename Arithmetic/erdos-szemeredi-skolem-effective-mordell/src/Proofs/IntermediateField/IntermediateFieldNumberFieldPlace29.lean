module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEq14
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe25

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

def AuxNs1294.aux_decl_978 (s : AuxNs1294) (Q : ℝ) : ℝ :=
  Q * (((s.σ.auxDef_1669 * s.β.d : ℕ) : ℝ) ^ 2 * 2 ^ (s.σ.auxDef_1669 * s.β.d) *
    ((((s.σ.auxDef_1669 * s.β.d : ℕ) : ℝ) * ((4 * s.aux_decl_836 : ℕ) : ℝ) + 1) *
      (2 * ((auxDef_6044 s.σ.g 4 : ℕ) + 1) * Q) ^ (s.σ.auxDef_1669 * s.β.d - 1)))

theorem AuxNs1294.exp_le_lem_39 (s : AuxNs1294) (c : ℝ) :
    ∃ c' : ℝ, 0 ≤ c' ∧ ∀ Q x : ℝ, 0 ≤ Q → 1 ≤ x → Q ≤ Real.exp (c * x) → s.aux_decl_978 Q ≤ Real.exp (c' * x) := by
  obtain ⟨n, hn⟩ : ∃ n, n = s.σ.auxDef_1669 * s.β.d := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (n : ℝ) ^ 2 * 2 ^ n * (((n : ℝ) * ((4 * s.aux_decl_836 : ℕ) : ℝ) + 1) *
      (2 * ((auxDef_6044 s.σ.g 4 : ℕ) + 1)) ^ (n - 1)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K + |c| * ((n - 1 + 1 : ℕ) : ℝ), add_nonneg hK0 (mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)), fun Q x hQ hx hQx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hQ' : Q ≤ Real.exp (|c| * x) :=
    hQx.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self c) hx0))
  have heq : s.aux_decl_978 Q = K * Q ^ (n - 1 + 1) := by
    rw [AuxNs1294.aux_decl_978, ← hn, hK, mul_pow]
    ring
  have h1 : K ≤ Real.exp (K * x) :=
    (by linarith [Real.add_one_le_exp K] : K ≤ Real.exp K).trans (Real.exp_le_exp.2 (by nlinarith))
  have h2 : Q ^ (n - 1 + 1) ≤ Real.exp (|c| * ((n - 1 + 1 : ℕ) : ℝ) * x) := by
    calc Q ^ (n - 1 + 1) ≤ Real.exp (|c| * x) ^ (n - 1 + 1) := pow_le_pow_left₀ hQ hQ' _
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  rw [heq]
  calc K * Q ^ (n - 1 + 1) ≤ Real.exp (K * x) * Real.exp (|c| * ((n - 1 + 1 : ℕ) : ℝ) * x) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = Real.exp ((K + |c| * ((n - 1 + 1 : ℕ) : ℝ)) * x) := by rw [← Real.exp_add]; ring_nf

namespace AuxNs3311

variable {s : AuxNs1294} {d : ℕ} {la : s.σ.Γ → aux_sym_6503 s.σ.g d} {X : aux_sym_2482 s.σ.g d}
  {e : Fin (aux_sym_8316 s.σ.g d) → X.K} (C : AuxNs3311 la X e) {f : auxDef_13761 s.σ.g → X.K}

theorem exists_of_place_norm_lem (hT : AuxStruct81) {Q : ℝ} {lam : auxDef_13761 s.σ.g → ℝ}
    (hf : ∀ k : AuxNs175 s.σ.g, AuxStruct253 (X.aux_sym_4787 k.1) ((C.aux_sym_2690 hT).aux_decl_422 (X.aux_sym_4787 k.1) k.1)
      ((C.aux_sym_2690 hT).norm s.aux_sym_4591 k.1) Q (fun a => f ⟨k, a⟩) fun a => lam ⟨k, a⟩)
    {v : InfinitePlace X.F} {t : auxDef_13761 s.σ.g → X.F} (aux_sym_9449 : ∀ i, t i ≠ 0) (ht : ∀ i, lam i ≤ v (t i))
    (ht' : ∀ i, v (t i) ≤ 2 * lam i) {A : ℕ} {aux_sym_4614 : X.F} (hq : ∀ i, v (aux_sym_4614 ^ A) * lam i ≤ 1) {z : X.F} {B : ℝ}
    {pivot : Fin (auxDef_6044 s.σ.g 4)} (hpos : 0 < lam ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩)
    (hB : v z * s.aux_decl_978 Q ≤ B * lam ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩) :
    ∃ T : aux_sym_6423 s, C.PlaceStruct f T (T.aux_sym_226 A (fun i => (t i)⁻¹) aux_sym_4614) z pivot v B := by
  classical
  have h_step_47110 : ∀ i, f i ∈ X.aux_sym_4787 i.1.1 := fun i => by
    rw [← (hf i.1).span_eq]
    exact Submodule.subset_span ⟨i.2, rfl⟩
  obtain ⟨c, γ, i, M, hc, hM, hMb⟩ := AuxNs6782.matrix_sum_le_of_norm_lem (C.aux_lem_24653 hT 4)
    (hf (AuxNs175.aux_decl_324 s.σ.g s.σ.two_le)) (v := v) (t := fun a => t ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩)
    (fun a => aux_sym_9449 _) (fun a => ht' _)
  obtain ⟨T, hTi, h_step_7668, h_step_43054, h_step_13241, h_step_23717, h_step_39840⟩ := aux_sym_6423.prod_eq_of_sum_lem (s := s) true false
    (L := auxDef_6876 (C.placeCardDef v)) (c := c) (fun l => (hc l).1) (fun l => (hc l).2.1)
    (i := i) (fun l => (hc l).2.2.trans s.aux_le_lem_1918.1)
  refine ⟨T, ⟨hTi, fun η hη c' => ?_, ?_⟩⟩
  · rw [h_step_43054] at hη
    have hr : (1 : ℝ) ≤ ((s.β.r : ℝ) + 2) ^ s.β.r := one_le_pow₀ (by linarith [(Nat.cast_nonneg s.β.r : (0 : ℝ) ≤ s.β.r)])
    rcases c' with j | b
    · have aux_sym_9897 : v (T.aux_sym_226 A (fun i => (t i)⁻¹) aux_sym_4614 (.inl j)) * lam j ≤ 1 := by
        simp only [aux_sym_6423.aux_sym_226, hTi, ite_true]
        split_ifs
        · rw [map_inv₀, inv_mul_le_iff₀ (v.pos_iff.2 (aux_sym_9449 j)), mul_one]
          exact ht j
        · exact hq j
      have hnorm : (C.aux_sym_288 η).aux_sym_109 v s.aux_sym_4591 (C.aux_decl_524 f η (.inl j)) ≤ lam j :=
        ((C.aux_sym_2690 hT).norm_le_lem_48 (k := j.1.1) hη (f j)).trans ((hf j.1).norm_le v j.2)
      rw [Frame.aux_eq_lem_4080]
      calc _ ≤ v (T.aux_sym_226 A (fun i => (t i)⁻¹) aux_sym_4614 (.inl j)) * lam j :=
            mul_le_mul_of_nonneg_left hnorm (AbsoluteValue.nonneg _ _)
        _ ≤ 1 := aux_sym_9897
        _ ≤ _ := hr
    cases b
    · have h0 : T.aux_sym_226 A (fun i => (t i)⁻¹) aux_sym_4614 (.inr false) = 0 := by simp [aux_sym_6423.aux_sym_226, h_step_7668]
      rw [h0, Frame.aux_eq_lem_4080, map_zero, zero_mul]
      positivity
    · simp only [aux_sym_6423.aux_sym_226, one_smul]
      exact C.le_of_place_lem_66 hη _
  · have aux_sym_9897 : ∀ a, T.aux_sym_226 A (fun i => (t i)⁻¹) aux_sym_4614 (s.auxDef_2542 a) =
        (t ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩)⁻¹ := fun a => by
      simp [aux_sym_6423.aux_sym_226, hTi, AuxNs175.aux_decl_324]
    have h_step_47478 : (Matrix.of fun l a => ((C.aux_sym_288 (T.line l)).polyTraceDef
        ((C.aux_sym_288 (T.line l)).triv 4 (f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩) *
          ∏ c', (T.aux_sym_226 A (fun i => (t i)⁻¹) aux_sym_4614 c' • C.aux_decl_524 f (T.line l) c') ^ (T.aux_sym_10904 l c' : ℕ))).coeff
            (T.index l)) =
        Matrix.of fun l a => (C.aux_sym_288 (c l)).auxDef_6991 4
          (fun a => (t ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩)⁻¹ • f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩) (γ l) (i l)
          (f ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, a⟩) := by
      ext l a
      simp only [Matrix.of_apply]
      rw [h_step_39840 X.K (fun c' => T.aux_sym_226 A (fun i => (t i)⁻¹) aux_sym_4614 c' • C.aux_decl_524 f (T.line l) c') l, h_step_23717 l, h_step_13241]
      simp only [aux_sym_9897, Frame.auxDef_6991, AuxNs3311.aux_decl_524, map_smul]
      rfl
    obtain ⟨N, hN, hNM⟩ := C.eq_of_matrix_coeff_lem h_step_47110 T
      (fun a => by rw [aux_sym_9897]; exact inv_ne_zero (aux_sym_9449 _)) (h_step_47478 ▸ hM)
    refine ⟨N, hN, fun j => ?_⟩
    rw [mul_assoc, hNM, map_mul]
    have hd : v (M pivot j) * lam ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩ ≤ s.aux_decl_978 Q := hMb pivot j
    refine le_of_mul_le_mul_right ?_ hpos
    calc v z * v (M pivot j) * lam ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩
        = v z * (v (M pivot j) * lam ⟨AuxNs175.aux_decl_324 s.σ.g s.σ.two_le, pivot⟩) := mul_assoc _ _ _
      _ ≤ v z * s.aux_decl_978 Q := mul_le_mul_of_nonneg_left hd (apply_nonneg v z)
      _ ≤ _ := hB

end AuxNs3311

end aux_sym_5167.aux_sym_3096
