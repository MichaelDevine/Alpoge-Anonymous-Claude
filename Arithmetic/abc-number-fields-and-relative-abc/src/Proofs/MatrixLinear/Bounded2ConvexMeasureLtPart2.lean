import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart4
import Proofs.CoreArithmetic.ECoreArithmeticEqPart13

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

variable {A : ConvexMeasureReductionNs} {n : ℕ} {L : CoreArithmeticGeneratorsNs A n}

private theorem convex_measure_lt_of_mvpoly_poly_lem (hU : L.WittSubspaceNs36) : 0 < L.x := by
  have h1 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.combinatorics_graph_le_lem_2790.1
  linarith [hU.size.2.2.2]

private theorem tendsto_log_prime_eventually_lem (hU : L.WittSubspaceNs36) : 1 ≤ L.J := by
  have h1 : (1 : ℝ) ≤ L.U := by exact_mod_cast le_trans (by norm_num) hU.combinatorics_graph_le_lem_2790.1
  have h2 : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ h1
  have h3 := hU.size.1
  have h4 := hU.size.2.2.1
  have h5 := convex_measure_lt_of_mvpoly_poly_lem hU
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ L.H + L.x)]

private theorem core_arithmetic_le_lem_6446 (hU : L.WittSubspaceNs36) : 0 ≤ L.IsLogPrimeEqPred := by
  unfold CoreArithmeticGeneratorsNs.IsLogPrimeEqPred
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [tendsto_log_prime_eventually_lem hU])) (Nat.cast_nonneg _)

private theorem matrix_linear_prop_of_card_sum_lem_2 (hU : L.WittSubspaceNs36) {𝒜 σ : Type} [Fintype 𝒜] [Fintype σ] (z : 𝒜 → ℝ)
    (a : σ × Fin n → ℝ≥0) (D : ℝ) (k k' : ℕ) (hcard : Fintype.card 𝒜 ≤ L.N)
    (h_eq_hyp_6070 : ∀ l, L.x ≤ z l) (ha : ∑ q, (a q : ℝ) ≤ L.U) (hD : 4 * D ≤ L.U * L.J) (hk : k ≤ L.U)
    (hk' : k' ≤ L.U) : L.ConvexMeasureSitesNs2 z a (L.S.κ * D + k' * L.IsLogPrimeEqPred) k := by
  refine ⟨hcard, h_eq_hyp_6070, ha, ?_, hk⟩
  have h_le_hyp_166 : (100 : ℝ) ≤ L.U := by exact_mod_cast hU.combinatorics_graph_le_lem_2790.1
  have matrix_eq_zero_lem_168 := tendsto_log_prime_eventually_lem hU
  have h_le_hyp_5262 : 0 ≤ L.S.κ := le_trans (by positivity) hU.lam.2.1
  have hκ := hU.lam.2.2
  have h_mem_hyp_2372 : (k' : ℝ) ≤ L.U := by exact_mod_cast hk'
  have hl : (0 : ℝ) ≤ (L.S.lam : ℝ) ^ 2 * L.J := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : L.S.κ * D ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
    rcases le_total D 0 with h | h
    · have h' : L.S.κ * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h_le_hyp_5262 h
      have h'' : 0 ≤ (L.S.lam : ℝ) ^ 2 * L.J * L.U / 10 := by
        have := mul_nonneg hl (by linarith : (0 : ℝ) ≤ L.U)
        linarith
      linarith
    · have e1 : L.S.κ * D ≤ 2 / 5 * (L.S.lam : ℝ) ^ 2 * D := mul_le_mul_of_nonneg_right hκ h
      have e2 : (L.S.lam : ℝ) ^ 2 * (4 * D) ≤ (L.S.lam : ℝ) ^ 2 * (L.U * L.J) :=
        mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      nlinarith
  have h2 : k' * L.IsLogPrimeEqPred ≤ (L.S.lam : ℝ) ^ 2 * L.J := by
    unfold CoreArithmeticGeneratorsNs.IsLogPrimeEqPred
    have h_lt_hyp_678 : (0 : ℝ) < L.U := by linarith
    calc (k' : ℝ) * ((L.S.lam : ℝ) ^ 2 * L.J / L.U)
        = (L.S.lam : ℝ) ^ 2 * L.J * (k' / L.U) := by ring
      _ ≤ (L.S.lam : ℝ) ^ 2 * L.J * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ h_mem_hyp_2372 h_lt_hyp_678.le) hl
      _ = (L.S.lam : ℝ) ^ 2 * L.J := mul_one _
  unfold CoreArithmeticGeneratorsNs.top
  nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_166 hl]

private theorem card_le_of_sum_lem_8 (order : IsCardDegSumExistsPred) {σ : Type} [Fintype σ] (o : σ → ℕ)
    (ho : ∀ α, o α ≤ n) (hs : ∑ α, o α ≤ L.U) : ∑ q, (coreArithmeticDef_992 (n := n) o q : ℝ) ≤ L.U := by
  classical
  exact (order L.S o ho).2.1.trans (by exact_mod_cast hs)

private theorem core_arithmetic_eq_lem_14572 (P : A.CoreArithmeticInjNs2) : ConvexMeasureNs2250 P (fun _ _ : Unit => (1 : A.CoreArithmeticNs16)) := by
  unfold ConvexMeasureNs2250 IsFrame
  rw [linearIndependent_unique_iff]
  intro h
  have h1 := congrFun h ()
  simp at h1

private theorem matrix_linear_prop_lem_2314 (j : Fin n) :
    coreArithmeticDef_992 (n := n) (fun _ : Unit => (j : ℕ) + 1) = Pi.single ((), j) 1 := by
  funext q
  obtain ⟨u, i⟩ := q
  by_cases h : i = j
  · subst h
    simp [coreArithmeticDef_992]
  · have h' : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
    simp [coreArithmeticDef_992, h', h]

private theorem matrix_linear_eq_lem_13792 (basic : CoreArithmeticNs3218) (h_step_hyp_55656 : IsMatrixDetCardNeZeroPred) (hU : L.WittSubspaceNs36)
    (hB : L.Base (3 * L.x)) (m : ℕ) (hm : m ≤ n) :
    L.MatrixLinearNs1664 (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16)) (fun _ => m) 0 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · have h0 :=
      (h_step_hyp_55656 L hU (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => (1 : A.CoreArithmeticNs16)) (fun _ => 0) 0 0).1
        core_arithmetic_eq_lem_14572
    exact ((h_step_hyp_55656 L hU _ _ (fun _ => 0) 0 0).2 h0).1 0 1 le_rfl zero_le_one
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hx := convex_measure_lt_of_mvpoly_poly_lem hU
    have hl := (basic L hU).1 (3 * L.x) (by linarith) hB ⟨k, by omega⟩
    rw [← matrix_linear_prop_lem_2314] at hl
    unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664
    refine (((basic L hU).2 _ _).2 _ _ _ hl).1 _ _ ?_ le_rfl
    have := core_arithmetic_le_lem_6446 hU
    push_cast
    linarith

private theorem matrix_linear_eq_lem_6804 (basic : CoreArithmeticNs3218) (h_step_hyp_55656 : IsMatrixDetCardNeZeroPred) (hU : L.WittSubspaceNs36)
    (hB : L.Base (3 * L.x)) (hN : 1 ≤ L.N) (m : ℕ) (hm : m ≤ n) (δ : A.CoreArithmeticNs16) (hδ : δ ≠ 0)
    (diff_on_diff_exists_lem_8 : logNorm δ ≤ L.J) :
    L.MatrixLinearNs1664 (fun _ : Unit => 3 * L.x) (fun _ _ : Unit => δ) (fun _ => m) 0 2 := by
  have h := matrix_linear_eq_lem_13792 basic h_step_hyp_55656 hU hB m hm
  have hx := convex_measure_lt_of_mvpoly_poly_lem hU
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun _ _ : Unit => δ).det = δ := by simp [Matrix.det_unique]
  have h2 := ((h_step_hyp_55656 L hU _ _ _ 0 1).2 h).2.2.1 (Matrix.of fun _ _ => δ) (fun _ => hm)
    (by rw [diff_det_eq_of_matrix_lem_6]; exact hδ) (by rw [diff_det_eq_of_matrix_lem_6]; exact diff_on_diff_exists_lem_8)
    (fun _ _ _ => le_rfl) (fun _ => by linarith) (by simpa using hN)
  have he : (Matrix.of (fun _ _ : Unit => δ) * Matrix.of fun _ _ : Unit => (1 : A.CoreArithmeticNs16)) =
      fun _ _ => δ := by
    funext a b
    simp [Matrix.mul_apply]
  rwa [he] at h2

theorem matrix_linear_exists_lem_364 : IsCoreArithmeticEqPred1828 := by
  intro house basic diff_eq_of_diff_on_lem_6 order core_arithmetic_exists_lem_1016 wittSubspaceDef_534 h_step_hyp_55656 A n L hU hB 𝒜 σ _ _ _ _ z w o α δ Y D c hR
    hcard hsum hα hδ hlh h_le_hyp_11368 h_mem_hyp_2592 hF hS
  obtain ⟨m, hm⟩ : ∃ m, m = o α - 1 := ⟨_, rfl⟩
  rw [← hm]
  have hm1 : m + 1 = o α := by omega
  have ho := hR.order
  have hmn : m ≤ n := by have := ho α; omega
  have hx := convex_measure_lt_of_mvpoly_poly_lem hU
  have matrix_eq_zero_lem_168 := tendsto_log_prime_eventually_lem hU
  have h_mem_hyp_2608 : 0 ≤ Y := le_trans (mul_nonneg (by positivity) hx.le) h_le_hyp_11368
  have diff_on_diff_exists_lem_8 : logNorm δ ≤ L.J := (house δ δ).2.1.trans hlh
  have h_step_hyp_51620 := hR.card_le_of_mvpoly_poly_lem_20
  have hW := matrix_linear_eq_lem_6804 basic h_step_hyp_55656 hU hB (by omega) m hmn δ hδ diff_on_diff_exists_lem_8
  have h_eq_hyp_6070 : ∀ l, L.x ≤ Sum.elim z (fun _ : Unit => 3 * L.x) l := by
    rintro (l | l)
    · exact hR.matrix_linear_mem_of_mvpoly_poly_lem_134 l
    · change L.x ≤ 3 * L.x
      linarith
  have h_card_hyp_162 : Fintype.card (𝒜 ⊕ Unit) + 1 ≤ L.N := by
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  have h_step_hyp_33364 : ∀ β, Sum.elim o (fun _ : Unit => m) β ≤ n := by
    rintro (β | β)
    exacts [ho β, hmn]
  have h_sum_mem_hyp_140 : ∑ β, Sum.elim o (fun _ : Unit => m) β + n ≤ L.U := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.sum_singleton]
    omega
  have h_step_hyp_7150 : L.ConvexMeasureSitesNs2 (Sum.elim z fun _ : Unit => 3 * L.x) (coreArithmeticDef_992 (Sum.elim o fun _ : Unit => m))
      (L.S.κ * (D + 0) + ((c + 2 + 1 : ℕ) : ℝ) * L.IsLogPrimeEqPred) (c + 2) :=
    matrix_linear_prop_of_card_sum_lem_2 hU _ _ _ _ _ (by omega) h_eq_hyp_6070 (card_le_of_sum_lem_8 order _ h_step_hyp_33364 (by omega))
      (by linarith [le_abs_self D, hR.ht]) (by omega) (by omega)
  have h_eq_hyp_2060 := ((h_step_hyp_55656 L hU z w o D c).2 hS).2.2.2.2.2 (fun _ : Unit => 3 * L.x)
    (fun _ _ : Unit => δ) (fun _ => m) 0 2 h_step_hyp_7150 hW
  have h_cont_hyp_126 : L.ConvexMeasureNs1152 (Sum.elim z fun _ : Unit => 3 * L.x) (absDef_190 w fun _ _ : Unit => δ)
      (fun _ : Unit => Sum.inl α) (fun _ => Sum.inr ()) Y := by
    refine core_arithmetic_exists_lem_1016 L hU z (fun _ : Unit => 3 * L.x) w (fun _ _ : Unit => δ) (fun _ : Unit => α)
      (fun _ : Unit => ()) Y (by simp only [Fintype.card_unit]; omega) ?_
    intro N hN b
    obtain ⟨F, val_fld_1424, val_fld_2760⟩ := hF N hN
    refine ⟨F, fun l => ?_, fun β => ?_⟩
    · have e : 3 * L.x + 2 * L.x = 5 * L.x := by ring
      change |(F l : ℝ)| * Real.exp (3 * L.x + 2 * L.x) ≤ Real.exp (z l)
      rw [e]
      exact val_fld_1424 l
    · rw [val_fld_2760 β]
      simp
  have h_card_lt_hyp : L.ConvexMeasureNs326 (Sum.elim z fun _ : Unit => 3 * L.x) (Sum.elim o fun _ : Unit => m) (D + 0)
      (c + 2 + 2 - 5) :=
    ⟨h_card_hyp_162, h_eq_hyp_6070, h_step_hyp_33364, h_sum_mem_hyp_140, by rw [add_zero]; exact hR.ht, by omega⟩
  have hg := wittSubspaceDef_534 L hU (Sum.elim z fun _ : Unit => 3 * L.x) (absDef_190 w fun _ _ : Unit => δ)
    (Sum.elim o fun _ : Unit => m) (Sum.inl α) (Sum.inr ()) Y (D + 0) (c + 2 + 2) h_card_lt_hyp hm1 h_cont_hyp_126
    h_le_hyp_11368 h_mem_hyp_2592 h_eq_hyp_2060
  have hrows : (absDef_190 w fun _ _ : Unit => δ) =
      Sum.elim (fun β => absDef_190 w (fun _ _ : Unit => δ) (Sum.inl β))
        (fun b => absDef_190 w (fun _ _ : Unit => δ) (Sum.inr b)) := by
    funext x
    cases x <;> rfl
  unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664 at hg
  rw [hrows] at hg
  have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun b b' : Unit => sum_eq_lem_32 (fun b => absDef_190 w (fun _ _ : Unit => δ)
      (Sum.inr b)) b ((fun _ : Unit => (Pi.single (Sum.inr ()) 1 : 𝒜 ⊕ Unit → ℤ)) b')).det = δ := by
    simp [Matrix.det_unique, sum_eq_lem_32, Fintype.sum_sum_type, absDef_190]
  have h_step_hyp_14074 :
      ∑ β, (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())) β ≤ L.U := by
    calc _ = ∑ β, Sum.elim o (fun _ : Unit => m) β := Equiv.sum_comp _ _
      _ ≤ L.U := by omega
  have h_eq_hyp_2888 := matrix_linear_prop_of_card_sum_lem_2 hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (coreArithmeticDef_992 (n := n) (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (D + 0 - Y) (c + 2 + 2 + 1) (c + 2 + 2 + 1) (by omega) h_eq_hyp_6070
    (card_le_of_sum_lem_8 order _ (fun β => h_step_hyp_33364 _) h_step_hyp_14074) (by linarith [le_abs_self D, hR.ht]) (by omega)
    (by omega)
  have hr := diff_eq_of_diff_on_lem_6 L hU (Sum.elim z fun _ : Unit => 3 * L.x)
    (fun β => absDef_190 w (fun _ _ : Unit => δ) (Sum.inl β))
    (fun b : Unit => absDef_190 w (fun _ _ : Unit => δ) (Sum.inr b))
    (coreArithmeticDef_992 (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ())))
    (fun _ => Pi.single (Sum.inr ()) 1) _ _ h_eq_hyp_2888 (by simp only [Fintype.card_unit]; omega)
    (fun β b => by simp [sum_eq_lem_32, Fintype.sum_sum_type, absDef_190])
    (by rw [diff_det_eq_of_matrix_lem_6]; exact hδ)
    (by rw [diff_det_eq_of_matrix_lem_6]; nlinarith)
    (by
      rintro b (l | l)
      · simp only [Pi.single_apply, reduceCtorEq, ↓reduceIte, Int.cast_zero, abs_zero, zero_mul]
        positivity
      · simp)
    hg
  have hwt : (fun q : σ × Fin n =>
      coreArithmeticDef_992 (Sum.elim o (fun _ : Unit => m) ∘ Equiv.swap (Sum.inl α) (Sum.inr ()))
        (Sum.inl q.1, q.2)) = coreArithmeticDef_992 (Function.update o α m) := by
    funext q
    obtain ⟨β, j⟩ := q
    rcases eq_or_ne β α with rfl | h
    · simp [coreArithmeticDef_992]
    · simp [coreArithmeticDef_992, Equiv.swap_apply_of_ne_of_ne, h]
  rw [hwt] at hr
  have hr' : L.MatrixLinearNs1664 (Sum.elim z fun _ : Unit => 3 * L.x)
      (fun β => absDef_190 w (fun _ _ : Unit => δ) (Sum.inl β)) (Function.update o α m) (D + 0 - Y)
      (c + 2 + 2 + 1 + 1) := by
    unfold CoreArithmeticGeneratorsNs.MatrixLinearNs1664
    refine (((basic L hU).2 _ _).2 _ _ _ hr).1 _ _ ?_ le_rfl
    have := core_arithmetic_le_lem_6446 hU
    push_cast
    linarith
  have h_det_eq_hyp_6 : ∀ β, Function.update o α m β ≤ n := by
    intro β
    rcases eq_or_ne β α with rfl | h
    · simpa using hmn
    · simpa [Function.update_of_ne h] using ho β
  have h_sum_le_hyp_6 : ∑ β, Function.update o α m β ≤ ∑ β, o β := by
    refine Finset.sum_le_sum fun β _ => ?_
    rcases eq_or_ne β α with rfl | h
    · simp
      omega
    · simp [Function.update_of_ne h]
  have hfin := ((h_step_hyp_55656 L hU _ _ _ _ _).2 hr').2.2.2.2.1 Sum.inl w Sum.inl_injective
    (fun β v => by simp [sum_eq_lem_32, Fintype.sum_sum_type, absDef_190]) h_eq_hyp_6070 (by omega) h_det_eq_hyp_6
    (by omega)
  have hz : (Sum.elim z fun _ : Unit => 3 * L.x) ∘ Sum.inl = z := Sum.elim_comp_inl _ _
  have e1 : D + 0 - Y = D - Y := by ring
  have e2 : c + 2 + 2 + 1 + 1 + 1 = c + 7 := by omega
  rw [hz, e1, e2] at hfin
  exact hfin

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70
open Arithmetic2.E (convexMeasureDef_52 ConvexMeasureNs2086 MatrixLinearNs2764 convexMeasureDef_90 IsZmodZmodExistsPred4)
open Arithmetic2.E.CoreArithmeticNs3364 (matrix_linear_exists_lem_20)

private theorem combinatorics_graph_eq_lem_2310 {𝒜 : Type} (Z : 𝒜 → convexMeasureDef_52) : MatrixLinearNs2764 Z Z 0 := by
  simp [MatrixLinearNs2764, MatrixLinearNs370.card_abs_prod_le_lem]

private theorem combinatorics_graph_eq_lem_2192 {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n) {σ : Type} [Fintype σ]
    [DecidableEq σ] [WittSubspaceNs18 σ] (α : σ) :
    IsCoreArithmeticPropPred62 (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) (fun _ : Unit => K.row (WittSubspaceNs18.int α))
      (fun _ : Unit => K.polynomial_rings_eq_lem_4394 σ α) := by
  refine ⟨⟨fun v v' => rfl, fun u => ⟨fun l => if l.1 = α then u l.2 else 0, ?_⟩⟩, fun _ v => ?_⟩
  · funext I
    simp
  · simp only [sum_eq_lem_32, CoreArithmeticNs104.polynomial_rings_eq_lem_4394, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single α (fun β _ hβ => by simp [hβ]) (by simp)]
    simp

private theorem combinatorics_graph_exists_lem_68 (h_step_hyp_44320 : WittSubspaceNs398) (h_step_hyp_24776 : IsCoreArithmeticMemPred48) (h_step_hyp_24002 : CombinatoricsGraphNs776) {A : ConvexMeasureReductionNs}
    {n : ℕ} {K : CoreArithmeticNs104 A n} (hK : K.Std) {σ : Type} [Fintype σ] [DecidableEq σ] [WittSubspaceNs18 σ]
    (Z : σ × K.C → convexMeasureDef_52) (z : σ → ℝ) (h_step_hyp_41566 : ConvexMeasureNs2086 Z (K.IsMatrixLinearLePred z) 0)
    (hsize : ∀ α, K.PolynomialRingsNs10 (WittSubspaceNs18.int α) (z α)) (i : σ × Fin n) (t : ℝ≥0) :
    ∃ y, A.ConvexMeasureNs4 (⌈(t : ℝ) * K.ρ₁⌉₊ + 1)
        ((t : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.coreArithmeticDef_1504 90 * K.lam * K.J)) y ∧
      K.S.ConvexMeasureNs2124 (K.μ / (K.Q : ℝ) ^ 20) fun P =>
        K.S.AbelianHeightsLogDerivNs P Z (K.polynomial_rings_eq_lem_4394 σ) (Pi.single i t) y ((t : ℝ) * K.coreArithmeticDef_1504 90 + 2) (100 * K.π) := by
  obtain ⟨α, j⟩ := i
  have hV : ConvexMeasureNs2086 (fun I => Z (α, I)) (fun I => z α + cardDef_2 K.x I) 0 :=
    Arithmetic2.E.ConvexMeasureNs106.convex_measure_eq_lem_200 Z (K.IsMatrixLinearLePred z) 0 h_step_hyp_41566 ⟨Prod.mk α, Prod.mk_right_injective α⟩
  obtain ⟨y₁, ⟨hfin, val_fld_5684, hD⟩, B, hB, hrep⟩ := hK.one (WittSubspaceNs18.int α) (z α) j _ (hsize α) hV
  obtain ⟨y, h_eq_hyp_1468, h_step_hyp_8358, h_mem_hyp_2138, hdist⟩ := A.convex_measure_exists_lem_386 hfin val_fld_5684.computable_exists_lem_38 t
  refine ⟨y, ⟨h_eq_hyp_1468, h_step_hyp_8358, h_mem_hyp_2138.trans (mul_le_mul_of_nonneg_left hD t.2)⟩, B, hB,
    fun P hP h_le_hyp_15198 => ?_⟩
  have hframe : ConvexMeasureNs2250 P (K.polynomial_rings_eq_lem_4394 σ) := ((h_step_hyp_24002 K).1 σ).frame P
  have h1 : K.S.AbelianHeightsLogDerivNs P Z (fun _ : Unit => K.polynomial_rings_eq_lem_4394 σ α) (Pi.single ((), j) 1) y₁ (K.coreArithmeticDef_1504 90)
      (100 * K.π) := by
    have := (h_step_hyp_24776 K.S P _ _ _ _ _ _ hP (hrep P hP h_le_hyp_15198)).carry Z
      (fun (v : σ × K.C → ℤ) (I : K.C) => v (α, I)) _ 1 0 hV.1 (combinatorics_graph_eq_lem_2310 _) (combinatorics_graph_eq_lem_2192 K α)
    rwa [one_smul, sub_zero] at this
  have h2 := (h_step_hyp_24776 K.S P _ _ _ _ _ _ hP h1).smul t
  have h3 := (h_step_hyp_24776 K.S P _ _ _ _ _ _ hP h2).sum_ne_zero_of_abs_lem y ((t : ℝ) * K.coreArithmeticDef_1504 90 + 2) (100 * K.π)
    (by linarith) le_rfl
  refine ⟨hframe, fun E hE => ?_⟩
  have hsub := (h_step_hyp_44320 K.S P (K.polynomial_rings_eq_lem_4394 σ) E hP hframe hE.1).sub (fun _ : Unit => α)
    (Pi.single (α, j) t) (t • Pi.single ((), j) 1) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ j' => by by_cases h : j' = j <;> simp [h])
    (fun x hx => by
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact (hx ⟨(), rfl⟩).elim)
  rw [hsub.2]
  exact h3.2 E hE

private theorem combinatorics_graph_le_lem_2138 {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (hN : K.CoreArithmeticNs1444) {b : Bool} {z : ℝ}
    (h : K.PolynomialRingsNs10 b z) : 0 ≤ z ∧ z ≤ 2 * K.J := by
  obtain ⟨hX1, h_le_hyp_7330, h_le_hyp_6646, hW, val_fld_2744, hx⟩ := hN.IsSchemesCurvesNeZeroPred10
  have matrix_eq_zero_lem_168 := hN.core_arithmetic_le_lem_4924
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 12) ≤ K.J / (K.Q : ℝ) ^ 0 := hN.core_arithmetic_le_lem_16 matrix_eq_zero_lem_168.le (by norm_num)
  have h_le_hyp_4054 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J := div_le_self matrix_eq_zero_lem_168.le (hN.convex_measure_le_lem_26 60)
  have hr : (0 : ℝ) ≤ K.r := Nat.cast_nonneg _
  rw [pow_zero, div_one] at h12
  cases b with
  | true =>
    have hz : z = K.val_fld_6270 := by simpa [CoreArithmeticNs104.PolynomialRingsNs10] using h
    subst hz
    constructor <;> linarith
  | false =>
    obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.val_fld_610 + i * K.L := by
      simpa [CoreArithmeticNs104.PolynomialRingsNs10] using h
    have hL := hN.core_arithmetic_lt_lem_774
    have h_le_hyp_14212 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
    have h_le_hyp_14560 : (i : ℝ) * K.L ≤ K.J + K.L := by
      calc (i : ℝ) * K.L ≤ ((K.Q : ℝ) ^ 13 + 1) * K.L := mul_le_mul_of_nonneg_right h_le_hyp_14212 hL.le
        _ = K.J + K.L := by rw [add_mul, hN.core_arithmetic_eq_lem_2562, one_mul]
    have hL' : K.L ≤ K.J / (K.Q : ℝ) ^ 12 :=
      div_le_div_of_nonneg_left matrix_eq_zero_lem_168.le (hN.core_arithmetic_le_lem_4584 12) (hN.core_arithmetic_le_lem_48 (by norm_num))
    have hxr : 0 ≤ 2 * K.x * K.r := by positivity
    have h_le_hyp_9852 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg matrix_eq_zero_lem_168.le (hN.core_arithmetic_le_lem_4584 12).le
    constructor
    · nlinarith [mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) hL.le]
    · linarith

private theorem combinatorics_graph_prop_of_sum_lem_66 {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n) {σ : Type} [Fintype σ] (z : σ → ℝ)
    (a : σ × Fin n → ℝ≥0) :
    K.affineHeight z a = ∑ i : σ × Fin n, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1) := by
  simp only [CoreArithmeticNs104.affineHeight, Heights.mass_2, Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => by ring

theorem combinatorics_graph_eq_lem_5092 : IsCoreArithmeticEqPred320 := by
  intro h_step_hyp_55342 h_step_hyp_44320 h_step_hyp_24776 h_step_hyp_6654 h_step_hyp_24002 A n K hK σ _ _ _ Z z a h_step_hyp_41566 hsize hcard hsum
  have hN := hK.num
  choose y hobj hrep using fun i : σ × Fin n =>
    combinatorics_graph_exists_lem_68 h_step_hyp_44320 h_step_hyp_24776 h_step_hyp_24002 hK Z z h_step_hyp_41566 hsize i (a i)
  set N : ℕ := Fintype.card (σ × Fin n) with h_step_hyp_57466
  set R : ℕ := K.Q ^ 29 * K.ρ₁ with h_eq_hyp_7114
  have h_ne_zero_hyp_118 : N ≤ K.Q ^ 16 := by
    rw [h_step_hyp_57466, Fintype.card_prod, Fintype.card_fin, pow_succ]
    exact Nat.mul_le_mul hcard hN.inj_le_lem_42
  have h_le_hyp_10584 : (N : ℝ) ≤ (K.Q : ℝ) ^ 16 := by exact_mod_cast h_ne_zero_hyp_118
  have h_le_hyp_12318 : 1 ≤ K.ρ₁ := hN.card_eq_lem_318.2.1
  have hk : 1 ≤ K.k := (hN.core_arithmetic_le_lem_702 122).trans hN.nodes.1
  have h_le_hyp_10208 : K.ρ₀ ≤ K.ρ := (Nat.le_mul_of_pos_left _ hk).trans hN.nodes.2.1
  have h_le_hyp_11796 : N * R ≤ K.ρ₀ := by
    calc N * R ≤ K.Q ^ 16 * R := Nat.mul_le_mul_right _ h_ne_zero_hyp_118
      _ = K.Q ^ 45 * K.ρ₁ := by rw [h_eq_hyp_7114]; ring
      _ ≤ K.ρ₀ := hN.card_eq_lem_318.1
  have ha : ∀ i, (a i : ℝ) ≤ (K.Q : ℝ) ^ 28 := fun i =>
    (Finset.single_le_sum (fun x _ => (a x).2) (Finset.mem_univ i)).trans hsum
  have hrange : ∀ i, ⌈(a i : ℝ) * K.ρ₁⌉₊ + 1 ≤ R := by
    intro i
    have hc : ⌈(a i : ℝ) * K.ρ₁⌉₊ ≤ K.Q ^ 28 * K.ρ₁ := by
      refine Nat.ceil_le.2 ?_
      push_cast
      exact mul_le_mul_of_nonneg_right (ha i) (Nat.cast_nonneg _)
    have h1 : 1 ≤ K.Q ^ 28 * K.ρ₁ := Nat.mul_le_mul (hN.core_arithmetic_le_lem_702 28) h_le_hyp_12318
    have hQ := hN.prop_fld_278
    have : K.Q ^ 29 * K.ρ₁ = K.Q * (K.Q ^ 28 * K.ρ₁) := by ring
    rw [h_eq_hyp_7114, this]
    nlinarith
  have matrix_eq_zero_lem_168 := hN.core_arithmetic_le_lem_4924
  have hL := hN.tendsto_eventually_lem_46
  set c : σ × Fin n → ℝ := fun i => ((i.2 : ℕ) + 1) * K.S.κ * z i.1 + K.coreArithmeticDef_1504 90 * K.lam * K.J
    with h_step_hyp_53444
  have h_step_hyp_2900 : ∀ i, A.ConvexMeasureNs4 R ((a i : ℝ) * c i) (y i) := fun i =>
    ⟨(hobj i).1, (hobj i).2.1.mono (hrange i), (hobj i).2.2⟩
  have h_sum_hyp_326 : ∑ i, ((a i : ℝ) * c i + K.S.coreArithmeticDef_2634) =
      K.affineHeight z a + (∑ i, (a i : ℝ)) * (K.coreArithmeticDef_1504 90 * K.lam * K.J) + N * K.S.coreArithmeticDef_2634 := by
    rw [combinatorics_graph_prop_of_sum_lem_66, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    simp only [h_step_hyp_53444, mul_add]
    rfl
  have ideal_iff_lem_88 : (N : ℝ) * K.S.coreArithmeticDef_2634 ≤ K.J := by
    calc (N : ℝ) * K.S.coreArithmeticDef_2634 ≤ N * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_left hN.coreArithmeticDef_2634 (Nat.cast_nonneg _)
      _ ≤ (K.Q : ℝ) ^ 60 * (K.J / (K.Q : ℝ) ^ 60) :=
          mul_le_mul_of_nonneg_right (h_le_hyp_10584.trans (hN.core_arithmetic_le_lem_48 (by norm_num)))
            (div_nonneg matrix_eq_zero_lem_168.le (hN.core_arithmetic_le_lem_4584 60).le)
      _ = K.J := mul_div_cancel₀ _ (hN.core_arithmetic_le_lem_4584 60).ne'
  have hs0 : 0 ≤ ∑ i, (a i : ℝ) := Finset.sum_nonneg fun i _ => (a i).2
  have h_sum_le_hyp_86 : (∑ i, (a i : ℝ)) * (K.coreArithmeticDef_1504 90 * K.lam * K.J) ≤ K.coreArithmeticDef_1504 62 * K.lam * K.J := by
    calc (∑ i, (a i : ℝ)) * (K.coreArithmeticDef_1504 90 * K.lam * K.J)
        ≤ (K.Q : ℝ) ^ 28 * (K.coreArithmeticDef_1504 90 * K.lam * K.J) :=
          mul_le_mul_of_nonneg_right hsum (by have := hN.convex_measure_lt_lem_126 90; positivity)
      _ = ((K.Q : ℝ) ^ 28 * K.coreArithmeticDef_1504 90) * K.lam * K.J := by ring
      _ = K.coreArithmeticDef_1504 62 * K.lam * K.J := by rw [hN.core_arithmetic_eq_lem_15244 (by norm_num : 90 = 62 + 28)]
  have h_le_hyp_9790 : 100 * K.coreArithmeticDef_1504 62 ≤ K.coreArithmeticDef_1504 60 := hN.core_arithmetic_le_lem_574 (by norm_num)
  have h_le_hyp_11280 : (100 : ℝ) ≤ K.lam := by
    have := hN.witt_subspace_le_of_submodule_lem_4 (i := 0) (j := 60) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact this.trans hN.convex_measure_le_lem_2478
  have h_le_hyp_3366 : 1 ≤ K.coreArithmeticDef_1504 60 := hN.core_arithmetic_le_lem_5704 le_rfl
  have h_le_hyp_14504 : 100 * K.J ≤ K.coreArithmeticDef_1504 60 * K.lam * K.J := by
    have : (100 : ℝ) ≤ K.coreArithmeticDef_1504 60 * K.lam := by nlinarith
    exact mul_le_mul_of_nonneg_right this matrix_eq_zero_lem_168.le
  have h_sum_hyp_26 : ∑ i, ((a i : ℝ) * c i + K.S.coreArithmeticDef_2634) ≤ K.affineHeight z a + K.coreArithmeticDef_1504 60 * K.lam * K.J := by
    have h1 : 100 * (K.coreArithmeticDef_1504 62 * K.lam * K.J) ≤ K.coreArithmeticDef_1504 60 * K.lam * K.J := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_9790 (by positivity : 0 ≤ K.lam * K.J)
      linarith
    rw [h_sum_hyp_326]
    linarith
  have h_abs_hyp_36 : ∀ i : σ × Fin n, ((i.2 : ℕ) + 1) * K.S.κ * z i.1 ≤
      K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J) := by
    intro i
    have hj : ((i.2 : ℕ) : ℝ) + 1 ≤ K.Q := by
      have : (i.2 : ℕ) + 1 ≤ n := i.2.isLt
      exact (by exact_mod_cast this : ((i.2 : ℕ) : ℝ) + 1 ≤ n).trans hN.core_arithmetic_le_lem_5030
    obtain ⟨h_step_hyp_21172, hz2⟩ := combinatorics_graph_le_lem_2138 hN (hsize i.1)
    have hκ := K.S.prop_fld_2326
    exact mul_le_mul (mul_le_mul hj hN.ackermannBound.2 hκ hN.core_arithmetic_le_lem_6550.le) hz2 h_step_hyp_21172 (by positivity)
  have h_le_hyp_2630 : K.affineHeight z a ≤ (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by
    rw [combinatorics_graph_prop_of_sum_lem_66]
    calc ∑ i, (a i : ℝ) * (((i.2 : ℕ) + 1) * K.S.κ * z i.1)
        ≤ ∑ i, (a i : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h_abs_hyp_36 i) (a i).2
      _ = (∑ i, (a i : ℝ)) * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsum (by have := hN.core_arithmetic_le_lem_6550; positivity)
  have h_le_hyp_11480 : K.affineHeight z a + K.coreArithmeticDef_1504 60 * K.lam * K.J ≤ K.D₁ := by
    have h_le_hyp_4608 : K.coreArithmeticDef_1504 60 ≤ K.lam := (hN.convex_measure_le_lem_3740 (Nat.zero_le 60)).trans_eq CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_lt_lem_878
    have hW : 0 ≤ K.lam ^ 2 * K.J := by positivity
    have h_step_hyp_53966 : 100 * (K.Q : ℝ) ^ 29 ≤ (K.Q : ℝ) ^ 30 := hN.witt_subspace_le_of_submodule_lem_4 (by norm_num)
    have h1 := hN.convex_measure_le_lem_26 29
    have hQ : (K.Q : ℝ) ^ 28 * (K.Q * (2 / 5 * K.lam ^ 2) * (2 * K.J)) =
        4 / 5 * (K.Q : ℝ) ^ 29 * (K.lam ^ 2 * K.J) := by ring
    have hE : K.coreArithmeticDef_1504 60 * K.lam * K.J ≤ K.lam ^ 2 * K.J := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_4608 (by positivity : 0 ≤ K.lam * K.J)
      nlinarith
    have hc : 4 / 5 * (K.Q : ℝ) ^ 29 + 1 ≤ (K.Q : ℝ) ^ 30 := by linarith
    have := mul_le_mul_of_nonneg_right hc hW
    have hs := hN.card_eq_lem_318.2.2.1
    nlinarith
  have h_le_hyp_1338 : K.D₁ ≤ K.D₀ := by
    have h_le_hyp_13018 : 0 ≤ K.D₁ := le_trans (by positivity) hN.card_eq_lem_318.2.2.1
    have h_le_hyp_14672 : (1 : ℝ) ≤ K.k := by exact_mod_cast hk
    exact (le_mul_of_one_le_left h_le_hyp_13018 h_le_hyp_14672).trans hN.nodes.2.2.1
  have h_eq_hyp_8532 : ∑ i, ((a i : ℝ) * c i + K.S.coreArithmeticDef_2634) ≤ K.S.AbelianHeightsNs490 := by
    have h1 : (1 : ℝ) ≤ (K.Q : ℝ) ^ 200 * K.ρ := by
      have := hN.convex_measure_le_lem_26 200
      have : (1 : ℝ) ≤ K.ρ := by exact_mod_cast hN.convex_measure_le_lem_3906
      nlinarith
    have h2 : K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ := le_mul_of_one_le_left hN.core_arithmetic_le_lem_4090.le h1
    linarith [hN.low.2.1]
  have h_le_hyp_14146 : N * R ≤ K.S.CombinatoricsGraphNs470 :=
    (h_le_hyp_11796.trans h_le_hyp_10208).trans ((Nat.le_mul_of_pos_left _ (hN.core_arithmetic_le_lem_702 200)).trans hN.low.1)
  have h_step_hyp_56812 : K.S.ConvexMeasureNs2124 (N * (K.μ / (K.Q : ℝ) ^ 20)) fun P => ConvexMeasureNs2250 P (K.polynomial_rings_eq_lem_4394 σ) ∧
      ∀ i, K.S.AbelianHeightsLogDerivNs P Z (K.polynomial_rings_eq_lem_4394 σ) (Pi.single i (a i)) (y i) ((a i : ℝ) * K.coreArithmeticDef_1504 90 + 2)
        (100 * K.π) := by
    have := (h_step_hyp_55342 K.S).all Finset.univ (K.μ / (K.Q : ℝ) ^ 20) _ fun i _ => hrep i
    rw [Finset.card_univ] at this
    exact (h_step_hyp_55342 K.S).mono this le_rfl fun P _ hP =>
      ⟨((h_step_hyp_24002 K).1 σ).frame P, fun i => hP i (Finset.mem_univ i)⟩
  obtain ⟨x, ⟨h_step_hyp_48654, h_step_hyp_21530, hxD⟩, h_step_hyp_52970⟩ := h_step_hyp_6654 K.S Z (K.polynomial_rings_eq_lem_4394 σ) (fun i => Pi.single i (a i)) y R
    (fun i => (a i : ℝ) * c i) (fun i => (a i : ℝ) * K.coreArithmeticDef_1504 90 + 2) (100 * K.π) _ h_step_hyp_2900 h_le_hyp_14146 h_eq_hyp_8532 h_step_hyp_56812
  have hsa : ∑ i, Pi.single i (a i) = a := Finset.univ_sum_single a
  simp only [hsa] at h_step_hyp_52970
  have h_sum_hyp_8 : ∑ i, ((a i : ℝ) * K.coreArithmeticDef_1504 90 + 2 + K.S.mvpoly_poly_eq_lem_4) ≤ K.coreArithmeticDef_1504 60 := by
    have hsplit : ∑ i, ((a i : ℝ) * K.coreArithmeticDef_1504 90 + 2 + K.S.mvpoly_poly_eq_lem_4) =
        (∑ i, (a i : ℝ)) * K.coreArithmeticDef_1504 90 + N * (2 + K.S.mvpoly_poly_eq_lem_4) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_mul, ← h_step_hyp_57466]
      ring
    rw [hsplit]
    have hs1 : (∑ i, (a i : ℝ)) * K.coreArithmeticDef_1504 90 ≤ K.coreArithmeticDef_1504 62 :=
      (mul_le_mul_of_nonneg_right hsum (hN.convex_measure_lt_lem_126 90).le).trans_eq
        (hN.core_arithmetic_eq_lem_15244 (by norm_num : 90 = 62 + 28))
    have h_le_hyp_2296 : K.Q ^ 44 ≤ K.ρ₀ :=
      ((Nat.pow_le_pow_right (by linarith [hN.prop_fld_278]) (by norm_num : 44 ≤ 45)).trans
        (Nat.le_mul_of_pos_right _ h_le_hyp_12318)).trans hN.card_eq_lem_318.1
    have hsq : (K.Q : ℝ) ^ 22 ≤ √(K.ρ₀ : ℝ) :=
      Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast h_le_hyp_2296)
    have core_arithmetic_eq_lem_23628 := hN.card_eq_lem_318.2.2.2
    have h_le_hyp_12610 : (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 22 := hN.core_arithmetic_le_lem_48 (by norm_num)
    have matrix_linear_mem_lem_1702 : 0 ≤ K.S.mvpoly_poly_eq_lem_4 := Real.sqrt_nonneg _
    have prop_fld_854 : (N : ℝ) * (2 + K.S.mvpoly_poly_eq_lem_4) ≤ (K.Q : ℝ) ^ 16 * 3 :=
      mul_le_mul h_le_hyp_10584 (by linarith [hN.core_arithmetic_le_lem_2354]) (by positivity) (hN.core_arithmetic_le_lem_4584 16).le
    have := hN.convex_measure_lt_lem_126 62
    linarith
  have h_le_hyp_4226 : N * (K.μ / (K.Q : ℝ) ^ 20) + N * K.S.coreArithmeticDef_1400 ≤ K.μ := by
    have hμ := hN.core_arithmetic_le_lem_5734
    have h_ne_zero_hyp_608 := hN.coreArithmeticDef_1400.1
    have h1 : (N : ℝ) * (K.μ / (K.Q : ℝ) ^ 20) ≤ K.μ / (K.Q : ℝ) ^ 4 :=
      (mul_le_mul_of_nonneg_right h_le_hyp_10584 (div_nonneg hμ (hN.core_arithmetic_le_lem_4584 20).le)).trans_eq
        (hN.core_arithmetic_eq_lem_16542 K.μ (by norm_num : 20 = 4 + 16))
    have h2 : 100 * (K.μ / (K.Q : ℝ) ^ 4) ≤ K.μ / (K.Q : ℝ) ^ 0 := hN.core_arithmetic_le_lem_16 hμ (by norm_num)
    rw [pow_zero, div_one] at h2
    have h3 : (N : ℝ) * K.S.coreArithmeticDef_1400 ≤ (K.Q : ℝ) ^ 16 * K.S.coreArithmeticDef_1400 := mul_le_mul_of_nonneg_right h_le_hyp_10584 h_ne_zero_hyp_608
    have h4 : 100 * (K.Q : ℝ) ^ 16 ≤ (K.Q : ℝ) ^ 20 := hN.witt_subspace_le_of_submodule_lem_4 (by norm_num)
    have h5 := hN.coreArithmeticDef_1400.2.1
    have core_arithmetic_eq_lem_23628 : 100 * ((K.Q : ℝ) ^ 16 * K.S.coreArithmeticDef_1400) ≤ (K.Q : ℝ) ^ 20 * K.S.coreArithmeticDef_1400 := by
      have := mul_le_mul_of_nonneg_right h4 h_ne_zero_hyp_608
      linarith
    linarith
  obtain ⟨B, hB, hq⟩ := h_step_hyp_52970
  refine ⟨x, ⟨h_step_hyp_48654, h_step_hyp_21530.mono h_le_hyp_11796, hxD.trans (h_sum_hyp_26.trans h_le_hyp_11480)⟩,
    ⟨⟨h_step_hyp_48654, h_step_hyp_21530.mono (by rw [one_mul]; exact h_le_hyp_11796.trans h_le_hyp_10208), ?_⟩, B, ?_, fun P hP h_le_hyp_15198 => ?_⟩,
    hxD.trans h_sum_hyp_26⟩
  · rw [Nat.cast_one, one_mul]
    exact (hxD.trans (h_sum_hyp_26.trans h_le_hyp_11480)).trans h_le_hyp_1338
  · rw [Nat.cast_one, one_mul]
    exact hB.trans (mul_le_mul_of_nonneg_right h_le_hyp_4226 (zero_le_one.trans A.finrank_le_lem_336))
  · obtain ⟨hfr, hd⟩ := hq P hP h_le_hyp_15198
    refine ⟨hfr, fun E hE => (hd E ?_).trans h_sum_hyp_8⟩
    simpa using hE

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2

end

end
