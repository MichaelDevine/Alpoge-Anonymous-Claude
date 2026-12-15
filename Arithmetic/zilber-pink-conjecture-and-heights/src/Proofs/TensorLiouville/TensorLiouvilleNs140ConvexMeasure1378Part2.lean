module

public import Proofs.CoreArithmetic.CoreArithmeticNs662CoreArithmeticEqPart4

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs140
open CoreArithmeticNs662
variable {ρ κ ρ' κ' : Type} {F : Flat} {I : Finset matrixDef_658} {E : Finset ℝ}

theorem convex_measure_prop_lem_1378 [DecidableEq ρ] [DecidableEq ρ'] {Q : ConvexMeasureNs406 matrixDef_658 → Prop} {s : WittSubspaceNs1120 matrixDef_658 ρ κ}
    {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hs : s.CoreArithmeticModelNs Q) (hs' : s'.CoreArithmeticModelNs Q) : (s.core_arithmetic_prop_lem_8 s').CoreArithmeticModelNs Q := by
  refine ⟨Sum.rec hs.1 hs'.1, ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩

theorem tensor_liouville_lt_lem_20 [DecidableEq ρ] [Nonempty ρ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs (Local2 I E)) :
    ∀ e ∈ E, 0 < e :=
  (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1

theorem tendsto_eq_lem_606 : Tendsto (fun p : ℕ × ℕ => absDef_16 p.2) core_arithmetic_prop_lem_2590 (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
  simpa [absDef_16, Function.comp_def] using
    h.sqrt.comp (tendsto_atTop.2 fun j => (core_arithmetic_eventually_lem_32 j).mono fun p hp => hp.2)

theorem tendsto_le_lem_50 : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) core_arithmetic_prop_lem_2590 atTop :=
  tendsto_natCast_atTop_atTop.comp <| tendsto_atTop.2 fun b =>
    eventually_curry_iff.2 <|
      (eventually_ge_atTop b).mono fun _ h => Eventually.of_forall fun _ => h

theorem tensor_liouville_le_of_tendsto_lem_4 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f tensorLiouvilleDef_106 (𝓝 a))
    (hg : Tendsto g tensorLiouvilleDef_106 (𝓝 b)) (K K' : ℝ)
    (h : ∀ᶠ p in core_arithmetic_prop_lem_2590, f p ≤ g p + K * absDef_16 p.2 + K' / p.1) : a ≤ b := by
  have hle : (tensorLiouvilleDef_106 : Filter (ℕ × ℕ)) ≤ core_arithmetic_prop_lem_2590 := Ultrafilter.of_le core_arithmetic_prop_lem_2590
  have h1 := (hg.add ((tendsto_eq_lem_606.const_mul K).mono_left hle)).add
    ((tendsto_const_nhds (x := K')).div_atTop tendsto_le_lem_50 |>.mono_left hle)
  simp only [mul_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (hle h)

theorem tensor_liouville_eq_of_tendsto_lem_4 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f tensorLiouvilleDef_106 (𝓝 a))
    (hg : Tendsto g tensorLiouvilleDef_106 (𝓝 b)) (h : ∀ᶠ p in core_arithmetic_prop_lem_2590, f p = g p) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (Ultrafilter.of_le core_arithmetic_prop_lem_2590 h)

variable (Φ : TensorLiouvilleAuxNs F I E)

theorem tensor_liouville_eq_lem_786 {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  have : Nonempty (univ : Finset (CombinatoricsGraphStruct42 E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.combinatorics_graph_le_lem_808, Flat.convex_measure_eq_lem_3028, Φ.sum_eq_lem_1440 p hp, convex_measure_eq_lem_5086, convex_measure_eq_lem_5086]
  congr 1
  ext
  simp

theorem tensor_liouville_le_lem_254 (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * absDef_16 p.2 := by
  obtain ⟨K, hK⟩ := tensor_liouville_le_lem_48 hE
  exact ⟨K, fun p hp => by rw [Φ.sum_eq_lem_1440 p hp]; exact hK p.2 p.1 (Nat.cast_nonneg _)⟩

theorem tensor_liouville_le_lem_76 (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, (Φ.Φ p).g (ArtinGaloisStruct12 E) ≤ K * absDef_16 p.2 := by
  obtain ⟨n, e, he⟩ := tensor_liouville_exists_lem_56 hE
  refine ⟨e (Fin.last n), fun p => ?_⟩
  have : Nonempty (ArtinGaloisStruct12 E) := ⟨⟨_, core_arithmetic_iff_lem_454⟩⟩
  rw [Φ.combinatorics_graph_le_lem_808, Flat.convex_measure_eq_lem_3028]
  exact tensor_liouville_le_lem_24 hE p.2 (he.tensor_liouville_le_lem_6 _) he.tensor_liouville_le_lem

private theorem log_exp_le_of_abs_lem_2 {G L K b t c : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b)
    (ht : |t| ≤ K) :
    Real.exp ((t / b + L * (Real.log b + c)) / G) ≤
      Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
  have h_ne_zero_hyp_1506 : 0 < G := hL.trans_le hG
  have polynomial_rings_eq_lem_496 : 0 < b := one_pos.trans_le hb
  set x := t / b / G with hx
  have h1 : |x| ≤ 1 := by
    rw [hx, abs_div, abs_div, abs_of_pos polynomial_rings_eq_lem_496, abs_of_pos h_ne_zero_hyp_1506, div_div, div_le_one (by positivity)]
    nlinarith
  have diff_on_diff_exists_lem_8 : Real.exp (L * Real.log b / G) ≤ b := by
    rw [← Real.exp_log polynomial_rings_eq_lem_496, Real.exp_le_exp, Real.exp_log polynomial_rings_eq_lem_496, div_le_iff₀ h_ne_zero_hyp_1506]
    nlinarith [Real.log_nonneg hb]
  have hx2 : b * x ^ 2 ≤ K ^ 2 / (G * L) := by
    rw [hx, div_div, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul (sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2)
      (mul_le_mul_of_nonneg_left (hG.trans (le_mul_of_one_le_left h_ne_zero_hyp_1506.le hb)) (mul_pos polynomial_rings_eq_lem_496 h_ne_zero_hyp_1506).le)
      (by positivity) (sq_nonneg K)]
  rw [show (t / b + L * (Real.log b + c)) / G = L * c / G + (L * Real.log b / G + x) by
    rw [hx]; ring, Real.exp_add, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc _ ≤ b * (1 + x + x ^ 2) := mul_le_mul diff_on_diff_exists_lem_8
        (by linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2])
        (Real.exp_pos _).le polynomial_rings_eq_lem_496.le
    _ = b + t / G + b * x ^ 2 := by rw [hx]; field_simp
    _ ≤ _ := by linarith

theorem log_le_of_exp_lem_38 {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b)
    (hb' : 1 ≤ b') (ht : |t| ≤ K) (ht' : |t'| ≤ K)
    (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have h_ne_zero_hyp_1506 : 0 < G := hL.trans_le hG
  have hB : 0 < b + b' := by linarith
  set y := a / G - L * c / G - Real.log (b + b') with hy
  have h3 : Real.exp (a / G) = Real.exp (L * c / G) * ((b + b') * Real.exp y) := by
    rw [hy, Real.exp_sub, Real.exp_sub, Real.exp_log hB]
    field_simp
  have h5 : (b + b') * (y + 1) ≤ (b + b') + (t + t') / G + 2 * K ^ 2 / (G * L) := by
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (L * c / G))
    calc _ ≤ Real.exp (a / G) := h3 ▸ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) hB.le) (Real.exp_pos _).le
      _ ≤ _ := h.trans (add_le_add (log_exp_le_of_abs_lem_2 hL hG hK hb ht) (log_exp_le_of_abs_lem_2 hL hG hK hb' ht'))
      _ = _ := by ring
  have core_arithmetic_eq_lem_23628 := mul_nonneg h_ne_zero_hyp_1506.le (sub_nonneg.2 h5)
  have h7 : G * ((b + b') + (t + t') / G + 2 * K ^ 2 / (G * L) - (b + b') * (y + 1)) =
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L -
        (b + b') * (a - L * (Real.log (b + b') + c)) := by
    rw [hy]; field_simp; ring
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs140
