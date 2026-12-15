module

public import Proofs.CoreArithmetic.CoreArithmeticNs662CoreArithmeticEqPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs140
open CoreArithmeticNs662
variable {ρ κ ρ' κ' : Type} {F : Flat} {I : Finset matrixDef_658} {E : Finset ℝ}

theorem convex_measure_prop_lem_1378 [DecidableEq ρ] [DecidableEq ρ'] {Q : ConvexMeasureNs406 matrixDef_658 → Prop} {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {s' : WittSubspaceNs1120 matrixDef_658 ρ' κ'}
    (hs : s.CoreArithmeticModelNs Q) (hs' : s'.CoreArithmeticModelNs Q) : (s.core_arithmetic_prop_lem_8 s').CoreArithmeticModelNs Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [WittSubspaceNs1120.core_arithmetic_prop_lem_8, WittSubspaceNs1120.core_arithmetic_prop_of_matrix_lem, hi]⟩

theorem tensor_liouville_lt_lem_20 [DecidableEq ρ] [Nonempty ρ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs (Local2 I E)) : ∀ e ∈ E, 0 < e :=
  let ⟨i, _⟩ := hs.2 (Classical.arbitrary ρ)
  (hs.1 i).2.2.1

theorem tendsto_eq_lem_606 : Tendsto (fun p : ℕ × ℕ => absDef_16 p.2) core_arithmetic_prop_lem_2590 (𝓝 0) := by
  have h1 : Tendsto absDef_16 atTop (𝓝 0) := Real.sqrt_zero ▸
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).sqrt
  exact h1.comp (tendsto_atTop.2 fun j => (core_arithmetic_eventually_lem_32 j).mono fun _ h => h.2)

theorem tendsto_le_lem_50 : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) core_arithmetic_prop_lem_2590 atTop :=
  tendsto_atTop.2 fun a => eventually_curry_iff.2
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop a).mono fun _ h => .of_forall fun _ => h)

theorem tensor_liouville_le_of_tendsto_lem_4 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f tensorLiouvilleDef_106 (𝓝 a)) (hg : Tendsto g tensorLiouvilleDef_106 (𝓝 b))
    (K K' : ℝ) (h : ∀ᶠ p in core_arithmetic_prop_lem_2590, f p ≤ g p + K * absDef_16 p.2 + K' / p.1) : a ≤ b := by
  have hU : (tensorLiouvilleDef_106 : Filter (ℕ × ℕ)) ≤ core_arithmetic_prop_lem_2590 := Ultrafilter.of_le _
  have h1 := (hg.add ((tendsto_eq_lem_606.mono_left hU).const_mul K)).add
    ((tendsto_const_nhds (x := K')).div_atTop (tendsto_le_lem_50.mono_left hU))
  rw [mul_zero, add_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (h.filter_mono hU)

theorem tensor_liouville_eq_of_tendsto_lem_4 {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f tensorLiouvilleDef_106 (𝓝 a)) (hg : Tendsto g tensorLiouvilleDef_106 (𝓝 b))
    (h : ∀ᶠ p in core_arithmetic_prop_lem_2590, f p = g p) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (h.filter_mono (Ultrafilter.of_le _))

variable (Φ : TensorLiouvilleAuxNs F I E)

theorem tensor_liouville_eq_lem_786 {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  have : Nonempty (univ : Finset (CombinatoricsGraphStruct42 E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.combinatorics_graph_le_lem_808, Φ.sum_eq_lem_1440 p hp, F.convex_measure_eq_lem_3028, convex_measure_eq_lem_5086, convex_measure_eq_lem_5086]
  congr 1
  exact Set.ext fun _ => ⟨fun ⟨v, h⟩ => ⟨v, h⟩, fun ⟨v, h⟩ => ⟨⟨v, mem_univ v⟩, h⟩⟩

theorem tensor_liouville_le_lem_254 (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * absDef_16 p.2 :=
  (tensor_liouville_le_lem_48 hE).imp fun _ h p hp => Φ.sum_eq_lem_1440 p hp ▸ h p.2 p.1 p.1.cast_nonneg

theorem tensor_liouville_le_lem_76 (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ p : ℕ × ℕ, (Φ.Φ p).g (ArtinGaloisStruct12 E) ≤ K * absDef_16 p.2 := by
  obtain ⟨n, e, he⟩ := tensor_liouville_exists_lem_56 hE
  have : Nonempty (ArtinGaloisStruct12 E) := ⟨⟨_, core_arithmetic_iff_lem_454⟩⟩
  exact ⟨e (Fin.last n), fun p =>
    ((Φ.combinatorics_graph_le_lem_808 p _).trans (F.convex_measure_eq_lem_3028 _)).trans_le (tensor_liouville_le_lem_24 hE p.2 (he.tensor_liouville_le_lem_6 _) he.tensor_liouville_le_lem)⟩

private theorem log_exp_le_of_abs_lem_2 {G L K b t c : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (ht : |t| ≤ K) :
    Real.exp ((t / b + L * (Real.log b + c)) / G) ≤ Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
  have h_ne_zero_hyp_1506 : 0 < G := hL.trans_le hG
  have polynomial_rings_eq_lem_496 : 0 < b := one_pos.trans_le hb
  have hx : |t / b / G| ≤ 1 := by
    rw [abs_div, abs_div, abs_of_pos polynomial_rings_eq_lem_496, abs_of_pos h_ne_zero_hyp_1506, div_le_one h_ne_zero_hyp_1506]
    exact (div_le_self (abs_nonneg t) hb).trans (ht.trans (hK.trans hG))
  have h1 : Real.exp (L * Real.log b / G) ≤ b := by
    refine (Real.exp_le_exp.2 ?_).trans_eq (Real.exp_log polynomial_rings_eq_lem_496)
    rw [div_le_iff₀' h_ne_zero_hyp_1506]
    exact mul_le_mul_of_nonneg_right hG (Real.log_nonneg hb)
  have h2 : b * (t / b / G) ^ 2 ≤ K ^ 2 / (G * L) := by
    have polynomial_rings_eq_lem_2624 : t ^ 2 ≤ K ^ 2 := sq_abs t ▸ pow_le_pow_left₀ (abs_nonneg t) ht 2
    calc b * (t / b / G) ^ 2 = t ^ 2 / (G * (b * G)) := by field_simp
      _ ≤ K ^ 2 / (G * L) := by
        gcongr
        exact hG.trans (le_mul_of_one_le_left h_ne_zero_hyp_1506.le hb)
  have h3 : b * Real.exp (t / b / G) ≤ b + t / G + K ^ 2 / (G * L) := by
    have h4 := mul_le_mul_of_nonneg_left (le_of_abs_le (Real.abs_exp_sub_one_sub_id_le hx)) polynomial_rings_eq_lem_496.le
    have h5 : b * (t / b / G) = t / G := by field_simp
    linarith
  calc Real.exp ((t / b + L * (Real.log b + c)) / G)
      = Real.exp (L * c / G) * (Real.exp (L * Real.log b / G) * Real.exp (t / b / G)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3) (Real.exp_pos _).le

theorem log_le_of_exp_lem_38 {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b) (hb' : 1 ≤ b')
    (ht : |t| ≤ K) (ht' : |t'| ≤ K) (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have h_ne_zero_hyp_1506 : 0 < G := hL.trans_le hG
  have hB : 0 < b + b' := by linarith
  have h1 := h.trans (add_le_add (log_exp_le_of_abs_lem_2 hL hG hK hb ht) (log_exp_le_of_abs_lem_2 hL hG hK hb' ht'))
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a / G - L * c / G - Real.log (b + b'))) hB.le
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log hB, mul_div_cancel₀ _ hB.ne'] at h2
  rw [← mul_add, ← div_le_iff₀' (Real.exp_pos _)] at h1
  have h3 := mul_le_mul_of_nonneg_left (h2.trans h1) h_ne_zero_hyp_1506.le
  have e1 : G * ((b + b') * (a / G - L * c / G - Real.log (b + b') + 1)) =
      (b + b') * (a - L * c - G * Real.log (b + b') + G) := by field_simp
  have e2 : G * (b + t / G + K ^ 2 / (G * L) + (b' + t' / G + K ^ 2 / (G * L))) =
      (b + b') * G + t + t' + 2 * K ^ 2 / L := by field_simp; ring
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs140
