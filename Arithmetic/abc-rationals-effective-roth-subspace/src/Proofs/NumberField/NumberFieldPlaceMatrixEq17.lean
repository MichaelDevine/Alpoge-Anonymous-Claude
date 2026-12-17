import Proofs.NumberField.NumberFieldPlaceMatrix51
import Proofs.NumberField.NumberFieldPlaceMatrixEq20
import Proofs.NumberField.NumberFieldPlaceMatrixLe51
import Proofs.NumberField.NumberFieldPlaceMatrixLe49
import Proofs.NumberField.NumberFieldMatrixDetEq19
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private theorem finrank_log_eq_of_place_lem {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (h_step_14247 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (aux_sym_5389 v i) ⬝ᵥ x ≠ 0) :
    placeFinrankLogDef_2 L T h_step_14247 aux_sym_5389 x = -Real.log (lhs L T h_step_14247 aux_sym_5389 x) / (Module.finrank ℚ K : ℝ) := by
  rw [place_log_mem_of_finset_lem L T h_step_14247 aux_sym_5389 hx hI hT]
  unfold placeFinrankLogDef_2
  congr 1
  have e1 : ∀ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (placeISupDef_2 w x / w (L (h_step_14247 w i)
      ⬝ᵥ x)) =
      -((w.mult : ℝ) * ∑ i, (Real.log (w (L (h_step_14247 w i) ⬝ᵥ x)) - Real.log (placeISupDef_2 w x))) := by
    intro w
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (lt_of_place_lem_5 w hx).ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
    ring
  have e2 : ∀ v ∈ T, ∑ i : Fin n, Real.log (placeISupDef v x / v (L (aux_sym_5389 v i) ⬝ᵥ x)) =
      -∑ i, (Real.log (v (L (aux_sym_5389 v i) ⬝ᵥ x)) - Real.log (placeISupDef v x)) := by
    intro v aux_sym_6589
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (lt_of_place_lem_16 v hx).ne' (FinitePlace.pos_iff.mpr (hT v aux_sym_6589 i)).ne']
    ring
  rw [Finset.sum_congr rfl fun w _ => e1 w, Finset.sum_congr rfl e2, Finset.sum_neg_distrib,
    Finset.sum_neg_distrib]
  ring

set_option maxHeartbeats 800000 in
theorem aux_sym_9455 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ)
    (h_step_39155 : ℕ → ℕ) (hMin : numberFieldPlaceFinsetDef_2) (hMk : numberFieldPlaceFinrankDef_75 C₃) (h_step_50854 : numberFieldPlaceFinrankDef_18 C₇)
    (hSP : numberFieldPlaceFinrankDef_83 h_step_39155) (h_step_3341 : numberFieldPlaceFinrankDef_46 G) {R d t : ℕ} (hn : 2 ≤ n)
    (hd : Module.finrank ℚ K = d) (L : Fin R → Fin n → K) (m : Fin R → ℕ) (hm : ∀ r, 0 < m r)
    (hInt : expDef_13 (fun r j => (m r : K) * L r j) (Cₛ n R d * (1 + aux_sym_2782 L)))
    (h_step_27957 : ∀ r, Real.log (m r) ≤ Cₛ n R d * (1 + aux_sym_2782 L)) (T : Finset (FinitePlace K))
    (h_step_14247 : InfinitePlace K → Fin n → Fin R) (aux_sym_5389 : FinitePlace K → Fin n → Fin R)
    (hF : AuxNs100 L T h_step_14247 aux_sym_5389) {x : Fin n → K} (hx : x ≠ 0)
    (hA : (aux_decl_678 G C₃ C₇ Cₛ h_step_39155 n R d t : ℝ) * aux_sym_8602 L < aux_decl_372 x) :
    (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ (∃ U : Submodule K (Fin n → K), auxDef_12003 L U ∧ x ∈ U) ∨
      placeFinrankLogDef_2 L T h_step_14247 aux_sym_5389 x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * aux_decl_372 x +
        (n.choose 2 : ℝ) * (Real.log (placeIdealFinsetDef T) / (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨hHs, h_step_3799, aux_sym_9300, -, -, -, h_step_14032, h_step_2458⟩ := aux_lem_5927
  by_cases hD0 : (∃ w i, L (h_step_14247 w i) ⬝ᵥ x = 0) ∨ ∃ v ∈ T, ∃ i, L (aux_sym_5389 v i) ⬝ᵥ x = 0
  · left
    rcases hD0 with ⟨w, i, h0⟩ | ⟨v, aux_sym_6589, i, h0⟩
    · exact ⟨h_step_14247 w i, (hF.1 w).ne_zero i, h0⟩
    · exact ⟨aux_sym_5389 v i, (hF.2 v aux_sym_6589).ne_zero i, h0⟩
  right
  push_neg at hD0
  obtain ⟨hI, hT⟩ := hD0
  have aux_sym_1930 : 0 < n := by omega
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hR : 0 < R := Fin.pos (h_step_14247 w₀ ⟨0, aux_sym_1930⟩)
  have h_step_21006 : 0 < d := by
    rw [← hd]
    exact Module.finrank_pos
  obtain ⟨hD, h_step_38920, h_step_14704, -⟩ := h_step_14032 K n R L T
  obtain ⟨h_step_28110, aux_sym_1792⟩ := aux_sym_9300 K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast h_step_21006
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast aux_sym_1930
  have h_step_10213 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = aux_sym_8602 L := ⟨_, rfl⟩
  have h_step_29811 : H = 1 + aux_sym_2782 L + Real.log |(discr K : ℝ)| := by
    rw [hH]
    rfl
  have h_step_28323 : 1 ≤ H := by
    rw [h_step_29811]
    linarith
  rw [← hH] at hA
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, h₁ = (Cₛ n R d : ℝ) * (1 + aux_sym_2782 L) := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fin R → Fin n → K, L' = fun r => (m r : K) • L r := ⟨_, rfl⟩
  have h_step_10451 : ∀ r j, L' r j = (m r : K) * L r j := fun r j => by rw [hL']; rfl
  have h_step_49381 : expDef_13 L' h₁ := by
    intro r j
    rw [h_step_10451, hh₁]
    exact hInt r j
  have h_step_53411 : 0 ≤ h₁ := by
    rw [hh₁]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_step_30565 : h₁ ≤ (Cₛ n R d : ℝ) * H := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [h_step_29811]; linarith) (Nat.cast_nonneg _)
  have h_step_36553 : ∀ r, Real.log (m r) ≤ h₁ := fun r => by
    rw [hh₁]
    exact h_step_27957 r
  have h_step_50450 : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have h_step_34781 : ∀ g : Fin n → Fin R, LinearIndependent K (fun i => L (g i)) →
      LinearIndependent K (fun i => L' (g i)) := by
    intro g hg
    have h2 := hg.units_smul fun i => Units.mk0 (m (g i) : K) (h_step_50450 _)
    convert h2 using 1
    funext i
    rw [hL']
    simp [Pi.smul_apply', Units.smul_def]
  have hF' : AuxNs100 L' T h_step_14247 aux_sym_5389 := ⟨fun w => h_step_34781 _ (hF.1 w), fun v aux_sym_6589 => h_step_34781 _ (hF.2 v aux_sym_6589)⟩
  obtain ⟨μ, hμ, h_step_27829, h_step_53648, hμf⟩ := hSP n d K hd x hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (h_step_39155 d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have h_step_54433 : c ≤ (h_step_39155 d : ℝ) * H := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [h_step_29811]; linarith) (Nat.cast_nonneg _)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, x' = μ • x := ⟨_, rfl⟩
  rw [← hx', ← hc] at h_step_53648
  rw [← hx', ← hc] at hμf
  have h_step_13186 : x' ≠ 0 := by
    rw [hx']
    exact smul_ne_zero hμ hx
  have h_step_45192 : ∀ j, IsIntegral ℤ (x' j) := fun j => by
    rw [hx']
    exact h_step_27829 j
  have h_step_16954 : ∀ r, L' r ⬝ᵥ x' = (m r : K) * μ * (L r ⬝ᵥ x) := by
    intro r
    rw [hL', hx']
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hI' : ∀ w i, L' (h_step_14247 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [h_step_16954]
    exact mul_ne_zero (mul_ne_zero (h_step_50450 _) hμ) (hI w i)
  have hT' : ∀ v ∈ T, ∀ i, L' (aux_sym_5389 v i) ⬝ᵥ x' ≠ 0 := fun v aux_sym_6589 i => by
    rw [h_step_16954]
    exact mul_ne_zero (mul_ne_zero (h_step_50450 _) hμ) (hT v aux_sym_6589 i)
  have h_step_53395 : ∀ w i, L (h_step_14247 w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hI w i)
  have hT'' : ∀ v ∈ T, ∀ i, L (aux_sym_5389 v i) ⬝ᵥ x' ≠ 0 := fun v aux_sym_6589 i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hT v aux_sym_6589 i)
  have hgx' : aux_decl_372 x' = aux_decl_372 x := by
    rw [hx']
    exact hHs K n x μ hμ
  have h_step_45971 : lhs L T h_step_14247 aux_sym_5389 x' = lhs L T h_step_14247 aux_sym_5389 x := by
    rw [hx']
    exact h_step_3799 K n R L T h_step_14247 aux_sym_5389 x μ hμ
  obtain ⟨a, ha⟩ : ∃ a : FinitePlace K → Fin n → ℕ,
      a = fun v i => placeLogDef_2 v (L' (aux_sym_5389 v i) ⬝ᵥ x') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : InfinitePlace K → Fin n → ℝ,
      b = fun (w : InfinitePlace K) i => Real.log (w (L' (h_step_14247 w i) ⬝ᵥ x')) := ⟨_, rfl⟩
  have h_step_6662 : x' ∈ aux_sym_5846 (aux_sym_10109.placeMatrixFinsetDef_3 L' T h_step_14247 aux_sym_5389) a := by
    rw [ha]
    exact mem_of_place_finset_lem L' T h_step_14247 aux_sym_5389 (fun r j => (h_step_49381 r j).1) h_step_45192 hT'
  have aux_sym_9715 : placeExpISupDef (aux_sym_10109.placeMatrixFinsetDef_3 L' T h_step_14247 aux_sym_5389) b x' = 1 := by
    rw [hb]
    exact place_log_eq_of_finset_lem_3 L' T h_step_14247 aux_sym_5389 aux_sym_1930 hI'
  have h_step_31351 : 0 ≤ Real.log n := Real.log_nonneg hnR
  have h_step_17724 : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = aux_decl_372 x + Real.log n + h₁ + c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    linarith
  have hwB : ∀ r (w : InfinitePlace K), Real.log (w (L' r ⬝ᵥ x')) ≤ B := by
    intro r w
    rcases eq_or_lt_of_le (apply_nonneg w (L' r ⬝ᵥ x')) with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact hB0
    · rw [Real.log_le_iff_le_exp hpos]
      have h1 := le_of_place_lem_57 w (fun j => (h_step_49381 r j).2) x'
      have h2 := h_step_53648 w
      calc w (L' r ⬝ᵥ x') ≤ n * Real.exp h₁ * placeISupDef_2 w x' := h1
        _ ≤ n * Real.exp h₁ * Real.exp (aux_decl_372 x + c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp B := by
          rw [hB]
          simp only [Real.exp_add]
          rw [Real.exp_log (by linarith : (0 : ℝ) < n)]
          ring
  obtain ⟨S₀, h_step_11691⟩ : ∃ S₀ : ℝ, S₀ = R * (Real.log n + h₁ + c) := ⟨_, rfl⟩
  have h_step_1677 : 0 ≤ S₀ := by
    rw [h_step_11691]
    exact mul_nonneg (by linarith) (by linarith)
  have hBS : B ≤ aux_decl_372 x + S₀ := by
    rw [hB, h_step_11691]
    have := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log n + h₁ + c) h_step_10213
    linarith
  have h_step_23559 : ∀ w i, b w i ≤ aux_decl_372 x + S₀ := fun w i => by
    rw [hb]
    exact (hwB _ w).trans hBS
  have h_step_20369 : -placeLogSumDef (aux_sym_10109.placeMatrixFinsetDef_3 L' T h_step_14247 aux_sym_5389) a b ≤ d * (R * aux_decl_372 x + S₀) := by
    have h1 := place_finrank_le_of_finset_lem_3 L' T h_step_14247 aux_sym_5389 hF' (fun r j => (h_step_49381 r j).1) h_step_45192 hT' hB0 hwB
    rw [← ha, ← hb, hd] at h1
    calc _ ≤ R * d * B := h1
      _ = d * (R * aux_decl_372 x + S₀) := by
          rw [hB, h_step_11691]
          ring
  obtain ⟨xs, lam, aux_sym_4595⟩ := hMin n R K L' T h_step_14247 aux_sym_5389 hF' a b
  obtain ⟨aux_sym_2101, hlm⟩ := h_step_2458 K n R L' T h_step_14247 aux_sym_5389 hF' a b xs lam aux_sym_4595
  have hli : LinearIndependent K xs := aux_sym_4595.1
  have htop : aux_sym_140 xs n = ⊤ := eq_of_lin_indep_lem_4 hli
  obtain ⟨aux_sym_5270, aux_sym_6142, h_step_6985⟩ : ∃ aux_sym_5270, x' ∈ aux_sym_140 xs aux_sym_5270 ∧ ∀ k < aux_sym_5270, x' ∉ aux_sym_140 xs k := by
    classical
    have hex : ∃ k, x' ∈ aux_sym_140 xs k := ⟨n, by rw [htop]; exact Submodule.mem_top⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have h_step_7565 : 1 ≤ aux_sym_5270 := by
    rcases Nat.eq_zero_or_pos aux_sym_5270 with h0 | h0
    · rw [h0, aux_eq_lem_7739, Submodule.mem_bot] at aux_sym_6142
      exact absurd aux_sym_6142 h_step_13186
    · exact h0
  have h_step_46517 : aux_sym_5270 ≤ n := by
    by_contra hcon
    push_neg at hcon
    exact h_step_6985 n hcon (by rw [htop]; exact Submodule.mem_top)
  have h_step_3503 : lam ⟨aux_sym_5270 - 1, by omega⟩ ≤ 1 := by
    have h1 := (aux_sym_4595.2 ⟨aux_sym_5270 - 1, by omega⟩).2.2 x' h_step_6662 (h_step_6985 (aux_sym_5270 - 1) (by omega))
    rwa [aux_sym_9715] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((C₃ n R d : ℝ) + C₇ n R d + h_step_39155 d + 1) * ((Cₛ n R d : ℝ) + 1) *
      ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (G n R d (n ^ 2 * (t + 1) - 1)
      (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) := ⟨_, rfl⟩
  have h_step_10671 : (aux_decl_678 G C₃ C₇ Cₛ h_step_39155 n R d t : ℝ) =
      8 * n ^ 2 * (t + 1) * M * (g + 1) + 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by
    rw [hM, hg]
    unfold aux_decl_678
    push_cast
    ring
  obtain ⟨h_step_52482, h_step_37731, h_step_56129, h_step_53812, h_step_1794⟩ := aux_le_lem_3801 (C₃ n R d) (C₇ n R d) (Cₛ n R d) (h_step_39155 d)
    n R d t (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1))
    (by omega) hR hM
  rw [← hg] at h_step_56129 h_step_53812 h_step_1794
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ C₇ n R d := Nat.cast_nonneg _
  have h_step_20010 : (0 : ℝ) ≤ (R : ℝ) ^ n := by positivity
  have aux_sym_9466 : (0 : ℝ) ≤ 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by positivity
  have h_step_36564 : (0 : ℝ) ≤ H := by linarith
  have h_step_34477 : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * H ≤ (aux_decl_678 G C₃ C₇ Cₛ h_step_39155 n R d t : ℝ) * H := fun X hX =>
    mul_le_mul_of_nonneg_right (by rw [h_step_10671]; linarith) h_step_36564
  have hsS : numberFieldLogDef_7 K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * H := by
    have e : numberFieldLogDef_7 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have aux_sym_5959 : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [h_step_29811]
      linarith
    rw [e]
    linarith
  have h_step_4269 : numberFieldLogDef_7 K h₁ + S₀ ≤ M * H := by
    have e : numberFieldLogDef_7 K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have aux_sym_7635 : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * H + Cₛ n R d * H + h_step_39155 d * H) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * H := le_mul_of_one_le_right (by linarith) h_step_28323
      linarith
    have aux_sym_4725 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + h_step_39155 d)) * H ≤ M * H :=
      mul_le_mul_of_nonneg_right h_step_37731 h_step_36564
    have aux_sym_5959 : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [h_step_29811]
      linarith
    have aux_sym_6145 : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + h_step_39155 d)) * H =
        H + Cₛ n R d * H + R * (n * H + Cₛ n R d * H + h_step_39155 d * H) := by
      ring
    rw [e, h_step_11691]
    linarith
  have h_step_16030 : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (numberFieldLogDef_7 K h₁ + S₀) ≤ aux_decl_372 x := by
    rw [← hg]
    have aux_sym_7635 : g * (numberFieldLogDef_7 K h₁ + S₀) ≤ g * (M * H) :=
      mul_le_mul_of_nonneg_left h_step_4269 hg0
    have aux_sym_4725 := h_step_34477 (g * M) h_step_56129
    have aux_sym_5959 : g * (M * H) = g * M * H := by ring
    linarith
  have hs₁ : ((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 2 * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ n ^ 2 * (t + 1) := Nat.mul_pos (pow_pos aux_sym_1930 2) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hu₁ : ((2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hR n))
        (pow_pos aux_sym_1930 2)) (by omega)) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have h_step_8984 : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have aux_sym_9449 : (t : ℝ) + 1 ≠ 0 := by positivity
  have h_step_6057 : (n : ℝ) + R + 1 ≠ 0 := by positivity
  have h_step_34329 : (R : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hq : (0 : ℝ) < (n : ℝ) ^ 2 * ((t : ℝ) + 1) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  by_cases hE : ∃ k, ∃ hk : k < n, aux_sym_5270 ≤ k ∧
      Real.log (placeIdealFinsetDef T) / d + aux_decl_372 x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  ·
    left
    obtain ⟨k, hk, h_step_9280, aux_sym_3898⟩ := hE
    have aux_sym_6640 : 1 ≤ k := le_trans h_step_7565 h_step_9280
    have hω := h_step_3341 n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ h_step_49381 h_step_53411 T h_step_14247 aux_sym_5389 hF' a b xs lam aux_sym_4595 (aux_decl_372 x) S₀ h_step_1677 h_step_23559 h_step_20369 k hk aux_sym_6640 aux_sym_3898
      h_step_16030
    rw [hu₁] at hω
    have e1 : (R : ℝ) ^ n * (((n : ℝ) + R + 1) * aux_decl_372 x /
        (2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1))) =
        aux_decl_372 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      field_simp
    have e2 : (R : ℝ) ^ n * aux_decl_372 (aux_sym_245 (auxDef_3289 xs k hk.le)) ≤
        aux_decl_372 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left hω h_step_20010
    have aux_sym_7858 : (C₇ n R d : ℝ) * numberFieldLogDef_7 K h₁ < aux_decl_372 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      have aux_sym_7635 : (C₇ n R d : ℝ) * numberFieldLogDef_7 K h₁ ≤ (C₇ n R d : ℝ) * (((Cₛ n R d : ℝ) + 1) * H) :=
        mul_le_mul_of_nonneg_left hsS h7
      have aux_sym_4725 := mul_le_mul_of_nonneg_right aux_sym_7635
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have aux_sym_6145 := h_step_34477 _ h_step_53812
      linarith
    rw [hs₁] at aux_sym_3898
    have hN1 : 0 ≤ Real.log (placeIdealFinsetDef T) / d := div_nonneg h_step_38920 (by linarith)
    have h_step_17637 := h_step_50854 n R d K hd L' h₁ h_step_49381 h_step_53411 T h_step_14247 aux_sym_5389 hF' a b xs lam aux_sym_4595 k hk aux_sym_6640
      (by linarith)
    refine ⟨aux_sym_140 xs k, of_submodule_lin_indep_lem_5 L hli hk aux_sym_6640 ?_, ?_⟩
    · have e := aux_eq_lem_14721 L h_step_50450 (aux_sym_245 (auxDef_3289 xs k hk.le))
      rw [← hL'] at e
      rw [← e]
      exact h_step_17637
    · have h1 : x' ∈ aux_sym_140 xs k := aux_le_lem_8882 xs h_step_9280 aux_sym_6142
      have h2 : x = μ⁻¹ • x' := by rw [hx', smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ h1
  ·
    right
    push_neg at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = aux_decl_372 x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = Real.log (placeIdealFinsetDef T) / d := ⟨_, rfl⟩
    have aux_sym_6653 : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have aux_sym_2439 : 0 ≤ q := by
      rw [hq']
      exact div_nonneg aux_sym_1792 hq.le
    have h_step_12390 : 0 ≤ ν := by
      rw [hν]
      exact div_nonneg h_step_38920 (by linarith)
    have h_step_42058 : ∀ k (hk : k < n), aux_sym_5270 ≤ k →
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < ν + q := by
      intro k hk h_step_9280
      have := hE k hk h_step_9280
      rwa [hs₁, ← hq', ← hν] at this
    have hsum := log_sum_le_lem_63 lam aux_sym_2101 hlm h_step_7565 h_step_46517 (fun _ => h_step_3503)
      (add_nonneg h_step_12390 aux_sym_2439) h_step_42058
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = aux_decl_372 x / ((t : ℝ) + 1) := ⟨_, rfl⟩
    have hε'0 : 0 ≤ ε' := by
      rw [hε']
      positivity
    have h_step_2030 : q * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ ε' / 2 := by
      have e : ε' / 2 - q * ((n : ℝ) * ((n : ℝ) - 1) / 2) = ε' / (2 * n) := by
        rw [hε', hq']
        field_simp
        ring
      have : 0 ≤ ε' / (2 * n) := by positivity
      linarith
    have h_step_38756 : (d : ℝ) * ν = Real.log (placeIdealFinsetDef T) := by
      rw [hν]
      field_simp
    have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
    have h_step_17771 : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤
        (n.choose 2 : ℝ) * Real.log (placeIdealFinsetDef T) + d * (ε' / 2) := by
      have aux_sym_7635 := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ d)
      have aux_sym_4725 := mul_le_mul_of_nonneg_left h_step_2030 (by linarith : (0 : ℝ) ≤ d)
      have e : (d : ℝ) * ((ν + q) * ((n : ℝ) * ((n : ℝ) - 1) / 2)) =
          (n.choose 2 : ℝ) * (d * ν) + d * (q * ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
        rw [hch]
        ring
      rw [h_step_38756] at e
      linarith
    have aux_sym_1068 := hMk n R d K hd L' h₁ h_step_49381 h_step_53411 T h_step_14247 aux_sym_5389 hF' a b xs lam aux_sym_4595
    rw [Real.log_prod (fun j _ => (aux_sym_2101 j).ne')] at aux_sym_1068
    have h_step_19234 := (abs_le.mp aux_sym_1068).1
    have hV := place_finrank_le_of_finset_lem_5 L L' m h_step_10451 (fun r j => (h_step_49381 r j).1) T h_step_14247 aux_sym_5389 h_step_13186 h_step_45192 hm
      h_step_36553 h_step_53395 hT''
    rw [← ha, ← hb, hd] at hV
    have hip : 0 < ∏ w : InfinitePlace K, placeISupDef_2 w x' ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (lt_of_place_lem_5 w h_step_13186) _
    have hfp : 0 < ∏ᶠ v : FinitePlace K, placeISupDef v x' := lt_of_lt_of_le (Real.exp_pos _) hμf
    have hW : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (placeISupDef_2 w x') ≤ d * aux_decl_372 x + c := by
      have h1 : Real.log (auxDef_2074 x') = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (placeISupDef_2 w x') +
          Real.log (∏ᶠ v : FinitePlace K, placeISupDef v x') := by
        unfold auxDef_2074
        rw [Real.log_mul hip.ne' hfp.ne',
          Real.log_prod (fun w _ => (pow_pos (lt_of_place_lem_5 w h_step_13186) _).ne')]
        simp only [Real.log_pow]
      have h2 : Real.log (auxDef_2074 x') = d * aux_decl_372 x := by
        have e : aux_decl_372 x' = Real.log (auxDef_2074 x') / (Module.finrank ℚ K : ℝ) := rfl
        rw [← hgx', e, hd]
        field_simp
      have h3 : -c ≤ Real.log (∏ᶠ v : FinitePlace K, placeISupDef v x') :=
        (Real.le_log_iff_exp_le hfp).mpr hμf
      linarith
    have h_step_48380 := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have aux_sym_7167 : (C₃ n R d : ℝ) * numberFieldLogDef_7 K h₁ ≤
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) := by
      have aux_sym_7635 := mul_le_mul_of_nonneg_left hsS h3
      have aux_sym_4725 : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have aux_sym_4350 : (n : ℝ) * c ≤ d * ((n : ℝ) * h_step_39155 d * H) := by
      have aux_sym_7635 := mul_le_mul_of_nonneg_left h_step_54433 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have aux_sym_4725 : (n : ℝ) * h_step_39155 d * H ≤ d * ((n : ℝ) * h_step_39155 d * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have aux_sym_5151 : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * H) := by
      have aux_sym_7635 := mul_le_mul_of_nonneg_left h_step_30565 (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : ℝ, Z = (n : ℝ) * (h_step_39155 d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) := ⟨_, rfl⟩
    have aux_sym_1266 : 2 * ((t : ℝ) + 1) * Z * H ≤ aux_decl_372 x := by
      have := h_step_34477 _ h_step_1794
      rw [aux_sym_5944]
      linarith
    have hZ2 : Z * H ≤ ε' / 2 := by
      rw [hε', div_div, le_div_iff₀ (by positivity)]
      linarith
    have h_step_52626 := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ d)
    have h_step_1067 : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) + d * ((n : ℝ) * h_step_39155 d * H) +
        d * ((n : ℝ) * Cₛ n R d * H) ≤ d * (Z * H) := by
      have : (0 : ℝ) ≤ d * n * H := by positivity
      rw [aux_sym_5944]
      linarith
    have h_step_7688 : -Real.log (lhs L T h_step_14247 aux_sym_5389 x) ≤
        d * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * aux_decl_372 x) + (n.choose 2 : ℝ) * Real.log (placeIdealFinsetDef T) := by
      have e : (d : ℝ) * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * aux_decl_372 x) = n * (d * aux_decl_372 x) + d * ε' := by
        rw [hε']
        ring
      rw [← h_step_45971, e]
      linarith
    rw [finrank_log_eq_of_place_lem L T h_step_14247 aux_sym_5389 hx hI hT, hd, div_le_iff₀ (by linarith : (0 : ℝ) < d)]
    have e : (n.choose 2 : ℝ) * (Real.log (placeIdealFinsetDef T) / d) * d = (n.choose 2 : ℝ) * Real.log (placeIdealFinsetDef
        T) := by
      rw [mul_assoc, div_mul_cancel₀ _ aux_sym_6653]
    rw [add_mul, e]
    linarith

theorem aux_lem_23425 : auxDef_11060 := by
  intro G C₃ C₇ Cₛ h_step_39155 hMin hMk h_step_50854 h_step_2868 h_step_51424 hSc hSP h_step_3341 n R d t hn K _ _ hd L x hx hno hA T h_step_14247 aux_sym_5389
    hF
  obtain ⟨-, -, -, -, -, h_step_6425, h_step_14032, -⟩ := aux_lem_5927
  obtain ⟨-, -, h_step_14704, -⟩ := h_step_14032 K n R L T
  obtain ⟨m, hm, hInt, h_step_27957⟩ := hSc n R d K hd L
  have hB : ((auxDef_7266 n : ℕ) : ℝ) = 4 ^ n * n * ((n : ℝ) + 1) := by
    unfold auxDef_7266
    push_cast
    ring
  have hc : (0 : ℝ) ≤ 4 ^ n * n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rcases aux_sym_9455 G C₃ C₇ Cₛ h_step_39155 hMin hMk h_step_50854 hSP h_step_3341 hn hd L m hm hInt h_step_27957 T h_step_14247
    aux_sym_5389 hF hx hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩ | h
  · exfalso
    obtain ⟨h1, h2⟩ := h_step_6425 K n R L r hr0
    refine hno (L r) hr0 ?_ hr
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * n * ((n : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        hn1) (by linarith)
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ 1 + aux_sym_2782 L) h4
    linarith
  · exfalso
    obtain ⟨y, hy0, hyU, hyh⟩ := h_step_51424 n K U hU.2.1
    have h_step_28396 := h_step_2868 n R K L U hU
    refine hno y hy0 ?_ (hyU x hxU)
    rw [hB]
    have key : aux_sym_2782 L + n ≤ ((n : ℝ) + 1) * (1 + aux_sym_2782 L) := by nlinarith
    have := mul_le_mul_of_nonneg_left key hc
    linarith
  · exact h

end aux_sym_4781.AuxNs4098
