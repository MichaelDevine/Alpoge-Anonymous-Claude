module
public import Proofs.AbelianHeights.CorollariesPrimeSpectrum64

@[expose] public section

namespace Corollaries

open WeierstrassCurve

private lemma abelian_heights_le_lem_350 {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (hb : v W.b₈ ≤ 1) : abelianHeightsDef_714 v W 0 = 1 := by
  have h : √(v W.b₈) ≤ 1 := (Real.sqrt_le_sqrt hb).trans_eq Real.sqrt_one
  simp [abelianHeightsDef_714, WeierstrassCurve.Affine.Point.xRep_zero, h]

private lemma abelian_heights_lt_lem_110 {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (hb : W.b₈ ≠ 0) (P : W.toAffine.Point) :
    0 < abelianHeightsDef_714 v W P :=
  lt_of_lt_of_le (Real.sqrt_pos.mpr (v.pos hb)) (le_max_right _ _)

open Classical in
private lemma abelian_heights_eq_lem_602 (hL : AbelianHeightsStruct120) {K : Type} [Field K]
    (v : AbsoluteValue K ℝ) (W : WeierstrassCurve K) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    (hW : IsAbelianHeightsNeZeroPred68 v W) (P Q : W.toAffine.Point)
    (h : abelianHeightsDef_714 v W P = abelianHeightsDef_714 v W Q) :
    abelianHeightsDef_714 v W (P + Q) = 1 ∨ abelianHeightsDef_714 v W (P - Q) = 1 := by
  have hs := abelian_heights_lt_lem_110 v W hW.2.2.2.2 Q
  have key := hL K v W core_arithmetic_eq_lem_15176 hW P Q _ _ rfl rfl
  rw [h, min_self, max_self, div_self hs.ne'] at key
  have hm : (1 : ℝ) ∈ ({abelianHeightsDef_714 v W (P + Q), abelianHeightsDef_714 v W (P - Q)} : Multiset ℝ) := by
    rw [key]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with h1 | h1
  · exact Or.inl h1.symm
  · exact Or.inr h1.symm

open Classical in
private lemma abelian_heights_eq_lem_1454 (hL : AbelianHeightsStruct120) {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (hW : IsAbelianHeightsNeZeroPred68 v W)
    (P Q : W.toAffine.Point) (hP : abelianHeightsDef_714 v W P = 1) (hQ : abelianHeightsDef_714 v W Q = 1) :
    abelianHeightsDef_714 v W (P + Q) = 1 := by
  have hb : v W.b₈ ≤ 1 := hW.2.2.2.1.le
  have key := hL K v W core_arithmetic_eq_lem_15176 hW P Q _ _ rfl rfl
  rw [hP, hQ] at key
  simp only [min_self, max_self, div_one, mul_one, max_eq_left hb] at key
  have hm : abelianHeightsDef_714 v W (P + Q) ∈ ({1, 1} : Multiset ℝ) := by
    rw [← key]; simp
  simpa using hm

private lemma zmod_eq_of_prime_lem_72 {p : ℕ} [Fact p.Prime] (u k : Fin 2 → ZMod p) (hu : u ≠ 0) :
    (∃ c : ZMod p, k = c • u) ∨ ∀ a : Fin 2 → ZMod p, ∃ c d : ZMod p, a = c • u + d • k := by
  by_cases hδ : u 0 * k 1 - u 1 * k 0 = 0
  · left
    by_cases h0 : u 0 = 0
    · have h1 : u 1 ≠ 0 := by
        intro h1; apply hu; ext i; fin_cases i <;> simp [h0, h1]
      have core_arithmetic_exists_lem_758 : k 0 = 0 := by
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hδ
        exact (mul_eq_zero.mp hδ).resolve_left h1
      refine ⟨k 1 / u 1, ?_⟩
      ext i; fin_cases i
      · simp [h0, core_arithmetic_exists_lem_758]
      · simp [h1]
    · refine ⟨k 0 / u 0, ?_⟩
      ext i; fin_cases i
      · simp [h0]
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination hδ
  · right
    intro a
    refine ⟨(a 0 * k 1 - a 1 * k 0) / (u 0 * k 1 - u 1 * k 0),
      (u 0 * a 1 - u 1 * a 0) / (u 0 * k 1 - u 1 * k 0), ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hδ]
      ring
    · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hδ]
      ring

private lemma abelian_heights_le_lem_92 {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (hb : v W.b₈ ≤ 1) (P : W.toAffine.Point) :
    abelianHeightsDef_714 v W P ≤ 1 :=
  max_le (min_le_right _ _) ((Real.sqrt_le_sqrt hb).trans_eq Real.sqrt_one)

private lemma zmod_ne_zero_of_prime_lem {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) :
    ∃ c : Fin 2 → ZMod p, ∀ j : ZMod p, c + j • a ≠ 0 := by
  by_cases ha : a 0 = 0
  · refine ⟨Pi.single 0 1, fun j h => ?_⟩
    have h0 := congrFun h 0
    simp [ha] at h0
  · refine ⟨Pi.single 1 1, fun j h => ?_⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    rw [Pi.single_eq_of_ne (by decide), zero_add] at h0
    rw [Pi.single_eq_same] at h1
    have hj : j = 0 := (mul_eq_zero.mp h0).resolve_right ha
    rw [hj, zero_mul, add_zero] at h1
    exact one_ne_zero h1

open Classical in
private lemma abelian_heights_exists_of_prime_zmod_lem (hL : AbelianHeightsStruct120) {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) (p : ℕ) [Fact p.Prime] (e : (Fin 2 → ZMod p) →+ W.toAffine.Point)
    (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (hW : IsAbelianHeightsNeZeroPred68 v W) :
    ∃ u, u ≠ 0 ∧ abelianHeightsDef_714 v W (e u) = 1 := by
  by_contra hK
  push Not at hK
  have hb : v W.b₈ ≤ 1 := hW.2.2.2.1.le
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (· ≠ 0))
    (fun x => abelianHeightsDef_714 v W (e x)) ⟨Pi.single 0 1, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hmax
  have hs1 : abelianHeightsDef_714 v W (e a) < 1 :=
    lt_of_le_of_ne (abelian_heights_le_lem_92 v W hb _) (hK a ha)
  obtain ⟨c, hc⟩ := zmod_ne_zero_of_prime_lem a
  obtain ⟨j, hj⟩ := Finite.exists_max (fun i : ZMod p => abelianHeightsDef_714 v W (e (c + i • a)))
  have primeSpectrumIdealPrimeDef : abelianHeightsDef_714 v W (e (c + j • a)) ≤ abelianHeightsDef_714 v W (e a) := hmax _ (hc j)
  have ht := abelian_heights_lt_lem_110 v W hW.2.2.2.2 (e (c + j • a))
  have key := hL K v W core_arithmetic_eq_lem_15176 hW (e (c + j • a)) (e a) _ _ rfl rfl
  rw [min_eq_left primeSpectrumIdealPrimeDef, max_eq_right primeSpectrumIdealPrimeDef] at key
  have matrix_linear_le_lem_250 : e (c + j • a) + e a = e (c + (j + 1) • a) := by
    rw [← map_add, add_smul, one_smul, add_assoc]
  have hsub : e (c + j • a) - e a = e (c + (j - 1) • a) := by
    rw [← map_sub, sub_smul, one_smul, add_sub_assoc]
  rw [matrix_linear_le_lem_250, hsub] at key
  have hm : abelianHeightsDef_714 v W (e (c + j • a)) / abelianHeightsDef_714 v W (e a) ∈
      ({abelianHeightsDef_714 v W (e (c + (j + 1) • a)), abelianHeightsDef_714 v W (e (c + (j - 1) • a))} :
        Multiset ℝ) := by
    rw [key]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  have hle : abelianHeightsDef_714 v W (e (c + j • a)) / abelianHeightsDef_714 v W (e a) ≤
      abelianHeightsDef_714 v W (e (c + j • a)) := by
    rcases hm with h | h
    · rw [h]; exact hj _
    · rw [h]; exact hj _
  have hs := abelian_heights_lt_lem_110 v W hW.2.2.2.2 (e a)
  rw [div_le_iff₀ hs] at hle
  nlinarith

open Classical in
theorem abelian_heights_eq_lem_1836 : IsAbelianHeightsEqPred96 := by
  intro hL K _ v W p _ e core_arithmetic_eq_lem_15176 hW _ _
  have witt_subspace_eq_zero_lem_174 : abelianHeightsDef_714 v W (e 0) = 1 := by
    rw [map_zero]; exact abelian_heights_le_lem_350 v W hW.2.2.2.1.le
  have matrix_linear_le_lem_250 : ∀ a c, abelianHeightsDef_714 v W (e a) = 1 → abelianHeightsDef_714 v W (e c) = 1 →
      abelianHeightsDef_714 v W (e (a + c)) = 1 := fun a c ha hc => by
    rw [map_add]; exact abelian_heights_eq_lem_1454 hL v W core_arithmetic_eq_lem_15176 hW _ _ ha hc
  have h_step_hyp_23444 : ∀ a, abelianHeightsDef_714 v W (e a) = 1 → ∀ n : ℕ,
      abelianHeightsDef_714 v W (e (n • a)) = 1 := by
    intro a ha n
    induction n with
    | zero => rw [zero_nsmul]; exact witt_subspace_eq_zero_lem_174
    | succ n ih => rw [succ_nsmul]; exact matrix_linear_le_lem_250 _ _ ih ha
  have supp_deg_mem_lem : ∀ a, abelianHeightsDef_714 v W (e a) = 1 → ∀ c : ZMod p,
      abelianHeightsDef_714 v W (e (c • a)) = 1 := by
    intro a ha c
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    exact h_step_hyp_23444 a ha _
  by_cases core_arithmetic_eq_lem_7230 : ∀ a, abelianHeightsDef_714 v W (e a) = 1
  · exact Or.inl core_arithmetic_eq_lem_7230
  right
  push Not at core_arithmetic_eq_lem_7230
  obtain ⟨a₀, ha₀⟩ := core_arithmetic_eq_lem_7230
  obtain ⟨u, hu, hKu⟩ := abelian_heights_exists_of_prime_zmod_lem hL v W p e core_arithmetic_eq_lem_15176 hW
  have h_step_hyp_45128 : ∀ k, abelianHeightsDef_714 v W (e k) = 1 → ∃ c : ZMod p, k = c • u := by
    intro k hk
    rcases zmod_eq_of_prime_lem_72 u k hu with h | h
    · exact h
    · obtain ⟨c, d, hcd⟩ := h a₀
      rw [hcd] at ha₀
      exact absurd (matrix_linear_le_lem_250 _ _ (supp_deg_mem_lem u hKu c) (supp_deg_mem_lem k hk d)) ha₀
  refine ⟨u, hu, supp_deg_mem_lem u hKu, fun a b hab => ?_⟩
  rcases abelian_heights_eq_lem_602 hL v W core_arithmetic_eq_lem_15176 hW (e a) (e b) hab with h | h
  · exact Or.inr (h_step_hyp_45128 _ (by rwa [map_add]))
  · exact Or.inl (h_step_hyp_45128 _ (by rwa [map_sub]))

end Corollaries
