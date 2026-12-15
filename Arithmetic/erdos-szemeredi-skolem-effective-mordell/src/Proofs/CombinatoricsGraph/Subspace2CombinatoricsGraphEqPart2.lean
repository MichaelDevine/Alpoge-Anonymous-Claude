module
public import Proofs.ArtinGalois.Subspace2FinrankStruct34
public import Proofs.WittSubspace.Subspace2LogHeightFinrank
public import Proofs.AbelianHeights.Subspace2FinrankLt16
public import Proofs.AbelianHeights.Subspace2LogHeightFinrank

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open Polynomial

private theorem combinatorics_graph_eq_lem_5614 {s : ℕ} {x : Fin s → ℂ} (hx : ∀ j, x j ≠ 0)
    (v w : Fin s → ℤ) : prodDef_58 x (v + w) = prodDef_58 x v * prodDef_58 x w := by
  simp only [prodDef_58, Pi.add_apply, zpow_add₀ (hx _), Finset.prod_mul_distrib]

private theorem combinatorics_graph_eq_lem_1258 {s : ℕ} (x : Fin s → ℂ) (j : Fin s) (k : ℤ) :
    prodDef_58 x (Pi.single j k) = x j ^ k := by
  unfold prodDef_58
  rw [Finset.prod_eq_single j]
  · simp
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · simp

private def absDef_70 (D : ℕ) (t : ℤ) : ℤ := max 0 (2 * |t| - D)

private def sumDef_540 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ := ∑ j, absDef_70 D (v j)

private def IsCardLePred4 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  ((Finset.univ.filter fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D)).card : ℤ)

private def IsCombinatoricsGraphLePred {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : ℤ :=
  sumDef_540 D v * (s + 1) + IsCardLePred4 D v

private theorem combinatorics_graph_le_lem_52 (D : ℕ) (t : ℤ) : 0 ≤ absDef_70 D t := le_max_left _ _

private theorem combinatorics_graph_le_lem_1024 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : 0 ≤ sumDef_540 D v :=
  Finset.sum_nonneg fun j _ => combinatorics_graph_le_lem_52 D (v j)

private theorem combinatorics_graph_le_lem_2614 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) : IsCardLePred4 D v ≤ s := by
  unfold IsCardLePred4
  have := Finset.card_filter_le (Finset.univ : Finset (Fin s))
    (fun j => ¬(-(D : ℤ) ≤ v j ∧ v j < D))
  simp only [Finset.card_univ, Fintype.card_fin] at this
  exact_mod_cast this

private theorem combinatorics_graph_le_lem_988 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) :
    0 ≤ IsCombinatoricsGraphLePred D v := by
  unfold IsCombinatoricsGraphLePred IsCardLePred4
  have := combinatorics_graph_le_lem_1024 D v
  positivity

private theorem combinatorics_graph_le_lem_2248 {s : ℕ} (D : ℕ) (v w : Fin s → ℤ) (j : Fin s) (a b : ℤ)
    (hle : ∀ l, absDef_70 D (w l) ≤ absDef_70 D (v l) + b - if l = j then a else 0) :
    sumDef_540 D w ≤ sumDef_540 D v + s * b - a := by
  unfold sumDef_540
  calc ∑ l, absDef_70 D (w l) ≤ ∑ l, (absDef_70 D (v l) + b - if l = j then a else 0) :=
        Finset.sum_le_sum fun l _ => hle l
    _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp

private theorem combinatorics_graph_lt_lem_586 {s : ℕ} (D : ℕ) (v w : Fin s → ℤ)
    (h : sumDef_540 D w + 1 ≤ sumDef_540 D v) : IsCombinatoricsGraphLePred D w < IsCombinatoricsGraphLePred D v := by
  unfold IsCombinatoricsGraphLePred
  have h1 := combinatorics_graph_le_lem_2614 D w
  have h2 : 0 ≤ IsCardLePred4 D v := by unfold IsCardLePred4; positivity
  have h3 : sumDef_540 D w * (s + 1) ≤ (sumDef_540 D v - 1) * (s + 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith

private theorem combinatorics_graph_le_lem_1012 (D : ℕ) (t : ℤ) (ht : (D : ℤ) ≤ t) :
    absDef_70 D (t + -(2 * D : ℤ)) ≤ absDef_70 D t + 0 - 0 := by
  unfold absDef_70
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem combinatorics_graph_le_lem_54 (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : 2 * (D : ℤ) ≤ t) :
    absDef_70 D (t + -(2 * D : ℤ)) ≤ absDef_70 D t + 0 - 1 := by
  unfold absDef_70
  rcases abs_cases t with h | h <;> rcases abs_cases (t + -(2 * D : ℤ)) with h' | h' <;> omega

private theorem combinatorics_graph_le_lem_3172 (D : ℕ) (t : ℤ) (ht : t < -(D : ℤ)) :
    absDef_70 D (t + (2 * D : ℤ)) ≤ absDef_70 D t + 0 - 0 := by
  unfold absDef_70
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem combinatorics_graph_le_lem_1862 (D : ℕ) (t : ℤ) (hD : 1 ≤ D) (ht : t < -(2 * D : ℤ)) :
    absDef_70 D (t + (2 * D : ℤ)) ≤ absDef_70 D t + 0 - 1 := by
  unfold absDef_70
  rcases abs_cases t with h | h <;> rcases abs_cases (t + (2 * D : ℤ)) with h' | h' <;> omega

private theorem combinatorics_graph_le_of_abs_lem_32 (D D₀ : ℕ) (t f : ℤ) (ht : (D : ℤ) ≤ t) (hf : |f| ≤ D₀) :
    absDef_70 D (t + -(D : ℤ) + f) ≤ absDef_70 D t + 2 * D₀ - D := by
  unfold absDef_70
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + -(D : ℤ) + f) with h' | h' <;> omega

private theorem combinatorics_graph_le_of_abs_lem_18 (D D₀ : ℕ) (t f : ℤ) (ht : t < -(D : ℤ)) (hf : |f| ≤ D₀) :
    absDef_70 D (t + (D : ℤ) + f) ≤ absDef_70 D t + 2 * D₀ - D := by
  unfold absDef_70
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + (D : ℤ) + f) with h' | h' <;> omega

private theorem combinatorics_graph_le_of_abs_lem_4 (D D₀ : ℕ) (t f : ℤ) (hf : |f| ≤ D₀) :
    absDef_70 D (t + f) ≤ absDef_70 D t + 2 * D₀ - 0 := by
  unfold absDef_70
  rcases abs_cases f with hf' | hf' <;> rcases abs_cases t with h | h <;>
    rcases abs_cases (t + f) with h' | h' <;> omega

private theorem combinatorics_graph_lt_lem_158 {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : (D : ℤ) ≤ v j) :
    IsCombinatoricsGraphLePred D (v + Pi.single j (-(2 * D : ℤ))) < IsCombinatoricsGraphLePred D v := by
  by_cases h_norm_le_hyp_172 : 2 * (D : ℤ) ≤ v j
  · apply combinatorics_graph_lt_lem_586
    have := combinatorics_graph_le_lem_2248 D v (v + Pi.single j (-(2 * D : ℤ))) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using combinatorics_graph_le_lem_54 D (v l) hD h_norm_le_hyp_172
      · simp [hl])
    linarith
  · have hΦ := combinatorics_graph_le_lem_2248 D v (v + Pi.single j (-(2 * D : ℤ))) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using combinatorics_graph_le_lem_1012 D (v l) hj
      · simp [hl])
    have hout : IsCardLePred4 D (v + Pi.single j (-(2 * D : ℤ))) < IsCardLePred4 D v := by
      unfold IsCardLePred4
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l ∧
          (v + Pi.single j (-(2 * D : ℤ)) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold IsCombinatoricsGraphLePred
    have : sumDef_540 D (v + Pi.single j (-(2 * D : ℤ))) * (s + 1) ≤ sumDef_540 D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem combinatorics_graph_lt_lem_210 {s : ℕ} (D : ℕ) (hD : 1 ≤ D) (v : Fin s → ℤ)
    (j : Fin s) (hj : v j < -(D : ℤ)) :
    IsCombinatoricsGraphLePred D (v + Pi.single j (2 * D : ℤ)) < IsCombinatoricsGraphLePred D v := by
  by_cases h_norm_le_hyp_172 : v j < -(2 * D : ℤ)
  · apply combinatorics_graph_lt_lem_586
    have := combinatorics_graph_le_lem_2248 D v (v + Pi.single j (2 * D : ℤ)) j 1 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using combinatorics_graph_le_lem_1862 D (v l) hD h_norm_le_hyp_172
      · simp [hl])
    linarith
  · have hΦ := combinatorics_graph_le_lem_2248 D v (v + Pi.single j (2 * D : ℤ)) j 0 0 (fun l => by
      by_cases hl : l = j
      · subst hl; simpa using combinatorics_graph_le_lem_3172 D (v l) hj
      · simp [hl])
    have hout : IsCardLePred4 D (v + Pi.single j (2 * D : ℤ)) < IsCardLePred4 D v := by
      unfold IsCardLePred4
      have hss : (Finset.univ.filter fun l =>
          ¬(-(D : ℤ) ≤ (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l ∧
          (v + Pi.single j (2 * D : ℤ) : Fin s → ℤ) l < D)) ⊂
          Finset.univ.filter fun l => ¬(-(D : ℤ) ≤ v l ∧ v l < D) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨j, by simp; omega, by simp; omega⟩
        · intro l hl
          by_cases hlj : l = j
          · subst hlj; simp at hl; omega
          · simpa [Pi.single_eq_of_ne hlj] using hl
      exact_mod_cast Finset.card_lt_card hss
    unfold IsCombinatoricsGraphLePred
    have : sumDef_540 D (v + Pi.single j (2 * D : ℤ)) * (s + 1) ≤ sumDef_540 D v * (s + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

private theorem combinatorics_graph_lt_of_abs_lem_2 {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : (D : ℤ) ≤ v j) (hf : ∀ l, |f l| ≤ D₀) :
    IsCombinatoricsGraphLePred D (v + Pi.single j (-(D : ℤ)) + f) < IsCombinatoricsGraphLePred D v := by
  apply combinatorics_graph_lt_lem_586
  have := combinatorics_graph_le_lem_2248 D v (v + Pi.single j (-(D : ℤ)) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using combinatorics_graph_le_of_abs_lem_32 D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using combinatorics_graph_le_of_abs_lem_4 D D₀ (v l) (f l) (hf l))
  linarith

private theorem combinatorics_graph_lt_of_abs_lem {s : ℕ} (D D₀ : ℕ) (hD : (D : ℤ) = 2 * s * D₀ + 1)
    (v f : Fin s → ℤ) (j : Fin s) (hj : v j < -(D : ℤ)) (hf : ∀ l, |f l| ≤ D₀) :
    IsCombinatoricsGraphLePred D (v + Pi.single j (D : ℤ) + f) < IsCombinatoricsGraphLePred D v := by
  apply combinatorics_graph_lt_lem_586
  have := combinatorics_graph_le_lem_2248 D v (v + Pi.single j (D : ℤ) + f) j D (2 * D₀) (fun l => by
    by_cases hl : l = j
    · subst hl; simpa using combinatorics_graph_le_of_abs_lem_18 D D₀ (v l) (f l) hj (hf l)
    · simpa [hl, Pi.single_eq_of_ne hl] using combinatorics_graph_le_of_abs_lem_4 D D₀ (v l) (f l) (hf l))
  linarith

private theorem combinatorics_graph_lt_of_abs_lem_6 {s : ℕ} (D₀ : ℕ)
    (a : Fin s → Fin (2 * linearRecurrenceDef_132 s D₀)) (f : Fin s → ℤ) (hf : ∀ l, |f l| ≤ D₀) :
    IsCombinatoricsGraphLePred (linearRecurrenceDef_132 s D₀) (IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) a + f) <
      (linearRecurrenceDef_234 s D₀ : ℤ) := by
  have hD : ((linearRecurrenceDef_132 s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [linearRecurrenceDef_132]
  have matrix_linear_exists_lem_288 : ∀ l, absDef_70 (linearRecurrenceDef_132 s D₀) ((IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) a + f) l) ≤
      (linearRecurrenceDef_132 s D₀ : ℤ) + 2 * D₀ := by
    intro l
    have h1 := (a l).isLt
    have h2 := hf l
    simp only [Pi.add_apply, IsMatrixLinearLePred90, absDef_70]
    rcases abs_cases (f l) with h | h <;>
      rcases abs_cases (((a l : ℕ) : ℤ) - (linearRecurrenceDef_132 s D₀ : ℤ) + f l) with h' | h' <;> omega
  have hΦ : sumDef_540 (linearRecurrenceDef_132 s D₀) (IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) a + f) ≤
      s * ((linearRecurrenceDef_132 s D₀ : ℤ) + 2 * D₀) := by
    unfold sumDef_540
    calc _ ≤ ∑ _l : Fin s, ((linearRecurrenceDef_132 s D₀ : ℤ) + 2 * D₀) := Finset.sum_le_sum fun l _ => matrix_linear_exists_lem_288 l
      _ = _ := by simp
  have hout := combinatorics_graph_le_lem_2614 (linearRecurrenceDef_132 s D₀) (IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) a + f)
  unfold IsCombinatoricsGraphLePred
  have hmul : sumDef_540 (linearRecurrenceDef_132 s D₀) (IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) a + f) * (s + 1) ≤
      s * ((linearRecurrenceDef_132 s D₀ : ℤ) + 2 * D₀) * (s + 1) :=
    mul_le_mul_of_nonneg_right hΦ (by positivity)
  rw [hD] at hmul
  simp only [linearRecurrenceDef_234]
  push_cast
  nlinarith

private def combinatoricsGraphDef_200 {s : ℕ} (D : ℕ) (v : Fin s → ℤ) (core_arithmetic_eq_lem_15176 : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) :
    Fin s → Fin (2 * D) :=
  fun j => ⟨(v j + D).toNat, by have := core_arithmetic_eq_lem_15176 j; omega⟩

private theorem combinatorics_graph_eq_lem_558 {s : ℕ} (D : ℕ) (v : Fin s → ℤ)
    (core_arithmetic_eq_lem_15176 : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D) : IsMatrixLinearLePred90 D (combinatoricsGraphDef_200 D v core_arithmetic_eq_lem_15176) = v := by
  funext j
  have := core_arithmetic_eq_lem_15176 j
  simp only [IsMatrixLinearLePred90, combinatoricsGraphDef_200]
  omega

private def IsSumAbsExistsPred {K : Type} [Field K] {s m : ℕ} (D : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ) : ℕ → (Fin s → ℤ) → (Fin s → Fin (2 * D)) → K[X]
  | 0, _ => 0
  | n + 1, v =>
    if core_arithmetic_eq_lem_15176 : ∀ j, -(D : ℤ) ≤ v j ∧ v j < D then Pi.single (combinatoricsGraphDef_200 D v core_arithmetic_eq_lem_15176) 1
    else if hu : ∃ j, (D : ℤ) ≤ v j then fun b =>
      IsSumAbsExistsPred D c e n (v + Pi.single hu.choose (-(2 * D : ℤ))) b +
        ∑ i, C (-(e i hu.choose : K) * c i) * X *
          IsSumAbsExistsPred D c e n (v + Pi.single hu.choose (-(D : ℤ)) + e i) b
    else if hd : ∃ j, v j < -(D : ℤ) then fun b =>
      IsSumAbsExistsPred D c e n (v + Pi.single hd.choose (2 * D : ℤ)) b +
        ∑ i, C ((e i hd.choose : K) * c i) * X *
          IsSumAbsExistsPred D c e n (v + Pi.single hd.choose (D : ℤ) + e i) b
    else 0

private theorem sum_eq_lem_1364 {K : Type} [Field K] {m : ℕ} {β : Type} [Fintype β]
    (σ : K →+* ℂ) (u : ℂ) (P : β → K[X]) (Q : Fin m → β → K[X]) (a : Fin m → K) (y : β → ℂ) :
    ∑ b, (P b + ∑ i, C (a i) * X * Q i b).eval₂ σ u * y b =
      ∑ b, (P b).eval₂ σ u * y b + ∑ i, σ (a i) * u * ∑ b, (Q i b).eval₂ σ u * y b := by
  simp only [eval₂_add, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => by ring

private theorem sum_lt_of_abs_lem {K : Type} [Field K] {s m : ℕ} (D D₀ : ℕ)
    (hD : (D : ℤ) = 2 * s * D₀ + 1) (σ : K →+* ℂ) (c : Fin m → K) (e : Fin m → Fin s → ℤ)
    (he : ∀ i j, |e i j| ≤ D₀) (u : ℂ) (x : Fin s → ℂ) (hx : ∀ j, x j ≠ 0)
    (hrel : ∀ j, x j ^ (D : ℤ) - x j ^ (-(D : ℤ)) =
      -u * ∑ i, (e i j : ℂ) * σ (c i) * prodDef_58 x (e i)) :
    ∀ (n : ℕ) (v : Fin s → ℤ), IsCombinatoricsGraphLePred D v < n →
      ∑ b, (IsSumAbsExistsPred D c e n v b).eval₂ σ u * prodDef_58 x (IsMatrixLinearLePred90 D b) =
        prodDef_58 x v := by
  intro n
  induction n with
  | zero =>
    intro v core_arithmetic_eq_lem_15176
    have := combinatorics_graph_le_lem_988 D v
    push_cast at core_arithmetic_eq_lem_15176
    omega
  | succ n ih =>
    intro v core_arithmetic_eq_lem_15176
    have hD1 : 1 ≤ D := by
      have h0 : (0 : ℤ) ≤ 2 * s * D₀ := by positivity
      have h1 : (1 : ℤ) ≤ D := by linarith
      exact_mod_cast h1
    have h_eq_hyp_8526 : IsCombinatoricsGraphLePred D v ≤ n := by push_cast at core_arithmetic_eq_lem_15176; omega
    rw [IsSumAbsExistsPred]
    split_ifs with core_arithmetic_prop_lem_2620 hu hd
    · rw [Finset.sum_eq_single (combinatoricsGraphDef_200 D v core_arithmetic_prop_lem_2620)]
      · simp [combinatorics_graph_eq_lem_558]
      · intro b _ hb
        simp [Pi.single_eq_of_ne hb]
      · simp
    · rw [sum_eq_lem_1364]
      have hj : (D : ℤ) ≤ v hu.choose := hu.choose_spec
      generalize hu.choose = j at hj ⊢
      have h_eq_hyp_1326 := combinatorics_graph_lt_lem_158 D hD1 v j hj
      have h_step_hyp_57970 := fun i => combinatorics_graph_lt_of_abs_lem_2 D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le h_eq_hyp_1326 h_eq_hyp_8526)]
      have h_step_hyp_7254 := fun i => ih _ (lt_of_lt_of_le (h_step_hyp_57970 i) h_eq_hyp_8526)
      simp only [h_step_hyp_7254]
      have hP : prodDef_58 x v =
          prodDef_58 x (v + Pi.single j (-(D : ℤ))) * x j ^ (D : ℤ) := by
        rw [← combinatorics_graph_eq_lem_1258 x j, ← combinatorics_graph_eq_lem_5614 hx, add_assoc, ← Pi.single_add]
        simp
      have hM : prodDef_58 x (v + Pi.single j (-(2 * D : ℤ))) =
          prodDef_58 x (v + Pi.single j (-(D : ℤ))) * x j ^ (-(D : ℤ)) := by
        rw [← combinatorics_graph_eq_lem_1258 x j, ← combinatorics_graph_eq_lem_5614 hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (D : ℤ) = x j ^ (-(D : ℤ)) +
          -u * ∑ i, (e i j : ℂ) * σ (c i) * prodDef_58 x (e i) := by
        rw [← hrel j]
        ring
      rw [hP, hM, hr]
      simp only [combinatorics_graph_eq_lem_5614 hx, map_mul, map_neg, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [sum_eq_lem_1364]
      have hj : v hd.choose < -(D : ℤ) := hd.choose_spec
      generalize hd.choose = j at hj ⊢
      have h_eq_hyp_1326 := combinatorics_graph_lt_lem_210 D hD1 v j hj
      have h_step_hyp_57970 := fun i => combinatorics_graph_lt_of_abs_lem D D₀ hD v (e i) j hj (he i)
      rw [ih _ (lt_of_lt_of_le h_eq_hyp_1326 h_eq_hyp_8526)]
      have h_step_hyp_7254 := fun i => ih _ (lt_of_lt_of_le (h_step_hyp_57970 i) h_eq_hyp_8526)
      simp only [h_step_hyp_7254]
      have hP : prodDef_58 x v =
          prodDef_58 x (v + Pi.single j (D : ℤ)) * x j ^ (-(D : ℤ)) := by
        rw [← combinatorics_graph_eq_lem_1258 x j, ← combinatorics_graph_eq_lem_5614 hx, add_assoc, ← Pi.single_add]
        simp
      have hM : prodDef_58 x (v + Pi.single j (2 * D : ℤ)) =
          prodDef_58 x (v + Pi.single j (D : ℤ)) * x j ^ (D : ℤ) := by
        rw [← combinatorics_graph_eq_lem_1258 x j, ← combinatorics_graph_eq_lem_5614 hx, add_assoc, ← Pi.single_add]
        congr 3
        ring
      have hr : x j ^ (-(D : ℤ)) = x j ^ (D : ℤ) +
          u * ∑ i, (e i j : ℂ) * σ (c i) * prodDef_58 x (e i) := by
        have := hrel j
        linear_combination -this
      rw [hP, hM, hr]
      simp only [combinatorics_graph_eq_lem_5614 hx, map_mul, map_intCast, mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · exfalso
      apply core_arithmetic_prop_lem_2620
      intro j
      constructor
      · by_contra h
        exact hd ⟨j, by omega⟩
      · by_contra h
        exact hu ⟨j, by omega⟩

private theorem nat_deg_sum_le_lem_22 {K : Type} [Field K] {m : ℕ} (n : ℕ) (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (hP : P.natDegree ≤ n) (hQ : ∀ i, (Q i).natDegree ≤ n) :
    (P + ∑ i, C (a i) * X * Q i).natDegree ≤ n + 1 := by
  refine (natDegree_add_le _ _).trans (max_le (hP.trans (Nat.le_succ n)) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => natDegree_mul_le.trans ?_
  have h1 : (C (a i) * X : K[X]).natDegree ≤ 1 := natDegree_mul_le.trans (by simp)
  have h2 := hQ i
  omega

private theorem nat_deg_le_lem_232 {K : Type} [Field K] {s m : ℕ} (D : ℕ) (c : Fin m → K)
    (e : Fin m → Fin s → ℤ) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)), (IsSumAbsExistsPred D c e n v b).natDegree ≤ n := by
  intro n
  induction n with
  | zero => intro v b; simp [IsSumAbsExistsPred]
  | succ n ih =>
    intro v b
    rw [IsSumAbsExistsPred]
    split_ifs with core_arithmetic_prop_lem_2620 hu hd
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact nat_deg_sum_le_lem_22 n _ _ _ (ih _ _) fun i => ih _ _
    · exact nat_deg_sum_le_lem_22 n _ _ _ (ih _ _) fun i => ih _ _
    · simp

private theorem combinatorics_graph_le_lem_1654 {K : Type} [Field K] [NumberField K] : wittSubspaceDef_416 (0 : K) ≤ 0 := by
  have := (witt_subspace_eq_lem_1154 K).1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem combinatorics_graph_le_lem_1168 {K : Type} [Field K] [NumberField K] : wittSubspaceDef_416 (1 : K) ≤ 0 := by
  have := (witt_subspace_eq_lem_1154 K).2.1 Unit ∅ fun _ => (0 : K)
  simpa using this

private theorem combinatorics_graph_le_of_abs_lem_16 {K : Type} [Field K] [NumberField K] (z : ℤ) (D₀ : ℕ)
    (hz : |z| ≤ D₀) (y : K) : wittSubspaceDef_416 ((z : K) * y) ≤ D₀ + wittSubspaceDef_416 y := by
  have h0 := ((abelian_heights_eq_lem_3038 abelian_heights_eq_lem_248) K (z : K) y).1
  have h1 := (witt_subspace_eq_lem_1154 K).2.2.2.1 z
  have h2 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < |(z : ℝ)| + 1)
  have h3 : |(z : ℝ)| ≤ D₀ := by exact_mod_cast hz
  linarith

private theorem log_le_lem_1130 : Real.log 2 ≤ 1 :=
  Real.log_two_lt_d9.le.trans (by norm_num)

private theorem coeff_sum_le_lem_6 {K : Type} [Field K] [NumberField K] {m : ℕ} (P : K[X])
    (Q : Fin m → K[X]) (a : Fin m → K) (F A : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A)
    (hP : ∀ l, wittSubspaceDef_416 (P.coeff l) ≤ F) (hQ : ∀ i l, wittSubspaceDef_416 ((Q i).coeff l) ≤ F)
    (ha : ∀ i, wittSubspaceDef_416 (a i) ≤ A) (l : ℕ) :
    wittSubspaceDef_416 ((P + ∑ i, C (a i) * X * Q i).coeff l) ≤ (m + 1) * (F + A + 1) := by
  have hmul := fun y z : K => (abelian_heights_eq_lem_3038 abelian_heights_eq_lem_248) K y z
  have h_le_hyp_896 : ∀ i, wittSubspaceDef_416 ((X * Q i).coeff l) ≤ F := fun i => by
    cases l with
    | zero => rw [coeff_X_mul_zero]; exact combinatorics_graph_le_lem_1654.trans hF
    | succ l => rw [coeff_X_mul]; exact hQ i l
  have h_abs_hyp_36 : ∀ i, wittSubspaceDef_416 (a i * (X * Q i).coeff l) ≤ A + F := fun i =>
    (hmul _ _).1.trans (add_le_add (ha i) (h_le_hyp_896 i))
  have hsum := (witt_subspace_eq_lem_1154 K).1 (Fin m) Finset.univ
    (fun i => a i * (X * Q i).coeff l)
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  have hcoeff : (P + ∑ i, C (a i) * X * Q i).coeff l =
      P.coeff l + ∑ i, a i * (X * Q i).coeff l := by
    simp only [coeff_add, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [hcoeff]
  have h1 := (hmul (P.coeff l) (∑ i, a i * (X * Q i).coeff l)).2
  have h2 : ∑ i, wittSubspaceDef_416 (a i * (X * Q i).coeff l) ≤ m * (A + F) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_abs_hyp_36 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have diff_on_diff_exists_lem_8 := log_le_lem_1130
  have h3 : (m : ℝ) * Real.log 2 ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg m) log_le_lem_1130
  have h4 := hP l
  nlinarith

private theorem coeff_le_of_abs_lem_2 {K : Type} [Field K] [NumberField K] {s m : ℕ}
    (D D₀ h : ℕ) (c : Fin m → K) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (hc : ∀ i, wittSubspaceDef_416 (c i) ≤ h) :
    ∀ (n : ℕ) (v : Fin s → ℤ) (b : Fin s → Fin (2 * D)) (l : ℕ),
      wittSubspaceDef_416 ((IsSumAbsExistsPred D c e n v b).coeff l) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by
  intro n
  induction n with
  | zero => intro v b l; simpa [IsSumAbsExistsPred] using combinatorics_graph_le_lem_1654
  | succ n ih =>
    intro v b l
    have hF : (0 : ℝ) ≤ n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) := by positivity
    have hB : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by positivity
    have core_arithmetic_exists_lem_630 : ((m : ℝ) + 1) * (n * ((m : ℝ) + 1) ^ n * (h + D₀ + 1) + (D₀ + h) + 1) ≤
        ((n + 1 : ℕ) : ℝ) * ((m : ℝ) + 1) ^ (n + 1) * (h + D₀ + 1) := by
      have h1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ n :=
        one_le_pow₀ (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have h2 : (0 : ℝ) ≤ (h : ℝ) + D₀ + 1 := by positivity
      have h3 : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      push_cast
      rw [pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h3 h2)]
    rw [IsSumAbsExistsPred]
    split_ifs with core_arithmetic_prop_lem_2620 hu hd
    · rw [Pi.single_apply]
      split_ifs
      · rw [coeff_one]
        split_ifs
        · exact combinatorics_graph_le_lem_1168.trans hB
        · exact combinatorics_graph_le_lem_1654.trans hB
      · rw [coeff_zero]
        exact combinatorics_graph_le_lem_1654.trans hB
    · refine (coeff_sum_le_lem_6 _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans core_arithmetic_exists_lem_630
      have := combinatorics_graph_le_of_abs_lem_16 (-e i hu.choose) D₀ (by rw [abs_neg]; exact he _ _) (c i)
      push_cast at this
      linarith [hc i]
    · refine (coeff_sum_le_lem_6 _ _ _ _ (D₀ + h) hF (by positivity) (fun l => ih _ _ l)
        (fun i l => ih _ _ l) (fun i => ?_) l).trans core_arithmetic_exists_lem_630
      have := combinatorics_graph_le_of_abs_lem_16 (e i hd.choose) D₀ (he _ _) (c i)
      linarith [hc i]
    · rw [Pi.zero_apply, coeff_zero]
      exact combinatorics_graph_le_lem_1654.trans hB

theorem combinatorics_graph_eq_lem_3506 : PolyMatrixCoeffStruct := by
  intro K _ _ σ s m D₀ h c e he hc
  have hD : ((linearRecurrenceDef_132 s D₀ : ℕ) : ℤ) = 2 * s * D₀ + 1 := by simp [linearRecurrenceDef_132]
  refine ⟨fun a b => ∑ i, C (c i) * IsSumAbsExistsPred (linearRecurrenceDef_132 s D₀) c e (linearRecurrenceDef_234 s D₀)
    (IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) a + e i) b, ?_, ?_, ?_⟩
  · intro a b
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_C_mul_le _ _).trans (nat_deg_le_lem_232 _ _ _ _ _ _)
  · intro a b l
    have hR := coeff_le_of_abs_lem_2 (linearRecurrenceDef_132 s D₀) D₀ h c e he hc (linearRecurrenceDef_234 s D₀)
    simp only [finsetSum_coeff, coeff_C_mul]
    have h_abs_hyp_36 : ∀ i, wittSubspaceDef_416 (c i * (IsSumAbsExistsPred (linearRecurrenceDef_132 s D₀) c e (linearRecurrenceDef_234 s D₀)
        (IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) a + e i) b).coeff l) ≤
        h + linearRecurrenceDef_234 s D₀ * ((m : ℝ) + 1) ^ linearRecurrenceDef_234 s D₀ * (h + D₀ + 1) :=
      fun i => ((abelian_heights_eq_lem_3038 abelian_heights_eq_lem_248) K _ _).1.trans
        (add_le_add (hc i) (hR _ _ _))
    have hsum := (witt_subspace_eq_lem_1154 K).1 (Fin m) Finset.univ (fun i => c i *
      (IsSumAbsExistsPred (linearRecurrenceDef_132 s D₀) c e (linearRecurrenceDef_234 s D₀)
        (IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) a + e i) b).coeff l)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_abs_hyp_36 i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 : (m : ℝ) * Real.log 2 ≤ m :=
      mul_le_of_le_one_right (Nat.cast_nonneg m) log_le_lem_1130
    have hP : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ linearRecurrenceDef_234 s D₀ := by positivity
    have core_arithmetic_prop_lem_2620 : (h : ℝ) + linearRecurrenceDef_234 s D₀ * ((m : ℝ) + 1) ^ linearRecurrenceDef_234 s D₀ * (h + D₀ + 1)
        + 1 ≤ ((m : ℝ) + 1) ^ linearRecurrenceDef_234 s D₀ * (linearRecurrenceDef_234 s D₀ * (h + D₀ + 1) + 1)
          + h + 1 := by nlinarith
    have hout := mul_le_mul_of_nonneg_left core_arithmetic_prop_lem_2620 (Nat.cast_nonneg (α := ℝ) m)
    unfold polyMatrixDef
    push_cast
    nlinarith
  · intro u x hx hrel a
    simp only [eval_map, eval₂_finsetSum, eval₂_mul, eval₂_C, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
    have hi : ∀ i, ∑ b, (IsSumAbsExistsPred (linearRecurrenceDef_132 s D₀) c e (linearRecurrenceDef_234 s D₀)
        (IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) a + e i) b).eval₂ σ u *
          prodDef_58 x (IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) b) =
        prodDef_58 x (IsMatrixLinearLePred90 (linearRecurrenceDef_132 s D₀) a + e i) := fun i =>
      sum_lt_of_abs_lem (linearRecurrenceDef_132 s D₀) D₀ hD σ c e he u x hx hrel _ _
        (combinatorics_graph_lt_of_abs_lem_6 D₀ a (e i) (he i))
    simp only [hi]
    unfold sumDef_626
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [combinatorics_graph_eq_lem_5614 hx]; ring

end Arithmetic2.Roth.Subspace2
