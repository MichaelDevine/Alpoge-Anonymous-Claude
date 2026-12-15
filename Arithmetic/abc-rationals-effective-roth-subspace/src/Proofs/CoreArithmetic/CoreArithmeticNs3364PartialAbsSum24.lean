import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart20
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticLePart18

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2
open Arithmetic2.G (WittSubspaceNs122)

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : CombinatoricsGraphNs514 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

section Partial
variable (K dep)

private def absSumDef_24 (u : ℤ) (c : WittSubspaceNs122 dep → ℕ) (v : CoreArithmeticStruct32 K dep → ℤ) :
    CoreArithmeticStruct32 K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ c x.1 then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (IsConvexMeasureEqZeroPred14 K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

private def coreArithmeticDef_762 (u : ℤ) (β : WittSubspaceNs122 dep) (i : ℕ) (v : CoreArithmeticStruct32 K dep → ℤ) :
    CoreArithmeticStruct32 K dep → ℤ :=
  Function.update v (IsConvexMeasureEqZeroPred14 K dep β (i + 1)) (v (IsConvexMeasureEqZeroPred14 K dep β (i + 1)) + u * v (IsConvexMeasureEqZeroPred14 K dep β i))

variable {K dep}

omit [Fintype ι] [DecidableEq ι] in
private theorem abs_eq_lem_226 (u : ℤ) : absSumDef_24 K dep u 0 = id := by
  funext v x
  cases x <;> simp [absSumDef_24]

omit [Fintype ι] [DecidableEq ι] in
private theorem core_arithmetic_eq_lem_10004 (u : ℤ) :
    absSumDef_24 K dep u (fun β => absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) = IsConvexMeasureLePred18 K dep τ u := by
  funext v x
  cases x <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem core_arithmetic_eq_lem_24540 (β : WittSubspaceNs122 dep) {i : ℕ} (h : i < K.Q ^ 13 + 1) :
    IsConvexMeasureEqZeroPred14 K dep β (i + 1) = .inl (β, ⟨i, h⟩) :=
  core_arithmetic_le_lem_5084 (β, ⟨i, h⟩)

omit [Fintype ι] [DecidableEq ι] in
private theorem sum_mem_lem_268 (u : ℤ) (c : WittSubspaceNs122 dep → ℕ) (v : CoreArithmeticStruct32 K dep → ℤ)
    (β : WittSubspaceNs122 dep) {i : ℕ} (hi : i ≤ c β) (hQ : i ≤ K.Q ^ 13 + 1) :
    absSumDef_24 K dep u c v (IsConvexMeasureEqZeroPred14 K dep β i) =
      ∑ k ∈ Finset.range (i + 1), u ^ (i - k) * v (IsConvexMeasureEqZeroPred14 K dep β k) := by
  cases i with
  | zero => simp [absSumDef_24, IsConvexMeasureEqZeroPred14]
  | succ j =>
    rw [core_arithmetic_eq_lem_24540 β (by omega)]
    simp [absSumDef_24, hi]

omit [Fintype ι] in
private theorem core_arithmetic_eq_lem_24956 (u : ℤ) (c : WittSubspaceNs122 dep → ℕ) (β : WittSubspaceNs122 dep)
    (hc : c β < K.Q ^ 13 + 1) :
    absSumDef_24 K dep u (c + Pi.single β 1) =
      coreArithmeticDef_762 K dep u β (c β) ∘ absSumDef_24 K dep u c := by
  funext v x
  have hr := core_arithmetic_eq_lem_24540 (K := K) β hc
  simp only [Function.comp_apply, coreArithmeticDef_762]
  by_cases hx : x = IsConvexMeasureEqZeroPred14 K dep β (c β + 1)
  · subst hx
    rw [Function.update_self, sum_mem_lem_268 u c v β le_rfl hc.le, hr]
    simp only [absSumDef_24, Pi.add_apply, Pi.single_eq_same, le_refl, ↓reduceIte,
      show ¬ (c β + 1 ≤ c β) by omega]
    rw [Finset.sum_range_succ, Finset.mul_sum, add_comm, Nat.sub_self, pow_zero, one_mul, ← hr]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show c β + 1 - k = c β - k + 1 by have := Finset.mem_range.mp hk; omega, pow_succ']
    ring
  · rw [Function.update_of_ne hx]
    rcases x with ⟨β', i'⟩ | x
    · have h_diff_on_diff_eventually_hyp : (i' : ℕ) + 1 ≤ (c + Pi.single β 1 : WittSubspaceNs122 dep → ℕ) β' ↔ (i' : ℕ) + 1 ≤ c β' := by
        by_cases hb : β' = β
        · subst hb
          have coeff_ne_zero_of_val_lem : (i' : ℕ) ≠ c β' := by
            intro he
            apply hx
            rw [hr]
            congr
            exact Fin.ext he
          simp only [Pi.add_apply, Pi.single_eq_same]
          omega
        · simp [hb]
      simp only [absSumDef_24, h_diff_on_diff_eventually_hyp]
    · rfl

private theorem sum_le_of_prime_lem_30 (hs : CardStruct94 K dep τ) {q : Nat.Primes}
    {Z : CoreArithmeticStruct32 K dep → convexMeasureDef_228} {pt : A.X q} {u : ℤ} {p δ : ℝ} (IsConvexMeasureExistsPred82 : ∀ α, Loc (Z α))
    (core_arithmetic_exists_lem_630 : ∀ (β : WittSubspaceNs122 dep) (i : ℕ), i + 1 ≤ absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) →
      CoreArithmeticNs650 Z pt (coreArithmeticDef_762 K dep u β i) p δ) (N : ℕ) :
    ∀ c : WittSubspaceNs122 dep → ℕ, (∀ β, c β ≤ absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) → ∑ β, c β = N →
      CoreArithmeticNs650 Z pt (absSumDef_24 K dep u c) (N * p) (N * δ) := by
  induction N with
  | zero =>
    intro c _ hsum
    obtain rfl : c = 0 := funext fun β => Finset.sum_eq_zero_iff.mp hsum β (Finset.mem_univ β)
    simpa [abs_eq_lem_226] using core_arithmetic_le_lem_3968
  | succ N ih =>
    intro c hle hsum
    obtain ⟨β, hβ⟩ : ∃ β, c β ≠ 0 := by
      by_contra! core_arithmetic_eq_lem_7230
      simp [core_arithmetic_eq_lem_7230] at hsum
    set c₀ := Function.update c β (c β - 1)
    have hsplit : c = c₀ + Pi.single β 1 := by
      funext β'
      by_cases hb : β' = β
      · subst hb; simp [c₀]; omega
      · simp [c₀, hb]
    have h_sum_hyp_138 : ∑ β', c₀ β' = N := by
      rw [hsplit] at hsum
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single'] using hsum
    have h_le_hyp_92 : ∀ β', c₀ β' ≤ absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β') := by
      intro β'
      by_cases hb : β' = β
      · subst hb; simpa [c₀] using (Nat.sub_le _ _).trans (hle β')
      · simpa [c₀, hb] using hle β'
    have htop : c₀ β + 1 ≤ absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) := by
      have := hle β
      simp only [c₀, Function.update_self]
      omega
    have hQ : c₀ β < K.Q ^ 13 + 1 := by
      have := (core_arithmetic_le_lem_4324 hs (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2.1
      omega
    have h_cont_hyp_126 := (ih c₀ h_le_hyp_92 h_sum_hyp_138).comp IsConvexMeasureExistsPred82 (core_arithmetic_exists_lem_630 β (c₀ β) htop)
    rw [← core_arithmetic_eq_lem_24956 u c₀ β hQ, ← hsplit] at h_cont_hyp_126
    rwa [Nat.cast_succ, add_one_mul, add_one_mul]

end Partial

theorem core_arithmetic_prop_of_prime_lem_72 (h : K.CombinatoricsGraphNs1010) (hs : CardStruct94 K dep τ) {q : Nat.Primes}
    {Z : CoreArithmeticStruct32 K dep → convexMeasureDef_228} {pt : A.X q} {u : ℤ} {p δ : ℝ} (IsConvexMeasureExistsPred82 : ∀ α, Loc (Z α))
    (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (core_arithmetic_exists_lem_630 : ∀ (β : WittSubspaceNs122 dep) (i : ℕ), i + 1 ≤ absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) → CoreArithmeticNs650 Z pt
      (fun v => Function.update v (IsConvexMeasureEqZeroPred14 K dep β (i + 1))
        (v (IsConvexMeasureEqZeroPred14 K dep β (i + 1)) + u * v (IsConvexMeasureEqZeroPred14 K dep β i))) p δ) :
    CoreArithmeticNs650 Z pt (IsConvexMeasureLePred18 K dep τ u) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ) := by
  have hN : ∑ β : WittSubspaceNs122 dep, absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) ≤ K.Q ^ 15 :=
    calc ∑ β : WittSubspaceNs122 dep, absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) ≤ ∑ _β : WittSubspaceNs122 dep, (K.Q ^ 13 + 1) :=
          Finset.sum_le_sum fun β _ => (core_arithmetic_le_lem_4324 hs _).2.1
      _ = Fintype.card (CoreArithmeticStruct266 K dep) := by simp [Fintype.card_prod]
      _ ≤ K.Q ^ 15 := (card_le_lem_654 h hs).2.1
  have hN' : ((∑ β : WittSubspaceNs122 dep, absDef_128 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    exact_mod_cast hN
  have h_cont_hyp_126 := sum_le_of_prime_lem_30 hs IsConvexMeasureExistsPred82 core_arithmetic_exists_lem_630 _ _ (fun _ => le_rfl) rfl
  rw [core_arithmetic_eq_lem_10004] at h_cont_hyp_126
  exact h_cont_hyp_126.mono (mul_le_mul_of_nonneg_right hN' hp) (mul_le_mul_of_nonneg_right hN' hδ)

end ExplicitBounds.CoreArithmeticNs3364
