import Proofs.TensorLiouville.MatrixLinearNs796LinePolynomialRings562
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
open Matrix Complex MatrixLinearNs2372 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
open Height
variable {g r M : ℕ}

theorem prod_eq_of_sum_lem_36 {ι : Type} [Fintype ι] (a : ι → ℂ) (e : ι → ℤ) (h : ∑ o, e o = 0) {n : ℂ} (hn : n ≠ 0) :
    ∏ o, (a o / n) ^ e o = ∏ o, a o ^ e o := by
  classical
  have : ∀ t : Finset ι, ∏ o ∈ t, n ^ e o = n ^ ∑ o ∈ t, e o := fun t => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hn, ih]
  simp only [div_zpow, Finset.prod_div_distrib, this, h, zpow_zero, div_one]
def absSumDef_22 {k : AlgClosureLoc10} [NumberField k] (x : k) : ℝ := logHeight₁ x / Module.finrank ℚ k
section
variable {k : AlgClosureLoc10} [NumberField k]
theorem log_height_le_lem_46 (x : k) : 0 ≤ absSumDef_22 x := div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem artin_galois_eq_lem_4484 (h0 : CardStruct) {k' : AlgClosureLoc10} [NumberField k'] {x : k} {x' : k'} (e : (x : ℂ) = x') : absSumDef_22 x = absSumDef_22 x' := by
  have a := log_height_finrank_eq_lem_70 h0 k x 1 one_ne_zero
  have b := log_height_finrank_eq_lem_70 h0 k' x' 1 one_ne_zero
  rw [div_one] at a b
  have c : (fun i => ((![x, 1] i : k) : ℂ)) = fun i => ((![x', 1] i : k') : ℂ) := funext (Fin.forall_fin_two.2 ⟨e, rfl⟩)
  exact a.symm.trans ((congrArg absDef_560 c).trans b)
theorem finrank_lt_lem_86 {κ : Type} [Fintype κ] (y : κ → k) : ht y = ∑ i, absSumDef_22 (y i) := Finset.sum_div _ _ _
theorem artin_galois_le_lem_400 {κ : Type} [Fintype κ] (y : κ → k) (i : κ) : absSumDef_22 (y i) ≤ ht y :=
  (Finset.single_le_sum (fun i _ => log_height_le_lem_46 (y i)) (Finset.mem_univ i)).trans (finrank_lt_lem_86 y).ge
theorem log_height_sum_prod_le_lem_4 (x : k) (n : ℤ) : absSumDef_22 (x ^ n) = n.natAbs * absSumDef_22 x := by rw [absSumDef_22, logHeight₁_zpow, mul_div_assoc, absSumDef_22]
theorem poly_log_height_abs_ne_zero_lem {ι : Type} [Fintype ι] (x : ι → k) : absSumDef_22 (∏ i, x i) ≤ ∑ i, absSumDef_22 (x i) :=
  (div_le_div_of_nonneg_right (logHeight₁_prod_le _ _) (Nat.cast_nonneg _)).trans (Finset.sum_div _ _ _).le
theorem log_height_le_lem_54 (a b c d : k) : absSumDef_22 (a * b / (c * d)) ≤ absSumDef_22 a + absSumDef_22 b + (absSumDef_22 c + absSumDef_22 d) := by
  simp only [absSumDef_22, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [div_eq_mul_inv]
  exact (logHeight₁_mul_le _ _).trans (add_le_add (logHeight₁_mul_le _ _)
    ((logHeight₁_inv _).le.trans (logHeight₁_mul_le _ _)))
theorem sum_exists_lem_144 (h0 : CardStruct) {X : Type} [Fintype X] {T : ArtinGaloisNs1088 (g + r)} {c₀ : complexAnalyticDef_96 r → MatrixLinearNs1568 g M} {e : X → complexAnalyticDef_96 r → ℤ} {k' : AlgClosureLoc10}
    [NumberField k'] {y : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M → k'} (hy : ∀ i, (y i : ℂ) = IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M T) i)
    (ne : ∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) (he : ∀ χ, ∑ o, e χ o = 0) (z : tensorLiouvilleDef_74 g r M ⊕ X → k) (hz : ∀ j, (z j : ℂ) = mvpolyPolySuppDef_90 c₀ e T j) :
    (∀ j, absSumDef_22 (z j) ≤ (1 + ∑ χ, ∑ o, ((e χ o).natAbs : ℝ)) * ht y) ∧
    ((∀ o, OptimalSubvarieties.co M T (o, c₀ o) = OptimalSubvarieties.co M T (none, c₀ none) ∨ ∃ χ, e χ o ≠ 0 ∧
      ∀ o' ≠ o, e χ o' = 0 ∨ OptimalSubvarieties.co M T (o', c₀ o') = OptimalSubvarieties.co M T (none, c₀ none)) →
      ht y ≤ Fintype.card (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) * (4 * ht z)) := by
  have a1 : ∀ p, absSumDef_22 (z (.inl p)) = absSumDef_22 (y (p, p.1, c₀ p.1)) := fun p => artin_galois_eq_lem_4484 h0 (by rw [hz, hy]; rfl)
  have a2 : ∀ χ, absSumDef_22 (z (.inr χ)) = absSumDef_22 (∏ o, y ((o, c₀ o), none, c₀ none) ^ e χ o) := fun χ => artin_galois_eq_lem_4484 h0 (by
    rw [hz]
    change ∏ o, OptimalSubvarieties.co M T (o, c₀ o) ^ e χ o = algebraMap k' ℂ _
    rw [← prod_eq_of_sum_lem_36 (fun o => OptimalSubvarieties.co M T (o, c₀ o)) (e χ) (he χ) (ne none), map_prod]
    exact Finset.prod_congr rfl fun o _ => by rw [map_zpow₀, IntermediateField.algebraMap_apply, hy]; rfl)
  have sumDef_200 : 0 ≤ ht y := (Finset.sum_nonneg fun i _ => log_height_le_lem_46 (y i)).trans (finrank_lt_lem_86 y).ge
  have s0 : ∀ χ, 0 ≤ ∑ o, ((e χ o).natAbs : ℝ) := fun χ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨?_, fun h => ?_⟩
  · rintro (p | χ)
    · exact ((a1 p).le.trans (artin_galois_le_lem_400 y _)).trans
        (le_mul_of_one_le_left sumDef_200 (le_add_of_nonneg_right (Finset.sum_nonneg fun χ _ => s0 χ)))
    · refine (a2 χ).le.trans ((poly_log_height_abs_ne_zero_lem _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le
        zero_le_one (Finset.single_le_sum (fun χ _ => s0 χ) (Finset.mem_univ χ))) sumDef_200)))
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun o _ => (log_height_sum_prod_le_lem_4 _ _).le.trans (mul_le_mul_of_nonneg_left (artin_galois_le_lem_400 y _) (Nat.cast_nonneg _))
  have one : ∀ o, OptimalSubvarieties.co M T (o, c₀ o) = OptimalSubvarieties.co M T (none, c₀ none) → y ((o, c₀ o), none, c₀ none) = 1 := fun o h =>
    Subtype.ext (by
      rw [hy]
      change OptimalSubvarieties.co M T (o, c₀ o) / OptimalSubvarieties.co M T (none, c₀ none) = 1
      rw [h, div_self (ne none)])
  have a3 : ∀ o, absSumDef_22 (y ((o, c₀ o), none, c₀ none)) ≤ ht z := fun o => by
    obtain h | ⟨χ, h1, h2⟩ := h o
    · rw [one o h, absSumDef_22, logHeight₁_one, zero_div]
      exact (log_height_le_lem_46 _).trans (artin_galois_le_lem_400 z (.inl (o, c₀ o)))
    · refine le_trans ?_ (artin_galois_le_lem_400 z (.inr χ))
      rw [a2, Finset.prod_eq_single o (fun o' _ ho => ?_) (by simp), log_height_sum_prod_le_lem_4]
      · exact le_mul_of_one_le_left (log_height_le_lem_46 _) (Nat.one_le_cast.2 (Int.natAbs_pos.2 h1))
      · rcases h2 o' ho with h | h
        · rw [h, zpow_zero]
        · rw [one o' h, _root_.one_zpow]
  rw [finrank_lt_lem_86, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun ⟨p, q⟩ _ => ?_
  have e : y (p, q) = y (p, p.1, c₀ p.1) * y ((p.1, c₀ p.1), none, c₀ none) /
      (y (q, q.1, c₀ q.1) * y ((q.1, c₀ q.1), none, c₀ none)) := (algebraMap k' ℂ).injective (by
    simp only [map_div₀, map_mul, IntermediateField.algebraMap_apply, hy, IsMvpolyPolyCoeffNeZeroPred, div_mul_div_cancel₀ (ne _),
      div_div_div_cancel_right₀ (ne none)])
  rw [e]
  refine (log_height_le_lem_54 _ _ _ _).trans ?_
  linarith [a1 p, a1 q, a3 p.1, a3 q.1, artin_galois_le_lem_400 z (.inl p), artin_galois_le_lem_400 z (.inl q)]
end

theorem artin_galois_mem_of_sum_prod_lem {𝔲 : Sub r} {T : ArtinGaloisNs1088 (g + r)} {k : AlgClosureLoc10} (h : ∀ e : tensorLiouvilleDef_74 g r M → ℤ, ∑ j, e j = 0 →
    (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (injDef_100 S) = 0) → ∏ j, OptimalSubvarieties.co M T j ^ e j ∈ k) {X : Type} (c₀ : complexAnalyticDef_96 r → MatrixLinearNs1568 g M)
    {e : X → complexAnalyticDef_96 r → ℤ} (he : ∀ χ, MatrixLinearNs2128 𝔲 (e χ)) (j) : mvpolyPolySuppDef_90 c₀ e T j ∈ k := by
  classical
  rcases j with p | χ
  · change OptimalSubvarieties.co M T p / OptimalSubvarieties.co M T (p.1, c₀ p.1) ∈ k
    by_cases hp : p = (p.1, c₀ p.1)
    · rw [← hp]
      by_cases z : OptimalSubvarieties.co M T p = 0
      · rw [z, div_zero]; exact zero_mem _
      · rw [div_self z]; exact one_mem _
    · have := h (Pi.single p 1 - Pi.single (p.1, c₀ p.1) 1) (by simp) fun S _ => by
        simp [sub_mul, Pi.single_apply]
      rw [Fintype.prod_eq_mul _ _ hp fun x hx => by simp [hx.1, hx.2], Pi.sub_apply, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_same, Pi.single_eq_of_ne hp, Pi.single_eq_of_ne (Ne.symm hp)] at this
      simpa [div_eq_mul_inv] using this
  · have := h (fun j => if j.2 = c₀ j.1 then e χ j.1 else 0) (by simpa [Fintype.sum_prod_type] using (he χ).1)
      fun S hS => by simpa [Fintype.sum_prod_type] using (he χ).2 S hS
    simpa [Fintype.prod_prod_type, mvpolyPolySuppDef_90] using this

theorem tendsto_eq_lem_376 {a q h : ℕ → ℝ} {C : ℝ} (a0 : ∀ m, 0 ≤ a m) (ha : ∀ m, a m ≤ C * q m) (hq : ∀ m, 0 < q m)
    (hh : ∀ m : ℕ, (m + 1) * q m < h m) : Tendsto (fun m => a m / h m) (hyperfilter ℕ) (𝓝 0) := by
  have p : ∀ m : ℕ, 0 < (m + 1) * q m := fun m => mul_pos (by positivity) (hq m)
  refine (squeeze_zero (fun m => div_nonneg (a0 m) ((p m).trans (hh m)).le) (fun m => ?_)
    (mul_zero C ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C)).mono_left Nat.hyperfilter_le_atTop
  refine (div_le_div₀ ((a0 m).trans (ha m)) (ha m) (p m) (hh m).le).trans (le_of_eq ?_)
  rw [mul_div_mul_right _ _ (hq m).ne', mul_one_div]

theorem triv (k : Type) [Field k] : ∃ v : AbsoluteValue k ℝ, (∀ p, v p ≤ 1) ∧ ∀ p q, v (p + q) ≤ Real.exp 0 * max (v p) (v q) := by
  classical
  have a : ∀ p : k, (AbsoluteValue.trivial : AbsoluteValue k ℝ) p ≤ 1 := fun p => by
    by_cases h : p = 0 <;> simp [h]
  refine ⟨_, a, fun p q => ?_⟩
  rw [Real.exp_zero, one_mul]
  by_cases h : p = 0
  · rw [h, zero_add]; exact le_max_right _ _
  · exact (a _).trans (le_max_of_le_left (AbsoluteValue.trivial_apply h).ge)

structure MatrixLinearNs1610 {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) (E : AlgClosureLoc10) (V : Set (ArtinGaloisNs1088 (g + r)))
    (θ : Finset (CombinatoricsGraphNs978 r) × (complexAnalyticDef_96 r → MatrixLinearNs1568 g M) × Set (tensorLiouvilleDef_74 g r M)) where
  T : ArtinGaloisNs1088 (g + r)
  (k k₁ : AlgClosureLoc10)
  sum_exists_of_lin_indep_lem : NumberField k
  val_fld_1344 : NumberField k₁
  y : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M → k₁
  t : ℝ
  mem : T ∈ V
  le : E ≤ k
  ζ : hasDerivDef_8 M ∈ k
  rat : ∀ i, IsMvpolyPolyCoeffNeZeroPred (D.θ T) i ∈ k
  matrix_linear_nonempty_lem_12 : PolynomialRingsNs1702 M T k₁ y
  abs_ne_zero_of_mvpoly_poly_lem_22 : IsCoreArithmeticMemPred42 𝔲 V T
  wt : ConvexMeasureNs1494 k (WittSubspaceNs24 M 𝔲 T) t
  bij : Function.Bijective fun (S : 𝔲) (m : θ.1) => injDef_100 S.1 m.1
  ne : ∀ o, OptimalSubvarieties.co M T (o, θ.2.1 o) ≠ 0
  nm : ∀ μ ∈ θ.1, OptimalSubvarieties.co M T (some μ, θ.2.1 (some μ)) = OptimalSubvarieties.co M T (none, θ.2.1 none)
  polynomial_rings_eq_lem_776 : ∀ j, OptimalSubvarieties.co M T j = 0 ↔ j ∈ θ.2.2
attribute [instance] MatrixLinearNs1610.sum_exists_of_lin_indep_lem MatrixLinearNs1610.val_fld_1344
theorem det_lt_of_coprime_lem (k : AlgClosureLoc10) [NumberField k] {P t} (h : ConvexMeasureNs1494 k P t) : 0 ≤ discrFinrankLogDef_6 k ∧ 0 ≤ t ∧ (0 : ℝ) < Module.finrank ℚ k := by
  have d : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  exact ⟨div_nonneg ((Real.log_intCast_nonneg _).trans (Real.log_abs _).ge) d.le,
    nonneg_of_mul_nonneg_left (h ∅ fun _ h => absurd h (Finset.notMem_empty _)) d, d⟩


end OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796
