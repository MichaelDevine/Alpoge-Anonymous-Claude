module
public import Proofs.WittSubspace.WittSubspaceNs586CombinatoricsGraph34Part2
public import Proofs.CoreArithmetic.WittSubspaceNs586ConvexMeasureLtPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {c : ℕ → ℕ}
  {K A : Type} [Field K] [CharP K p] [CommRing A] [Algebra K A]

variable (p) in
structure WittSubspaceNs122 (F : ConvexMeasureNs1988 K A (ConvexMeasureNs106 dep → ℕ)) (D : ℕ) (n : ConvexMeasureNs106 dep → ℕ → A) : Prop where
  mem : ∀ β i, n β i ∈ F.G (· = Pi.single β (p ^ i))
  nil : ∀ β i, n β i ^ p ^ (β.1.2 + 1) = 0
  cut : ∀ β : ConvexMeasureNs106 dep, ∀ x ∈ F.G fun w => p ^ (D + β.1.2 + 1) ≤ w β, x = 0

omit [Fact p.Prime] in
theorem prime_eq_zero_lem_26 (K : Type) [Field K] [CharP K p] {A : Type} [CommRing A] [Algebra K A] :
    (p : A) = 0 :=
  (map_natCast (algebraMap K A) p).symm.trans (by rw [CharP.cast_eq_zero, map_zero])

variable {F : ConvexMeasureNs1988 K A (ConvexMeasureNs106 dep → ℕ)} {D : ℕ} {n : ConvexMeasureNs106 dep → ℕ → A}

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem WittSubspaceNs122.witt_subspace_mem_of_witt_lem (h : WittSubspaceNs122 p F D n) (β : ConvexMeasureNs106 dep) (i s : ℕ) :
    n β i ^ s ∈ F.G (· = Pi.single β (s * p ^ i)) :=
  F.mono (fun _ hw => hw.trans (by rw [← Pi.single_smul, smul_eq_mul]))
    (F.witt_subspace_mem_of_witt_lem matrix_linear_eq_lem_9908 (h.mem β i) s)

omit [Fintype ι] [CharP K p] in
theorem WittSubspaceNs122.witt_subspace_eq_zero_lem_4 (h : WittSubspaceNs122 p F D n) (β : ConvexMeasureNs106 dep) {i k : ℕ} (hi : D + β.1.2 + 1 ≤ k + i) :
    n β i ^ p ^ k = 0 :=
  h.cut β _ <| F.mono (fun w hw => by
    rw [hw, Pi.single_eq_same, ← pow_add]
    exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos hi) (h.witt_subspace_mem_of_witt_lem β i _)

variable (p c) in
def IsWittProdEqZeroPred (D : ℕ) (n : ConvexMeasureNs106 dep → ℕ → A) (β : ConvexMeasureNs106 dep) (z : ℤ) : A :=
  ∏ i ∈ Finset.range D, coeffSumProdDef c (β.1.2 + 1) ((-z : ℤ) : WittVector p A) (n β i)

omit [Fintype ι] [CharP K p] in
theorem WittSubspaceNs122.witt_subspace_eq_zero_lem_244 (h : WittSubspaceNs122 p F D n) (hc : WittWittStruct p c) (β : ConvexMeasureNs106 dep) (z : ℤ) :
    IsWittProdEqZeroPred p c D n β z ∈ F.G fun w => w β ≤ 2 * p ^ (D + β.1.2) ∧ ∀ β' ≠ β, w β' = 0 := by
  have hR : MatrixLinearStruct30 fun (m : ℕ) (w : ConvexMeasureNs106 dep → ℕ) => w β ≤ m ∧ ∀ β' ≠ β, w β' = 0 :=
    ⟨⟨le_rfl, fun _ _ => rfl⟩, fun _ _ _ _ h₁ h₂ => ⟨Nat.add_le_add h₁.1 h₂.1, fun β' hβ' => by
      simp [h₁.2 β' hβ', h₂.2 β' hβ']⟩⟩
  refine F.mono (fun w hw => ⟨hw.1.trans (abs_sum_le_lem_210 D β.1.2), hw.2⟩)
    (F.sum_prod_mem_of_witt_lem hR _ fun i _ => ?_)
  refine witt_mem_of_submodule_lem hc.zero (fun s => ?_) _ _
  rcases lt_or_ge s (p ^ (β.1.2 + 1)) with hs | hs
  · refine F.mono (fun w hw => ?_) (h.witt_subspace_mem_of_witt_lem β i s)
    subst hw
    exact ⟨by rw [Pi.single_eq_same]; exact Nat.mul_le_mul_right _ hs.le,
      fun β' hβ' => Pi.single_eq_of_ne hβ' _⟩
  · rw [pow_eq_zero_of_le hs (h.nil β i)]; exact zero_mem _

omit [Fintype ι] in
theorem WittSubspaceNs122.witt_prod_mem_lem (h : WittSubspaceNs122 p F D n) (hc : WittWittStruct p c) (β : ConvexMeasureNs106 dep) (z : ℤ) {M : ℕ}
    (hM : D + β.1.2 + 1 ≤ M) :
    (∏ i ∈ Finset.range M, coeffSumProdDef c (β.1.2 + 1) (z : WittVector p A) (n β i)) * IsWittProdEqZeroPred p c D n β z =
      ∏ k ∈ Finset.range (β.1.2 + 1), coeffSumProdDef c (β.1.2 + 1) (z : WittVector p A) (n β (D + k)) := by
  have hinv : (∏ i ∈ Finset.range D, coeffSumProdDef c (β.1.2 + 1) (z : WittVector p A) (n β i)) *
      IsWittProdEqZeroPred p c D n β z = 1 := by
    rw [IsWittProdEqZeroPred, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by
      rw [Int.cast_neg]; exact witt_subspace_eq_of_witt_lem_10 hc (prime_eq_zero_lem_26 K) (h.nil β i) _
  rw [← Finset.prod_subset (Finset.range_mono (by omega : D + (β.1.2 + 1) ≤ M)) fun i _ hi => ?_,
    Finset.prod_range_add, mul_right_comm, hinv, one_mul]
  rw [Finset.mem_range, not_lt] at hi
  have h0 : n β i = 0 := by simpa using h.witt_subspace_eq_zero_lem_4 β (i := i) (k := 0) (by omega)
  rw [h0, witt_eq_zero_lem_2 hc.zero]

omit [Fintype ι] in
theorem WittSubspaceNs122.witt_poly_coeff_mem_lem (h : WittSubspaceNs122 p F D n) (hc : WittWittStruct p c) (β : ConvexMeasureNs106 dep) :
    ∃ f : Polynomial K, f.coeff 0 = 1 ∧ ∏ k ∈ Finset.range (β.1.2 + 1),
      coeffSumProdDef c (β.1.2 + 1) (((p : ℤ) ^ β.1.2 : ℤ) : WittVector p A) (n β (D + k)) =
        Polynomial.aeval (n β D ^ p ^ β.1.2) f := by
  refine ⟨∑ i ∈ Finset.range (p ^ (β.1.2 + 1)), Polynomial.C (c i : K) * Polynomial.X ^ i, ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    simpa [Polynomial.eval_finsetSum] using
      sum_ne_zero_lem (S := K) hc.zero (witt_prime_ne_zero_lem (p := p) (β.1.2 + 1))
  rw [Finset.prod_eq_single_of_mem 0 (by simp) fun k _ hk => ?_,
    witt_sum_mem_lem_2 K hc.zero (Nat.lt_succ_self _)]
  · simp
  rw [witt_sum_mem_lem_2 K hc.zero (Nat.lt_succ_self _),
    h.witt_subspace_eq_zero_lem_4 β (i := D + k) (k := β.1.2) (by omega)]
  exact sum_ne_zero_lem hc.zero (witt_prime_ne_zero_lem _)

variable (p) in
def shift (D : ℕ) : CombinatoricsGraphNs4 dep →+ (ConvexMeasureNs106 dep → ℕ) where
  toFun s β := p ^ D * s β
  map_zero' := funext fun _ => by simp
  map_add' s s' := funext fun _ => by simp [mul_add]

variable (dep) in
def absDef_100 : Finset (Σ _ : ConvexMeasureNs106 dep, ℕ) := Finset.univ.sigma fun β => Finset.range (β.1.2 + 1)

omit [DecidableEq ι] in
theorem witt_subspace_iff_lem_66 {a : Σ _ : ConvexMeasureNs106 dep, ℕ} : a ∈ absDef_100 dep ↔ a.2 ≤ a.1.1.2 := by
  rw [absDef_100, Finset.mem_sigma, Finset.mem_range, Nat.lt_add_one_iff]
  exact and_iff_right (Finset.mem_univ _)

variable (p c) in
def matrix_linear_eventually_lem_106 (D : ℕ) (n : ConvexMeasureNs106 dep → ℕ → A) : CoreArithmeticNs16 A dep :=
  ∏ a ∈ absDef_100 dep, computable_abs_exists_lem p dep c a.1.1.1 (dep a.1.1.1 - 1 - a.2) (n a.1 (D + (a.1.1.2 - a.2)))

omit [Fact p.Prime] [Fintype ι] [CharP K p] in
theorem WittSubspaceNs122.witt_subspace_mem_lem_612 (h : WittSubspaceNs122 p F D n) (β : ConvexMeasureNs106 dep) (e : ℕ) :
    n β (D + e) ∈ (F.tensorLiouvilleDef_10 (shift p D)).G (· = Finsupp.single β (p ^ e)) := by
  refine F.mono (fun w hw => ⟨_, rfl, hw.trans (funext fun γ => ?_)⟩) (h.mem β (D + e))
  by_cases hγ : γ = β <;> simp [shift, hγ, pow_add]

omit [Fintype ι] [CharP K p] in
theorem WittSubspaceNs122.witt_subspace_mem_lem_124 (h : WittSubspaceNs122 p F D n) (β : ConvexMeasureNs106 dep) {k : ℕ} (hk : k ≤ β.1.2) :
    n β (D + (β.1.2 - k)) ∈
      (F.tensorLiouvilleDef_10 (shift p D)).G (CoreArithmeticNs786 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - k)))) :=
  (F.tensorLiouvilleDef_10 _).mono (fun _ hs => by rw [hs]; exact core_arithmetic_prop_lem_1126 β hk) (h.witt_subspace_mem_lem_612 β _)

omit [Fintype ι] [CharP K p] in
theorem WittSubspaceNs122.nil' (h : WittSubspaceNs122 p F D n) (β : ConvexMeasureNs106 dep) (i : ℕ) : n β i ^ p ^ dep β.1.1 = 0 :=
  pow_eq_zero_of_le (Nat.pow_le_pow_right (Fact.out : p.Prime).pos β.2) (h.nil β i)

theorem WittSubspaceNs122.witt_subspace_le_lem_74 (h : WittSubspaceNs122 p F D n) (hc : WittWittStruct p c) : WittSubspaceFacNs p (matrix_linear_eventually_lem_106 p c D n) :=
  prod_mem_lem_130 _ fun a _ => witt_subspace_prop_lem_122 hc (prime_eq_zero_lem_26 K) _ _ (h.nil' a.1 _)

theorem WittSubspaceNs122.witt_subspace_le_lem_824 (h : WittSubspaceNs122 p F D n) (u : ι → ℕ) :
    IsSubmoduleCoeffAbsExistsPred2 p K (matrix_linear_eventually_lem_106 p c D n) u ≤ (F.tensorLiouvilleDef_10 (shift p D)).G (CoreArithmeticNs786 p u) := by
  have hg : (F.tensorLiouvilleDef_10 (shift p D)).MatrixLinearNs130 (fun I => CoreArithmeticNs786 p (absDef_436 p I)) (matrix_linear_eventually_lem_106 p c D n) :=
    ConvexMeasureNs1988.MatrixLinearNs130.sum_prod_mem_of_mvpoly_poly_lem (witt_subspace_eq_zero_lem_14 core_arithmetic_eq_lem_22774) _
      fun a ha => witt_subspace_prop_lem_744 (prime_eq_zero_lem_26 K) core_arithmetic_eq_lem_22774 (h.witt_subspace_mem_lem_124 a.1 (witt_subspace_iff_lem_66.1 ha))
  rw [IsSubmoduleCoeffAbsExistsPred2, Submodule.span_le]
  rintro _ ⟨I, rfl, rfl⟩
  exact hg I

theorem WittSubspaceNs122.witt_prod_mem_lem_4 (h : WittSubspaceNs122 p F D n) (hc : WittWittStruct p c) (z : ι → ℤ) :
    ev A dep (wittDef_82 p A z) (matrix_linear_eventually_lem_106 p c D n) =
      ∏ β : ConvexMeasureNs106 dep, ∏ k ∈ Finset.range (β.1.2 + 1),
        coeffSumProdDef c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)) := by
  rw [matrix_linear_eventually_lem_106, map_prod, absDef_100, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect
    (fun k => coeffSumProdDef c (β.1.2 + 1) (z β.1.1 : WittVector p A) (n β (D + k)))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [witt_eq_lem_82 (prime_eq_zero_lem_26 K), witt_subspace_eq_of_witt_lem_34 hc.zero β.2 _ (h.nil β _), Nat.add_sub_cancel]

theorem WittSubspaceNs122.coeff_mem_lem_14 (h : WittSubspaceNs122 p F D n) (hc : WittWittStruct p c) (β : ConvexMeasureNs106 dep) (hl : 0 < dep β.1.1) :
    (matrix_linear_eventually_lem_106 p c D n).coeff (Finsupp.single (combinatoricsGraphDef_34 β.1.1 0 hl) (p ^ (dep β.1.1 - 1 - β.1.2))) - n β D ∈
      (F.tensorLiouvilleDef_10 (shift p D)).G (CoreArithmeticNs3566 p (Pi.single β.1.1 (p ^ (dep β.1.1 - 1 - β.1.2)))) := by
  have hm : (⟨β, β.1.2⟩ : Σ _ : ConvexMeasureNs106 dep, ℕ) ∈ absDef_100 dep := witt_subspace_iff_lem_66.2 le_rfl
  have key : (matrix_linear_eventually_lem_106 p c D n).coeff _ - _ ∈ _ :=
    coeff_sum_prod_mem_lem_8 hc (prime_eq_zero_lem_26 K) core_arithmetic_eq_lem_22774 core_arithmetic_prop_lem_84 (absDef_100 dep) (L := fun a => a.1.1.1)
      (e := fun a => dep a.1.1.1 - 1 - a.2) (ν := fun a => n a.1 (D + (a.1.1.2 - a.2)))
      (fun a ha => h.witt_subspace_mem_lem_124 a.1 (witt_subspace_iff_lem_66.1 ha)) (fun a _ => h.nil' a.1 _) hl
      (dep β.1.1 - 1 - β.1.2)
  rw [← Finset.add_sum_erase _ _ hm, ← sub_sub] at key
  have := (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ ?_)).1 key
  · convert this using 3; simp
  rintro ⟨γ, k⟩ ha
  obtain ⟨coeff_ne_zero_of_val_lem, hk⟩ := Finset.mem_erase.1 ha
  have hk : k ≤ γ.1.2 := witt_subspace_iff_lem_66.1 hk
  dsimp only
  split_ifs with h_step_hyp_3288
  · obtain ⟨hl', he⟩ : γ.1.1 = β.1.1 ∧ dep γ.1.1 - 1 - k = dep β.1.1 - 1 - β.1.2 := h_step_hyp_3288
    have hkj : k = β.1.2 := by have := γ.2; have := β.2; have := congrArg dep hl'; omega
    have hpos : γ.1.2 - k ≠ 0 := fun h0 => coeff_ne_zero_of_val_lem (by
      obtain rfl : γ = β := Subtype.ext (Prod.ext hl' (by omega))
      rw [hkj])
    refine (F.tensorLiouvilleDef_10 _).mono (fun s hs => ?_) (h.witt_subspace_mem_lem_612 γ _)
    rw [hs, CoreArithmeticNs3566, Finsupp.degree_single, ← he, ← hl']
    exact ⟨core_arithmetic_prop_lem_1126 γ hk, Nat.one_lt_pow hpos (Fact.out : p.Prime).one_lt⟩
  · exact zero_mem _

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs586
