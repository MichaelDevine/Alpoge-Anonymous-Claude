import Proofs.WittSubspace.PolynomialRingsNs340SuppLePred2

open scoped BigOperators
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section
variable {ι φ : Type} {s : ℕ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k : ℕ} {hn : 0 < n}
  {τ : ι → ℝ}

omit [Fact p.Prime] in
private theorem matrix_linear_prop_lem_1180 (m : ℕ) :
    matrixDef_272 (φ := φ) (s := s) p n k τ (Finsupp.single (wittSubspaceDef_796 n hn) m) = m := by
  rw [matrixDef_272, Finsupp.weight_single]
  simp [wittSubspaceDef_796, polynomialRingsDef_282, absDef_540]

omit [Fact p.Prime] in
private theorem matrix_linear_eq_lem_8992 (a b : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n)) :
    matrixDef_272 p n k τ (a + b) = matrixDef_272 p n k τ a + matrixDef_272 p n k τ b :=
  map_add _ a b

omit [Fact p.Prime] in
private theorem coeff_sum_mem_of_supp_lem_6 (N : ℕ) (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n))
    {S : Finset (CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n))} (hS : F.support ⊆ S) :
    wittSubspaceDef_804 p K n k hn τ N F = ∑ a ∈ S,
      monomial (a + Finsupp.single (wittSubspaceDef_796 n hn) (N - matrixDef_272 p n k τ a)) (F.coeff a) :=
  Finset.sum_subset hS fun a _ ha => by rw [notMem_support_iff.mp ha, monomial_zero]

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_7372 (N : ℕ) (F G : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) :
    wittSubspaceDef_804 p K n k hn τ N (F + G) =
      wittSubspaceDef_804 p K n k hn τ N F + wittSubspaceDef_804 p K n k hn τ N G := by
  classical
  have hS : (F + G).support ⊆ F.support ∪ G.support := fun a ha => by
    contrapose! ha
    simp_all [Finset.mem_union, not_or]
  rw [coeff_sum_mem_of_supp_lem_6 N _ hS,
    coeff_sum_mem_of_supp_lem_6 N F Finset.subset_union_left,
    coeff_sum_mem_of_supp_lem_6 N G Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => map_add _ _ _

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_12180 (N : ℕ) (c : K) (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) :
    wittSubspaceDef_804 p K n k hn τ N (c • F) = c • wittSubspaceDef_804 p K n k hn τ N F := by
  rw [coeff_sum_mem_of_supp_lem_6 N _ support_smul, wittSubspaceDef_804, Finset.smul_sum]
  simp only [coeff_smul, smul_monomial]

private def matrixLinearDef_786 (N : ℕ) :
    CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n) →ₗ[K] CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n) where
  toFun := wittSubspaceDef_804 p K n k hn τ N
  map_add' := matrix_linear_eq_lem_7372 N
  map_smul' := matrix_linear_eq_lem_12180 N

omit [Fact p.Prime] in
private theorem sum_mem_lem_634 {α : Type*} (N : ℕ) (S : Finset α)
    (f : α → CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) :
    wittSubspaceDef_804 p K n k hn τ N (∑ i ∈ S, f i) = ∑ i ∈ S, wittSubspaceDef_804 p K n k hn τ N (f i) :=
  map_sum (matrixLinearDef_786 (p := p) (k := k) (hn := hn) (τ := τ) N) f S

omit [Fact p.Prime] in
private theorem matrix_linear_eq_lem_10894 (N : ℕ) (b : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n)) (c : K) :
    wittSubspaceDef_804 p K n k hn τ N (monomial b c) =
      monomial (b + Finsupp.single (wittSubspaceDef_796 n hn) (N - matrixDef_272 p n k τ b)) c := by
  classical
  rw [coeff_sum_mem_of_supp_lem_6 N _ support_monomial_subset, Finset.sum_singleton]
  simp

omit [Fact p.Prime] in
private theorem matrix_linear_mem_of_supp_lem_2 (N : ℕ) (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n))
    {S : Set (CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n))}
    (h : ∀ a ∈ F.support,
      a + Finsupp.single (wittSubspaceDef_796 n hn) (N - matrixDef_272 p n k τ a) ∈ S) :
    wittSubspaceDef_804 p K n k hn τ N F ∈ restrictSupport K S :=
  Submodule.sum_mem _ fun a ha => (mem_restrictSupport_iff K).mpr fun x hx => by
    rw [Finset.mem_singleton.mp (support_monomial_subset (Finset.mem_coe.mp hx))]
    exact h a ha

omit [Fact p.Prime] in
private theorem matrix_linear_le_of_supp_lem_4 {N : ℕ}
    {F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)} (hF : F ∈ mvpolyPolyDef_922 p K n k τ N)
    {a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n)} (ha : a ∈ F.support) :
    matrixDef_272 p n k τ a ≤ N :=
  (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_378 {N N' : ℕ} {F G : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)}
    (hF : F ∈ mvpolyPolyDef_922 p K n k τ N) (hG : G ∈ mvpolyPolyDef_922 p K n k τ N') :
    wittSubspaceDef_804 p K n k hn τ (N + N') (F * G) =
      wittSubspaceDef_804 p K n k hn τ N F * wittSubspaceDef_804 p K n k hn τ N' G := by
  have hFG : F * G =
      ∑ a ∈ F.support, ∑ b ∈ G.support, monomial (a + b) (F.coeff a * G.coeff b) := by
    conv_lhs => rw [F.as_sum, G.as_sum]
    simp only [Finset.sum_mul_sum, monomial_mul_monomial]
  rw [hFG, coeff_sum_mem_of_supp_lem_6 N F subset_rfl,
    coeff_sum_mem_of_supp_lem_6 N' G subset_rfl, Finset.sum_mul_sum, sum_mem_lem_634]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [sum_mem_lem_634]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [matrix_linear_eq_lem_10894]
  have := matrix_linear_le_of_supp_lem_4 hF ha
  have := matrix_linear_le_of_supp_lem_4 hG hb
  rw [monomial_mul_monomial, matrix_linear_eq_lem_8992,
    show N + N' - (matrixDef_272 p n k τ a + matrixDef_272 p n k τ b) =
      (N - matrixDef_272 p n k τ a) + (N' - matrixDef_272 p n k τ b) by omega,
    Finsupp.single_add, add_add_add_comm]

omit [Fact p.Prime] in
theorem matrix_linear_prop_lem_2012 (N : ℕ) :
    wittSubspaceDef_804 (ι := ι) (φ := φ) (s := s) p K n k hn τ N 1 = X (wittSubspaceDef_796 n hn) ^ N := by
  rw [← C_1, C_apply, matrix_linear_eq_lem_10894, X_pow_eq_monomial]
  simp [matrixDef_272]

omit [Fact p.Prime] in
theorem matrix_linear_mem_lem_2744 {N : ℕ} {F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)}
    (hF : F ∈ mvpolyPolyDef_922 p K n k τ N) :
    wittSubspaceDef_804 p K n k hn τ N F ∈ submoduleDef_56 p K n k τ N := by
  refine matrix_linear_mem_of_supp_lem_2 N F fun a ha => ?_
  have := matrix_linear_le_of_supp_lem_4 hF ha
  simp only [Set.mem_ofPred_eq, matrix_linear_eq_lem_8992, matrix_linear_prop_lem_1180]
  omega

private theorem matrix_linear_eq_lem_2394 (ω : PolynomialRingsStruct210 ι φ s → ℝ)
    (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n)) (m : ℕ) :
    deg_ne_lem p ω (a + Finsupp.single (wittSubspaceDef_796 n hn) m) =
      deg_ne_lem p ω a + m * (ω polynomialRingsDef_282 / (p : ℝ) ^ (n - 1)) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  have h_step_hyp_42908 : val_iff_lem_160 p (wittSubspaceDef_796 (ι := ι) (φ := φ) (s := s) n hn) = 1 / (p : ℝ) ^ (n - 1) := by
    simp only [val_iff_lem_160, wittSubspaceDef_796, zero_add, pow_one, hpn]
    field_simp
  rw [deg_ne_lem, deg_ne_lem, map_add, Finsupp.weight_single, nsmul_eq_mul, h_step_hyp_42908, mul_one_div]
  rfl

theorem matrix_linear_mem_lem_1896 {N : ℕ} {F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)} {d : ℝ}
    (hF : F ∈ IsSubmoduleAbsLePred p _ K 1 d) :
    wittSubspaceDef_804 p K n k hn τ N F ∈ IsSubmoduleAbsLePred p _ K 1 (d + N / (p : ℝ) ^ (n - 1)) := by
  refine matrix_linear_mem_of_supp_lem_2 N F fun a ha => ?_
  have h1 : deg_ne_lem p 1 a ≤ d := (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)
  have h2 : ((N - matrixDef_272 p n k τ a : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le _ _
  simp only [Set.mem_ofPred_eq, matrix_linear_eq_lem_2394, Pi.one_apply, mul_one_div]
  gcongr

theorem matrix_linear_prop_lem_996 {N : ℕ} {F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)}
    {d : ℝ}
    (hF : F ∈ IsSubmoduleAbsLePred p _ K (absDef_254 (ι := ι) (φ := φ) (s := s)) d) :
    wittSubspaceDef_804 p K n k hn τ N F ∈ IsSubmoduleAbsLePred p _ K absDef_254 d := by
  refine matrix_linear_mem_of_supp_lem_2 N F fun a ha => ?_
  rw [Set.mem_ofPred_eq, matrix_linear_eq_lem_2394]
  simpa [absDef_254, polynomialRingsDef_282] using
    (mem_restrictSupport_iff K).mp hF (Finset.mem_coe.mpr ha)

omit [Fact p.Prime] in
private theorem matrix_linear_eq_lem_9970 (l : PolynomialRingsStruct210 ι φ s) :
    IsSuppLePred2 n k τ l = absDef_540 n k τ l := by
  rcases l with l | _ | _ <;> simp [IsSuppLePred2, absDef_540]

private theorem matrix_linear_eq_lem_3600 (a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n)) :
    deg_ne_lem p (IsSuppLePred2 n k τ) a = (matrixDef_272 p n k τ a : ℝ) / (p : ℝ) ^ (n - 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [deg_ne_lem, matrixDef_272, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨⟨l, j⟩, hj⟩ := v
  have hpn : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.zero_lt_of_lt hj)]
  simp only [val_iff_lem_160, matrix_linear_eq_lem_9970, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, hpn, pow_succ]
  field_simp
  push_cast
  ring

theorem matrix_linear_iff_lem_870 (E : ℕ) (F : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)) :
    F ∈ IsSubmoduleAbsLePred p _ K (IsSuppLePred2 n k τ) E ↔ F ∈ mvpolyPolyDef_922 p K n k τ (p ^ (n - 1) * E) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have h_closed_hyp_32 : {a : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n) | deg_ne_lem p (IsSuppLePred2 n k τ) a ≤ E} =
      {a | matrixDef_272 p n k τ a ≤ p ^ (n - 1) * E} := by
    ext a
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, matrix_linear_eq_lem_3600, div_le_iff₀ hp, mul_comm]
    exact_mod_cast Iff.rfl
  rw [IsSubmoduleAbsLePred, mvpolyPolyDef_922, h_closed_hyp_32]

omit [Fact p.Prime] in
private theorem matrix_linear_eq_lem_5736 (e : CombinatoricsGraphNs4 (fun _ : PolynomialRingsStruct210 ι φ s => n))
    (he : e (wittSubspaceDef_796 n hn) = 0) (m : ℕ) (c : K) :
    mvpolyPolyDef_462 K n hn (monomial (e + Finsupp.single (wittSubspaceDef_796 n hn) m) c) = monomial e c := by
  have h1 : mvpolyPolyDef_462 K n hn (X (wittSubspaceDef_796 (ι := ι) (φ := φ) (s := s) n hn)) = 1 := by
    simp [mvpolyPolyDef_462]
  rw [monomial_add_single, map_mul, map_pow, h1, one_pow, mul_one, mvpolyPolyDef_462, aeval_monomial,
    monomial_eq, algebraMap_eq]
  congr 1
  refine Finsupp.prod_congr fun v core_arithmetic_eq_lem_15176 => ?_
  have : v ≠ wittSubspaceDef_796 n hn := by rintro rfl; exact Finsupp.mem_support_iff.mp core_arithmetic_eq_lem_15176 he
  simp [this]

omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_13698 {N : ℕ} {G : CoreArithmeticNs16 K (fun _ : PolynomialRingsStruct210 ι φ s => n)}
    (hG : G ∈ submoduleDef_56 p K n k τ N) :
    wittSubspaceDef_804 p K n k hn τ N (mvpolyPolyDef_462 K n hn G) = G := by
  classical
  conv_rhs => rw [G.as_sum]
  conv_lhs => rw [G.as_sum, map_sum, sum_mem_lem_634]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hw : matrixDef_272 p n k τ b = N :=
    (mem_restrictSupport_iff K).mp hG (Finset.mem_coe.mpr hb)
  have hsplit := Finsupp.erase_add_single (wittSubspaceDef_796 n hn) b
  rw [← hsplit, matrix_linear_eq_lem_8992, matrix_linear_prop_lem_1180] at hw
  conv_lhs => rw [← hsplit]
  rw [matrix_linear_eq_lem_5736 _ Finsupp.erase_same, matrix_linear_eq_lem_10894,
    show N - matrixDef_272 p n k τ (b.erase (wittSubspaceDef_796 n hn)) = b (wittSubspaceDef_796 n hn) by omega,
    hsplit]

end

end ExplicitBounds.PolynomialRingsNs340
