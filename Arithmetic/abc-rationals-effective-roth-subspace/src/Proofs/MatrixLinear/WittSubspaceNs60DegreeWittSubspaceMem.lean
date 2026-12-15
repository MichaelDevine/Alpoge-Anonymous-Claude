import Proofs.WittSubspace.WittSubspaceNs60SpecializePart2

noncomputable section

namespace ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Finset
open ExplicitBounds.WittSubspaceNs940 (WittMvpolyPolyStruct12)

section Degree

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

omit [Fact p.Prime] in
private theorem witt_subspace_mem_lem_32 {Q : CoreArithmeticNs16 K dep} {γ γ' : ℝ} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ' := by
  rw [IsSubmoduleAbsLePred, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show deg_ne_lem p ω m ≤ γ from hQ hm).trans h

omit [Fact p.Prime] in
theorem matrix_linear_mem_lem_1910 {c m m' : ℕ} {Q : CoreArithmeticNs16 K dep}
    (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ IsSubmoduleAbsLePred p dep K ω ((m' * c : ℕ) : ℝ) :=
  witt_subspace_mem_lem_32 hQ (by exact_mod_cast Nat.mul_le_mul_right c h)

theorem matrix_linear_mem_lem_2106 {c m m' : ℕ} {Q R : CoreArithmeticNs16 K dep}
    (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω ((m * c : ℕ) : ℝ)) (hR : R ∈ IsSubmoduleAbsLePred p dep K ω ((m' * c : ℕ) : ℝ)) :
    Q * R ∈ IsSubmoduleAbsLePred p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  witt_subspace_mem_lem_32 (witt_subspace_mem_lem_190 hQ hR) (le_of_eq (by push_cast; ring))

theorem matrix_linear_mem_lem_210 {c m : ℕ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω ((m * c : ℕ) : ℝ))
    (N : ℕ) : Q ^ N ∈ IsSubmoduleAbsLePred p dep K ω ((N * m * c : ℕ) : ℝ) :=
  witt_subspace_mem_lem_32 (abs_mem_lem_232 hQ N) (le_of_eq (by push_cast; ring))

theorem sum_prod_mem_lem_6 {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → CoreArithmeticNs16 K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ IsSubmoduleAbsLePred p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ IsSubmoduleAbsLePred p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact matrix_linear_mem_lem_2106 (hf i (mem_insert_self i s))
      (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))

end Degree

theorem sum_exists_lem_172 (d a c : ℕ) (G : Fin d → ℕ) : ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type)
    [Field K] (n : ℕ) (I : Submodule K (WittMvpolyPolyStruct12 K n ι)) (g : WittMvpolyPolyStruct12 K n ι)
    (h ℓ t w v : Fin d → WittMvpolyPolyStruct12 K n ι),
    g ∈ IsSubmoduleAbsLePred p _ K 1 c →
    (∀ i, h i ∈ IsSubmoduleAbsLePred p _ K 1 c ∧ ℓ i ∈ IsSubmoduleAbsLePred p _ K 1 c ∧ t i ∈ IsSubmoduleAbsLePred p _ K 1 c ∧ w i ∈ IsSubmoduleAbsLePred p _ K 1 c ∧
      v i ∈ IsSubmoduleAbsLePred p _ K 1 c ∧ ℓ i - (t i * h i + w i * v i) ∈ I) →
    let F : ℕ → WittMvpolyPolyStruct12 K n ι := fun j => g * ∏ i : Fin d,
      if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
    ∀ j : Fin d, F (j + 1) ∈ IsSubmoduleAbsLePred p _ K 1 k ∧
      F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) *
        IsSubmoduleAbsLePred p _ K 1 k := by
  set S := ∑ i : Fin d, (a + G i + d * G i)
  refine ⟨(1 + 4 * S) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg core_arithmetic_eq_lem_7230 F j
  have hc : ∀ y : WittMvpolyPolyStruct12 K n ι, y ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  replace hg := hc _ hg
  choose hh hℓ ht hw core_arithmetic_eq_lem_15176 hI using core_arithmetic_eq_lem_7230
  replace hh := fun i => hc _ (hh i)
  replace hℓ := fun i => hc _ (hℓ i)
  replace ht := fun i => hc _ (ht i)
  replace hw := fun i => hc _ (hw i)
  replace core_arithmetic_eq_lem_15176 := fun i => hc _ (core_arithmetic_eq_lem_15176 i)
  set B : ℕ → Fin d → WittMvpolyPolyStruct12 K n ι := fun j' i =>
    if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a with hB
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun _ => rfl
  have h_step_hyp_33326 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i =>
    (sum_le_sum_of_subset (erase_subset _ _)).trans (by simp)
  have h_step_hyp_818 : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    sum_prod_mem_lem_6 _ _ _ fun i' _ => matrix_linear_mem_lem_210 (hw i') (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d),
      B j' i ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    simp only [hB]
    split_ifs
    · exact matrix_linear_mem_lem_1910 (matrix_linear_mem_lem_2106 (matrix_linear_mem_lem_210 (hℓ i) (a + G i)) (h_step_hyp_818 i))
        (by have := h_step_hyp_33326 i; omega)
    · exact matrix_linear_mem_lem_1910 (matrix_linear_mem_lem_210 (hh i) a) (by omega)
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i =>
    single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have artin_galois_eq_lem_10008 : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := sum_le_sum_of_subset (erase_subset _ _)
  refine ⟨matrix_linear_mem_lem_1910 (matrix_linear_mem_lem_2106 hg (sum_prod_mem_lem_6 univ _ _ fun i _ => hfac _ i))
    (by omega), ?_⟩
  set N := a + G j
  set W := ∏ i' ∈ univ.erase j, w i' ^ G j
  set R := g * ∏ i ∈ univ.erase j, B j i with hR
  set x := t j * h j + w j * v j with hx
  have h_exists_hyp_30 : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := fun i hi => by
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    simp only [hB, show (i : ℕ) < j + 1 ↔ (i : ℕ) < j by omega]
  have h_le_hyp_7938 : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR]; simp [hB]; ring
  have h_step_hyp_47136 : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR, prod_congr rfl h_exists_hyp_30]; simp [hB]; ring
  have h_prod_eq_hyp_10 : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have h_mem_hyp_2030 : R ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) :=
    matrix_linear_mem_lem_1910 (matrix_linear_mem_lem_2106 hg (sum_prod_mem_lem_6 _ _ _ fun i _ => hfac j i)) (by omega)
  have h_step_hyp_59764 : W ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) :=
    matrix_linear_mem_lem_1910 (h_step_hyp_818 j) (by have := h_step_hyp_33326 j; have := he j; omega)
  have h_step_hyp_7972 := matrix_linear_mem_lem_2106 (ht j) (hh j)
  have hwv := matrix_linear_mem_lem_2106 (hw j) (core_arithmetic_eq_lem_15176 j)
  have hxm : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := Submodule.add_mem _ h_step_hyp_7972 hwv
  have h_le_hyp_12420 : N ≤ S := by have := he j; omega
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have h_eq_hyp_5880 : (∏ i, w i) ^ G j ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have h_step_hyp_51326 : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hI j))
  have h_mem_hyp_3206 : R * h j ^ a ∈ T := h_le_hyp_7938 ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [h_step_hyp_47136]; linear_combination (-(R * W)) * geom_sum₂_mul (ℓ j) x N
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul h_step_hyp_51326 ?_) ?_
  · have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 ((2 * N * c : ℕ) : ℝ) :=
      Submodule.sum_mem _ fun i hi => matrix_linear_mem_lem_1910
        (matrix_linear_mem_lem_2106 (matrix_linear_mem_lem_210 (hℓ j) i) (matrix_linear_mem_lem_210 hxm _))
        (by have := mem_range.1 hi; omega)
    exact matrix_linear_mem_lem_1910 (matrix_linear_mem_lem_2106 (matrix_linear_mem_lem_2106 h_mem_hyp_2030 h_step_hyp_59764) hsum) (by omega)
  rw [hx, add_pow, mul_sum (range (N + 1))]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [mul_comm _ ((N.choose m : ℕ) : WittMvpolyPolyStruct12 K n ι), ← mul_assoc, mul_comm (R * W), mul_assoc,
    ← nsmul_eq_mul]
  refine nsmul_mem ?_ _
  by_cases ham : a ≤ m
  · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
    rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
      R * h j ^ a * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
    exact Submodule.mul_mem_mul h_mem_hyp_3206 <| matrix_linear_mem_lem_1910
      (matrix_linear_mem_lem_2106 (matrix_linear_mem_lem_2106 (matrix_linear_mem_lem_2106 h_step_hyp_59764 (matrix_linear_mem_lem_210 (ht j) _))
        (matrix_linear_mem_lem_210 (hh j) r)) (matrix_linear_mem_lem_210 hwv _)) (by omega)
  · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
    rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
      w j ^ G j * W * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← h_prod_eq_hyp_10]
    exact Submodule.mul_mem_mul h_eq_hyp_5880 <| matrix_linear_mem_lem_1910
      (matrix_linear_mem_lem_2106 (matrix_linear_mem_lem_2106 (matrix_linear_mem_lem_2106 h_mem_hyp_2030 (matrix_linear_mem_lem_210 h_step_hyp_7972 m))
        (matrix_linear_mem_lem_210 (hw j) s)) (matrix_linear_mem_lem_210 (core_arithmetic_eq_lem_15176 j) _)) (by omega)

end ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60
