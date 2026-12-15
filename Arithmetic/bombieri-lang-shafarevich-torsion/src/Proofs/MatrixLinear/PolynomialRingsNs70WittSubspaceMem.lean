module
public import Proofs.WittSubspace.WittSubspaceNs60Specialize

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60.PolynomialRingsNs70
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem witt_subspace_mem_lem_32 {Q : CoreArithmeticNs16 K dep} {γ γ' : ℝ} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ IsSubmoduleAbsLePred p dep K ω γ' := by
  rw [IsSubmoduleAbsLePred, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show deg_ne_lem p ω m ≤ γ from hQ hm).trans h

omit [Fact p.Prime] in
theorem matrix_linear_mem_lem_1910 {c m m' : ℕ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ IsSubmoduleAbsLePred p dep K ω ((m' * c : ℕ) : ℝ) :=
  witt_subspace_mem_lem_32 hQ (by exact_mod_cast Nat.mul_le_mul_right c h)

theorem matrix_linear_mem_lem_2106 {c m m' : ℕ} {Q R : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω ((m * c : ℕ) : ℝ))
    (hR : R ∈ IsSubmoduleAbsLePred p dep K ω ((m' * c : ℕ) : ℝ)) : Q * R ∈ IsSubmoduleAbsLePred p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  witt_subspace_mem_lem_32 (witt_subspace_mem_lem_190 hQ hR) (le_of_eq (by push_cast; ring))

theorem matrix_linear_mem_lem_210 {c m : ℕ} {Q : CoreArithmeticNs16 K dep} (hQ : Q ∈ IsSubmoduleAbsLePred p dep K ω ((m * c : ℕ) : ℝ)) (N : ℕ) :
    Q ^ N ∈ IsSubmoduleAbsLePred p dep K ω ((N * m * c : ℕ) : ℝ) :=
  witt_subspace_mem_lem_32 (abs_mem_lem_232 hQ N) (le_of_eq (by push_cast; ring))

theorem sum_prod_mem_lem_6 {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → CoreArithmeticNs16 K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ IsSubmoduleAbsLePred p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ IsSubmoduleAbsLePred p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω 0 := by
      simpa using abs_mem_lem_232 (Submodule.zero_mem (IsSubmoduleAbsLePred p dep K ω 0)) 0
    simpa using h1
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact matrix_linear_mem_lem_2106 (hf i (mem_insert_self i s)) (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))

end Arithmetic2.V.WittSubspaceNs60.PolynomialRingsNs70

namespace Arithmetic2.V.WittSubspaceNs60
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Finset Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.V.WittSubspaceNs60.PolynomialRingsNs70

theorem sum_exists_lem_172 : IsSubmodulePrimeExistsPred4 := by
  intro d a c G
  refine ⟨(1 + 4 * ∑ i : Fin d, (a + G i + d * G i)) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg core_arithmetic_eq_lem_7230 F j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin d, (a + G i + d * G i) := ⟨_, rfl⟩
  rw [← hS]
  show F ((j : ℕ) + 1) ∈ _ ∧ F ((j : ℕ) + 1) ∈ _
  have u : ∀ y : MatrixLinearNs166 K n ι, y ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin d → MatrixLinearNs166 K n ι, B = fun (j' : ℕ) (i : Fin d) =>
      if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a := ⟨_, rfl⟩
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun j' => by subst hB; rfl
  have h_step_hyp_33326 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i => by
    calc ∑ _i' ∈ univ.erase i, G i * 1 ≤ ∑ _i' : Fin d, G i * 1 := sum_le_sum_of_subset (erase_subset _ _)
      _ = d * G i := by simp
  have h_step_hyp_818 : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    sum_prod_mem_lem_6 _ (fun i' => w i' ^ G i) (fun _ => G i * 1)
      fun i' _ => matrix_linear_mem_lem_210 (u _ (core_arithmetic_eq_lem_7230 i').2.2.2.1) (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d), B j' i ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    rw [hB]
    dsimp only
    split_ifs
    · exact matrix_linear_mem_lem_1910 (matrix_linear_mem_lem_2106 (matrix_linear_mem_lem_210 (u _ (core_arithmetic_eq_lem_7230 i).2.1) (a + G i)) (h_step_hyp_818 i))
        (Nat.add_le_add (Nat.mul_one _).le (h_step_hyp_33326 i))
    · exact matrix_linear_mem_lem_1910 (matrix_linear_mem_lem_210 (u _ (core_arithmetic_eq_lem_7230 i).1) a)
        (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.mul_one a).le))
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i => by
    rw [hS]; exact single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have artin_galois_eq_lem_10008 : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := by
    rw [hS]; exact sum_le_sum_of_subset (erase_subset _ _)
  have h_step_hyp_40660 : ∀ j' : ℕ, F j' ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := fun j' => by
    rw [hF, hS]
    exact matrix_linear_mem_lem_2106 (u _ hg) (sum_prod_mem_lem_6 univ _ _ fun i _ => hfac j' i)
  refine ⟨matrix_linear_mem_lem_1910 (h_step_hyp_40660 _) (by omega), ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a + G j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ i' ∈ univ.erase j, w i' ^ G j := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = g * ∏ i ∈ univ.erase j, B j i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = t j * h j + w j * v j := ⟨_, rfl⟩
  have h_coeff_hyp_82 : B j j = h j ^ a := by rw [hB]; simp
  have h_step_hyp_18786 : B (j + 1) j = ℓ j ^ N * W := by rw [hB, hN, hW]; simp
  have h_exists_hyp_30 : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := by
    intro i hi
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    rw [hB]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)
  have h_le_hyp_7938 : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), h_coeff_hyp_82, hR]; ring
  have h_step_hyp_47136 : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), h_step_hyp_18786, hR, prod_congr rfl h_exists_hyp_30]; ring
  have h_prod_eq_hyp_10 : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [hW, ← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have h_mem_hyp_2030 : R ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := by
    rw [hR]
    exact matrix_linear_mem_lem_1910 (matrix_linear_mem_lem_2106 (u _ hg) (sum_prod_mem_lem_6 _ _ _ fun i _ => hfac j i)) (by omega)
  have h_step_hyp_59764 : W ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) := by
    rw [hW]; exact matrix_linear_mem_lem_1910 (h_step_hyp_818 j) ((h_step_hyp_33326 j).trans (le_trans (Nat.le_add_left _ _) (he j)))
  have hxm : x ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := by
    rw [hx]
    exact Submodule.add_mem _ (matrix_linear_mem_lem_2106 (u _ (core_arithmetic_eq_lem_7230 j).2.2.1) (u _ (core_arithmetic_eq_lem_7230 j).1))
      (matrix_linear_mem_lem_2106 (u _ (core_arithmetic_eq_lem_7230 j).2.2.2.1) (u _ (core_arithmetic_eq_lem_7230 j).2.2.2.2.1))
  have h_le_hyp_12420 : N ≤ S := by rw [hN]; exact le_trans (Nat.le_add_right _ _) (he j)
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have h_eq_hyp_5880 : (∏ i, w i) ^ G j ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have h_step_hyp_51326 : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hx ▸ (core_arithmetic_eq_lem_7230 j).2.2.2.2.2))
  have h_mem_hyp_3206 : R * h j ^ a ∈ T := by rw [← h_le_hyp_7938]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have h_eq_hyp_9550 := geom_sum₂_mul (ℓ j) x N
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [h_step_hyp_47136]; linear_combination (-(R * W)) * h_eq_hyp_9550
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul h_step_hyp_51326 ?_) ?_
  ·
    have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((2 * N) * c : ℕ) : ℝ) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have convexMeasureDef_912 := mem_range.1 hi
      exact matrix_linear_mem_lem_1910 (matrix_linear_mem_lem_2106 (matrix_linear_mem_lem_210 (u _ (core_arithmetic_eq_lem_7230 j).2.1) i) (matrix_linear_mem_lem_210 hxm _))
        (by omega)
    exact matrix_linear_mem_lem_1910 (matrix_linear_mem_lem_2106 (matrix_linear_mem_lem_2106 h_mem_hyp_2030 h_step_hyp_59764) hsum) (by omega)
  ·
    rw [hx, add_pow, mul_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m) * ((N.choose m : ℕ) : MatrixLinearNs166 K n ι)) =
      N.choose m • (R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m))) by rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    have hwv : w j * v j ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
      matrix_linear_mem_lem_2106 (u _ (core_arithmetic_eq_lem_7230 j).2.2.2.1) (u _ (core_arithmetic_eq_lem_7230 j).2.2.2.2.1)
    by_cases ham : a ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
      rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
        (R * h j ^ a) * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
      refine Submodule.mul_mem_mul h_mem_hyp_3206 ?_
      exact matrix_linear_mem_lem_1910 (matrix_linear_mem_lem_2106 (matrix_linear_mem_lem_2106 (matrix_linear_mem_lem_2106 h_step_hyp_59764
        (matrix_linear_mem_lem_210 (u _ (core_arithmetic_eq_lem_7230 j).2.2.1) _)) (matrix_linear_mem_lem_210 (u _ (core_arithmetic_eq_lem_7230 j).1) r)) (matrix_linear_mem_lem_210 hwv _))
        (by omega)
    · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
      rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
        (w j ^ G j * W) * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← h_prod_eq_hyp_10]
      refine Submodule.mul_mem_mul h_eq_hyp_5880 ?_
      have h_step_hyp_7972 : t j * h j ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
        matrix_linear_mem_lem_2106 (u _ (core_arithmetic_eq_lem_7230 j).2.2.1) (u _ (core_arithmetic_eq_lem_7230 j).1)
      exact matrix_linear_mem_lem_1910 (matrix_linear_mem_lem_2106 (matrix_linear_mem_lem_2106 (matrix_linear_mem_lem_2106 h_mem_hyp_2030 (matrix_linear_mem_lem_210 h_step_hyp_7972 m))
        (matrix_linear_mem_lem_210 (u _ (core_arithmetic_eq_lem_7230 j).2.2.2.1) s)) (matrix_linear_mem_lem_210 (u _ (core_arithmetic_eq_lem_7230 j).2.2.2.2.1) _))
        (by omega)

end Arithmetic2.V.WittSubspaceNs60
