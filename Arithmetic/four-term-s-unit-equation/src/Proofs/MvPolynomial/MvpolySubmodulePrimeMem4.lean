module
public import Proofs.WittVector.WittNumberFieldPlace2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_309.AuxNs279
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial Finset

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem aux_mem_lem_262 {Q : AuxStruct4 K dep} {γ γ' : ℝ} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ submoduleDef_45 p dep K ω γ' := by
  rw [submoduleDef_45, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show aux_sym_377 p ω m ≤ γ from hQ hm).trans h

omit [Fact p.Prime] in
theorem aux_mem_lem_1878 {c m m' : ℕ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ submoduleDef_45 p dep K ω ((m' * c : ℕ) : ℝ) :=
  aux_mem_lem_262 hQ (by exact_mod_cast Nat.mul_le_mul_right c h)

theorem aux_mem_lem_2073 {c m m' : ℕ} {Q R : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω ((m * c : ℕ) : ℝ))
    (hR : R ∈ submoduleDef_45 p dep K ω ((m' * c : ℕ) : ℝ)) : Q * R ∈ submoduleDef_45 p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  aux_mem_lem_262 (aux_sym_3570 hQ hR) (le_of_eq (by push_cast; ring))

theorem aux_mem_lem_225 {c m : ℕ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω ((m * c : ℕ) : ℝ)) (N : ℕ) :
    Q ^ N ∈ submoduleDef_45 p dep K ω ((N * m * c : ℕ) : ℝ) :=
  aux_mem_lem_262 (aux_mem_lem_1507 hQ N) (le_of_eq (by push_cast; ring))

theorem sum_prod_mem_of_finset_lem_3 {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → AuxStruct4 K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ submoduleDef_45 p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ submoduleDef_45 p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (1 : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K ω 0 := by
      simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0
    simpa using h1
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact aux_mem_lem_2073 (hf i (mem_insert_self i s)) (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))

end aux_sym_5167.V.aux_sym_309.AuxNs279

namespace aux_sym_5167.V.aux_sym_309
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial Finset aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.V.aux_sym_309.AuxNs279

theorem aux_decl_733 : auxDef_5819 := by
  intro d a c G
  refine ⟨(1 + 4 * ∑ i : Fin d, (a + G i + d * G i)) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg aux_sym_3246 F j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i : Fin d, (a + G i + d * G i) := ⟨_, rfl⟩
  rw [← hS]
  show F ((j : ℕ) + 1) ∈ _ ∧ F ((j : ℕ) + 1) ∈ _
  have u : ∀ y : AuxNs536 K n ι, y ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ submoduleDef_45 p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  obtain ⟨B, hB⟩ : ∃ B : ℕ → Fin d → AuxNs536 K n ι, B = fun (j' : ℕ) (i : Fin d) =>
      if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a := ⟨_, rfl⟩
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun j' => by subst hB; rfl
  have h_step_29356 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i => by
    calc ∑ _i' ∈ univ.erase i, G i * 1 ≤ ∑ _i' : Fin d, G i * 1 := sum_le_sum_of_subset (erase_subset _ _)
      _ = d * G i := by simp
  have h_step_676 : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      submoduleDef_45 p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    sum_prod_mem_of_finset_lem_3 _ (fun i' => w i' ^ G i) (fun _ => G i * 1)
      fun i' _ => aux_mem_lem_225 (u _ (aux_sym_3246 i').2.2.2.1) (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d), B j' i ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    rw [hB]
    dsimp only
    split_ifs
    · exact aux_mem_lem_1878 (aux_mem_lem_2073 (aux_mem_lem_225 (u _ (aux_sym_3246 i).2.1) (a + G i)) (h_step_676 i))
        (Nat.add_le_add (Nat.mul_one _).le (h_step_29356 i))
    · exact aux_mem_lem_1878 (aux_mem_lem_225 (u _ (aux_sym_3246 i).1) a)
        (Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.mul_one a).le))
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i => by
    rw [hS]; exact single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have aux_sym_10470 : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := by
    rw [hS]; exact sum_le_sum_of_subset (erase_subset _ _)
  have h_step_35926 : ∀ j' : ℕ, F j' ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := fun j' => by
    rw [hF, hS]
    exact aux_mem_lem_2073 (u _ hg) (sum_prod_mem_of_finset_lem_3 univ _ _ fun i _ => hfac j' i)
  refine ⟨aux_mem_lem_1878 (h_step_35926 _) (by omega), ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = a + G j := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ∏ i' ∈ univ.erase j, w i' ^ G j := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = g * ∏ i ∈ univ.erase j, B j i := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = t j * h j + w j * v j := ⟨_, rfl⟩
  have h_step_51467 : B j j = h j ^ a := by rw [hB]; simp
  have h_step_16592 : B (j + 1) j = ℓ j ^ N * W := by rw [hB, hN, hW]; simp
  have h_step_3820 : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := by
    intro i hi
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    rw [hB]
    dsimp only
    split_ifs <;> first | rfl | (exfalso; omega)
  have h_step_28428 : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), h_step_51467, hR]; ring
  have h_step_41658 : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), h_step_16592, hR, prod_congr rfl h_step_3820]; ring
  have h_step_26812 : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [hW, ← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have h_step_26250 : R ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) := by
    rw [hR]
    exact aux_mem_lem_1878 (aux_mem_lem_2073 (u _ hg) (sum_prod_mem_of_finset_lem_3 _ _ _ fun i _ => hfac j i)) (by omega)
  have h_step_52881 : W ∈ submoduleDef_45 p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) := by
    rw [hW]; exact aux_mem_lem_1878 (h_step_676 j) ((h_step_29356 j).trans (le_trans (Nat.le_add_left _ _) (he j)))
  have hxm : x ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := by
    rw [hx]
    exact Submodule.add_mem _ (aux_mem_lem_2073 (u _ (aux_sym_3246 j).2.2.1) (u _ (aux_sym_3246 j).1))
      (aux_mem_lem_2073 (u _ (aux_sym_3246 j).2.2.2.1) (u _ (aux_sym_3246 j).2.2.2.2.1))
  have h_step_44574 : N ≤ S := by rw [hN]; exact le_trans (Nat.le_add_right _ _) (he j)
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have h_step_33833 : (∏ i, w i) ^ G j ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have h_step_45446 : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hx ▸ (aux_sym_3246 j).2.2.2.2.2))
  have h_step_41530 : R * h j ^ a ∈ T := by rw [← h_step_28428]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have h_step_54523 := geom_sum₂_mul (ℓ j) x N
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [h_step_41658]; linear_combination (-(R * W)) * h_step_54523
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul h_step_45446 ?_) ?_
  ·
    have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        submoduleDef_45 p (fun _ : ι => n) K 1 (((2 * N) * c : ℕ) : ℝ) := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have aux_sym_11024 := mem_range.1 hi
      exact aux_mem_lem_1878 (aux_mem_lem_2073 (aux_mem_lem_225 (u _ (aux_sym_3246 j).2.1) i) (aux_mem_lem_225 hxm _))
        (by omega)
    exact aux_mem_lem_1878 (aux_mem_lem_2073 (aux_mem_lem_2073 h_step_26250 h_step_52881) hsum) (by omega)
  ·
    rw [hx, add_pow, mul_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [show R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m) * ((N.choose m : ℕ) : AuxNs536 K n ι)) =
      N.choose m • (R * W * ((t j * h j) ^ m * (w j * v j) ^ (N - m))) by rw [nsmul_eq_mul]; ring]
    refine nsmul_mem ?_ _
    have hwv : w j * v j ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
      aux_mem_lem_2073 (u _ (aux_sym_3246 j).2.2.2.1) (u _ (aux_sym_3246 j).2.2.2.2.1)
    by_cases ham : a ≤ m
    · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
      rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
        (R * h j ^ a) * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
      refine Submodule.mul_mem_mul h_step_41530 ?_
      exact aux_mem_lem_1878 (aux_mem_lem_2073 (aux_mem_lem_2073 (aux_mem_lem_2073 h_step_52881
        (aux_mem_lem_225 (u _ (aux_sym_3246 j).2.2.1) _)) (aux_mem_lem_225 (u _ (aux_sym_3246 j).1) r)) (aux_mem_lem_225 hwv _))
        (by omega)
    · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
      rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
        (w j ^ G j * W) * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← h_step_26812]
      refine Submodule.mul_mem_mul h_step_33833 ?_
      have h_step_7003 : t j * h j ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) :=
        aux_mem_lem_2073 (u _ (aux_sym_3246 j).2.2.1) (u _ (aux_sym_3246 j).1)
      exact aux_mem_lem_1878 (aux_mem_lem_2073 (aux_mem_lem_2073 (aux_mem_lem_2073 h_step_26250 (aux_mem_lem_225 h_step_7003 m))
        (aux_mem_lem_225 (u _ (aux_sym_3246 j).2.2.2.1) s)) (aux_mem_lem_225 (u _ (aux_sym_3246 j).2.2.2.2.1) _))
        (by omega)

end aux_sym_5167.V.aux_sym_309
