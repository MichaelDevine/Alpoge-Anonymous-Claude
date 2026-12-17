import Proofs.WittVector.WittNumberFieldPlace18

noncomputable section

namespace aux_sym_4781.aux_sym_5681.aux_sym_309

open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial Finset
open aux_sym_4781.aux_sym_8528 (auxDef_4972)

section Degree

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

omit [Fact p.Prime] in
private theorem aux_mem_lem_262 {Q : AuxStruct4 K dep} {γ γ' : ℝ} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) (h : γ ≤ γ') :
    Q ∈ submoduleDef_45 p dep K ω γ' := by
  rw [submoduleDef_45, MvPolynomial.mem_restrictSupport_iff] at hQ ⊢
  exact fun m hm => (show aux_sym_377 p ω m ≤ γ from hQ hm).trans h

omit [Fact p.Prime] in
theorem aux_mem_lem_1878 {c m m' : ℕ} {Q : AuxStruct4 K dep}
    (hQ : Q ∈ submoduleDef_45 p dep K ω ((m * c : ℕ) : ℝ)) (h : m ≤ m') :
    Q ∈ submoduleDef_45 p dep K ω ((m' * c : ℕ) : ℝ) :=
  aux_mem_lem_262 hQ (by exact_mod_cast Nat.mul_le_mul_right c h)

theorem aux_mem_lem_2073 {c m m' : ℕ} {Q R : AuxStruct4 K dep}
    (hQ : Q ∈ submoduleDef_45 p dep K ω ((m * c : ℕ) : ℝ)) (hR : R ∈ submoduleDef_45 p dep K ω ((m' * c : ℕ) : ℝ)) :
    Q * R ∈ submoduleDef_45 p dep K ω (((m + m') * c : ℕ) : ℝ) :=
  aux_mem_lem_262 (aux_sym_3570 hQ hR) (le_of_eq (by push_cast; ring))

theorem aux_mem_lem_225 {c m : ℕ} {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω ((m * c : ℕ) : ℝ))
    (N : ℕ) : Q ^ N ∈ submoduleDef_45 p dep K ω ((N * m * c : ℕ) : ℝ) :=
  aux_mem_lem_262 (aux_mem_lem_1507 hQ N) (le_of_eq (by push_cast; ring))

theorem sum_prod_mem_of_finset_lem_3 {κ : Type} {c : ℕ} (s : Finset κ) (f : κ → AuxStruct4 K dep) (m : κ → ℕ)
    (hf : ∀ i ∈ s, f i ∈ submoduleDef_45 p dep K ω ((m i * c : ℕ) : ℝ)) :
    ∏ i ∈ s, f i ∈ submoduleDef_45 p dep K ω (((∑ i ∈ s, m i) * c : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_1507 (Submodule.zero_mem (submoduleDef_45 p dep K ω 0)) 0
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact aux_mem_lem_2073 (hf i (mem_insert_self i s))
      (ih fun i' hi' => hf i' (mem_insert_of_mem hi'))

end Degree

theorem aux_decl_733 (d a c : ℕ) (G : Fin d → ℕ) : ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type)
    [Field K] (n : ℕ) (I : Submodule K (auxDef_4972 K n ι)) (g : auxDef_4972 K n ι)
    (h ℓ t w v : Fin d → auxDef_4972 K n ι),
    g ∈ submoduleDef_45 p _ K 1 c →
    (∀ i, h i ∈ submoduleDef_45 p _ K 1 c ∧ ℓ i ∈ submoduleDef_45 p _ K 1 c ∧ t i ∈ submoduleDef_45 p _ K 1 c ∧ w i ∈ submoduleDef_45 p _ K 1 c ∧
      v i ∈ submoduleDef_45 p _ K 1 c ∧ ℓ i - (t i * h i + w i * v i) ∈ I) →
    let F : ℕ → auxDef_4972 K n ι := fun j => g * ∏ i : Fin d,
      if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
    ∀ j : Fin d, F (j + 1) ∈ submoduleDef_45 p _ K 1 k ∧
      F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) *
        submoduleDef_45 p _ K 1 k := by
  set S := ∑ i : Fin d, (a + G i + d * G i)
  refine ⟨(1 + 4 * S) * c, ?_⟩
  intro p _ K ι _ n I g h ℓ t w v hg aux_sym_3246 F j
  have hc : ∀ y : auxDef_4972 K n ι, y ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (c : ℝ) →
      y ∈ submoduleDef_45 p (fun _ : ι => n) K 1 ((1 * c : ℕ) : ℝ) := fun y hy => by simpa using hy
  replace hg := hc _ hg
  choose hh hℓ ht hw aux_sym_6589 hI using aux_sym_3246
  replace hh := fun i => hc _ (hh i)
  replace hℓ := fun i => hc _ (hℓ i)
  replace ht := fun i => hc _ (ht i)
  replace hw := fun i => hc _ (hw i)
  replace aux_sym_6589 := fun i => hc _ (aux_sym_6589 i)
  set B : ℕ → Fin d → auxDef_4972 K n ι := fun j' i =>
    if (i : ℕ) < j' then ℓ i ^ (a + G i) * ∏ i' ∈ univ.erase i, w i' ^ G i else h i ^ a with hB
  have hF : ∀ j' : ℕ, F j' = g * ∏ i, B j' i := fun _ => rfl
  have h_step_29356 : ∀ i : Fin d, ∑ _i' ∈ univ.erase i, G i * 1 ≤ d * G i := fun i =>
    (sum_le_sum_of_subset (erase_subset _ _)).trans (by simp)
  have h_step_676 : ∀ i : Fin d, ∏ i' ∈ univ.erase i, w i' ^ G i ∈
      submoduleDef_45 p (fun _ : ι => n) K 1 (((∑ _i' ∈ univ.erase i, G i * 1) * c : ℕ) : ℝ) := fun i =>
    sum_prod_mem_of_finset_lem_3 _ _ _ fun i' _ => aux_mem_lem_225 (hw i') (G i)
  have hfac : ∀ (j' : ℕ) (i : Fin d),
      B j' i ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (((a + G i + d * G i) * c : ℕ) : ℝ) := by
    intro j' i
    simp only [hB]
    split_ifs
    · exact aux_mem_lem_1878 (aux_mem_lem_2073 (aux_mem_lem_225 (hℓ i) (a + G i)) (h_step_676 i))
        (by have := h_step_29356 i; omega)
    · exact aux_mem_lem_1878 (aux_mem_lem_225 (hh i) a) (by omega)
  have he : ∀ i : Fin d, a + G i + d * G i ≤ S := fun i =>
    single_le_sum (f := fun i => a + G i + d * G i) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have aux_sym_10470 : ∑ i ∈ univ.erase j, (a + G i + d * G i) ≤ S := sum_le_sum_of_subset (erase_subset _ _)
  refine ⟨aux_mem_lem_1878 (aux_mem_lem_2073 hg (sum_prod_mem_of_finset_lem_3 univ _ _ fun i _ => hfac _ i))
    (by omega), ?_⟩
  set N := a + G j
  set W := ∏ i' ∈ univ.erase j, w i' ^ G j
  set R := g * ∏ i ∈ univ.erase j, B j i with hR
  set x := t j * h j + w j * v j with hx
  have h_step_3820 : ∀ i ∈ univ.erase j, B (j + 1) i = B j i := fun i hi => by
    have hij : (i : ℕ) ≠ j := Fin.val_ne_of_ne (ne_of_mem_erase hi)
    simp only [hB, show (i : ℕ) < j + 1 ↔ (i : ℕ) < j by omega]
  have h_step_28428 : F j = R * h j ^ a := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR]; simp [hB]; ring
  have h_step_41658 : F ((j : ℕ) + 1) = R * (ℓ j ^ N * W) := by
    rw [hF, ← mul_prod_erase univ _ (mem_univ j), hR, prod_congr rfl h_step_3820]; simp [hB]; ring
  have h_step_26812 : (∏ i, w i) ^ G j = w j ^ G j * W := by
    rw [← prod_pow, mul_prod_erase univ (fun i => w i ^ G j) (mem_univ j)]
  have h_step_26250 : R ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (((1 + S) * c : ℕ) : ℝ) :=
    aux_mem_lem_1878 (aux_mem_lem_2073 hg (sum_prod_mem_of_finset_lem_3 _ _ _ fun i _ => hfac j i)) (by omega)
  have h_step_52881 : W ∈ submoduleDef_45 p (fun _ : ι => n) K 1 ((S * c : ℕ) : ℝ) :=
    aux_mem_lem_1878 (h_step_676 j) (by have := h_step_29356 j; have := he j; omega)
  have h_step_7003 := aux_mem_lem_2073 (ht j) (hh j)
  have hwv := aux_mem_lem_2073 (hw j) (aux_sym_6589 j)
  have hxm : x ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (((1 + 1) * c : ℕ) : ℝ) := Submodule.add_mem _ h_step_7003 hwv
  have h_step_44574 : N ≤ S := by have := he j; omega
  set T := Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F (j : ℕ)}
  have h_step_33833 : (∏ i, w i) ^ G j ∈ T :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have h_step_45446 : ℓ j - x ∈ T := Submodule.mem_sup_left (Submodule.mem_sup_right (hI j))
  have h_step_41530 : R * h j ^ a ∈ T := h_step_28428 ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hsplit : F ((j : ℕ) + 1) =
      (ℓ j - x) * (R * W * ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i)) + R * W * x ^ N := by
    rw [h_step_41658]; linear_combination (-(R * W)) * geom_sum₂_mul (ℓ j) x N
  rw [hsplit]
  refine Submodule.add_mem _ (Submodule.mul_mem_mul h_step_45446 ?_) ?_
  · have hsum : ∑ i ∈ range N, ℓ j ^ i * x ^ (N - 1 - i) ∈
        submoduleDef_45 p (fun _ : ι => n) K 1 ((2 * N * c : ℕ) : ℝ) :=
      Submodule.sum_mem _ fun i hi => aux_mem_lem_1878
        (aux_mem_lem_2073 (aux_mem_lem_225 (hℓ j) i) (aux_mem_lem_225 hxm _))
        (by have := mem_range.1 hi; omega)
    exact aux_mem_lem_1878 (aux_mem_lem_2073 (aux_mem_lem_2073 h_step_26250 h_step_52881) hsum) (by omega)
  rw [hx, add_pow, mul_sum (range (N + 1))]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hmN : m ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [mul_comm _ ((N.choose m : ℕ) : auxDef_4972 K n ι), ← mul_assoc, mul_comm (R * W), mul_assoc,
    ← nsmul_eq_mul]
  refine nsmul_mem ?_ _
  by_cases ham : a ≤ m
  · obtain ⟨r, rfl⟩ : ∃ r, m = a + r := ⟨m - a, by omega⟩
    rw [show R * W * ((t j * h j) ^ (a + r) * (w j * v j) ^ (N - (a + r))) =
      R * h j ^ a * (W * t j ^ (a + r) * h j ^ r * (w j * v j) ^ (N - (a + r))) by ring]
    exact Submodule.mul_mem_mul h_step_41530 <| aux_mem_lem_1878
      (aux_mem_lem_2073 (aux_mem_lem_2073 (aux_mem_lem_2073 h_step_52881 (aux_mem_lem_225 (ht j) _))
        (aux_mem_lem_225 (hh j) r)) (aux_mem_lem_225 hwv _)) (by omega)
  · obtain ⟨s, hs⟩ : ∃ s, N - m = G j + s := ⟨a - m, by omega⟩
    rw [hs, show R * W * ((t j * h j) ^ m * (w j * v j) ^ (G j + s)) =
      w j ^ G j * W * (R * (t j * h j) ^ m * w j ^ s * v j ^ (G j + s)) by ring, ← h_step_26812]
    exact Submodule.mul_mem_mul h_step_33833 <| aux_mem_lem_1878
      (aux_mem_lem_2073 (aux_mem_lem_2073 (aux_mem_lem_2073 h_step_26250 (aux_mem_lem_225 h_step_7003 m))
        (aux_mem_lem_225 (hw j) s)) (aux_mem_lem_225 (aux_sym_6589 j) _)) (by omega)

end aux_sym_4781.aux_sym_5681.aux_sym_309
