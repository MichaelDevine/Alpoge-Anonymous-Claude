module
public import Proofs.WittSubspace.Subspace2Poly118
public import Proofs.WittSubspace.Subspace2FinPlaceEqPart2
public import Proofs.WittSubspace.Subspace2WittSubspaceLePart5

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {K : Type} [Field K]

private theorem combinatorics_graph_prop_lem_492 (g : K → ℝ) {n r : ℕ} (α : Fin n → K) (f : Fin r → Fin n) :
    ⨆ j : Fin (r + 1), g ((Fin.cons 1 (α ∘ f) : Fin (r + 1) → K) j) ≤
      ⨆ j : Fin (n + 1), g ((Fin.cons 1 α : Fin (n + 1) → K) j) := by
  have hb := (Set.finite_range fun j : Fin (n + 1) => g ((Fin.cons 1 α : Fin (n + 1) → K) j)).bddAbove
  refine ciSup_le fun j => ?_
  refine Fin.cases ?_ (fun j' => ?_) j
  · exact le_ciSup_of_le hb 0 (by simp)
  · exact le_ciSup_of_le hb (f j').succ (by simp)

variable [NumberField K]

private theorem poly_le_lem_16 {n r : ℕ} (α : Fin n → K) (f : Fin r → Fin n) : formHeight (α ∘ f) ≤ formHeight α :=
  witt_subspace_le_of_inf_place_fin_place_lem_6 _ _ (fun w => combinatorics_graph_prop_lem_492 (fun y => w y) α f)
    (fun v => combinatorics_graph_prop_lem_492 (fun y => v y) α f)

private theorem witt_subspace_le_of_poly_lem_2 {n : ℕ} (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : 0 ≤ coeffSumPolyDef e α P :=
  add_nonneg (witt_subspace_le_lem_472 α) (Finset.sum_nonneg fun i _ => witt_subspace_le_lem_472 _)

private theorem combinatorics_graph_le_of_poly_inj_lem {n r : ℕ} (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K)
    {f : Fin r → Fin n} (hf : Function.Injective f) : coeffSumPolyDef e (α ∘ f) (P ∘ f) ≤ coeffSumPolyDef e α P := by
  classical
  unfold coeffSumPolyDef
  have h1 := poly_le_lem_16 α f
  have h2 : ∑ j, formHeight (fun i : Fin (e + 1) => ((P ∘ f) j).coeff i) ≤
      ∑ i, formHeight (fun j : Fin (e + 1) => (P i).coeff j) := by
    have core_arithmetic_eq_of_has_deriv_lem := Finset.sum_image (s := Finset.univ) (g := f)
      (f := fun i => formHeight (fun j : Fin (e + 1) => (P i).coeff j)) (fun a _ b _ h => hf h)
    simp only [Function.comp_apply] at core_arithmetic_eq_of_has_deriv_lem ⊢
    rw [← core_arithmetic_eq_of_has_deriv_lem]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => witt_subspace_le_lem_472 _)
  linarith

private theorem sum_ne_zero_of_poly_discr_lem {R : ℕ → ℕ → ℕ → ℕ} (hR : IsWittSubspaceEqPred1536 R) {n e d : ℕ}
    (hd : Module.finrank ℚ K = d) (α : Fin n → K) (P : Fin n → Polynomial K) (hα : IsWittSubspaceNeZeroPred44 α)
    (IsPolyCoeffNatDegLePred6 : ∀ i, (P i).natDegree ≤ e) {k : ℕ}
    (hk : ((wittSubspaceDef_826 R n e d : ℝ) + 1) * (1 + coeffSumPolyDef e α P + Real.log |(discr K : ℝ)|) ≤ k)
    {r : ℕ} (g : Fin r → Fin n) (hg : Function.Injective g) (coeff_ne_zero_of_val_lem : ∀ j, (P (g j)).eval (k : K) ≠ 0)
    (hr : 0 < r) : ∑ j, (P (g j)).eval (k : K) * α (g j) ^ k ≠ 0 := by
  intro h0
  have hα' : IsWittSubspaceNeZeroPred44 (α ∘ g) :=
    ⟨fun j => hα.1 _, fun i j hij q hq => hα.2 _ _ (hg.ne hij) q hq⟩
  have hb := hR r e d K hd (α ∘ g) (P ∘ g) hα' (fun j => IsPolyCoeffNatDegLePred6 _) (k : ℤ)
    (by simpa [Function.comp_apply, zpow_natCast] using h0) ⟨⟨0, hr⟩, by simpa using coeff_ne_zero_of_val_lem _⟩
  have hb' : (k : ℝ) ≤ R r e d * (1 + coeffSumPolyDef e (α ∘ g) (P ∘ g) + Real.log |(discr K : ℝ)|) :=
    le_trans (le_of_eq (by simp)) hb
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_injective g hg
  have h_le_hyp_14146 : (R r e d : ℝ) ≤ wittSubspaceDef_826 R n e d := by
    exact_mod_cast Finset.le_sup (f := fun n' => R n' e d) (Finset.mem_range.2 (by omega))
  have hH := combinatorics_graph_le_of_poly_inj_lem e α P hg
  have h_ne_zero_hyp_280 := witt_subspace_le_of_poly_lem_2 e (α ∘ g) (P ∘ g)
  have hD := discr_abs_le_lem_22 (K := K)
  have h1 : (R r e d : ℝ) * (1 + coeffSumPolyDef e (α ∘ g) (P ∘ g) + Real.log |(discr K : ℝ)|) ≤
      wittSubspaceDef_826 R n e d * (1 + coeffSumPolyDef e α P + Real.log |(discr K : ℝ)|) :=
    mul_le_mul h_le_hyp_14146 (by linarith) (by linarith) (Nat.cast_nonneg _)
  nlinarith

theorem combinatorics_graph_eq_lem_4550 : IsPolyDiscrFinrankExistsPred := by
  classical
  intro R hR K _ _ n e d hd α P hα IsPolyCoeffNatDegLePred6 k hk hex
  set S := Finset.univ.filter fun i => (P i).eval (k : K) ≠ 0 with hS
  let ι : Fin S.card → Fin n := fun l => (S.equivFin.symm l : Fin n)
  have hι : Function.Injective ι := Subtype.val_injective.comp S.equivFin.symm.injective
  have coeff_ne_zero_of_val_lem : ∀ l, (P (ι l)).eval (k : K) ≠ 0 := fun l => (Finset.mem_filter.1 (S.equivFin.symm l).2).2
  have hsub : ∀ J : Finset (Fin S.card), J.Nonempty → ∑ l ∈ J, polyDef_118 α P ι k l ≠ 0 := by
    intro J matrix_eq_zero_lem_168
    have h := sum_ne_zero_of_poly_discr_lem hR hd α P hα IsPolyCoeffNatDegLePred6 hk (fun j => ι (J.equivFin.symm j))
      (hι.comp (Subtype.val_injective.comp J.equivFin.symm.injective)) (fun j => coeff_ne_zero_of_val_lem _)
      (Finset.card_pos.2 matrix_eq_zero_lem_168)
    have heq : ∑ j, (P (ι (J.equivFin.symm j))).eval (k : K) * α (ι (J.equivFin.symm j)) ^ k =
        ∑ l ∈ J, polyDef_118 α P ι k l := by
      rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp J.equivFin.symm]
      rfl
    rwa [heq] at h
  have hsum : ∑ i, (P i).eval (k : K) * α i ^ k = ∑ l, polyDef_118 α P ι k l := by
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => (P i).eval (k : K) ≠ 0)
      (fun i _ h hz => h (by rw [hz, zero_mul]))]
    rw [← hS, ← Finset.sum_coe_sort S, ← Equiv.sum_comp S.equivFin.symm]
    rfl
  obtain ⟨i₀, hi₀⟩ := hex
  have h_mem_hyp_3444 : i₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨i₀, h_mem_hyp_3444⟩
  have hu : ∑ l, polyDef_118 α P ι k l ≠ 0 := hsub Finset.univ ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  refine ⟨S.card, ι, hι, coeff_ne_zero_of_val_lem, fun i hi => ⟨S.equivFin ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩,
    by simp [ι]⟩, hsum, fun l => mul_ne_zero (coeff_ne_zero_of_val_lem l) (pow_ne_zero _ (hα.1 _)), hu, ?_⟩
  set y := polyDef_118 α P ι k with hy
  set x : Fin (S.card + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
  intro I hI h_step_hyp_37866
  set J := Finset.univ.filter fun l : Fin S.card => l.succ ∈ I with matrix_eq_zero_lem_168
  have hsplit : ∑ i ∈ I, x i = (if (0 : Fin (S.card + 1)) ∈ I then -(∑ l, y l) else 0) + ∑ l ∈ J, y l := by
    have h1 : ∑ i ∈ I, x i = ∑ i, if i ∈ I then x i else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Fin.sum_univ_succ, matrix_eq_zero_lem_168, Finset.sum_filter]
    simp only [hx, Fin.cons_zero, Fin.cons_succ]
  rw [hsplit]
  by_cases h0 : (0 : Fin (S.card + 1)) ∈ I
  ·
    rw [if_pos h0]
    obtain ⟨i, hi⟩ : ∃ i, i ∉ I := by
      by_contra h
      push_neg at h
      exact h_step_hyp_37866 (Finset.eq_univ_of_forall h)
    have matrix_linear_eq_zero_lem_1390 : i ≠ 0 := fun h => hi (h ▸ h0)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 matrix_linear_eq_zero_lem_1390
    have hc : (Jᶜ).Nonempty := ⟨l, by simp [matrix_eq_zero_lem_168, hi]⟩
    have hcomp := Finset.sum_add_sum_compl J y
    have hne' := hsub _ hc
    intro hz
    apply hne'
    linear_combination hcomp - hz
  · rw [if_neg h0, zero_add]
    obtain ⟨i, hi⟩ := hI
    have matrix_linear_eq_zero_lem_1390 : i ≠ 0 := fun h => h0 (h ▸ hi)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 matrix_linear_eq_zero_lem_1390
    exact hsub J ⟨l, by simp [matrix_eq_zero_lem_168, hi]⟩

end Arithmetic2.Roth.Subspace2
