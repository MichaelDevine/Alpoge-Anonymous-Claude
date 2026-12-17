module
public import Proofs.NumberField.NumberFieldPlacePoly28
public import Proofs.NumberField.NumberFieldPlaceLinIndep
public import Proofs.NumberField.NumberFieldPlaceLogLe4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

variable {K : Type} [Field K]

private theorem i_sup_le_lem_9 (g : K → ℝ) {n r : ℕ} (α : Fin n → K) (f : Fin r → Fin n) :
    ⨆ j : Fin (r + 1), g ((Fin.cons 1 (α ∘ f) : Fin (r + 1) → K) j) ≤
      ⨆ j : Fin (n + 1), g ((Fin.cons 1 α : Fin (n + 1) → K) j) := by
  have hb := (Set.finite_range fun j : Fin (n + 1) => g ((Fin.cons 1 α : Fin (n + 1) → K) j)).bddAbove
  refine ciSup_le fun j => ?_
  refine Fin.cases ?_ (fun j' => ?_) j
  · exact le_ciSup_of_le hb 0 (by simp)
  · exact le_ciSup_of_le hb (f j').succ (by simp)

variable [NumberField K]

private theorem aux_le_lem_2675 {n r : ℕ} (α : Fin n → K) (f : Fin r → Fin n) : aux_sym_9179 (α ∘ f) ≤ aux_sym_9179 α :=
  le_of_place_lem_42 _ _ (fun w => i_sup_le_lem_9 (fun y => w y) α f)
    (fun v => i_sup_le_lem_9 (fun y => v y) α f)

private theorem le_of_poly_lem_21 {n : ℕ} (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K) : 0 ≤ aux_sym_6448 e α P :=
  add_nonneg (aux_le_lem_3861 α) (Finset.sum_nonneg fun i _ => aux_le_lem_3861 _)

private theorem le_of_poly_lem_62 {n r : ℕ} (e : ℕ) (α : Fin n → K) (P : Fin n → Polynomial K)
    {f : Fin r → Fin n} (hf : Function.Injective f) : aux_sym_6448 e (α ∘ f) (P ∘ f) ≤ aux_sym_6448 e α P := by
  classical
  unfold aux_sym_6448
  have h1 := aux_le_lem_2675 α f
  have h2 : ∑ j, aux_sym_9179 (fun i : Fin (e + 1) => ((P ∘ f) j).coeff i) ≤
      ∑ i, aux_sym_9179 (fun j : Fin (e + 1) => (P i).coeff j) := by
    have aux_sym_6739 := Finset.sum_image (s := Finset.univ) (g := f)
      (f := fun i => aux_sym_9179 (fun j : Fin (e + 1) => (P i).coeff j)) (fun a _ b _ h => hf h)
    simp only [Function.comp_apply] at aux_sym_6739 ⊢
    rw [← aux_sym_6739]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => aux_le_lem_3861 _)
  linarith

private theorem eval_sum_ne_zero_of_poly_lem {R : ℕ → ℕ → ℕ → ℕ} (hR : auxDef_13679 R) {n e d : ℕ}
    (hd : Module.finrank ℚ K = d) (α : Fin n → K) (P : Fin n → Polynomial K) (hα : auxDef_11405 α)
    (aux_sym_8921 : ∀ i, (P i).natDegree ≤ e) {k : ℕ}
    (hk : ((aux_sym_8627 R n e d : ℝ) + 1) * (1 + aux_sym_6448 e α P + Real.log |(discr K : ℝ)|) ≤ k)
    {r : ℕ} (g : Fin r → Fin n) (hg : Function.Injective g) (aux_sym_8036 : ∀ j, (P (g j)).eval (k : K) ≠ 0)
    (hr : 0 < r) : ∑ j, (P (g j)).eval (k : K) * α (g j) ^ k ≠ 0 := by
  intro h0
  have hα' : auxDef_11405 (α ∘ g) :=
    ⟨fun j => hα.1 _, fun i j hij q hq => hα.2 _ _ (hg.ne hij) q hq⟩
  have hb := hR r e d K hd (α ∘ g) (P ∘ g) hα' (fun j => aux_sym_8921 _) (k : ℤ)
    (by simpa [Function.comp_apply, zpow_natCast] using h0) ⟨⟨0, hr⟩, by simpa using aux_sym_8036 _⟩
  have hb' : (k : ℝ) ≤ R r e d * (1 + aux_sym_6448 e (α ∘ g) (P ∘ g) + Real.log |(discr K : ℝ)|) :=
    le_trans (le_of_eq (by simp)) hb
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_injective g hg
  have h_step_51115 : (R r e d : ℝ) ≤ aux_sym_8627 R n e d := by
    exact_mod_cast Finset.le_sup (f := fun n' => R n' e d) (Finset.mem_range.2 (by omega))
  have hH := le_of_poly_lem_62 e α P hg
  have h_step_8519 := le_of_poly_lem_21 e (α ∘ g) (P ∘ g)
  have hD := log_le_lem_384 (K := K)
  have h1 : (R r e d : ℝ) * (1 + aux_sym_6448 e (α ∘ g) (P ∘ g) + Real.log |(discr K : ℝ)|) ≤
      aux_sym_8627 R n e d * (1 + aux_sym_6448 e α P + Real.log |(discr K : ℝ)|) :=
    mul_le_mul h_step_51115 (by linarith) (by linarith) (Nat.cast_nonneg _)
  nlinarith

theorem aux_lem_24104 : numberFieldPolyFinrankDef_39 := by
  classical
  intro R hR K _ _ n e d hd α P hα aux_sym_8921 k hk hex
  set S := Finset.univ.filter fun i => (P i).eval (k : K) ≠ 0 with hS
  let ι : Fin S.card → Fin n := fun l => (S.equivFin.symm l : Fin n)
  have hι : Function.Injective ι := Subtype.val_injective.comp S.equivFin.symm.injective
  have aux_sym_8036 : ∀ l, (P (ι l)).eval (k : K) ≠ 0 := fun l => (Finset.mem_filter.1 (S.equivFin.symm l).2).2
  have hsub : ∀ J : Finset (Fin S.card), J.Nonempty → ∑ l ∈ J, polyEvalDef_30 α P ι k l ≠ 0 := by
    intro J aux_sym_5952
    have h := eval_sum_ne_zero_of_poly_lem hR hd α P hα aux_sym_8921 hk (fun j => ι (J.equivFin.symm j))
      (hι.comp (Subtype.val_injective.comp J.equivFin.symm.injective)) (fun j => aux_sym_8036 _)
      (Finset.card_pos.2 aux_sym_5952)
    have heq : ∑ j, (P (ι (J.equivFin.symm j))).eval (k : K) * α (ι (J.equivFin.symm j)) ^ k =
        ∑ l ∈ J, polyEvalDef_30 α P ι k l := by
      rw [← Finset.sum_coe_sort J, ← Equiv.sum_comp J.equivFin.symm]
      rfl
    rwa [heq] at h
  have hsum : ∑ i, (P i).eval (k : K) * α i ^ k = ∑ l, polyEvalDef_30 α P ι k l := by
    rw [← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => (P i).eval (k : K) ≠ 0)
      (fun i _ h hz => h (by rw [hz, zero_mul]))]
    rw [← hS, ← Finset.sum_coe_sort S, ← Equiv.sum_comp S.equivFin.symm]
    rfl
  obtain ⟨i₀, hi₀⟩ := hex
  have h_step_44710 : i₀ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨i₀, h_step_44710⟩
  have hu : ∑ l, polyEvalDef_30 α P ι k l ≠ 0 := hsub Finset.univ ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  refine ⟨S.card, ι, hι, aux_sym_8036, fun i hi => ⟨S.equivFin ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩,
    by simp [ι]⟩, hsum, fun l => mul_ne_zero (aux_sym_8036 l) (pow_ne_zero _ (hα.1 _)), hu, ?_⟩
  set y := polyEvalDef_30 α P ι k with hy
  set x : Fin (S.card + 1) → K := Fin.cons (-(∑ l, y l)) y with hx
  intro I hI h_step_33445
  set J := Finset.univ.filter fun l : Fin S.card => l.succ ∈ I with aux_sym_5952
  have hsplit : ∑ i ∈ I, x i = (if (0 : Fin (S.card + 1)) ∈ I then -(∑ l, y l) else 0) + ∑ l ∈ J, y l := by
    have h1 : ∑ i ∈ I, x i = ∑ i, if i ∈ I then x i else 0 := by
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, Fin.sum_univ_succ, aux_sym_5952, Finset.sum_filter]
    simp only [hx, Fin.cons_zero, Fin.cons_succ]
  rw [hsplit]
  by_cases h0 : (0 : Fin (S.card + 1)) ∈ I
  ·
    rw [if_pos h0]
    obtain ⟨i, hi⟩ : ∃ i, i ∉ I := by
      by_contra h
      push_neg at h
      exact h_step_33445 (Finset.eq_univ_of_forall h)
    have aux_sym_8999 : i ≠ 0 := fun h => hi (h ▸ h0)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 aux_sym_8999
    have hc : (Jᶜ).Nonempty := ⟨l, by simp [aux_sym_5952, hi]⟩
    have hcomp := Finset.sum_add_sum_compl J y
    have hne' := hsub _ hc
    intro hz
    apply hne'
    linear_combination hcomp - hz
  · rw [if_neg h0, zero_add]
    obtain ⟨i, hi⟩ := hI
    have aux_sym_8999 : i ≠ 0 := fun h => h0 (h ▸ hi)
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 aux_sym_8999
    exact hsub J ⟨l, by simp [aux_sym_5952, hi]⟩

end aux_sym_5167.AuxNs191.AuxNs380
