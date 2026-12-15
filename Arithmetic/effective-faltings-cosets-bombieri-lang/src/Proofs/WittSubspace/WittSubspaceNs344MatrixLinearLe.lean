module
public import Proofs.WittSubspace.WittSubspaceNs344WittSubspaceNs12

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {ι : Type}

theorem matrix_linear_le_lem_754 {γ γ' : ℝ} (h : γ ≤ γ') :
    IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 γ ≤ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

private theorem submodule_le_lem_22 (γ γ' : ℝ) :
    IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 γ * IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 γ' ≤ IsSubmoduleAbsLePred p (fun _ : ι => n) K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ hx _ hy => witt_subspace_mem_lem_190 hx hy

theorem witt_subspace_le_lem_962 {κ : Type} {t t' : ℝ} (h : t ≤ t') (k : ℕ) (r : ArtinGaloisNs1088 p κ (MatrixLinearNs166 K n ι)) :
    IsConvexMeasureLePred100 p K n t' k r ≤ IsConvexMeasureLePred100 p K n t k r :=
  Submodule.map_mono (inf_le_inf_right _ fun _ hQ => supp_iff_lem_72.2 fun a ha => h.trans (supp_iff_lem_72.1 hQ a ha))

theorem coeff_eq_of_witt_prime_lem_8 {S : Type} [CommRing S] (x : WittVector p S) (e : ℕ) : (x ^ e).coeff 0 = x.coeff 0 ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, WittVector.one_coeff_zero]
  | succ e ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem matrix_linear_eq_of_witt_mvpoly_lem {σ τ S : Type} [CommRing S] [Algebra K S] (f : σ → τ) (x : τ → WittVector p S)
    (P : MvPolynomial σ (WittVector p K)) : wittMvpolyPolyDef_6 p K x (rename f P) = wittMvpolyPolyDef_6 p K (x ∘ f) P := by
  simp only [wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_rename]

theorem witt_subspace_eq_of_witt_lem_64 {σ S : Type} [CommRing S] [Algebra K S] (x : σ → WittVector p S) (l : σ) :
    wittMvpolyPolyDef_6 p K x (X l) = x l := by
  simp only [wittMvpolyPolyDef_6, coe_eval₂Hom, eval₂_X]
end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β : Type}

def polyPolyDef_2 (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (l : β) :
    MvPolynomial (α ⊕ β) (WittVector p K) :=
  rename Sum.inl den * X (Sum.inr l) - rename Sum.inl (num l)

theorem witt_subspace_eq_of_witt_mvpoly_lem_14 (n : ℕ) (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) :
    rel p K n den num = fun l => wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p _ K) (polyPolyDef_2 den num l) := by
  funext l
  simp only [polyPolyDef_2, map_sub, map_mul, matrix_linear_eq_of_witt_mvpoly_lem, witt_subspace_eq_of_witt_lem_64]
  rfl

theorem tot_deg_le_of_witt_mvpoly_lem_4 {c : ℕ} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (l : β) :
    (polyPolyDef_2 den num l).totalDegree ≤ c + 1 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans hden) 1
  · exact (totalDegree_rename_le _ _).trans ((hnum l).trans (Nat.le_succ c))
end

theorem witt_subspace_prop_lem_2 : Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344.WittSubspaceNs12 := by
  intro hT p _ K _ _ n α β _ _ den num c e θ b A C Y I hn hden hnum hC hH hI
  classical
  obtain ⟨-, h_step_hyp_26376, h_step_hyp_30772, -, -⟩ := hT p K n
  set M := Submodule.span K {x | ∃ I', deg_ne_lem p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔
    submoduleAbsDef_20 p K n b (rel p K n den num)
  have h_step_hyp_34084 : IsConvexMeasureLePred100 p K n 1 b (rel p K n den num) = submoduleAbsDef_20 p K n b (rel p K n den num) := rfl
  have key : ∀ J : CombinatoricsGraphNs4 fun _ : α ⊕ β => n, deg_ne_lem p 1 J ≤ θ →
      D p K J (coeffDef_64 p K n den ^ e * A) ∈ M * IsSubmoduleAbsLePred p _ K 1 ((c + 2) * b : ℕ) := by
    intro J matrix_eq_zero_lem_168
    have h1 : D p K J (coeffDef_64 p K n den ^ e * A - C * Y) ∈ M * IsSubmoduleAbsLePred p _ K 1 ((c + 2) * b : ℕ) := by
      rw [witt_subspace_eq_of_witt_mvpoly_lem_14] at hH
      have := h_step_hyp_26376 (polyPolyDef_2 den num) (c + 1) b ((θ + 1 : ℕ) : ℝ) (b : ℝ) J _
        (tot_deg_le_of_witt_mvpoly_lem_4 hden hnum) hH
      rw [← witt_subspace_eq_of_witt_mvpoly_lem_14] at this
      refine mul_le_mul' ?_ (matrix_linear_le_lem_754 ?_) this
      · refine (witt_subspace_le_lem_962 ?_ b _).trans (h_step_hyp_34084.le.trans le_sup_right)
        push_cast
        linarith
      · push_cast
        linarith
    have h2 : D p K J (C * Y) ∈ M * IsSubmoduleAbsLePred p _ K 1 ((c + 2) * b : ℕ) := by
      rw [sum_mem_lem_210]
      refine Submodule.sum_mem _ fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have IsPolyCoeffNatDegLePred6 := witt_subspace_le_lem_1044 (p := p) (1 : α ⊕ β → ℝ) q.1 q.2
      rw [hq] at IsPolyCoeffNatDegLePred6
      have h0 := witt_subspace_le_lem_98 (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) q.1
      have h_deriv_hyp_28 := witt_subspace_le_lem_98 (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) q.2
      rw [mul_comm (D p K q.1 C)]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span
        (show D p K q.2 Y ∈ {x | ∃ I', deg_ne_lem p 1 I' ≤ θ ∧ x = D p K I' Y} from ⟨q.2, ?_, rfl⟩)))
        (matrix_linear_le_lem_754 ?_ (witt_subspace_mem_lem_516 q.1 hC))
      · linarith
      · have : (0 : ℝ) ≤ (c : ℝ) * b := by positivity
        push_cast
        nlinarith
    have := add_mem h1 h2
    rwa [map_sub, sub_add_cancel] at this
  have h_supp_le_hyp_2 : (rename Sum.inl (den ^ e) : MvPolynomial (α ⊕ β) (WittVector p K)).totalDegree ≤ c * e :=
    (totalDegree_rename_le _ _).trans ((totalDegree_pow _ _).trans (by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right e hden))
  have h_eq_hyp_9414 : (wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : α ⊕ β => n) K)
      (rename Sum.inl (den ^ e) : MvPolynomial (α ⊕ β) (WittVector p K))).coeff 0 ^ p ^ (n - 1) =
      coeffDef_64 p K n (β := β) den ^ e := by
    rw [matrix_linear_eq_of_witt_mvpoly_lem, map_pow, coeff_eq_of_witt_prime_lem_8, coeffDef_64, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rfl
  have hB := (h_step_hyp_30772 (rename Sum.inl (den ^ e)) (c * e) (θ + 1) A I hn h_supp_le_hyp_2 (by push_cast; linarith)).1
  rw [h_eq_hyp_9414, ← pow_mul] at hB
  have h_mem_hyp_2074 : Submodule.span K {x | ∃ I', deg_ne_lem p 1 I' ≤ deg_ne_lem p 1 I ∧ x = D p K I' (coeffDef_64 p K n den ^ e * A)} ≤
      M * IsSubmoduleAbsLePred p _ K 1 ((c + 2) * b : ℕ) :=
    Submodule.span_le.2 fun _ ⟨I', hI', hx⟩ => hx ▸ key I' (hI'.trans hI)
  refine ((mul_le_mul' h_mem_hyp_2074 le_rfl).trans ?_) hB
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((submodule_le_lem_22 _ _).trans (matrix_linear_le_lem_754 (le_of_eq ?_)))
  push_cast
  ring

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
