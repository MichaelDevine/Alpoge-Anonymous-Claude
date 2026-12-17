module
public import Proofs.WittVector.WittMvpolyMatrix12

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs2143
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.AuxNs243

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {ι : Type}

theorem aux_lem_10211 {γ γ' : ℝ} (h : γ ≤ γ') :
    submoduleDef_45 p (fun _ : ι => n) K 1 γ ≤ submoduleDef_45 p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

private theorem aux_le_lem_786 (γ γ' : ℝ) :
    submoduleDef_45 p (fun _ : ι => n) K 1 γ * submoduleDef_45 p (fun _ : ι => n) K 1 γ' ≤ submoduleDef_45 p (fun _ : ι => n) K 1 (γ + γ') :=
  Submodule.mul_le.2 fun _ hx _ hy => aux_sym_3570 hx hy

theorem aux_le_lem_7516 {κ : Type} {t t' : ℝ} (h : t ≤ t') (k : ℕ) (r : aux_sym_3628 p κ (AuxNs536 K n ι)) :
    aux_sym_8070 p K n t' k r ≤ aux_sym_8070 p K n t k r :=
  Submodule.map_mono (inf_le_inf_right _ fun _ hQ => aux_iff_lem_1923.2 fun a ha => h.trans (aux_iff_lem_1923.1 hQ a ha))

theorem coeff_of_witt_lem_6 {S : Type} [CommRing S] (x : WittVector p S) (e : ℕ) : (x ^ e).coeff 0 = x.coeff 0 ^ e := by
  induction e with
  | zero => rw [pow_zero, pow_zero, WittVector.one_coeff_zero]
  | succ e ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

theorem eq_of_witt_mvpoly_lem_2 {σ τ S : Type} [CommRing S] [Algebra K S] (f : σ → τ) (x : τ → WittVector p S)
    (P : MvPolynomial σ (WittVector p K)) : wittMvpolyRingHomDef p K x (rename f P) = wittMvpolyRingHomDef p K (x ∘ f) P := by
  simp only [wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_rename]

theorem eq_of_witt_lem_21 {σ S : Type} [CommRing S] [Algebra K S] (x : σ → WittVector p S) (l : σ) :
    wittMvpolyRingHomDef p K x (X l) = x l := by
  simp only [wittMvpolyRingHomDef, coe_eval₂Hom, eval₂_X]
end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {α β : Type}

def auxDef_3921 (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (l : β) :
    MvPolynomial (α ⊕ β) (WittVector p K) :=
  rename Sum.inl den * X (Sum.inr l) - rename Sum.inl (num l)

theorem eq_of_witt_mvpoly_lem_3 (n : ℕ) (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) :
    rel p K n den num = fun l => wittMvpolyRingHomDef p K (aux_sym_3790 p _ K) (auxDef_3921 den num l) := by
  funext l
  simp only [auxDef_3921, map_sub, map_mul, eq_of_witt_mvpoly_lem_2, eq_of_witt_lem_21]
  rfl

theorem mvpoly_le_of_witt_lem_4 {c : ℕ} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    (hden : den.totalDegree ≤ c) (hnum : ∀ l, (num l).totalDegree ≤ c) (l : β) :
    (auxDef_3921 den num l).totalDegree ≤ c + 1 := by
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    exact Nat.add_le_add_right ((totalDegree_rename_le _ _).trans hden) 1
  · exact (totalDegree_rename_le _ _).trans ((hnum l).trans (Nat.le_succ c))
end

theorem aux_lem_114 : aux_sym_5167.aux_sym_10678.AuxNs2143.AuxNs69 := by
  intro hT p _ K _ _ n α β _ _ den num c e θ b A C Y I hn hden hnum hC hH hI
  classical
  obtain ⟨-, h_step_23329, h_step_27164, -, -⟩ := hT p K n
  set M := Submodule.span K {x | ∃ I', aux_sym_377 p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔
    aux_sym_8787 p K n b (rel p K n den num)
  have h_step_30039 : aux_sym_8070 p K n 1 b (rel p K n den num) = aux_sym_8787 p K n b (rel p K n den num) := rfl
  have key : ∀ J : aux_sym_87 fun _ : α ⊕ β => n, aux_sym_377 p 1 J ≤ θ →
      D p K J (aux_sym_5221 p K n den ^ e * A) ∈ M * submoduleDef_45 p _ K 1 ((c + 2) * b : ℕ) := by
    intro J aux_sym_5952
    have h1 : D p K J (aux_sym_5221 p K n den ^ e * A - C * Y) ∈ M * submoduleDef_45 p _ K 1 ((c + 2) * b : ℕ) := by
      rw [eq_of_witt_mvpoly_lem_3] at hH
      have := h_step_23329 (auxDef_3921 den num) (c + 1) b ((θ + 1 : ℕ) : ℝ) (b : ℝ) J _
        (mvpoly_le_of_witt_lem_4 hden hnum) hH
      rw [← eq_of_witt_mvpoly_lem_3] at this
      refine mul_le_mul' ?_ (aux_lem_10211 ?_) this
      · refine (aux_le_lem_7516 ?_ b _).trans (h_step_30039.le.trans le_sup_right)
        push_cast
        linarith
      · push_cast
        linarith
    have h2 : D p K J (C * Y) ∈ M * submoduleDef_45 p _ K 1 ((c + 2) * b : ℕ) := by
      rw [aux_lem_3213]
      refine Submodule.sum_mem _ fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have aux_sym_8921 := aux_lem_25787 (p := p) (1 : α ⊕ β → ℝ) q.1 q.2
      rw [hq] at aux_sym_8921
      have h0 := aux_le_lem_931 (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) q.1
      have h_step_51736 := aux_le_lem_931 (p := p) (ω := (1 : α ⊕ β → ℝ)) (fun _ => zero_le_one) q.2
      rw [mul_comm (D p K q.1 C)]
      refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.subset_span
        (show D p K q.2 Y ∈ {x | ∃ I', aux_sym_377 p 1 I' ≤ θ ∧ x = D p K I' Y} from ⟨q.2, ?_, rfl⟩)))
        (aux_lem_10211 ?_ (aux_mem_lem_2196 q.1 hC))
      · linarith
      · have : (0 : ℝ) ≤ (c : ℝ) * b := by positivity
        push_cast
        nlinarith
    have := add_mem h1 h2
    rwa [map_sub, sub_add_cancel] at this
  have h_step_53182 : (rename Sum.inl (den ^ e) : MvPolynomial (α ⊕ β) (WittVector p K)).totalDegree ≤ c * e :=
    (totalDegree_rename_le _ _).trans ((totalDegree_pow _ _).trans (by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right e hden))
  have h_step_53719 : (wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : α ⊕ β => n) K)
      (rename Sum.inl (den ^ e) : MvPolynomial (α ⊕ β) (WittVector p K))).coeff 0 ^ p ^ (n - 1) =
      aux_sym_5221 p K n (β := β) den ^ e := by
    rw [eq_of_witt_mvpoly_lem_2, map_pow, coeff_of_witt_lem_6, aux_sym_5221, ← pow_mul, ← pow_mul, Nat.mul_comm]
    rfl
  have hB := (h_step_27164 (rename Sum.inl (den ^ e)) (c * e) (θ + 1) A I hn h_step_53182 (by push_cast; linarith)).1
  rw [h_step_53719, ← pow_mul] at hB
  have h_step_26873 : Submodule.span K {x | ∃ I', aux_sym_377 p 1 I' ≤ aux_sym_377 p 1 I ∧ x = D p K I' (aux_sym_5221 p K n den ^ e * A)} ≤
      M * submoduleDef_45 p _ K 1 ((c + 2) * b : ℕ) :=
    Submodule.span_le.2 fun _ ⟨I', hI', hx⟩ => hx ▸ key I' (hI'.trans hI)
  refine ((mul_le_mul' h_step_26873 le_rfl).trans ?_) hB
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ((aux_le_lem_786 _ _).trans (aux_lem_10211 (le_of_eq ?_)))
  push_cast
  ring

end aux_sym_5167.aux_sym_10678.AuxNs2143
