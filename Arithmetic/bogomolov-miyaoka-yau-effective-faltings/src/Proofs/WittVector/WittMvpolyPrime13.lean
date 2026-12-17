import Proofs.NumberField.NumberFieldMvpolyPrime2
import Proofs.MvPolynomial.MvpolySubmodulePrime3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_10514

namespace AuxNs4340
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
theorem eval_lem_31 [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type} {u : σ → WittVector p (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) n T) γ m (u i))
    {P : MvPolynomial σ (AuxNs265 p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) n T) (e * γ) m (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine aux_sym_6310.aux_sym_3264.aux_sym_39 fun a ha => ?_
  have aux_sym_8200 : ∀ s : Finset σ, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using aux_sym_6310.aux_sym_3264.aux_sym_62
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).aux_lem_439 (by push_cast; ring)
  have hc : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) n T) 0 m (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact aux_sym_6310.aux_mem_lem_2219 _ _
  refine (hc.mul (aux_sym_8200 a.support)).mono (AuxNs2270.aux_mono_lem_158 (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem mem_of_mvpoly_lem_71 {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (AuxNs265 p)) {k : ℕ} (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : aux_sym_87 (fun _ : κ => n)) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : κ => n) (wittMvpolyPrimeDef_24 p n ρ) (monomial B 1) ∈
      submoduleDef_45 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) 1 (k * aux_sym_377 p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) (m + 1) Finset.univ) 1 m
      (aux_sym_3790 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) l) := fun l => by
    have h := mem_of_finset_lem_39 (p := p) (dep := fun _ : ι => m + 1) (K := aux_sym_1256.aux_sym_7932 p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) (aux_sym_1256.aux_sym_7932 p) (m + 1) Finset.univ) ((k : ℕ) : ℤ) m
      (wittMvpolyPrimeDef_24 p (m + 1) ρ c) := fun c => by
    have h := eval_lem_31 zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : aux_sym_1256.aux_sym_7932 p)) ∈ submoduleDef_45 p (fun _ : κ => m + 1) (aux_sym_1256.aux_sym_7932 p) 1 (aux_sym_377 p 1 B) := by
    refine aux_sym_6919.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact AuxNs2270.aux_mem_lem_1242 (fun _ => le_rfl) hz hA

end AuxNs4340

theorem aux_lem_6761 : AuxNs4340 := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (aux_sym_1256.aux_sym_7932 p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact aux_mem_lem_1190 (mem_of_mvpoly_lem_29 hn _ h1)
  · intro B
    exact aux_mem_lem_1190 (AuxNs4340.mem_of_mvpoly_lem_71 ρ hρ hn B)

end aux_sym_5167.aux_sym_10058.AuxStruct12
