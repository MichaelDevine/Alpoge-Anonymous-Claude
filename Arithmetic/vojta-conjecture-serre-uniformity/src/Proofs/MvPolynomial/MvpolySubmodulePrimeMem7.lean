module
public import Proofs.WittVector.WittMvpolyRingHom16

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs477.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs3940

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ}

theorem aux_sym_3449 {γ γ' : ℝ} (h : γ ≤ γ') {Q : AuxStruct4 K dep} (hQ : Q ∈ submoduleDef_45 p dep K ω γ) :
    Q ∈ submoduleDef_45 p dep K ω γ' :=
  aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

theorem sum_prod_mem_of_finset_lem_17 {σ : Type} (s : Finset σ) (f : σ → AuxStruct4 K dep) (a : σ → ℕ) (c : σ → ℝ)
    (hf : ∀ v ∈ s, f v ∈ submoduleDef_45 p dep K ω (c v)) :
    ∏ v ∈ s, f v ^ a v ∈ submoduleDef_45 p dep K ω (∑ v ∈ s, (a v : ℝ) * c v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_mem_lem_1507 (p := p) (ω := ω) (γ := 0) (Q := (0 : AuxStruct4 K dep)) (zero_mem _) 0
  | insert v s aux_sym_6589 ih =>
    rw [Finset.prod_insert aux_sym_6589, Finset.sum_insert aux_sym_6589]
    exact aux_sym_3570 (aux_mem_lem_1507 (hf v (Finset.mem_insert_self v s)) _)
      (ih fun w hw => hf w (Finset.mem_insert_of_mem hw))

theorem aux_eq_lem_4662 {n m : ℕ} (v : aux_sym_384 (auxDef_2553 n (m + 1))) : aux_sym_3308 p v = (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [aux_sym_3308]
  simp only [auxDef_2553]
  rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]

theorem sum_eq_lem_154 {n m : ℕ} (a : aux_sym_87 (auxDef_2553 n (m + 1))) :
    aux_sym_377 p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul, aux_eq_lem_4662]

end AuxNs3940

open AuxNs3940 in
theorem aux_lem_25417 : AuxNs3940 := by
  intro p _ K _ ι dep m ω n x Λ D' Q hΛ _ hx hQ
  classical
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [ev, aeval_monomial, ← Algebra.smul_def, Finsupp.prod]
  refine Submodule.smul_mem _ _ (aux_sym_3449 ?_ (sum_prod_mem_of_finset_lem_17 a.support
    (fun v => (x v.1.1).coeff v.1.2) a (fun v => Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m)
    fun v _ => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)))
  calc ∑ v ∈ a.support, (a v : ℝ) * (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) = Λ * aux_sym_377 p 1 a := by
        rw [sum_eq_lem_154, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ Λ * D' := mul_le_mul_of_nonneg_left (aux_sym_6919.1 hQ a ha) hΛ

end aux_sym_5167.AuxNs477.aux_sym_9507
