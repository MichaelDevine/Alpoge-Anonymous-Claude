module
public import Proofs.MvPolynomial.MvpolyAlgHomPrime4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

def optionDef_144 (R : ℕ) {n : ℕ} (v : aux_sym_384 fun _ : Option (Fin 3) => n) : aux_sym_384 fun _ : auxDef_9981 R => n :=
  ⟨(Sum.inl 0, v.1.2), v.2⟩

def auxDef_767 (R : ℕ) {n : ℕ} (v : aux_sym_384 fun _ : Option (Fin 3) => n) : aux_sym_384 fun _ : auxDef_7383 R => n :=
  ⟨(Option.elim v.1.1 (auxDef_14028 R 0) (auxDef_14028 R), v.1.2), v.2⟩

private theorem aux_eq_lem_12973 {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {h_step_5712 : ι' → ℕ} (ω : ι → ℝ) (ω' : ι' → ℝ)
    (f : aux_sym_384 dep → aux_sym_384 h_step_5712) (a : aux_sym_87 dep)
    (hf : ∀ v ∈ a.support, ω' (f v).1.1 * aux_sym_3308 p (f v) = ω v.1.1 * aux_sym_3308 p v) :
    aux_sym_377 p ω' (Finsupp.mapDomain f a) = aux_sym_377 p ω a := by
  simp only [aux_sym_377, Finsupp.weight_apply]
  refine (Finsupp.sum_mapDomain_index
    (h := fun (i : {v : ι' × ℕ // v.2 < h_step_5712 v.1}) (c : ℕ) => c • (ω' i.1.1 * aux_sym_3308 p (dep := h_step_5712) i))
    (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)).trans ?_
  exact Finsupp.sum_congr fun v aux_sym_6589 => by rw [hf v aux_sym_6589]

private theorem eq_of_prime_option_lem_2 {p : ℕ} [Fact p.Prime] {n : ℕ} (a : aux_sym_87 fun _ : Option (Fin 3) => n) :
    aux_sym_377 p optionDef_119 (a.filter fun v => v.1.1 = none) = aux_sym_377 p optionDef_119 a := by
  classical
  conv_rhs => rw [← Finsupp.filter_add_filter_not a (fun v => v.1.1 = none)]
  rw [aux_lem_25787]
  suffices h : aux_sym_377 p optionDef_119 (a.filter fun v => ¬ v.1.1 = none) = 0 by rw [h, add_zero]
  simp only [aux_sym_377, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v aux_sym_6589 => ?_
  rw [Finsupp.support_filter, Finset.mem_filter] at aux_sym_6589
  have h0 : optionDef_119 v.1.1 = 0 := by simp [optionDef_119, aux_sym_6589.2]
  rw [h0, zero_mul, smul_zero]

theorem aux_lem_23787 : mvpolyPrimeOptionDef_2 := by
  classical
  intro p _ n d k R F Q E hd _ h_step_19626 hQ
  obtain ⟨hE, hg⟩ := Submodule.mem_inf.1 hQ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_41195 : ∀ l, optionDef_119 l ≤ optionDef_80 d l := fun l => by
    unfold optionDef_119 optionDef_80; split_ifs <;> linarith
  have hw1 : ∀ l, (1 : Option (Fin 3) → ℝ) l ≤ optionDef_80 d l := fun l => by
    unfold optionDef_80; split_ifs <;> simp [hd']
  have hw0 : ∀ l, 0 ≤ optionDef_80 d l := fun l => by
    unfold optionDef_80; split_ifs <;> linarith
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have aux_sym_4595 : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : aux_sym_1256.aux_sym_7932 p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [aux_sym_4595, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have h_step_52434 : aux_sym_377 p (optionDef_80 d) a = E := aux_iff_lem_956.1 hE a ha
  have h_step_30175 : 1 ≤ aux_sym_377 p optionDef_119 a := aux_iff_lem_1923.1 hg a ha
  set aux_sym_4870 := a.filter fun v => v.1.1 = none with h_step_9168
  set aux_sym_5380 := a.filter fun v => ¬ v.1.1 = none with h_step_23170
  have hsplit : aux_sym_377 p (optionDef_80 d) a = aux_sym_377 p (optionDef_80 d) aux_sym_4870 + aux_sym_377 p (optionDef_80 d) aux_sym_5380 := by
    rw [← aux_lem_25787, h_step_9168, h_step_23170, Finsupp.filter_add_filter_not]
  have h_step_52951 : 0 ≤ aux_sym_377 p (optionDef_80 d) aux_sym_4870 := aux_le_lem_931 hw0 aux_sym_4870
  have h_step_44330 : aux_sym_377 p optionDef_119 aux_sym_4870 ≤ k := by
    rw [eq_of_prime_option_lem_2]
    exact (aux_lem_31732 h_step_41195 a).trans (h_step_52434.trans_le h_step_19626)
  have h_step_49615 : aux_sym_377 p 1 aux_sym_5380 ≤ k := by
    refine (aux_lem_31732 hw1 aux_sym_5380).trans ?_
    linarith
  rw [mvpolyAlgHomPrimeDef_2, aeval_monomial, map_one, one_mul,
    ← Finsupp.prod_filter_mul_prod_filter_not (fun v => v.1.1 = none)]
  refine Submodule.mul_mem_mul ?_ ?_
  ·
    have aux_sym_8921 : aux_sym_377 p 1 (Finsupp.mapDomain (optionDef_144 R) aux_sym_4870) = aux_sym_377 p optionDef_119 aux_sym_4870 := by
      refine aux_eq_lem_12973 optionDef_119 1 (optionDef_144 R (n := n)) aux_sym_4870 fun v aux_sym_6589 => ?_
      rw [h_step_9168, Finsupp.support_filter, Finset.mem_filter] at aux_sym_6589
      have h1 : optionDef_119 v.1.1 = 1 := by simp [optionDef_119, aux_sym_6589.2]
      rw [h1, Pi.one_apply]
      rfl
    refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain (optionDef_144 R) aux_sym_4870) 1,
      Submodule.mem_inf.2 ⟨aux_iff_lem_1923.2 fun b hb => ?_, aux_sym_6919.2 fun b hb => ?_⟩, ?_⟩
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [aux_sym_8921, eq_of_prime_option_lem_2]
      exact h_step_30175
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [aux_sym_8921]
      exact h_step_44330
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      refine Finsupp.prod_congr fun v aux_sym_6589 => ?_
      rw [h_step_9168, Finsupp.support_filter, Finset.mem_filter] at aux_sym_6589
      obtain ⟨⟨l, j⟩, hj⟩ := v
      obtain rfl : l = none := aux_sym_6589.2
      rfl
  ·
    have key : monomial (Finsupp.mapDomain (auxDef_767 R) aux_sym_5380) (1 : aux_sym_1256.aux_sym_7932 p) ∈
        submoduleDef_45 p (fun _ : auxDef_7383 R => n) (aux_sym_1256.aux_sym_7932 p) 1 k := by
      refine aux_sym_6919.2 fun b hb => ?_
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [aux_eq_lem_12973 1 1 (auxDef_767 R (n := n)) aux_sym_5380 fun v _ => rfl]
      exact h_step_49615
    convert key using 1
    rw [monomial_eq, C_1, one_mul,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    refine Finsupp.prod_congr fun v aux_sym_6589 => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at aux_sym_6589
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 aux_sym_6589.2
    rfl

end aux_sym_5167.AuxNs191
