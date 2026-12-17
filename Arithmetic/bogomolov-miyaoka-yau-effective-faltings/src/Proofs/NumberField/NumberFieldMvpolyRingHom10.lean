import Proofs.NumberField.NumberFieldMvpolyFinrank77

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs1055
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev aux_decl_698 (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def auxDef_153 (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (aux_decl_698 j) 1

def finsetDef_252 (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem card_eq_of_finset_lem_10 (J : Finset (Fin (r * k))) (i : Fin r) :
    auxDef_153 J i = (J.filter fun j => aux_decl_698 j = i).card := by
  simp [auxDef_153, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem card_eq_of_finset_lem_12 (J : Finset (Fin (r * k))) : (auxDef_153 J).degree = J.card := by
  simp [auxDef_153, map_sum]

theorem prod_eq_of_finset_lem_16 {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (auxDef_153 J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (aux_decl_698 j) := by
  rw [auxDef_153, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem aux_eq_lem_8718 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    auxDef_153 (finsetDef_252 (k := k) μ) = μ := by
  ext i
  rw [card_eq_of_finset_lem_10]
  have : ((finsetDef_252 (k := k) μ).filter fun j => aux_decl_698 j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [finsetDef_252, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

section AuxNs1114
variable {F : Type} [Field F]

def auxDef_3598 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * auxDef_10582 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def AuxNs1351 (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (auxDef_153 J) (c J)

theorem sum_prod_mem_of_finset_lem_8 (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    aux_sym_6628 s (monomial (auxDef_153 J) a) =
      ∑ I ∈ J.powerset, monomial (auxDef_153 I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (aux_decl_698 j)) := by
  rw [aux_sym_6628, aeval_monomial, prod_eq_of_finset_lem_16]
  have aux_sym_1264 : ∀ j : Fin (r * k),
      (C (s (aux_decl_698 j)) + X (aux_decl_698 j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (aux_decl_698 j) + C (s (aux_decl_698 j)) := fun _ => add_comm _ _
  simp only [aux_sym_1264]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (aux_decl_698 j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (auxDef_153 I) 1 := by
    rw [auxDef_153, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem sum_eq_of_finset_lem_71 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    aux_sym_6628 s (AuxNs1351 c) = ∑ I, monomial (auxDef_153 I) (auxDef_3598 s c I) := by
  have h1 : aux_sym_6628 s (AuxNs1351 c) = ∑ J, aux_sym_6628 s (monomial (auxDef_153 J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [sum_prod_mem_of_finset_lem_8, auxDef_3598, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have aux_sym_5406 : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [aux_sym_5406, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold auxDef_10582
  split_ifs
  · rfl
  · simp

theorem aeval_eq_of_finset_lem_4 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    aux_sym_42 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (AuxNs1351 c) := by
  rw [aux_sym_42, AuxNs1351, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, prod_eq_of_finset_lem_16, auxDef_10582, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

end AuxNs1114

end aux_sym_5167.aux_sym_10058.AuxNs1055
