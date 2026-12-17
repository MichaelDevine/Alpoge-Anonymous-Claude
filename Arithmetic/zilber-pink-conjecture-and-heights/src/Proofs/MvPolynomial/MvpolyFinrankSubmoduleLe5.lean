import Proofs.MvPolynomial.MvpolyFinrankSubmodule4
import Proofs.WittVector.WittMvpolyFinrankLt2
import Proofs.WittVector.WittDerivationMvpolyEq9

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → ℤ}

theorem eval_le_lem_17 (x : aux_sym_7815 (AuxNs4792 ι V)) :
    x.eval (auxDef_2058 p dep N y) ≤ (aux_sym_5434 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (auxDef_2058 p dep N y) ⊔ x'.eval (auxDef_2058 p dep N y) ≤ (aux_sym_5434 p dep N y x ⊓ aux_sym_5434 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (auxDef_2058 p dep N y) ⊓ x'.eval (auxDef_2058 p dep N y) ≤ (aux_sym_5434 p dep N y x ⊔ aux_sym_5434 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem eval_le_lem_13 (x : aux_sym_7815 (AuxNs4792 ι V)) :
    (aux_sym_5434 p dep N y x).map (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype ≤
      aux_sym_8427 p dep (aux_sym_1256.aux_sym_7932 p) N (x.eval (auxDef_2058 p dep N y)) := by
  have h := iff_of_submodule_lem_16.1 (eval_le_lem_17 (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (aux_sym_5434 p dep N y x).dualAnnihilator =
      aux_decl_558 p dep (aux_sym_1256.aux_sym_7932 p) N ((aux_sym_5434 p dep N y x).map (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype) := by
    rw [aux_decl_558, Submodule.comap_map_eq_of_injective (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).injective_subtype]
  rw [e, eq_of_submodule_lem_11]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {K : Type} [Field K]

theorem finrank_finset_le_of_submodule_lem_3 {b : Submodule K (aux_sym_5392 p dep K N)} {F : AuxStruct4 K dep} {z : aux_sym_3628 p ι K} {θ : ℝ}
    (hF : ev K dep z F ≠ 0) (hb : ∀ Q ∈ submoduleDef_41 p dep K 1 θ, F * Q ∈ aux_sym_8427 p dep K N b) :
    (Module.finrank K (submoduleDef_41 p dep K 1 θ) : ℝ) ≤ finrankSubmoduleDef_10 (aux_decl_558 p dep K N (submoduleComapDef dep K z (aux_sym_5845 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun a b h => mul_left_cancel₀ hF0 h
  have h1 : aux_sym_5845 (Finset.univ : Finset ι) = 1 := by
    funext l
    simp [aux_sym_5845]
  have := finrank_le_of_submodule_lem_7 (a := aux_decl_558 p dep K N (submoduleComapDef dep K z (aux_sym_5845 Finset.univ) θ)) (b := b)
    (M := (submoduleDef_41 p dep K 1 θ).map (LinearMap.mulLeft K F)) (by rintro _ ⟨Q, hQ, rfl⟩; exact hb Q hQ) (by
      rw [eq_of_submodule_lem_11, h1, Submodule.disjoint_def]
      rintro _ ⟨Q, hQ, rfl⟩ ⟨h2, -⟩
      have h3 : aux_sym_79 dep K z Q ∈ submoduleDef_80 p dep K 1 θ := aux_mem_lem_1140 hF h2
      have h4 := aux_mem_lem_2768 (fun _ => zero_le_one) z hQ
      have h5 : aux_sym_79 dep K z Q = 0 := by
        by_contra aux_sym_10106
        obtain ⟨a, ha⟩ := support_nonempty.2 aux_sym_10106
        exact lt_asymm (aux_iff_lem_549.1 h3 a ha) (aux_iff_lem_1151.1 h4 a ha)
      have h7 := aux_eq_lem_2881 (-z) z Q
      rw [h5, map_zero, neg_add_cancel, aux_eq_lem_9178] at h7
      simp [show Q = 0 from h7])
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at this
  rw [finrankSubmoduleDef_10, le_sub_iff_add_le]
  exact_mod_cast this
end

theorem finset_eval_of_prime_lem {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} (v : V) (θ : ℝ) :
    (aux_sym_7815.atom (AuxNs4792.t v Finset.univ θ) : aux_sym_7815 (AuxNs4792 ι V)).eval (auxDef_2058 p dep N y) =
      aux_decl_558 p dep (aux_sym_1256.aux_sym_7932 p) N (submoduleComapDef dep (aux_sym_1256.aux_sym_7932 p) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (y v)) (aux_sym_5845 Finset.univ) (θ * N)) :=
  rfl

theorem aux_lem_8818 : finrankPrimeFinsetDef := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ submoduleDef_41 p dep (aux_sym_1256.aux_sym_7932 p) 1 (θ * N),
      F * Q ∈ aux_sym_8427 p dep (aux_sym_1256.aux_sym_7932 p) N (x'.eval (auxDef_2058 p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N).subtype) hA
    exact eval_le_lem_13 x' hm
  have key := finrank_finset_le_of_submodule_lem_3 (N := N) (b := x'.eval (auxDef_2058 p dep N y)) (θ := θ * N) hF hb
  rw [← finset_eval_of_prime_lem (N := N) (y := y) v θ] at key
  rw [aux_sym_8177]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end aux_sym_5167.aux_sym_10514
