module

public import Proofs.Topology.FilterNormLog2
public import Proofs.Finset.ExpFinsetSum5

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs3701
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ)

def auxDef_12243 (z : (V → Fin m) → A) (x : ∀ s : aux_sym_311 V m, Ξ s.1.2) (t : V → Fin (m + 1))
    (v : V) : Ξ v :=
  if h : ∃ q : V → Fin m, auxDef_4628 q v = t then r h.choose (z h.choose) v else x ⟨(t, v), h⟩

def aux_sym_10858 (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (x : ∀ s : aux_sym_311 V m, Ξ s.1.2) : ℚ :=
  ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * ∏ t, G t (auxDef_12243 r z x t)

theorem aux_eq_lem_7342 (z : (V → Fin m) → A) (x : ∀ s : aux_sym_311 V m, Ξ s.1.2) (q : V → Fin m)
    (v : V) :
    auxDef_12243 r z x (auxDef_4628 q v) v = r q (z q) v := by
  have h : ∃ q' : V → Fin m, auxDef_4628 q' v = auxDef_4628 q v := ⟨q, rfl⟩
  rw [auxDef_12243, dif_pos h, aux_injective_lem_355 v h.choose_spec]

theorem aux_eq_lem_15300 (z : (V → Fin m) → A) (x : ∀ s : aux_sym_311 V m, Ξ s.1.2) (s : aux_sym_311 V m) :
    auxDef_12243 r z x s.1.1 s.1.2 = x s :=
  dif_neg s.2

theorem aux_eq_lem_6196 (z : (V → Fin m) → A) (x : ∀ s : aux_sym_311 V m, Ξ s.1.2) {q : V → Fin m}
    (a : A) {t : V → Fin (m + 1)} {v : V} (h : auxDef_4628 q v ≠ t) :
    auxDef_12243 r (Function.update z q a) x t v = auxDef_12243 r z x t v := by
  unfold auxDef_12243
  split_ifs with h'
  · rw [Function.update_of_ne (by rintro rfl; exact h h'.choose_spec)]
  · rfl

theorem sum_eq_lem_251 {ι : Type} [Fintype ι] (G : ι → (∀ v, Ξ v) → ℚ) :
    aux_sym_10858 r θ (fun _ => ∑ k, G k) = ∑ c : (V → Fin (m + 1)) → ι, aux_sym_10858 r θ fun t => G (c t) := by
  funext x
  simp only [aux_sym_10858, Finset.sum_apply, Fintype.prod_sum, mul_sum]
  exact Finset.sum_comm

theorem aux_ne_zero_lem_174 {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : aux_sym_10858 r θ G ≠ 0)
    (t : V → Fin (m + 1)) :
    G t ≠ 0 := fun hG => h <| funext fun x => sum_eq_zero fun z _ => by
  rw [prod_eq_zero (mem_univ t) (congrFun hG _), mul_zero]

variable {θ}

theorem sum_prod_le_lem_6 (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (x : ∀ s : aux_sym_311 V m, Ξ s.1.2) :
    |(aux_sym_10858 r θ G x : ℝ)| ≤ ∑ z : (V → Fin m) → A, ∏ t, |(G t (auxDef_12243 r z x t) : ℝ)| := by
  rw [aux_sym_10858, Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  simp only [Rat.cast_mul, Rat.cast_prod, abs_mul, Finset.abs_prod]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => ?_)
  rcases hθ q (z q) with h | h <;> simp [h]

theorem sum_eq_lem_444 (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ}
    {N : ℕ} {e : (V → Fin (m + 1)) → ℕ} (hG : ∀ t w, ∃ n : ℤ, G t w = N ^ e t * n)
    (x : ∀ s : aux_sym_311 V m, Ξ s.1.2) :
    ∃ n : ℤ, aux_sym_10858 r θ G x = N ^ (∑ t, e t) * n := by
  choose n hn using hG
  have hk : ∀ q a, ∃ k : ℤ, θ q a = k := fun q a =>
    (hθ q a).elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
  choose k hk using hk
  refine ⟨∑ z, (∏ q, k q (z q)) * ∏ t, n t (auxDef_12243 r z x t), ?_⟩
  simp only [aux_sym_10858, hk, hn, prod_mul_distrib, prod_pow_eq_pow_sum, Int.cast_sum,
    Int.cast_mul, Int.cast_prod, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {aux_sym_10136 Wo : V → Type} [∀ v, Fintype (aux_sym_10136 v)] [∀ v, Fintype (Wo v)] {R ν : ℕ}
  (T : (∀ v, aux_sym_10136 v × Wo v) → ℚ)
  (u : (V → Fin m) → (Fin ν → (∀ v, aux_sym_10136 v) × Fin R) → Fin ν → ∀ v, Wo v)
  (θ : (V → Fin m) → (Fin ν → (∀ v, aux_sym_10136 v) × Fin R) → ℚ)

theorem aux_lem_29266 : ((prodDef_28 T m R).aux_sym_9569 ν).aux_decl_17 u θ =
    aux_sym_10858 (Ξ := fun v => Fin ν → aux_sym_10136 v × Wo v) (fun q a v i => ((a i).1 v, u q a i v)) θ
      fun _ => aux_sym_9569 ν T := by
  funext x
  simp only [AuxStruct302.aux_decl_17, AuxStruct302.aux_sym_9569, prodDef_28, aux_sym_10858, aux_sym_4249.aux_sym_9569]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_comm]
  refine congrArg _ (prod_congr rfl fun t _ => prod_congr rfl fun i _ =>
    congrArg T (funext fun v => ?_))
  unfold auxDef_12243
  split_ifs <;> rfl

theorem aux_lem_24157 (x) : ((prodDef_28 T m R).aux_sym_9569 ν).aux_decl_17 u θ x =
    aux_sym_10858 (Ξ := fun v => (Fin ν → aux_sym_10136 v) × (Fin ν → Wo v))
      (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) θ
      (fun _ => aux_decl_788 ν T) fun s => (fun i => (x s i).1, fun i => (x s i).2) := by
  simp only [AuxStruct302.aux_decl_17, AuxStruct302.aux_sym_9569, prodDef_28, aux_sym_10858, aux_decl_788]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_comm]
  refine congrArg _ (prod_congr rfl fun t _ => prod_congr rfl fun i _ =>
    congrArg T (funext fun v => ?_))
  unfold auxDef_12243
  split_ifs <;> rfl

end aux_sym_4249.AuxNs65.AuxNs3701
