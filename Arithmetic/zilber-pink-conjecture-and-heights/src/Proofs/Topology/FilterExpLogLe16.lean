module

public import Proofs.Topology.FilterLogFinset7

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

variable {P V : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  [∀ v, Fintype (U v)]

namespace AuxNs167

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem aux_le_lem_6412 {x : (∀ v, X v) → ℚ} {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M) (n : ℕ)
    (z : ∀ v, Fin n → X v) :
    |(aux_sym_9569 n x z : ℝ)| ≤ M ^ n := by
  simp only [aux_sym_9569, Rat.cast_prod, abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hM _).trans_eq (by simp)

theorem exp_le_lem_7 (x : (∀ v, X v) → ℚ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |(x z : ℝ)| ≤ Real.exp A := by
  refine ⟨∑ z, |(x z : ℝ)|, by positivity, fun z => ?_⟩
  linarith [Real.add_one_le_exp (∑ z, |(x z : ℝ)|),
    single_le_sum (f := fun z => |(x z : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ z)]

omit [DecidableEq V] in
theorem exp_card_le_of_log_lem {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) :
    ∏ v, (Fintype.card (X v) : ℝ) ≤ Real.exp B := by
  exact (prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => Real.le_exp_log _).trans
    ((Real.exp_sum _ _).symm.trans_le (Real.exp_le_exp.2 hX))

theorem exp_card_le_of_log_lem_2 {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B)
    (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B) (l : ℕ) :
    (Fintype.card (∀ v, Fin l → X v × Y v) : ℝ) ≤ Real.exp (2 * B * l) := by
  simp only [Fintype.card_pi, Fintype.card_prod, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [prod_pow, prod_mul_distrib, show 2 * B * l = l * (B + B) by ring, Real.exp_nat_mul,
    Real.exp_add]
  gcongr
  exacts [exp_card_le_of_log_lem hX, exp_card_le_of_log_lem hY]

omit [DecidableEq V] in
theorem log_card_le_lem_81 {N : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (l : ℕ) :
    ∑ v, Real.log (Fintype.card (Fin l → X v)) ≤ N * l := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
  rw [mul_comm]
  gcongr

end AuxNs167

namespace AuxStruct18.aux_sym_7087

variable {F : AuxStruct18 P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem aux_lem_6657 {l : ℕ} (H : F.aux_sym_7087 (aux_sym_9569 l x) y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b)
    {β : ℝ}
    (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.aux_sym_7087 (aux_sym_9569 l (aux_sym_4249.aux_sym_6806 x b)) y θ (δ * β ^ l) (h * β ^ l) (s + l * F.val (aux_sym_2072 b y)) := by
  have := (H.aux_sym_6806 (hb.aux_sym_9569 l) (AuxNs167.aux_le_lem_6412 hβ l)).aux_sym_60 (S := aux_sym_9569 l (aux_sym_4249.aux_sym_6806 x b))
    (fun v w => (Prod.fst ∘ w, Prod.snd ∘ w)) fun z => by
      simp [aux_sym_9569, aux_sym_4249.aux_sym_6806, prod_mul_distrib]
  rwa [F.pow] at this

theorem aux_sym_287 {m r l ϱ : ℕ} (H : F.aux_sym_7087 (aux_sym_9569 m x) y θ δ h s) (hx : Integral x) {M : ℝ}
    (hM : ∀ z, |(x z : ℝ)| ≤ M)
    (hm : m + r = l * ϱ) :
    F.aux_sym_7087 (aux_sym_9569 l (aux_sym_9569 ϱ x)) y θ (δ * M ^ r) (h * M ^ r) (s + r * F.val (aux_sym_2072 x y)) := by
  have e := (finSumFinEquiv.trans (finCongr hm)).trans finProdFinEquiv.symm
  have := (H.aux_sym_6806 (hx.aux_sym_9569 r) (AuxNs167.aux_le_lem_6412 hM r)).aux_sym_60 (S := aux_sym_9569 l (aux_sym_9569 ϱ x))
    (fun v w => (Function.uncurry w ∘ e ∘ .inl, Function.uncurry w ∘ e ∘ .inr)) fun z => by
      simp only [aux_sym_9569, aux_sym_4249.aux_sym_6806, Function.comp_apply, Function.uncurry_def]
      rw [← Fintype.prod_prod_type', ← e.prod_comp, Fintype.prod_sum_type]
  rwa [F.pow] at this

theorem log_card_lem_10 {S : (∀ v, U v) → ℚ} {acc : ℝ} {J : ℕ} (hS : AuxNs1756 θ acc J S x)
    (H : ∀ θ', F.aux_sym_7087 x y θ' δ h s) :
    F.aux_sym_7087 S y θ (acc + J * (Fintype.card (∀ v, X v) * δ))
      (J * (Fintype.card (∀ v, X v) * h)) (s + F.g y * Real.log J) := by
  obtain ⟨A, k, Z, aux_sym_5944⟩ := hS
  simpa only [Fintype.card_fin] using aux_sym_7087.aux_sym_39 (x := S) (fun j => (H (2 ^ k j)⁻¹).aux_decl_897 (A j))
    (H θ).aux_sym_189 fun z => by simpa only [inv_mul_eq_div] using aux_sym_5944 z

end AuxStruct18.aux_sym_7087

end aux_sym_4249
