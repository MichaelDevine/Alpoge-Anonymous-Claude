import Proofs.NumberField.NumberFieldPlaceMvpoly37
import Proofs.MvPolynomial.MvpolyPolyMatrix9

noncomputable section
namespace aux_sym_5167.AuxNs395
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs3435 aux_sym_4157 Height
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open Fintype (card)
open aux_sym_5167.AuxNs108 (aux_sym_6738 auxDef_10386 aux_decl_136)
variable {F : Type} [Field F]

namespace AuxNs4883
variable {γ ι : Type}

theorem aux_sym_2151 (c : γ → F) (y : ι → F) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with k | l <;> simp

theorem eq_of_mvpoly_lem_223 {σ ν : Type} (c : γ → F) (f : MvPolynomial (γ ⊕ σ) ℤ) :
    subst c (rename (Sum.map id (Sum.inl : σ → σ ⊕ ν)) f) = rename Sum.inl (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with k | l <;> simp

theorem mvpoly_eq_zero_lem_7 {σ ν : Type} (j : ν) (q : MvPolynomial σ F) :
    pderiv (Sum.inr j) (rename (Sum.inl : σ → σ ⊕ ν) q) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun hj => ?_
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (vars_rename Sum.inl q hj)
  exact Sum.inl_ne_inr hi

def aux_sym_2690 {σ : Type} {r : ℕ} (𝓛 : AuxNs455 σ r) (i : σ ⊕ Fin r) : MvPolynomial (𝓛.γ ⊕ σ ⊕ Fin r) ℤ :=
  Sum.elim (fun i => rename (Sum.map id Sum.inl) (𝓛.R i)) 𝓛.ρ i

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ}

omit [Fintype σ] [DecidableEq σ] in
theorem aux_lem_1313 {𝓛 : AuxNs455 σ r} {g : ℕ} (h : 𝓛.AuxNs32 g) (i : σ ⊕ Fin r) : aux_sym_388 g (aux_sym_2690 𝓛 i) := by
  rcases i with i | j
  · exact aux_sym_10023 (h.2.1 i) _
  · exact h.2.2 j

theorem aux_lem_23997 {𝓛 : AuxNs455 σ r} {c₀ : 𝓛.γ → F}
    {x : σ ⊕ Fin r → F} {V A} (h : aux_sym_6738 𝓛 c₀ x V A) (hs : 𝓛.s = 0) :
    mvpolyFinsetAevalDef_14 (∅ : Finset (σ ⊕ Fin r)) (fun i => subst c₀ (aux_sym_2690 𝓛 i)) x := by
  have hT : ∀ i, i ∉ Finset.univ.map 𝓛.e := fun i hi => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 hi
    exact absurd j.2 (by omega)
  refine ⟨fun i _ => ?_, fun v _ aux_sym_6589 => ?_⟩
  · rcases i with i | j
    · simp only [aux_sym_2690, Sum.elim_inl, eq_of_mvpoly_lem_223, aeval_rename]
      exact h.etale.1 i (hT i)
    · have := h.zero j
      simp only [aux_sym_2690, Sum.elim_inr, aux_sym_2151]
      simpa [aux_sym_636, aeval_def] using this
  · have h_step_31574 : (fun i => v (.inl i)) = 0 := by
      refine h.etale.2 _ (fun l hl => absurd hl (hT l)) fun i _ => ?_
      have := aux_sym_6589 (.inl i) (Finset.notMem_empty _)
      simpa [Fintype.sum_sum_type, aux_sym_2690, eq_of_mvpoly_lem_223, pderiv_rename Sum.inl_injective,
        mvpoly_eq_zero_lem_7, aeval_rename, eval_rename] using this
    have h_step_32633 : (fun j => v (.inr j)) = 0 := by
      by_contra aux_sym_8036
      apply h.aeval_fld_4
      rw [aux_sym_343, AlgHom.map_det]
      refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, aux_sym_8036, funext fun j => ?_⟩
      have := aux_sym_6589 (.inr j) (Finset.notMem_empty _)
      rw [Fintype.sum_sum_type] at this
      simp only [aux_sym_2690, Sum.elim_inr, fun i => congrFun h_step_31574 i, Pi.zero_apply, zero_mul,
        Finset.sum_const_zero, zero_add] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm] using this
    funext l
    rcases l with l | l
    · exact congrFun h_step_31574 l
    · exact congrFun h_step_32633 l

theorem aeval_eval_of_mvpoly_lem_8 (c : γ → F) (y : F) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | k <;> simp

theorem aux_le_lem_546 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (b : ℕ) : a * b ≤ G b ∧ b ≤ G b := by
  have key : a * b ≤ (a + b + 2) ^ 2 ∧ b ≤ (a + b + 2) ^ 2 :=
    ⟨by nlinarith, (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow two_ne_zero _)⟩
  have aux_sym_5406 : (a + b + 2) ^ 2 ≤ aux_sym_6031 a b :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  exact ⟨key.1.trans (aux_sym_5406.trans (hG.2 b)), key.2.trans (aux_sym_5406.trans (hG.2 b))⟩

theorem aux_sym_582 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (n b : ℕ) : b ≤ G^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (aux_le_lem_546 hG _).2

theorem aux_sym_2116 [NumberField F] {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 a G) (aux_sym_5102 : AuxNs5666.AuxNs1919 G)
    (aux_sym_5649 : AuxNs5243 a G) {g : ℕ} {𝓛 : AuxNs455 σ r} {c₀ : 𝓛.γ → F}
    {x : σ ⊕ Fin r → F} {V A} (hcard : card σ + r ≤ a)
    (hsize : 𝓛.AuxNs32 g) (h : aux_sym_6738 𝓛 c₀ x V A) (hs : 𝓛.s = 0) (l : σ ⊕ Fin r) :
    ht (x l) ≤ G (G (G g)) * aux_decl_136 c₀ := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < aux_sym_6031 a g := by unfold aux_sym_6031; positivity
    exact hpos.trans_le (hG.2 g)
  obtain ⟨P, hPb, hP0, hPx⟩ := aux_sym_5649 (G g) F F 𝓛.γ (σ ⊕ Fin r) c₀ ∅ (aux_sym_2690 𝓛) (X (.inr l)) x
    (by simp [Fintype.card_sum]; omega)
    (fun i => aux_sym_6714 ((aux_le_lem_546 hG g).2) (aux_lem_1313 hsize i))
    (aux_sym_6714 hg (mvpoly_lem_226 _)) (aux_lem_23997 h hs)
  set e : 𝓛.γ ⊕ Option ↥(∅ : Finset (σ ⊕ Fin r)) → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ (f : Option ↥(∅ : Finset (σ ⊕ Fin r)) → F), f = fun _ => f none := by
    intro f; funext o; rcases o with _ | ⟨t, ht⟩
    · rfl
    · exact absurd ht (Finset.notMem_empty t)
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c₀).toRingHom y =
      aeval (Sum.elim c₀ fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c₀) ∘ e = Sum.elim c₀ fun _ => y := by
      funext o; rcases o with k | o <;> rfl
    rw [aeval_eval_of_mvpoly_lem_8, aeval_rename, hcomp]
  have hsub : ∀ f : Option ↥(∅ : Finset (σ ⊕ Fin r)) → F, aeval f (subst c₀ P) =
      aeval (Sum.elim c₀ fun _ => f none) P := by
    intro f; rw [aux_sym_2151]; conv_lhs => rw [hunique f]
  have hbound := aux_sym_5102 (G (G g)) F 𝓛.γ c₀ (x l) _ (of_mvpoly_option_lem_19 (aux_sym_10023 hPb e))
    (by
      by_contra aux_sym_3246
      push Not at aux_sym_3246
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c₀ P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [aux_sym_3246])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  exact hbound

omit [Fintype σ] [DecidableEq σ] in
theorem aux_sym_5700 [NumberField F] {𝓛 : AuxNs455 σ r} {c₀ : 𝓛.γ → F}
    : 0 ≤ aux_decl_136 c₀ := by
  unfold aux_decl_136
  have : ∀ k, 0 ≤ ht (c₀ k) := fun k => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => this k
  linarith

end AuxNs4883

open AuxNs4883 in
theorem aux_lem_14225 : AuxNs4883 := by
  intro a G G' aux_sym_5024 aux_sym_5102 aux_sym_5649 F _ _ σ _ _ r g 𝓛 c₀ x V A hcard hsize h hs
  have h_step_40667 := aux_sym_2116 aux_sym_5024.1 aux_sym_5102 aux_sym_5649 hcard hsize h hs
  have hconst : ((a * G (G (G g)) : ℕ) : ℝ) ≤ G' g := by
    have h1 : a * G (G (G g)) ≤ G^[4] g := (aux_le_lem_546 aux_sym_5024.1 _).1
    have h2 : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact aux_sym_582 aux_sym_5024.1 5 _
    exact_mod_cast (h1.trans h2).trans (aux_sym_5024.2 g)
  calc ∑ l, ht (x l) ≤ ∑ _l : σ ⊕ Fin r, (G (G (G g)) : ℝ) * aux_decl_136 c₀ :=
        Finset.sum_le_sum fun l _ => h_step_40667 l
    _ = ((card σ + r : ℕ) : ℝ) * (G (G (G g)) * aux_decl_136 c₀) := by
        simp [Finset.sum_const, Fintype.card_sum]
    _ ≤ ((a * G (G (G g)) : ℕ) : ℝ) * aux_decl_136 c₀ := by
        rw [Nat.cast_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (mul_nonneg (Nat.cast_nonneg _) aux_sym_5700)
    _ ≤ G' g * aux_decl_136 c₀ := mul_le_mul_of_nonneg_right hconst aux_sym_5700

end aux_sym_5167.AuxNs395
