import Proofs.NumberField.NumberFieldMvpolyPowerSeries2
import Proofs.MvPolynomial.MvpolyPolyMatrix83

noncomputable section
namespace aux_sym_5167.AuxNs108
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst)
open aux_sym_4157 (ht)

namespace AuxNs698
variable {k γ ι : Type} [Field k]

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 hg hP

theorem mvpoly_lem_226 {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ 0 0 0 0).2.2.1 i

theorem aux_sym_10023 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (f : σ → τ) :
    aux_sym_388 g (rename f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ τ g 0 P 0
  exact h hP f

theorem of_mvpoly_option_lem_19 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ} (hR : aux_sym_388 g R) :
    AuxNs4315 g (optionEquivLeft ℤ σ R) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := aux_lem_31905 σ σ g 0 0 0
  exact h R hR

theorem aux_sym_2151 (c : γ → k) (y : ι → k) (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (subst c f) = aeval (Sum.elim c y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [subst, map_mul] at hp ⊢
    rw [hp]
    rcases i with j | j <;> simp

theorem aeval_eval_of_mvpoly_lem_8 (c : γ → k) (y : k) (Q : MvPolynomial (Option γ) ℤ) :
    (optionEquivLeft ℤ γ Q).eval₂ (aeval c).toRingHom y = aeval (fun o => o.elim y c) Q := by
  induction Q using MvPolynomial.induction_on with
  | C n => rw [optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, aeval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    rcases o with _ | j <;> simp

theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_le_lem_2100 [NumberField k] [Fintype γ] (c : γ → k) : 1 ≤ aux_decl_136 c := by
  unfold aux_decl_136
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => aux_sym_6339 (c j)
  linarith

theorem aux_lem_3255 {b : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 b G) (n : ℕ) : n ≤ G n ∧ b * (n + 1) < G n := by
  have aux_sym_5406 : (b + n + 2) ^ 2 ≤ aux_sym_6031 b n :=
    Nat.pow_le_pow_right (by omega) ((by norm_num : 2 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  have hsq : n ≤ (b + n + 2) ^ 2 := (by omega : n ≤ b + n + 2).trans (Nat.le_self_pow two_ne_zero _)
  have hlt : b * (n + 1) < (b + n + 2) ^ 2 := by nlinarith
  exact ⟨hsq.trans (aux_sym_5406.trans (hG.2 n)), hlt.trans_le (aux_sym_5406.trans (hG.2 n))⟩

theorem aux_sym_582 {b : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 b G) (n m : ℕ) : m ≤ G^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (aux_lem_3255 hG _).1

theorem aux_sym_2116 [NumberField k] {b : ℕ} {G : ℕ → ℕ} (hG : AuxNs6762 b G) (aux_sym_5102 : AuxNs5666.AuxNs1919 G)
    (aux_sym_5649 : AuxNs5243 b G) {d g : ℕ} {𝓛 : AuxNs455 (Fin d) 0} {c : 𝓛.γ → k} {a : Fin d → k} (hd : d ≤ b)
    (hsize : 𝓛.AuxNs32 g) (hst : auxDef_13735 𝓛 c a) (hs : 𝓛.s = 0) (l : Fin d) :
    ht (a l) ≤ G (G (G g)) * aux_decl_136 c := by
  have hg : 1 ≤ G g := by
    have hpos : 0 < aux_sym_6031 b g := by unfold aux_sym_6031; positivity
    exact hpos.trans_le (hG.2 g)
  set T := Finset.univ.map 𝓛.e
  have hT : ∀ t : T, False := fun t => by
    obtain ⟨j, -, -⟩ := Finset.mem_map.1 t.2
    exact absurd j.2 (by omega)
  obtain ⟨P, hPb, hP0, hPx⟩ := aux_sym_5649 (G g) k k 𝓛.γ (Fin d) c T 𝓛.R (X (.inr l)) a
    (by simp; omega)
    (fun i => aux_sym_6714 (aux_lem_3255 hG g).1 (hsize.2.1 i))
    (aux_sym_6714 hg (mvpoly_lem_226 _)) hst
  set e : 𝓛.γ ⊕ Option T → Option 𝓛.γ := Sum.elim some fun _ => none
  have hunique : ∀ f : Option T → k, f = fun _ => f none := by
    intro f; funext o; rcases o with _ | t
    · rfl
    · exact (hT t).elim
  have heval : ∀ y, (optionEquivLeft ℤ 𝓛.γ (rename e P)).eval₂ (aeval c).toRingHom y =
      aeval (Sum.elim c fun _ => y) P := by
    intro y
    have hcomp : (fun o => o.elim y c) ∘ e = Sum.elim c fun _ => y := by
      funext o; rcases o with j | o <;> rfl
    rw [aeval_eval_of_mvpoly_lem_8, aeval_rename, hcomp]
  have hsub : ∀ f : Option T → k, aeval f (subst c P) = aeval (Sum.elim c fun _ => f none) P := by
    intro f; rw [aux_sym_2151]; conv_lhs => rw [hunique f]
  have hbound := aux_sym_5102 (G (G g)) k 𝓛.γ c (a l) _ (of_mvpoly_option_lem_19 (aux_sym_10023 hPb e))
    (by
      by_contra aux_sym_3246
      push Not at aux_sym_3246
      apply hP0
      refine MvPolynomial.funext fun f => ?_
      show aeval f (subst c P) = aeval f 0
      rw [map_zero, hsub, ← heval, Polynomial.eval₂_eq_sum_range]
      simp [aux_sym_3246])
    (by rw [heval]; rw [hsub] at hPx; simpa [subst] using hPx)
  simpa [aux_decl_136] using hbound

end AuxNs698

open AuxNs698 in
theorem aux_lem_4109 : AuxNs698 := by
  intro b G G' aux_sym_5024 aux_sym_5102 aux_sym_5649 k _ _ d g 𝓛 c a hd hsize hst hs
  have hG := aux_sym_5024.1
  set N := G (G (G g))
  have hH := aux_le_lem_2100 c
  have h_step_40667 : ∑ l, ht (a l) ≤ d * (N * aux_decl_136 c) := by
    calc ∑ l, ht (a l) ≤ ∑ _l : Fin d, N * aux_decl_136 c :=
          Finset.sum_le_sum fun l _ => aux_sym_2116 hG aux_sym_5102 aux_sym_5649 hd hsize hst hs l
      _ = d * (N * aux_decl_136 c) := by simp [Finset.sum_const]
  have hconst : d * (N + 1) < G' g := by
    have h1 : d * (N + 1) < G N := ((Nat.mul_le_mul_right _ hd).trans_lt (aux_lem_3255 hG N).2)
    have h4 : G N = G^[4] g := by simp only [N, Function.iterate_succ_apply', Function.iterate_zero_apply]
    have h_step_256 : G^[4] g ≤ G^[9] g := by
      rw [show 9 = 5 + 4 from rfl, Function.iterate_add_apply]
      exact aux_sym_582 hG 5 _
    exact h1.trans_le ((h4 ▸ h_step_256).trans (aux_sym_5024.2 g))
  have h_step_26306 : ((d * (N + 1) : ℕ) : ℝ) < G' g := by exact_mod_cast hconst
  have hpos : (0 : ℝ) < aux_decl_136 c := by linarith
  calc ∑ l, ht (a l) + d ≤ d * (N * aux_decl_136 c) + d * aux_decl_136 c := by
        gcongr
        nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    _ = ((d * (N + 1) : ℕ) : ℝ) * aux_decl_136 c := by push_cast; ring
    _ < G' g * aux_decl_136 c := mul_lt_mul_of_pos_right h_step_26306 hpos

end aux_sym_5167.AuxNs108
