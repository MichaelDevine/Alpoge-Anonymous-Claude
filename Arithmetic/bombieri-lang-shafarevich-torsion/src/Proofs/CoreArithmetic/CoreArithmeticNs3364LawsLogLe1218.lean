import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs)
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

theorem log_le_lem_1218 (x : ℤ) : Arithmetic2.artinGaloisDef x = Real.log (x.natAbs : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Arithmetic2.artinGaloisDef]
  · have h1 : (1 : ℝ) ≤ |(x : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hx
    rw [Arithmetic2.artinGaloisDef, max_eq_right h1, Nat.cast_natAbs, Int.cast_abs]

theorem core_arithmetic_le_of_abs_sum_lem {α : Type} (F : α → ℝ) : ∀ l : List α, ∑ i : Fin l.length, F l[i] = (l.map F).sum
  | [] => by simp
  | a :: l => by
    show ∑ i : Fin (l.length + 1), F (a :: l)[(i : ℕ)] = _
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← core_arithmetic_le_of_abs_sum_lem F l]
    simp

theorem core_arithmetic_le_lem_2114 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b) (hε : 3 * b ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem core_arithmetic_le_lem_5814 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a) (hε : 3 * b ≤ ε * c) :
    -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)

theorem core_arithmetic_le_lem_722 {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J) (hε : 3 * (b * J) ≤ ε * c) :
    a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)

theorem core_arithmetic_le_lem_6640 {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') : a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem core_arithmetic_le_lem_2456 {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le

theorem core_arithmetic_le_lem_5904 {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4) (hε : 4 ≤ ε * c) :
    p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith

theorem core_arithmetic_le_lem_5236 {l lm lp g r σ J : ℝ} (hσ : 0 < σ) (matrix_eq_zero_lem_168 : 0 < J) (h : l ≤ lm * (g * σ) * r) (e : lp = lm) :
    l / (σ * J) ≤ lp / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ matrix_eq_zero_lem_168), e]
  refine h.trans (le_of_eq ?_)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff matrix_eq_zero_lem_168.ne']
  ring

theorem sum_le_lem_714 {κ : Type} [Fintype κ] (lm ln g : κ → ℝ) {σ J γ R I Ψ₁ h_eq_hyp_2736 E ε : ℝ} (hσ : 0 < σ) (matrix_eq_zero_lem_168 : 0 < J)
    (core_arithmetic_eq_lem_23628 : ∑ i, (lm i * (g i * σ) * R - ln i) ≤ I) (hL : I ≤ γ * σ * J * R - Ψ₁ - h_eq_hyp_2736 + E) (hE : E ≤ ε * (σ * J)) :
    ((∑ i, lm i / J * g i) - γ) * R ≤ ∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - h_eq_hyp_2736 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ matrix_eq_zero_lem_168
  have eA : ∑ i, lm i * (g i * σ) * R = (σ * J) * ((∑ i, lm i / J * g i) * R) := by
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff matrix_eq_zero_lem_168.ne']
    ring
  have eB : ∑ i, ln i = (σ * J) * ∑ i, ln i / (σ * J) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (mul_div_cancel₀ (ln i) hc.ne').symm
  have h := core_arithmetic_eq_lem_23628.trans hL
  rw [Finset.sum_sub_distrib, eA, eB] at h
  refine le_of_mul_le_mul_left ?_ hc
  have e₁ : σ * J * (Ψ₁ / (σ * J)) = Ψ₁ := mul_div_cancel₀ _ hc.ne'
  have e₀ : σ * J * (h_eq_hyp_2736 / (σ * J)) = h_eq_hyp_2736 := mul_div_cancel₀ _ hc.ne'
  have coreArithmeticDef_1016 : σ * J * (∑ i, ln i / (σ * J) - Ψ₁ / (σ * J) - h_eq_hyp_2736 / (σ * J) + ε) =
      σ * J * ∑ i, ln i / (σ * J) - σ * J * (Ψ₁ / (σ * J)) - σ * J * (h_eq_hyp_2736 / (σ * J)) + σ * J * ε := by ring
  have eL : σ * J * (((∑ i, lm i / J * g i) - γ) * R) = σ * J * ((∑ i, lm i / J * g i) * R) - γ * σ * J * R := by
    ring
  rw [coreArithmeticDef_1016, e₁, e₀, eL]
  linarith

theorem core_arithmetic_le_of_sum_lem_30 {α : Type} (l : List α) (lm ln g : α → ℝ) {σ J γ R I Ψ₁ h_eq_hyp_2736 E ε : ℝ} (hσ : 0 < σ)
    (matrix_eq_zero_lem_168 : 0 < J) (core_arithmetic_eq_lem_23628 : ∑ i : Fin l.length, (lm l[i] * (g l[i] * σ) * R - ln l[i]) ≤ I)
    (hL : I ≤ γ * σ * J * R - Ψ₁ - h_eq_hyp_2736 + E) (hE : E ≤ ε * (σ * J)) :
    ((l.map fun f => lm f / J * g f).sum - γ) * R ≤
      (l.map fun f => ln f / (σ * J)).sum - Ψ₁ / (σ * J) - h_eq_hyp_2736 / (σ * J) + ε := by
  rw [← core_arithmetic_le_of_abs_sum_lem, ← core_arithmetic_le_of_abs_sum_lem]
  exact sum_le_lem_714 (fun i => lm l[i]) (fun i => ln l[i]) (fun i => g l[i]) hσ matrix_eq_zero_lem_168 core_arithmetic_eq_lem_23628 hL hE

section CoreArithmeticNs2644
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {K : CoreArithmeticNs104 d n}

theorem core_arithmetic_le_lem_2298 (h : K.CoreArithmeticNs1444) : K.coreArithmeticDef_1504 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.core_arithmetic_le_lem_5902.1
  have hl := h.tendsto_eventually_lem_46
  have hQ := h.core_arithmetic_le_lem_4584 2
  have e : K.coreArithmeticDef_1504 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [CoreArithmeticNs104.CoreArithmeticNs1444.core_arithmetic_eq_lem_19790]
    exact div_mul_cancel₀ _ hQ.ne'
  rw [div_le_div_iff₀ h.combinatorics_graph_le_lem_2554 hQ, e]
  linarith

theorem core_arithmetic_le_lem_6382 (h : K.CoreArithmeticNs1444) : 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.core_arithmetic_le_lem_5902.1
  have hl := h.convex_measure_eventually_lem_86
  have hQ := h.core_arithmetic_le_lem_4584 2
  have matrix_eq_zero_lem_168 : 100 * (K.Q : ℝ) ^ 2 ≤ K.J := (h.witt_subspace_le_of_submodule_lem_4 (by norm_num : 2 < 60)).trans h.combinatorics_graph_le_lem_480
  have hσ : (1 / 2 : ℝ) ≤ K.sig := by linarith
  have h_le_hyp_6006 : 1 / 2 * K.J ≤ K.sig * K.J := mul_le_mul_of_nonneg_right hσ h.core_arithmetic_le_lem_4924.le
  rw [div_le_div_iff₀ (mul_pos h.combinatorics_graph_le_lem_2554 h.core_arithmetic_le_lem_4924) hQ]
  linarith

theorem core_arithmetic_le_lem_3126 {m : ℕ} (h : K.CoreArithmeticNs1444) (hQ : K.Q = 100 * m ^ 3) :
    3 * (2 / (K.Q : ℝ) ^ 2) ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.prop_fld_278
      rw [hQ, h0] at this
      norm_num at this
    · exact h0
  have h_eq_hyp_6570 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
  have core_arithmetic_eq_lem_23628 : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  have e : (100 * (m : ℝ) ^ 3) ^ 2 = 10000 * (m : ℝ) ^ 6 := by ring
  rw [h_eq_hyp_6570, e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem core_arithmetic_le_lem_3174 {m : ℕ} (h : K.CoreArithmeticNs1444) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.coreArithmeticDef_1504 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
  have a1 := core_arithmetic_le_lem_2298 h
  have a2 := core_arithmetic_le_lem_6382 h
  have a3 := core_arithmetic_le_lem_3126 h hQ
  have hσ := h.combinatorics_graph_le_lem_2554
  have matrix_eq_zero_lem_168 := h.core_arithmetic_le_lem_4924
  have hc : 0 < K.sig * K.J := mul_pos hσ matrix_eq_zero_lem_168
  have h2 : (0 : ℝ) ≤ 2 / (K.Q : ℝ) ^ 2 := by positivity
  constructor
  · have mvpoly_poly_eq_lem_1986 : K.coreArithmeticDef_1504 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have polynomial_rings_eq_lem_4406 : K.coreArithmeticDef_1504 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right mvpoly_poly_eq_lem_1986 matrix_eq_zero_lem_168.le
    have polynomial_rings_eq_lem_3516 : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by ring
    linarith
  · have mvpoly_poly_eq_lem_1986 : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have polynomial_rings_eq_lem_4406 : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith

end CoreArithmeticNs2644

section CMFieldProperties
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : CoreArithmeticNs104 d n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : CoreArithmeticLawsNs2 K dep τ}

theorem CoreArithmeticLawsNs2.CoreArithmeticLawsNs8.core_arithmetic_eq_lem_21718 (V : a.CoreArithmeticLawsNs8) (x : G.CoreArithmeticModNs dep (ι → ℤ)) : A.ConvexMeasureNs104 (V.val x) :=
  MatrixLinearNs110.convex_measure_mem_lem_258 _ ((V.fin _ _).2 _)

theorem core_arithmetic_prop_lem_664 {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.ConvexMeasureNs104 (f i)) (x : ArtinGaloisJoinNs α) : A.ConvexMeasureNs104 (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact MatrixLinearNs110.convex_measure_eq_lem_6516 ih ih'
  | inf x y ih ih' => exact MatrixLinearNs110.convex_measure_eq_lem_690 ih ih'

end CMFieldProperties

section WittSubspaceNs848
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} (T : WittSubspaceNs848) {K : CoreArithmeticNs104 d T.n} (a : CoreArithmeticLawsNs2 K T.dep T.τ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)

def coreArithmeticDef_542 (x : CoreArithmeticNs2322.ArtinGaloisNs1958 T) : G.CoreArithmeticModNs T.dep (T.ι → ℤ) :=
  G.CoreArithmeticModNs.map (fun v : CoreArithmeticNs2322.ArtinGaloisNs1088 T => coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v.1) x

def coreArithmeticDef_604 (o : Option T.V) : T.ι → ℤ := o.elim 0 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e)

variable {T a y e}

theorem core_arithmetic_eq_lem_17968 (V : a.CoreArithmeticLawsNs8) (x : ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T)) :
    A.ConvexMeasureNs104 (x.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) :=
  core_arithmetic_prop_lem_664 (fun _ => V.core_arithmetic_eq_lem_21718 _) x

theorem core_arithmetic_eq_lem_3188 (hz : coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e T.o = 0) (s t : WittSubspaceNs122 T.dep → ℝ≥0) (β : ℝ) :
    coreArithmeticDef_542 T a y e ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.CoreArithmeticModNs T.dep (T.ι → ℤ))) hz

theorem core_arithmetic_mem_lem_1144 (hz : coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e T.o = 0) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (ϖ : T.ι) (g θ : ℝ) :
    coreArithmeticDef_542 T a y e (G.CoreArithmeticNs3364.sum_ne_zero_of_abs_lem T.dep s (0 : CoreArithmeticNs2322.ArtinGaloisNs1088 T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0, G.absDef T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  show (⟨coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e T.o, fun β => if G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.absDef T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.CoreArithmeticModNs T.dep (T.ι → ℤ)) = _
  rw [hz]
  congr 1
  ring

theorem core_arithmetic_prop_of_abs_lem (hadm : ∀ v, a.ConvexMeasureNs1540 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v)) : ∀ o, a.ConvexMeasureNs1540 (coreArithmeticDef_604 T a y e o)
  | none => fun l => by
    show |(((0 : T.ι → ℤ) l : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v

theorem core_arithmetic_prop_lem_3124 {m : ℕ} (hadm : ∀ v, a.ConvexMeasureNs1540 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v)) {b : CoreArithmeticNs2322.ArtinGaloisNs1958 T}
    (hb : CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m b) : a.ConvexMeasureSitesNs2 (coreArithmeticDef_542 T a y e b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)

theorem core_arithmetic_prop_lem_526 {m : ℕ} (hadm : ∀ v, a.ConvexMeasureNs1540 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v)) {x : ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T)}
    (hx : x.CoreArithmeticNs186 (CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m)) : (x.map (coreArithmeticDef_542 T a y e)).CoreArithmeticNs186 a.ConvexMeasureSitesNs2 :=
  ArtinGaloisJoinNs.CoreArithmeticNs186.polynomial_rings_eq_lem_4 (q' := a.ConvexMeasureSitesNs2) (g := fun b => ArtinGaloisJoinNs.atom (coreArithmeticDef_542 T a y e b)) (fun _ hb => core_arithmetic_prop_lem_3124 hadm hb) hx

theorem abs_eq_zero_lem_410 {m : ℕ} (hz : coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e T.o = 0)
    (h_step_hyp_47216 : ∀ v ∈ T.small, IsExpAbsExistsPred16 K a.q a.CombinatoricsGraphNs978 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v)) :
    ∀ (o : Option T.V) (b : CoreArithmeticNs2322.ArtinGaloisNs1958 T), CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m b → CoreArithmeticNs2322.ArtinGaloisNs1958.absDef_18 T o b →
      (coreArithmeticDef_542 T a y e b).y = coreArithmeticDef_604 T a y e o ∨
        ((coreArithmeticDef_542 T a y e b).y = 0 ∧ (coreArithmeticDef_542 T a y e b).s ≤ (coreArithmeticDef_542 T a y e b).t) ∨
        (coreArithmeticDef_604 T a y e o = 0 ∧ IsExpAbsExistsPred16 K a.q a.CombinatoricsGraphNs978 (coreArithmeticDef_542 T a y e b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, h_step_hyp_47216 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ CoreArithmeticNs2322.ArtinGaloisNs1958.ArtinGaloisNs22 T b) with h | ⟨h0, hst⟩
    · left
      show coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e b.y.1 = coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      show coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e b.y.1 = 0
      rw [h0]
      exact hz

theorem core_arithmetic_le_lem_468 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T)} (hw : absDef_456 x ≤ 35 * m ^ 3) :
    absDef_456 (x.map (coreArithmeticDef_542 T a y e)) ≤ K.Q := by
  rw [MatrixLinearNs1650.ConvexMeasureNs1770.abs_le_lem_2314, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem core_arithmetic_le_lem_3984 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T)}
    (hw : absDef_456 x + absDef_456 x' ≤ 35 * m ^ 3) : absDef_456 (x.map (coreArithmeticDef_542 T a y e)) + absDef_456 (x'.map (coreArithmeticDef_542 T a y e)) ≤ K.Q := by
  rw [MatrixLinearNs1650.ConvexMeasureNs1770.abs_le_lem_2314, MatrixLinearNs1650.ConvexMeasureNs1770.abs_le_lem_2314, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))

theorem core_arithmetic_lt_lem_70 {v : T.V} {l : T.ι} (h : 0 < y v l) : 0 < coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v l :=
  mul_pos h (pow_pos (by exact_mod_cast a.q.2.pos) _)

theorem core_arithmetic_mem_lem_872 (v : T.V) (l : T.ι) : ((y v l).natAbs : ℤ) ∣ coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v l :=
  dvd_mul_of_dvd_left (Int.natAbs_dvd.2 dvd_rfl) _

end WittSubspaceNs848

section WittSubspaceNs360
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {T : WittSubspaceNs848} {K : CoreArithmeticNs104 d T.n} {a : CoreArithmeticLawsNs2 K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem core_arithmetic_le_lem_852 {s : MatrixLinearNs1650.CoreArithmeticNs3364} {m : ℕ} (hT : CoreArithmeticNs2322.MatrixLinearNs104 T s m) (hK : K.CoreArithmeticNs1444)
    {r : Arithmetic2.WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) {f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V} (hf : f ∈ r.pl) : 0 ≤ f.g * s.N * K.sig :=
  mul_nonneg (mul_nonneg ((hT.wf.rule r hr).2.2 f hf).2 s.convex_measure_le_lem_744.le) hK.combinatorics_graph_le_lem_2554.le

theorem core_arithmetic_dvd_lem_150 (core_arithmetic_eq_lem_15176 : CoprimeLogStruct T Q' K.J a.q y e) {r : Arithmetic2.WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V} (hf : f ∈ r.pl) : ¬ (a.q : ℕ) ∣ (y r.z f.ϖ).natAbs :=
  fun h => ((core_arithmetic_eq_lem_15176.norm_lt_of_prime_lem r hr).1 f hf).2.1 (Int.natCast_dvd.2 h)

theorem coprime_eq_lem_28 (core_arithmetic_eq_lem_15176 : CoprimeLogStruct T Q' K.J a.q y e) {r : Arithmetic2.WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) :
    Pairwise fun i j : Fin r.pl.length => Nat.Coprime (y r.z r.pl[i].ϖ).natAbs (y r.z r.pl[j].ϖ).natAbs := by
  intro i j hij
  have h_eq_hyp_6708 := (core_arithmetic_eq_lem_15176.norm_lt_of_prime_lem r hr).2
  rcases lt_or_gt_of_ne hij with h | h
  · exact Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 h_eq_hyp_6708 i j i.2 j.2 h)
  · exact Nat.Coprime.symm (Int.isCoprime_iff_gcd_eq_one.1 (List.pairwise_iff_getElem.1 h_eq_hyp_6708 j i j.2 i.2 h))

theorem core_arithmetic_eq_zero_lem_632 (core_arithmetic_eq_lem_15176 : CoprimeLogStruct T Q' K.J a.q y e) {r : Arithmetic2.WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) :
    ∀ l, r.ω l ≠ T.τ l → coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e r.z l = 0 := by
  intro l hl
  rcases core_arithmetic_eq_lem_15176.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · simp only [coreArithmeticDef_472, h0, zero_mul]

end WittSubspaceNs360

section Laws
variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {T : WittSubspaceNs848} {K : CoreArithmeticNs104 d T.n} {a : CoreArithmeticLawsNs2 K T.dep T.τ}
  {y : T.V → T.ι → ℤ} {e : T.V → T.ι → ℕ} {Q' : ℕ}

theorem core_arithmetic_prop_lem_1128 (V : a.CoreArithmeticLawsNs8) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m : ℕ) (hQ : K.Q = 100 * m ^ 3) (core_arithmetic_eq_lem_15176 : CoprimeLogStruct T Q' K.J a.q y e)
    (hS : ∀ r ∈ T.rules, a.IsLogExistsPred52 r.ω) (h_eq_hyp_7418 : IsCoreArithmeticEqZeroPred34 V) (hadm : ∀ v, a.ConvexMeasureNs1540 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v))
    (hz : coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e T.o = 0) {r : Arithmetic2.WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1)
    (x x' : ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T)) (hx : x.CoreArithmeticNs186 (CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m)) (hx' : x'.CoreArithmeticNs186 (CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m))
    (hw : absDef_456 x + absDef_456 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) ≤
      V.val (coreArithmeticDef_542 T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (h_eq_hyp_4572 : ((x.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) ⊔ (x'.eval fun b => V.val (coreArithmeticDef_542 T a y e b))) ⊓
      V.val (coreArithmeticDef_542 T a y e (G.CoreArithmeticNs3364.core_arithmetic_prop_lem_2 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (coreArithmeticDef_542 T a y e b))) :
    logPrimeDef_2 A a.q (x.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) (x'.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) ≤
      r.γ * s.N * K.sig * K.J * ConvexMeasureNs2062.rel (x.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) (x'.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) -
        a.coreArithmeticDef_44 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e r.z) (x.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) - a.coreArithmeticDef_44 0 (x'.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) + K.coreArithmeticDef_1504 2 * K.J := by
  have hβ' : ∀ β, (x.map (coreArithmeticDef_542 T a y e)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ← core_arithmetic_eq_lem_3188 hz]
    exact hβ β
  have h_step_hyp_56646 : ((x.map (coreArithmeticDef_542 T a y e)).eval V.val ⊔ (x'.map (coreArithmeticDef_542 T a y e)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β), r.γ * s.N⟩ ≤ (x'.map (coreArithmeticDef_542 T a y e)).eval V.val := by
    rw [ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ← core_arithmetic_eq_lem_3188 hz]
    exact h_eq_hyp_4572
  have hL := h_eq_hyp_7418 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e r.z) r.ω (r.γ * s.N) (x.map (coreArithmeticDef_542 T a y e))
    (x'.map (coreArithmeticDef_542 T a y e)) (hadm r.z) (hS r hr) hω (core_arithmetic_eq_zero_lem_632 core_arithmetic_eq_lem_15176 hr) (core_arithmetic_prop_lem_526 hadm hx)
    (core_arithmetic_prop_lem_526 hadm hx') (core_arithmetic_le_lem_3984 hQ hw) hβ' h_step_hyp_56646
  rw [ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12, ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12] at hL
  exact hL

theorem core_arithmetic_eq_of_sum_lem_4 (V : a.CoreArithmeticLawsNs8) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m : ℕ) (core_arithmetic_prop_lem_3032 : CoreArithmeticStruct360) (hK : K.CoreArithmeticNs1444) (hT : CoreArithmeticNs2322.MatrixLinearNs104 T s m)
    (core_arithmetic_eq_lem_15176 : CoprimeLogStruct T Q' K.J a.q y e) {r : Arithmetic2.WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) (x x' : ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T)) :
    ∑ i : Fin r.pl.length, (Arithmetic2.artinGaloisDef (y r.z r.pl[i].ϖ) * (r.pl[i].g * s.N * K.sig) *
        ConvexMeasureNs2062.rel (x.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) (x'.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) -
      CoreArithmeticNs908.logSumDef_22 A (y r.z r.pl[i].ϖ).natAbs (r.pl[i].g * s.N * K.sig) (x.eval fun b => V.val (coreArithmeticDef_542 T a y e b))
        (x'.eval fun b => V.val (coreArithmeticDef_542 T a y e b))) ≤
      logPrimeDef_2 A a.q (x.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) (x'.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) := by
  have h := (core_arithmetic_prop_lem_3032.exact.matrix_linear_prop_lem_1706 A d a.q _ _ (core_arithmetic_eq_lem_17968 (y := y) (e := e) V x)
    (core_arithmetic_eq_lem_17968 (y := y) (e := e) V x')).2.2 (Fin r.pl.length)
    (fun i => (y r.z r.pl[i].ϖ).natAbs) (fun i => r.pl[i].g * s.N * K.sig)
    (fun i => core_arithmetic_le_lem_852 hT hK hr (List.getElem_mem i.2)) (fun i => core_arithmetic_dvd_lem_150 core_arithmetic_eq_lem_15176 hr (List.getElem_mem i.2))
    (coprime_eq_lem_28 core_arithmetic_eq_lem_15176 hr)
  simp only [← log_le_lem_1218] at h
  exact h

theorem core_arithmetic_prop_lem_1200 (V : a.CoreArithmeticLawsNs8) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m : ℕ) (core_arithmetic_prop_lem_3032 : CoreArithmeticStruct360) (hK : K.CoreArithmeticNs1444) (hT : CoreArithmeticNs2322.MatrixLinearNs104 T s m)
    (hQ : K.Q = 100 * m ^ 3) (core_arithmetic_eq_lem_15176 : CoprimeLogStruct T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.IsLogExistsPred52 r.ω) (h_eq_hyp_7418 : IsCoreArithmeticEqZeroPred34 V)
    (hadm : ∀ v, a.ConvexMeasureNs1540 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v)) (hz : coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e T.o = 0)
    {r : Arithmetic2.WittSubspaceNs74 T.ι T.V} (hr : r ∈ T.rules) (hω : ∀ l, r.ω l ≤ 1) (x x' : ArtinGaloisJoinNs (CoreArithmeticNs2322.ArtinGaloisNs1958 T))
    (hx : x.CoreArithmeticNs186 (CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m)) (hx' : x'.CoreArithmeticNs186 (CoreArithmeticNs2322.ArtinGaloisNs1958.ConvexMeasureSitesNs2 T m)) (hw : absDef_456 x + absDef_456 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) ≤
      V.val (coreArithmeticDef_542 T a y e ⟨0, 0, Pi.single β 1, 0⟩))
    (h_eq_hyp_4572 : ((x.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) ⊔ (x'.eval fun b => V.val (coreArithmeticDef_542 T a y e b))) ⊓
      V.val (coreArithmeticDef_542 T a y e (G.CoreArithmeticNs3364.core_arithmetic_prop_lem_2 T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (coreArithmeticDef_542 T a y e b))) :
    ((r.pl.map fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        ConvexMeasureNs2062.rel (x.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) (x'.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) ≤
      (r.pl.map fun f => CoreArithmeticNs908.logSumDef_22 A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (coreArithmeticDef_542 T a y e b))
        (x'.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) / (K.sig * K.J)).sum -
        a.coreArithmeticDef_44 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e r.z) (x.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) / (K.sig * K.J) -
        a.coreArithmeticDef_44 0 (x'.eval fun b => V.val (coreArithmeticDef_542 T a y e b)) / (K.sig * K.J) + 1 / (1200 * (m : ℝ) ^ 6) := by
  have hL := core_arithmetic_prop_lem_1128 V s m hQ core_arithmetic_eq_lem_15176 hS h_eq_hyp_7418 hadm hz hr hω x x' hx hx' hw hβ h_eq_hyp_4572
  have core_arithmetic_eq_lem_23628 := core_arithmetic_eq_of_sum_lem_4 V s m core_arithmetic_prop_lem_3032 hK hT core_arithmetic_eq_lem_15176 hr x x'
  have h_sum_hyp_8 : K.coreArithmeticDef_1504 2 * K.J ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
    have h3 := (core_arithmetic_le_lem_3174 hK hQ).1
    have h0 : 0 ≤ K.coreArithmeticDef_1504 2 * K.J := mul_nonneg (hK.convex_measure_lt_lem_126 2).le hK.core_arithmetic_le_lem_4924.le
    linarith
  exact core_arithmetic_le_of_sum_lem_30 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ))
    (fun f => CoreArithmeticNs908.logSumDef_22 A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) (x.eval fun b => V.val (coreArithmeticDef_542 T a y e b))
      (x'.eval fun b => V.val (coreArithmeticDef_542 T a y e b)))
    (fun f => f.g * s.N) hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924 core_arithmetic_eq_lem_23628 hL h_sum_hyp_8

def coreArithmeticDef_1488 (V : a.CoreArithmeticLawsNs8) (s : MatrixLinearNs1650.CoreArithmeticNs3364) (m : ℕ) (core_arithmetic_prop_lem_3032 : CoreArithmeticStruct360) (hK : K.CoreArithmeticNs1444) (hT : CoreArithmeticNs2322.MatrixLinearNs104 T s m)
    (hQ : K.Q = 100 * m ^ 3) (core_arithmetic_eq_lem_15176 : CoprimeLogStruct T Q' K.J a.q y e) (hS : ∀ r ∈ T.rules, a.IsLogExistsPred52 r.ω) (htop : IsCoreArithmeticLePred360 V)
    (h_step_hyp_62602 : IsCoreArithmeticEqZeroPred46 V) (hcon : IsCoreArithmeticNeZeroPred22 V) (h_eq_hyp_7418 : IsCoreArithmeticEqZeroPred34 V) (hadm : ∀ v, a.ConvexMeasureNs1540 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v))
    (hz : coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e T.o = 0) (h_step_hyp_47216 : ∀ v ∈ T.small, IsExpAbsExistsPred16 K a.q a.CombinatoricsGraphNs978 (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e v))
    (h_step_hyp_22504 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    CoreArithmeticNs2322.CoreArithmeticNs940 T s m (fun v l => Arithmetic2.artinGaloisDef (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (coreArithmeticDef_542 T a y e b)
  Ψ o S := a.coreArithmeticDef_44 (coreArithmeticDef_604 T a y e o) S / (K.sig * K.J)
  io S S' := logPrimeDef_2 A a.q S S' / (K.sig * K.J)
  primeDef_258 r f S S' := CoreArithmeticNs908.logSumDef_22 A (y r.z f.ϖ).natAbs (f.g * s.N * K.sig) S S' / (K.sig * K.J)
  prop_fld_1432 x x' := div_nonneg (core_arithmetic_prop_lem_3032.exact.matrix_linear_lt_lem_352 A d a.q a.Λ _ _ (core_arithmetic_eq_lem_17968 (y := y) (e := e) V x)
      (core_arithmetic_eq_lem_17968 (y := y) (e := e) V x')).1 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924).le
  convex_measure_le_lem_498 r hr f hf S S' := core_arithmetic_le_lem_5236 hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924
      (core_arithmetic_prop_lem_3032.steps.1 A (y r.z f.ϖ).natAbs _ S S' (core_arithmetic_le_lem_852 hT hK hr hf)).2 (log_le_lem_1218 _)
  convex_measure_le_lem_3112 r hr f hf S S' S'' := core_arithmetic_le_lem_6640 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924)
      (core_arithmetic_prop_lem_3032.steps.2.1 A (y r.z f.ϖ).natAbs _ S S' S'' (core_arithmetic_le_lem_852 hT hK hr hf))
  convex_measure_le_lem_1374 r hr f hf x x' S := core_arithmetic_le_lem_2456 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924)
      ((core_arithmetic_prop_lem_3032.exact.matrix_linear_prop_lem_1706 A d a.q _ _ (core_arithmetic_eq_lem_17968 (y := y) (e := e) V x) (core_arithmetic_eq_lem_17968 (y := y) (e := e) V x')).2.1
        _ _ S (core_arithmetic_le_lem_852 hT hK hr hf) (core_arithmetic_dvd_lem_150 core_arithmetic_eq_lem_15176 hr hf)).1
  convex_measure_le_lem_662 r hr f hf x x' S := core_arithmetic_le_lem_2456 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924)
      ((core_arithmetic_prop_lem_3032.exact.matrix_linear_prop_lem_1706 A d a.q _ _ (core_arithmetic_eq_lem_17968 (y := y) (e := e) V x) (core_arithmetic_eq_lem_17968 (y := y) (e := e) V x')).2.1
        _ _ S (core_arithmetic_le_lem_852 hT hK hr hf) (core_arithmetic_dvd_lem_150 core_arithmetic_eq_lem_15176 hr hf)).2
  top o x hx hw := by
    have h := htop (coreArithmeticDef_604 T a y e o) (x.map (coreArithmeticDef_542 T a y e)) (core_arithmetic_prop_of_abs_lem hadm o) (core_arithmetic_prop_lem_526 hadm hx)
      (core_arithmetic_le_lem_468 hQ hw)
    rw [ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12] at h
    exact core_arithmetic_le_lem_2114 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924) (mul_nonneg (hK.convex_measure_lt_lem_126 2).le hK.core_arithmetic_le_lem_4924.le) h
      (core_arithmetic_le_lem_3174 hK hQ).1
  matrix_linear_le_of_matrix_lem_70 o x x' := core_arithmetic_le_lem_5904 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924)
      (core_arithmetic_prop_lem_3032.exact.matrix_linear_lt_lem_352 A d a.q (a.mv (coreArithmeticDef_604 T a y e o) • a.Λ) _ _ (core_arithmetic_eq_lem_17968 (y := y) (e := e) V x)
        (core_arithmetic_eq_lem_17968 (y := y) (e := e) V x')).2 (core_arithmetic_le_lem_3174 hK hQ).2
  matrix_linear_eq_zero_lem_1696 o b hb hf := core_arithmetic_le_lem_5814 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924)
      (mul_nonneg (hK.convex_measure_lt_lem_126 2).le hK.core_arithmetic_le_lem_4924.le)
      (h_step_hyp_62602 (coreArithmeticDef_604 T a y e o) (coreArithmeticDef_542 T a y e b) (core_arithmetic_prop_of_abs_lem hadm o) (core_arithmetic_prop_lem_3124 hadm hb)
        (abs_eq_zero_lem_410 hz h_step_hyp_47216 o b hb hf)) (core_arithmetic_le_lem_3174 hK hQ).1
  con r hr f hf := by
    obtain ⟨-, matrix_linear_eq_lem_8968⟩ := h_step_hyp_22504 r hr
    obtain ⟨h_lin_indep_not_hyp, hg0, h_step_hyp_18892⟩ := matrix_linear_eq_lem_8968 f hf
    have h := hcon (coreArithmeticDef_472 a.q a.CombinatoricsGraphNs978 y e r.z) f.ϖ (y r.z f.ϖ).natAbs (f.g * s.N)
      (G.absDef T.dep {f.ϖ} * s.A - r.θ * s.N) (fun β => if G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hadm r.z) h_lin_indep_not_hyp (core_arithmetic_lt_lem_70 ((core_arithmetic_eq_lem_15176.norm_lt_of_prime_lem r hr).1 f hf).1) (core_arithmetic_mem_lem_872 r.z f.ϖ) hg0 h_step_hyp_18892
      (fun β => by simp only [Finset.mem_singleton])
    rw [← core_arithmetic_mem_lem_1144 hz s f.ϖ f.g r.θ] at h
    exact core_arithmetic_le_lem_722 (mul_pos hK.combinatorics_graph_le_lem_2554 hK.core_arithmetic_le_lem_4924) h (core_arithmetic_le_lem_3174 hK hQ).1
  convex_measure_eq_lem_632 r hr x x' hx hx' _ _ hw hβ h_eq_hyp_4572 :=
    core_arithmetic_prop_lem_1200 V s m core_arithmetic_prop_lem_3032 hK hT hQ core_arithmetic_eq_lem_15176 hS h_eq_hyp_7418 hadm hz hr (h_step_hyp_22504 r hr).1 x x' hx hx' hw hβ h_eq_hyp_4572

end Laws

theorem core_arithmetic_eq_lem_4268 : IsCoreArithmeticEqPred528 := by
  intro core_arithmetic_prop_lem_3032 h_step_hyp_22504 hnum A d T K a V s m Q' y e hK hT hQ hQ' core_arithmetic_eq_lem_15176 hS htop h_step_hyp_62602 hcon h_eq_hyp_7418
  obtain ⟨-, hadm, hz, h_step_hyp_47216⟩ := hnum T a Q' y e hK hQ' core_arithmetic_eq_lem_15176
  obtain ⟨-, -, h_mem_hyp_1694⟩ := h_step_hyp_22504 T K s m hT hQ
  exact ⟨coreArithmeticDef_1488 V s m core_arithmetic_prop_lem_3032 hK hT hQ core_arithmetic_eq_lem_15176 hS htop h_step_hyp_62602 hcon h_eq_hyp_7418 hadm hz h_step_hyp_47216 h_mem_hyp_1694,
    fun x => congrArg ConvexMeasureNs2062.val (ArtinGaloisJoinNs.core_arithmetic_eq_of_matrix_lem_12 V.val (coreArithmeticDef_542 T a y e) x).symm⟩

end Arithmetic2.E.CoreArithmeticNs3364
