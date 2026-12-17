import Proofs.Measure.MeasureMvpolyComplexLe4

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {f g : X → ℂ}

theorem aux_lem_15370 {O O' : Set (AuxStruct22 n)} {σ : AuxStruct22 n → X} (h : U.auxDef_2664 O σ) (h_step_27837 : IsOpen O') (hs : O' ⊆ O) :
    U.auxDef_2664 O' σ := ⟨h_step_27837, h.2.1.mono hs, fun ξ hξ => h.2.2 ξ (hs hξ)⟩

theorem tendsto_nhds_lem_72 {O : Set (AuxStruct22 n)} {σ : AuxStruct22 n → X} (h : U.auxDef_2664 O σ) {ξ : AuxStruct22 n} (hξ : ξ ∈ O) :
    Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (σ ξ)) :=
  tendsto_nhdsWithin_iff.2 ⟨h.2.1.continuousAt (h.1.mem_nhds hξ),
    mem_of_superset (h.1.mem_nhds hξ) fun ζ hζ => (h.2.2 ζ hζ).1⟩

theorem aux_lem_27348 (hf : U.aux_sym_8435 f) (h : EqOn f g U.Ω) : U.aux_sym_8435 g := fun O σ hσ =>
  (hf O σ hσ).congr fun ξ hξ => (h (hσ.2.2 ξ hξ).1).symm

theorem of_complex_lem_225 (c : ℂ) : U.aux_sym_8435 fun _ => c := fun _ _ _ => differentiableOn_const c

theorem aux_lem_9683 (hf : U.aux_sym_8435 f) (hg : U.aux_sym_8435 g) : U.aux_sym_8435 fun x => f x + g x := fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

theorem aux_lem_11866 (hf : U.aux_sym_8435 f) (hg : U.aux_sym_8435 g) : U.aux_sym_8435 fun x => f x - g x := fun O σ hσ => (hf O σ hσ).sub (hg O σ hσ)

theorem aux_sym_8660 (hf : U.aux_sym_8435 f) (hg : U.aux_sym_8435 g) : U.aux_sym_8435 fun x => f x * g x := fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

theorem aux_lem_31749 (hf : U.aux_sym_8435 f) (k : ℕ) : U.aux_sym_8435 fun x => f x ^ k := fun O σ hσ => (hf O σ hσ).pow k

theorem aux_lem_14905 (hf : U.aux_sym_8435 f) (h : ∀ x ∈ U.Ω, f x ≠ 0) : U.aux_sym_8435 fun x => (f x)⁻¹ := fun O σ hσ =>
  (hf O σ hσ).inv fun ξ hξ => h _ (hσ.2.2 ξ hξ).1

theorem prod_mem_of_complex_finset_lem_7 {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.aux_sym_8435 (F i)) :
    U.aux_sym_8435 fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using of_complex_lem_225 1
  | cons i s hi ih =>
    simpa [Finset.prod_cons] using
      aux_sym_8660 (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem of_complex_deriv_lem_25 {S : Set (AuxStruct22 n)} {u : AuxStruct22 n → ℂ} (hu : DifferentiableOn ℂ u S) (hS : MapsTo U.p U.Ω S) :
    U.aux_sym_8435 fun x => u (U.p x) := fun O σ hσ => by
  refine (hu.mono fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · exact (hσ.2.2 ξ hξ).2 ▸ hS (hσ.2.2 ξ hξ).1
  · simp only [Function.comp_apply, (hσ.2.2 ξ hξ).2]

theorem eval_of_mvpoly_complex_lem_15 (Q : MvPolynomial (Fin n) ℂ) : U.aux_sym_8435 fun x => MvPolynomial.eval (U.p x) Q :=
  of_complex_deriv_lem_25 (complex_deriv_of_mvpoly_lem_6 Q).differentiableOn (mapsTo_univ _ _)

omit [TopologicalSpace X] in
private theorem mvpoly_norm_le_lem_2 {a m : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + aux_sym_1914 (U.p x)) ^ m) (k : ℕ) {e : ℕ}
    (he : m + k * U.Δ.totalDegree ≤ e) : ∃ C' > (0 : ℝ), ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖ ≤ C' * (1 + aux_sym_1914 (U.p x)) ^ e := by
  obtain ⟨K, hK, hb⟩ := norm_eval_le_of_complex_lem U.Δ
  refine ⟨K ^ k * max C 1, by positivity, fun x hx => ?_⟩
  have h1 := aux_le_lem_1620 (U.p x)
  have h0 := lt_of_complex_lem_25 (U.p x)
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ k * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖) := by ring
    _ ≤ (K * (1 + aux_sym_1914 (U.p x)) ^ U.Δ.totalDegree) ^ k * (max C 1 * (1 + aux_sym_1914 (U.p x)) ^ m) := by
        refine mul_le_mul (by gcongr; exact hb _) ((h x hx).trans ?_) (by positivity) (by positivity)
        gcongr
        exact le_max_left _ _
    _ = K ^ k * max C 1 * (1 + aux_sym_1914 (U.p x)) ^ (m + k * U.Δ.totalDegree) := by ring
    _ ≤ K ^ k * max C 1 * (1 + aux_sym_1914 (U.p x)) ^ e := by gcongr

theorem of_mvpoly_norm_lem (hf : U.aux_sym_8435 f) {a m : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + aux_sym_1914 (U.p x)) ^ m) : U.AuxNs3221 f := by
  obtain ⟨C', -, h'⟩ := mvpoly_norm_le_lem_2 h m (e := (a + m) * (U.Δ.totalDegree + 1)) (by nlinarith [Nat.zero_le a])
  exact ⟨hf, a + m, C', h'⟩

theorem mvpoly_eventually_le_lem_2 (hf : U.AuxNs3221 f) : ∀ᶠ a : ℕ in atTop, ∃ C > (0 : ℝ), ∀ x ∈ U.Ω,
    ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + aux_sym_1914 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := by
  obtain ⟨-, a, C, h⟩ := hf
  filter_upwards [eventually_ge_atTop a] with b hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact mvpoly_norm_le_lem_2 h k (by nlinarith [Nat.zero_le k])

theorem mvpoly_norm_le_of_complex_lem_6 {ι : Type*} [Finite ι] {F : ι → X → ℂ} (h : ∀ i, U.AuxNs3221 (F i)) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖F i x‖ ≤ C * (1 + aux_sym_1914 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := by
  obtain ⟨a, ha⟩ := (eventually_all.2 fun i => mvpoly_eventually_le_lem_2 (h i)).exists
  choose C hC hb using ha
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨a, max B 1, by positivity, fun i x hx => (hb i x hx).trans ?_⟩
  have h0 := lt_of_complex_lem_25 (U.p x)
  gcongr
  exact (hB (mem_range_self i)).trans (le_max_left _ _)

theorem aux_lem_3531 (hf : U.AuxNs3221 f) (h : EqOn f g U.Ω) : U.AuxNs3221 g := by
  obtain ⟨hh, a, C, hb⟩ := hf
  exact ⟨aux_lem_27348 hh h, a, C, fun x hx => h hx ▸ hb x hx⟩

theorem mvpoly_eval_of_complex_lem_5 (Q : MvPolynomial (Fin n) ℂ) : U.AuxNs3221 fun x => MvPolynomial.eval (U.p x) Q := by
  obtain ⟨C, -, hb⟩ := norm_eval_le_of_complex_lem Q
  exact of_mvpoly_norm_lem (eval_of_mvpoly_complex_lem_15 Q) (a := 0) (m := Q.totalDegree) (C := C) fun x _ => by simpa using hb (U.p x)

theorem of_complex_lem_250 (c : ℂ) : U.AuxNs3221 fun _ => c :=
  of_mvpoly_norm_lem (of_complex_lem_225 c) (a := 0) (m := 0) (C := ‖c‖) fun x _ => by simp

theorem aux_lem_7519 (hf : U.AuxNs3221 f) (hg : U.AuxNs3221 g) : U.AuxNs3221 fun x => f x + g x := by
  obtain ⟨a, ⟨C, -, h⟩, C', -, h'⟩ := ((mvpoly_eventually_le_lem_2 hf).and (mvpoly_eventually_le_lem_2 hg)).exists
  refine ⟨aux_lem_9683 hf.1 hg.1, a, C + C', fun x hx => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h x hx) (h' x hx))
  rw [← mul_add]
  gcongr
  exact norm_add_le _ _

theorem aux_lem_8303 (hf : U.AuxNs3221 f) (hg : U.AuxNs3221 g) : U.AuxNs3221 fun x => f x * g x := by
  obtain ⟨hf, a, C, h⟩ := hf
  obtain ⟨hg, b, C', h'⟩ := hg
  refine ⟨aux_sym_8660 hf hg, a + b, C * C', fun x hx => ?_⟩
  have := mul_le_mul (h x hx) (h' x hx) (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans (h x hx))
  rw [norm_mul, pow_add, add_mul, pow_add]
  linarith

theorem aux_lem_23602 (hf : U.AuxNs3221 f) (hg : U.AuxNs3221 g) : U.AuxNs3221 fun x => f x - g x :=
  aux_lem_3531 (aux_lem_7519 hf (aux_lem_8303 (of_complex_lem_250 (-1)) hg)) fun x _ => by ring

theorem aux_lem_28605 (hf : U.AuxNs3221 f) (k : ℕ) : U.AuxNs3221 fun x => f x ^ k := by
  induction k with
  | zero => simpa using of_complex_lem_250 1
  | succ k ih => simpa [pow_succ] using aux_lem_8303 ih hf

theorem sum_of_complex_lem_22 {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.AuxNs3221 (F i)) :
    U.AuxNs3221 fun x => ∑ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using of_complex_lem_250 0
  | cons i s hi ih =>
    simpa [Finset.sum_cons] using
      aux_lem_7519 (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem prod_mem_of_complex_finset_lem {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.AuxNs3221 (F i)) :
    U.AuxNs3221 fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using of_complex_lem_250 1
  | cons i s hi ih =>
    simpa [Finset.prod_cons] using
      aux_lem_8303 (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem mvpoly_eval_lem_25 (h : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) :
    U.AuxNs3221 fun x => (MvPolynomial.eval (U.p x) U.Δ)⁻¹ :=
  of_mvpoly_norm_lem (aux_lem_14905 (eval_of_mvpoly_complex_lem_15 U.Δ) h) (a := 1) (m := 0) (C := 1) fun x hx => by
    simp [mul_inv_cancel₀ (norm_ne_zero_iff.2 (h x hx))]

end aux_sym_5167.aux_sym_7962.AuxNs362
