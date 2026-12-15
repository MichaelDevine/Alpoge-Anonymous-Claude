import Proofs.MatrixLinear.ArtinGaloisNs52ConvexMeasureNs12

noncomputable section

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module Set
open scoped NNReal

section
variable {ι M : Type}

theorem polynomial_rings_le_lem_1932 (u : ι → ℝ≥0) (s : Finset ι) : 1 ≤ size u s := le_sup_left

theorem abelian_heights_le_lem_18 (u : ι → ℝ≥0) {s : Finset ι} {i : ι} (h : i ∈ s) : u i ≤ size u s :=
  (Finset.le_sup h).trans le_sup_right

theorem matrix_linear_le_lem_2 {u : ι → ℝ≥0} {s : Finset ι} {c : ℝ≥0} : size u s ≤ c ↔ 1 ≤ c ∧ ∀ i ∈ s, u i ≤ c := by
  simp [size]

theorem mvpoly_poly_le_lem_124 (u : ι → ℝ≥0) (s : Finset ι) : 0 < (size u s : ℝ) :=
  NNReal.coe_pos.2 (one_pos.trans_le (polynomial_rings_le_lem_1932 u s))

variable [Field M]

theorem exp_eq_lem_108 (a : ι → M) (s : Finset ι) (v : Valuation M ℝ≥0) :
    Real.exp (core_arithmetic_eq_lem_154 a s v) = size (fun i => v (a i)) s := Real.exp_log (mvpoly_poly_le_lem_124 _ _)

theorem log_le_lem_442 (a : ι → M) (s : Finset ι) : 0 ≤ core_arithmetic_eq_lem_154 a s := fun _ =>
  Real.log_nonneg (by exact_mod_cast polynomial_rings_le_lem_1932 _ _)

end

section
variable {F M : Type} [Field F] [Field M] [Algebra F M] {φ ψ : Valuation M ℝ≥0 → ℝ} {f g : M}

theorem ArtinGaloisNs356.matrix_linear_le_lem_42 {v : Valuation M ℝ≥0} (h : ArtinGaloisNs356 F v) (c : F) : v (algebraMap F M c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (h c hc).le

theorem PolynomialRingsNs2238.mono (h : φ ≤ ψ) : PolynomialRingsNs2238 F φ ⊆ PolynomialRingsNs2238 F ψ := fun _ hf v core_arithmetic_eq_lem_15176 => (hf v core_arithmetic_eq_lem_15176).trans (Real.exp_le_exp.2 (h v))

theorem PolynomialRingsNs2238.mul (hf : f ∈ PolynomialRingsNs2238 F φ) (hg : g ∈ PolynomialRingsNs2238 F ψ) : f * g ∈ PolynomialRingsNs2238 F (φ + ψ) := fun v core_arithmetic_eq_lem_15176 => by
  rw [map_mul, NNReal.coe_mul, Pi.add_apply, Real.exp_add]
  exact mul_le_mul (hf v core_arithmetic_eq_lem_15176) (hg v core_arithmetic_eq_lem_15176) (by positivity) (by positivity)

theorem PolynomialRingsNs2238.const (c : F) : algebraMap F M c ∈ PolynomialRingsNs2238 F (0 : Valuation M ℝ≥0 → ℝ) := fun v core_arithmetic_eq_lem_15176 => by
  simpa using core_arithmetic_eq_lem_15176.matrix_linear_le_lem_42 c

theorem PolynomialRingsNs2238.mvpoly_poly_eq_lem : (1 : M) ∈ PolynomialRingsNs2238 F (0 : Valuation M ℝ≥0 → ℝ) := by simpa using PolynomialRingsNs2238.const (M := M) (1 : F)

theorem PolynomialRingsNs2238.pow (hf : f ∈ PolynomialRingsNs2238 F φ) (n : ℕ) : f ^ n ∈ PolynomialRingsNs2238 F (n • φ) := by
  induction n with
  | zero => simpa using PolynomialRingsNs2238.mvpoly_poly_eq_lem
  | succ n ih => rw [pow_succ, succ_nsmul]; exact PolynomialRingsNs2238.mul ih hf

theorem PolynomialRingsNs2238.sum_prod_mem_of_mvpoly_poly_lem {ι : Type} (s : Finset ι) {f : ι → M} {φ : ι → Valuation M ℝ≥0 → ℝ} (h : ∀ i ∈ s, f i ∈ PolynomialRingsNs2238 F (φ i)) :
    ∏ i ∈ s, f i ∈ PolynomialRingsNs2238 F (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolynomialRingsNs2238.mvpoly_poly_eq_lem
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact PolynomialRingsNs2238.mul (h i (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem PolynomialRingsNs2238.core_arithmetic_eq_lem_154 {ι : Type} (a : ι → M) {s : Finset ι} {i : ι} (h : i ∈ s) : a i ∈ PolynomialRingsNs2238 F (core_arithmetic_eq_lem_154 a s) := fun v _ => by
  rw [exp_eq_lem_108]; exact_mod_cast abelian_heights_le_lem_18 (fun i => v (a i)) h

variable (F φ) in
def submoduleDef_134 : Submodule F M where
  carrier := PolynomialRingsNs2238 F φ
  zero_mem' v _ := by simpa using (Real.exp_pos _).le
  add_mem' {a b} ha hb v core_arithmetic_eq_lem_15176 := by
    refine le_trans (NNReal.coe_le_coe.2 (v.map_add a b)) ?_
    rw [NNReal.coe_max]; exact max_le (ha v core_arithmetic_eq_lem_15176) (hb v core_arithmetic_eq_lem_15176)
  smul_mem' c a ha := by
    rw [Algebra.smul_def]; simpa using PolynomialRingsNs2238.mul (PolynomialRingsNs2238.const c) ha

theorem PolynomialRingsNs2238.submodule_abs_le_of_matrix_lem {S : Set M} (h : S ⊆ PolynomialRingsNs2238 F φ) (hf : f ∈ Submodule.span F S) : f ∈ PolynomialRingsNs2238 F φ :=
  Submodule.span_le (p := submoduleDef_134 F φ) |>.2 h hf

theorem PolynomialRingsNs2238.polynomial_rings_iff_lem_288 {ι : Type} (a : ι → M) (s : Finset ι) :
    f ∈ PolynomialRingsNs2238 F (φ - ArtinGaloisNs52.core_arithmetic_eq_lem_154 a s) ↔ f ∈ PolynomialRingsNs2238 F φ ∧ ∀ i ∈ s, f * a i ∈ PolynomialRingsNs2238 F φ := by
  refine ⟨fun h => ⟨PolynomialRingsNs2238.mono (sub_le_self _ (log_le_lem_442 a s)) h, fun i hi => ?_⟩, fun h v core_arithmetic_eq_lem_15176 => ?_⟩
  · simpa using PolynomialRingsNs2238.mul h (PolynomialRingsNs2238.core_arithmetic_eq_lem_154 a hi)
  · rw [Pi.sub_apply, Real.exp_sub, exp_eq_lem_108, le_div_iff₀ (mvpoly_poly_le_lem_124 _ _)]
    have : v f * size (fun i => v (a i)) s ≤ NNReal.mk (Real.exp (φ v)) (Real.exp_pos _).le := by
      rw [size, NNReal.mul_sup, NNReal.mul_finset_sup, mul_one, sup_le_iff, Finset.sup_le_iff]
      exact ⟨h.1 v core_arithmetic_eq_lem_15176, fun i hi => by rw [← map_mul]; exact h.2 i hi v core_arithmetic_eq_lem_15176⟩
    exact_mod_cast this

theorem EffectiveForm.matrix_linear_mem_lem_2 (h : 0 ≤ φ) : φ ∈ EffectiveForm F := ⟨1, one_ne_zero, PolynomialRingsNs2238.mono h PolynomialRingsNs2238.mvpoly_poly_eq_lem⟩

theorem EffectiveForm.add (h : φ ∈ EffectiveForm F) (h' : ψ ∈ EffectiveForm F) : φ + ψ ∈ EffectiveForm F :=
  let ⟨f, linear_recurrence_eq_lem_96, hf⟩ := h
  let ⟨g, matrixLinearDef_936, hg⟩ := h'
  ⟨f * g, mul_ne_zero linear_recurrence_eq_lem_96 matrixLinearDef_936, PolynomialRingsNs2238.mul hf hg⟩

theorem EffectiveForm.polynomial_rings_eq_zero_lem_4 (h : φ ∈ EffectiveForm F) (n : ℕ) : n • φ ∈ EffectiveForm F :=
  let ⟨f, linear_recurrence_eq_lem_96, hf⟩ := h
  ⟨f ^ n, pow_ne_zero n linear_recurrence_eq_lem_96, PolynomialRingsNs2238.pow hf n⟩

theorem MatrixLinearNs2662.mono {A B : Finset M} (h : MatrixLinearNs2662 F A) (hAB : A ⊆ B) : MatrixLinearNs2662 F B :=
  ⟨fun z => (h.1 z).tower_top_of_subalgebra_le (A := (adjoin F (A : Set M)).toSubalgebra)
    (B := (adjoin F (B : Set M)).toSubalgebra) (adjoin.mono F _ _ hAB)⟩

variable {S T : Set M} {d e : ℕ}

theorem ConvexMeasureNs74.mvpoly_poly_eq_lem_20 : ConvexMeasureNs74 F S 0 := ⟨Fin.elim0, fun i => i.elim0, linearIndependent_empty_type⟩

theorem ConvexMeasureNs74.mono (h : ConvexMeasureNs74 F S d) (hS : S ⊆ T) : ConvexMeasureNs74 F T d :=
  let ⟨f, hf, hl⟩ := h
  ⟨f, fun i => hS (hf i), hl⟩

theorem ConvexMeasureNs74.matrix_linear_prop_of_lin_indep_card_lem {ι : Type} [Fintype ι] (f : ι → M) (hf : ∀ i, f i ∈ S) (hl : LinearIndependent F f)
    (h : d ≤ Fintype.card ι) : ConvexMeasureNs74 F S d :=
  ⟨fun i => f ((Fintype.equivFin ι).symm (i.castLE h)), fun _ => hf _,
    hl.comp _ ((Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective h))⟩

theorem MatrixLinearNs2846.mono (h : MatrixLinearNs2846 F T d) (hS : S ⊆ T) (hd : d ≤ e) : MatrixLinearNs2846 F S e := fun n hn => (h n (hn.mono hS)).trans hd

theorem MatrixLinearNs2846.polynomial_rings_prop_lem_754 (h : MatrixLinearNs2846 F S d) : ∃ e, ConvexMeasureNs74 F S e ∧ MatrixLinearNs2846 F S e := by
  classical
  exact ⟨Nat.findGreatest (ConvexMeasureNs74 F S) d, Nat.findGreatest_spec d.zero_le ConvexMeasureNs74.mvpoly_poly_eq_lem_20,
    fun n hn => Nat.le_findGreatest (h n hn) hn⟩

theorem MatrixLinearNs2846.sum_eq_lem_274 (h : MatrixLinearNs2846 F S d) : ∃ (e : ℕ) (g : Fin e → M), e ≤ d ∧ (∀ i, g i ∈ S) ∧
    LinearIndependent F g ∧ S ⊆ Submodule.span F (range g) := by
  obtain ⟨e, ⟨g, hg, hl⟩, he⟩ := h.polynomial_rings_prop_lem_754
  refine ⟨e, g, h e ⟨g, hg, hl⟩, hg, hl, fun z hz => by_contra fun hn => ?_⟩
  exact absurd (he (e + 1) ⟨Fin.cons z g, Fin.cases hz hg, hl.finCons hn⟩) (by omega)

end

section
variable {G : Type} [AddCommGroup G] {C IsPolynomialRingsExistsPred180 : Set G} {A : G}

theorem ComplexAnalyticNs.core_arithmetic_mem_lem_36 (h : ComplexAnalyticNs C IsPolynomialRingsExistsPred180) (hA : A ∈ C) {n : ℕ} (hn : 0 < n) : n • A ∈ C := by
  induction n, hn using Nat.le_induction with
  | base => simpa using hA
  | succ n _ ih => rw [succ_nsmul]; exact h.mvpoly_poly_deriv_exists_lem_52 _ ih _ hA

theorem ComplexAnalyticNs.abs_mem_lem_84 (h : ComplexAnalyticNs C IsPolynomialRingsExistsPred180) (hA : A ∈ IsPolynomialRingsExistsPred180) (n : ℕ) : n • A ∈ IsPolynomialRingsExistsPred180 := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => rw [succ_nsmul]; exact h.prop_fld_132 _ ih _ hA

end

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
