module

public import Mathlib

@[expose] public section

open Filter Finsupp
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearReductionNs2

section Reduction
variable {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)

def IsPolynomialRingsExistsPred102 (a : ℕ →₀ R) : ℕ →₀ K := a.mapRange φ φ.map_zero
def matrixLinearDef_1042 (f : Module.End R (ℕ →₀ R)) : Module.End K (ℕ →₀ K) :=
  linearCombination K fun l => IsPolynomialRingsExistsPred102 φ (f (single l 1))

theorem matrix_linear_eq_lem_7104 (a b : ℕ →₀ R) : IsPolynomialRingsExistsPred102 φ (a + b) = IsPolynomialRingsExistsPred102 φ a + IsPolynomialRingsExistsPred102 φ b := by ext; simp [IsPolynomialRingsExistsPred102]
theorem matrix_linear_eq_lem_2776 (c : R) (a : ℕ →₀ R) : IsPolynomialRingsExistsPred102 φ (c • a) = φ c • IsPolynomialRingsExistsPred102 φ a := by ext; simp [IsPolynomialRingsExistsPred102]
theorem matrix_linear_eq_lem_5948 (l : ℕ) (c : R) : IsPolynomialRingsExistsPred102 φ (single l c) = single l (φ c) := mapRange_single
theorem matrix_linear_eq_lem_5188 (f : Module.End R (ℕ →₀ R)) (l : ℕ) : matrixLinearDef_1042 φ f (single l 1) = IsPolynomialRingsExistsPred102 φ (f (single l 1)) := by
  simp [matrixLinearDef_1042]
theorem abs_eq_lem_310 (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) : matrixLinearDef_1042 φ f (IsPolynomialRingsExistsPred102 φ a) = IsPolynomialRingsExistsPred102 φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [IsPolynomialRingsExistsPred102]
  | add a b ha hb => rw [matrix_linear_eq_lem_7104, map_add, ha, hb, map_add, matrix_linear_eq_lem_7104]
  | single l c =>
    rw [matrix_linear_eq_lem_5948, ← smul_single_one, map_smul, matrix_linear_eq_lem_5188, ← smul_single_one l c, map_smul, matrix_linear_eq_lem_2776]
theorem matrix_linear_eq_lem_7522 : matrixLinearDef_1042 φ 1 = 1 := by
  ext l : 2
  simp [matrix_linear_eq_lem_5188, matrix_linear_eq_lem_5948]
theorem matrix_linear_eq_lem_11698 (f f' : Module.End R (ℕ →₀ R)) : matrixLinearDef_1042 φ (f * f') = matrixLinearDef_1042 φ f * matrixLinearDef_1042 φ f' := by
  ext l : 2
  simp [matrix_linear_eq_lem_5188, abs_eq_lem_310]
theorem matrix_linear_eq_lem_13506 {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    matrixLinearDef_1042 φ f ∘ₗ matrixLinearDef_1042 φ f' = LinearMap.id :=
  (matrix_linear_eq_lem_11698 φ f f').symm.trans ((congrArg (matrixLinearDef_1042 φ) h).trans (matrix_linear_eq_lem_7522 φ))
def matrixLinearDef_544 (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (matrixLinearDef_1042 φ g.toLinearMap) (matrixLinearDef_1042 φ g.symm.toLinearMap)
    (matrix_linear_eq_lem_13506 φ g.comp_symm) (matrix_linear_eq_lem_13506 φ g.symm_comp)
theorem matrix_linear_eq_lem_1120 (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a : ℕ →₀ K) : matrixLinearDef_544 φ g a = matrixLinearDef_1042 φ g.toLinearMap a := rfl

structure MatrixLinearReductionNs where
  sec : K → R
  prop_fld_1196 : sec 0 = 0
  artin_galois_mem_lem_40 : sec 1 = 1
  prop_fld_1934 : ∀ c, φ (sec c) = c
  π : R
  nil : IsNilpotent π
  dvd : ∀ x, φ x = 0 → π ∣ x

variable {φ} (T : MatrixLinearReductionNs φ)
def MatrixLinearReductionNs.lift (a : ℕ →₀ K) : ℕ →₀ R := a.mapRange T.sec T.prop_fld_1196
theorem MatrixLinearReductionNs.matrix_linear_eq_lem_10154 (a : ℕ →₀ K) : IsPolynomialRingsExistsPred102 φ (T.lift a) = a := by ext; simp [IsPolynomialRingsExistsPred102, MatrixLinearReductionNs.lift, T.prop_fld_1934]
theorem MatrixLinearReductionNs.supp_subset_lem (l : ℕ) : T.lift (single l 1) = single l 1 := by simp [MatrixLinearReductionNs.lift, T.artin_galois_mem_lem_40]
theorem MatrixLinearReductionNs.supp_exists_lem_18 (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support := support_mapRange

theorem MatrixLinearReductionNs.artin_galois_ne_zero_lem_280 {a : ℕ →₀ R} (h : IsPolynomialRingsExistsPred102 φ a = 0) : ∃ b, a = T.π • b := by
  have dvd : ∀ l, ∃ c, a l = T.π * c := fun l => T.dvd _ (by simpa [IsPolynomialRingsExistsPred102] using DFunLike.congr_fun h l)
  choose c hc using dvd
  classical
  refine ⟨onFinset a.support (fun l => if l ∈ a.support then c l else 0) fun l hl => by_contra fun h =>
    hl (ite_eq_right h), Finsupp.ext fun l => ?_⟩
  rw [Finsupp.smul_apply, onFinset_apply]
  split_ifs with hl
  · exact hc l
  · rw [smul_zero, notMem_support_iff.1 hl]

include T in
theorem MatrixLinearReductionNs.matrix_linear_exists_lem_18 {f : Module.End R (ℕ →₀ R)} (h : matrixLinearDef_1042 φ f = 1) : IsUnit f := by
  have step : ∀ a, ∃ b, (f - 1) a = T.π • b := fun a => T.artin_galois_ne_zero_lem_280 <| by
    have := abs_eq_lem_310 φ f a
    rw [h] at this
    ext l
    simpa [IsPolynomialRingsExistsPred102, sub_eq_zero] using (DFunLike.congr_fun this l).symm
  have pow : ∀ k a, ∃ b, ((f - 1) ^ k) a = T.π ^ k • b := fun k a => by
    induction k with
    | zero => exact ⟨a, by simp⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := step b
      exact ⟨c, by rw [pow_succ', Module.End.mul_apply, hb, map_smul, hc, smul_smul, pow_succ]⟩
  obtain ⟨k, hk⟩ := T.nil
  have nil : IsNilpotent (f - 1) := ⟨k, LinearMap.ext fun a => by
    obtain ⟨b, hb⟩ := pow k a
    rw [hb, hk, zero_smul, LinearMap.zero_apply]⟩
  simpa using nil.isUnit_add_one

include T in
theorem MatrixLinearReductionNs.polynomial_rings_prop_lem_1754 (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R) (core_arithmetic_eq_lem_15176 : ∀ l, IsPolynomialRingsExistsPred102 φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), matrixLinearDef_544 φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let f : Module.End R (ℕ →₀ R) := linearCombination R v
  let f' : Module.End R (ℕ →₀ R) := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hf : matrixLinearDef_1042 φ f = h.toLinearMap := by
    ext l : 2
    simp [matrix_linear_eq_lem_5188, f, core_arithmetic_eq_lem_15176]
  have hf' : matrixLinearDef_1042 φ f' = h.symm.toLinearMap := by
    ext l : 2
    simp [matrix_linear_eq_lem_5188, f', T.matrix_linear_eq_lem_10154]
  have right : IsUnit (f * f') := T.matrix_linear_exists_lem_18 (by rw [matrix_linear_eq_lem_11698, hf, hf']; ext; simp)
  have left : IsUnit (f' * f) := T.matrix_linear_exists_lem_18 (by rw [matrix_linear_eq_lem_11698, hf, hf']; ext; simp)
  rw [Module.End.isUnit_iff] at right left
  have bij : Function.Bijective f := ⟨.of_comp (f := f') left.1, .of_comp (g := f') right.2⟩
  refine ⟨LinearEquiv.ofBijective f bij, LinearEquiv.toLinearMap_injective hf, fun l => by simp [f]⟩
end Reduction

theorem matrix_linear_eventually_of_lin_indep_lem {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K) (h : LinearIndependent K a)
    (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K), (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧
      ∀ l, g (single (i l) 1) = a l := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, ∀ l, (a l).support ⊆ s ∧ i l ∈ s := by
    cases nonempty_fintype σ
    refine ⟨Finset.univ.biUnion fun l => insert (i l) (a l).support, fun l => ⟨fun k hk => ?_, ?_⟩⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_of_mem hk⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_self _ _⟩
  let V := supported K K (s : Set ℕ)
  let C := supported K K (s : Set ℕ)ᶜ
  have compl : IsCompl V C := ⟨disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← supported_union, Set.union_compl_self, supported_univ]⟩
  let v : σ → V := fun l => ⟨single (i l) 1, single_mem_supported K 1 (hs l).2⟩
  let w : σ → V := fun l => ⟨a l, (hs l).1⟩
  have core_arithmetic_eq_lem_15176 : LinearIndependent K v :=
    .of_comp V.subtype ((linearIndependent_single_one K ℕ).comp i i.injective)
  have hw : LinearIndependent K w := .of_comp V.subtype h
  have : FiniteDimensional K (Submodule.span K (Set.range v)) := .span_of_finite _ (Set.finite_range v)
  obtain ⟨g₀, hg₀⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Module.Basis.span core_arithmetic_eq_lem_15176).equiv (Module.Basis.span hw) (Equiv.refl σ))
  have move : ∀ l, g₀ (v l) = w l := fun l => by
    have := hg₀ (Module.Basis.span core_arithmetic_eq_lem_15176 l)
    rw [Module.Basis.equiv_apply, Module.Basis.span_apply, Module.Basis.span_apply] at this
    exact this.symm
  let E := V.prodEquivOfIsCompl C compl
  refine ⟨E.symm ≪≫ₗ g₀.prodCongr (.refl K C) ≪≫ₗ E, ?_, fun l => ?_⟩
  · filter_upwards [s.eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge] with n hn
    have := Submodule.prodEquivOfIsCompl_symm_apply_right V C compl ⟨single n 1, single_mem_supported K 1 hn⟩
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp
  · have := Submodule.prodEquivOfIsCompl_symm_apply_left V C compl (v l)
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp [move, w]

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearReductionNs2
