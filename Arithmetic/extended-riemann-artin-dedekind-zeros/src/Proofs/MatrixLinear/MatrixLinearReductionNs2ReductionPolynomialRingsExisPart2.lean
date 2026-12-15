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

theorem matrix_linear_eq_lem_2776 (c : R) (a : ℕ →₀ R) : IsPolynomialRingsExistsPred102 φ (c • a) = φ c • IsPolynomialRingsExistsPred102 φ a := by
  ext; simp [IsPolynomialRingsExistsPred102]

theorem matrix_linear_eq_lem_5948 (l : ℕ) (c : R) : IsPolynomialRingsExistsPred102 φ (single l c) = single l (φ c) := by
  simp [IsPolynomialRingsExistsPred102]

theorem matrix_linear_eq_lem_5188 (f : Module.End R (ℕ →₀ R)) (l : ℕ) :
    matrixLinearDef_1042 φ f (single l 1) = IsPolynomialRingsExistsPred102 φ (f (single l 1)) := by
  simp [matrixLinearDef_1042]

theorem abs_eq_lem_310 (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) :
    matrixLinearDef_1042 φ f (IsPolynomialRingsExistsPred102 φ a) = IsPolynomialRingsExistsPred102 φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [IsPolynomialRingsExistsPred102]
  | add x y hx hy => rw [matrix_linear_eq_lem_7104, map_add, hx, hy, map_add, matrix_linear_eq_lem_7104]
  | single l c =>
    rw [matrix_linear_eq_lem_5948, ← smul_single_one, map_smul, matrix_linear_eq_lem_5188, ← smul_single_one _ c, map_smul,
      matrix_linear_eq_lem_2776]

theorem matrix_linear_eq_lem_7522 : matrixLinearDef_1042 φ 1 = 1 :=
  Finsupp.basisSingleOne.ext fun l => by simp [matrix_linear_eq_lem_5188, matrix_linear_eq_lem_5948]

theorem matrix_linear_eq_lem_11698 (f f' : Module.End R (ℕ →₀ R)) : matrixLinearDef_1042 φ (f * f') = matrixLinearDef_1042 φ f * matrixLinearDef_1042 φ f' :=
  Finsupp.basisSingleOne.ext fun l => by simp [matrix_linear_eq_lem_5188, abs_eq_lem_310]

theorem matrix_linear_eq_lem_13506 {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    matrixLinearDef_1042 φ f ∘ₗ matrixLinearDef_1042 φ f' = LinearMap.id :=
  (matrix_linear_eq_lem_11698 φ f f').symm.trans (by rw [show f * f' = 1 from h, matrix_linear_eq_lem_7522]; rfl)

def matrixLinearDef_544 (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (matrixLinearDef_1042 φ g.toLinearMap) (matrixLinearDef_1042 φ g.symm.toLinearMap)
    (matrix_linear_eq_lem_13506 φ g.comp_symm) (matrix_linear_eq_lem_13506 φ g.symm_comp)

theorem matrix_linear_eq_lem_1120 (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a : ℕ →₀ K) :
    matrixLinearDef_544 φ g a = matrixLinearDef_1042 φ g.toLinearMap a := by
  rfl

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

theorem MatrixLinearReductionNs.matrix_linear_eq_lem_10154 (a : ℕ →₀ K) : IsPolynomialRingsExistsPred102 φ (T.lift a) = a := by
  ext; simp [IsPolynomialRingsExistsPred102, MatrixLinearReductionNs.lift, T.prop_fld_1934]

theorem MatrixLinearReductionNs.supp_subset_lem (l : ℕ) : T.lift (single l 1) = single l 1 := by
  simp [MatrixLinearReductionNs.lift, T.artin_galois_mem_lem_40]

theorem MatrixLinearReductionNs.supp_exists_lem_18 (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support :=
  support_mapRange

theorem MatrixLinearReductionNs.artin_galois_ne_zero_lem_280 {a : ℕ →₀ R} (h : IsPolynomialRingsExistsPred102 φ a = 0) : ∃ b, a = T.π • b := by
  choose c hc using fun n => T.dvd (a n) (by simpa [IsPolynomialRingsExistsPred102] using congr(($h) n))
  refine ⟨a.sum fun n _ => single n (c n), ?_⟩
  conv_lhs => rw [← a.sum_single]
  rw [Finsupp.smul_sum]; exact Finsupp.sum_congr fun n _ => by rw [smul_single, hc n, smul_eq_mul]

include T in
theorem MatrixLinearReductionNs.matrix_linear_exists_lem_18 {f : Module.End R (ℕ →₀ R)} (h : matrixLinearDef_1042 φ f = 1) : IsUnit f := by
  choose g hg using fun a => T.artin_galois_ne_zero_lem_280 (a := (f - 1) a) <| by
    have e := abs_eq_lem_310 φ f a; rw [h] at e; ext n; simpa [IsPolynomialRingsExistsPred102, sub_eq_zero] using congr($e n).symm
  have e : f - 1 = T.π • linearCombination R fun l => g (single l 1) :=
    Finsupp.basisSingleOne.ext fun l => (hg _).trans (by simp)
  simpa using (show IsNilpotent (f - 1) by
    rw [e, Algebra.smul_def]
    exact (Algebra.commute_algebraMap_left _ _).isNilpotent_mul_right (T.nil.map _)).isUnit_one_add

include T in
theorem MatrixLinearReductionNs.polynomial_rings_prop_lem_1754 (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R)
    (core_arithmetic_eq_lem_15176 : ∀ l, IsPolynomialRingsExistsPred102 φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), matrixLinearDef_544 φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let F := linearCombination R v
  let G := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hF : matrixLinearDef_1042 φ F = h.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [matrix_linear_eq_lem_5188, F, core_arithmetic_eq_lem_15176]
  have hG : matrixLinearDef_1042 φ G = h.symm.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [matrix_linear_eq_lem_5188, G, T.matrix_linear_eq_lem_10154]
  have u1 := T.matrix_linear_exists_lem_18 (f := G * F) (by rw [matrix_linear_eq_lem_11698, hG, hF]; ext; simp)
  have core_arithmetic_eq_lem_20322 := T.matrix_linear_exists_lem_18 (f := F * G) (by rw [matrix_linear_eq_lem_11698, hG, hF]; ext; simp)
  rw [Module.End.isUnit_iff] at u1 core_arithmetic_eq_lem_20322
  let g := LinearEquiv.ofBijective F ⟨Function.Injective.of_comp (f := ⇑G) u1.injective,
    Function.Surjective.of_comp (g := ⇑G) core_arithmetic_eq_lem_20322.surjective⟩
  exact ⟨g, LinearEquiv.ext fun a => congr($hF a), fun l => show F (single l 1) = v l by simp [F]⟩

end Reduction

private theorem matrix_linear_eq_of_lin_indep_lem_38 {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] {v : ι → V}
    (hs : LinearIndependent K v) (l : ι) : Module.Basis.sumExtend hs (Sum.inl l) = v l := by
  simp [Module.Basis.sumExtend]; rfl

theorem matrix_linear_eventually_of_lin_indep_lem {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K)
    (h : LinearIndependent K a) (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K),
      (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧ ∀ l, g (single (i l) 1) = a l := by
  classical
  obtain ⟨M, hM⟩ :=
    (Set.finite_iUnion fun l => ((a l).support.finite_toSet).insert (i l)).bddAbove
  set W := supported K K (Set.Iic M)
  set U := supported K K (Set.Iic M)ᶜ
  have : Module.Finite K W := by
    have := (Set.finite_Iic M).to_subtype
    exact Module.Finite.equiv (supportedEquivFinsupp _).symm
  have hWU : IsCompl W U := ⟨disjoint_supported_supported disjoint_compl_right,
    codisjoint_iff.2 (by rw [← supported_union, Set.union_compl_self, supported_univ])⟩
  let A : σ → W := fun l => ⟨a l, (mem_supported _ _).2 fun n hn =>
    hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert_of_mem _ hn⟩)⟩
  let B : σ → W := fun l => ⟨single (i l) 1,
    single_mem_supported K 1 (hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert ..⟩))⟩
  have hA : LinearIndependent K A := .of_comp W.subtype h
  have hB : LinearIndependent K B := .of_comp W.subtype
    (Finsupp.basisSingleOne.linearIndependent.comp i i.injective)
  let mvpoly_poly_card_le_lem_30 := Module.Basis.sumExtend hA
  let core_arithmetic_le_lem_3520 := Module.Basis.sumExtend hB
  have := Module.Finite.finite_basis mvpoly_poly_card_le_lem_30; have := Module.Finite.finite_basis core_arithmetic_le_lem_3520
  have := Finite.sum_right σ (β := Module.Basis.sumExtendIndex hA)
  have := Finite.sum_right σ (β := Module.Basis.sumExtendIndex hB)
  have hc := Nat.card_congr (core_arithmetic_le_lem_3520.indexEquiv mvpoly_poly_card_le_lem_30)
  rw [Nat.card_sum, Nat.card_sum, Nat.add_left_cancel_iff] at hc
  obtain ⟨τ⟩ := Finite.card_eq.1 hc
  let P := W.prodEquivOfIsCompl U hWU
  let f := core_arithmetic_le_lem_3520.equiv mvpoly_poly_card_le_lem_30 ((Equiv.refl σ).sumCongr τ)
  refine ⟨P.symm.trans ((f.prodCongr (LinearEquiv.refl K U)).trans P),
    eventually_atTop.2 ⟨M + 1, fun n hn => ?_⟩, fun l => ?_⟩
  · have e := Submodule.prodEquivOfIsCompl_symm_apply_right W U hWU
      ⟨single n 1, single_mem_supported K 1 (by simp; omega)⟩
    simp only [LinearEquiv.trans_apply] at e ⊢; rw [e]; simp [P]
  · have e := Submodule.prodEquivOfIsCompl_symm_apply_left W U hWU (B l)
    have hf : f (B l) = A l := by
      rw [← matrix_linear_eq_of_lin_indep_lem_38 hB, Module.Basis.equiv_apply]; exact matrix_linear_eq_of_lin_indep_lem_38 _ l
    simp only [LinearEquiv.trans_apply] at e ⊢; rw [e]; simp [P, hf, A]

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearReductionNs2
