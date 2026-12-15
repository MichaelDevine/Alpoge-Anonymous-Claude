module
public import Proofs.MatrixLinear.WittSubspaceNs1048WittSubspaceLe

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {N : ℝ} (c : PolynomialRingsPointsNs)

section
omit [CharP K p]
variable {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoreArithmeticNs16 K dep}

private theorem matrix_linear_le_lem_540 (h : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) (hγ : γ < γ') : Q ∈ IsSubmoduleAbsLtPred2 p dep K ω γ' :=
  supp_iff_lem_40.2 fun a ha => (supp_iff_lem_50.1 h a ha).trans_lt hγ
private theorem matrix_linear_mem_lem_2598 (h : Q ∈ IsSubmoduleAbsLtPred2 p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ IsSubmoduleAbsLtPred2 p dep K ω γ' :=
  supp_iff_lem_40.2 fun a ha => (supp_iff_lem_40.1 h a ha).trans_le hγ
end

omit [CharP K p] in
private theorem matrix_linear_eq_lem_5136 (z : MatrixLinearNs1650.ArtinGaloisNs1088 ℤ) (T : Finset (Fin 7)) (θ : ℝ) :
    matrix_linear_prop_lem_1924 p _ K N ((ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.t z T θ)).eval (zmodSubmoduleAbsDef p K m N)) =
      submoduleDef_36 _ K (wittDef_82 p K z) (wittSubspaceDef_564 T) (θ * N) ⊓ submoduleDef_258 p _ K N := submodule_eq_lem_38 _

omit [CharP K p] in
private theorem matrix_linear_eq_lem_5296 (ω : Fin 7 → NNReal) (γ : ℝ) :
    matrix_linear_prop_lem_1924 p _ K N ((ArtinGaloisJoinNs.atom (CoreArithmeticNs2806.c ω γ)).eval (zmodSubmoduleAbsDef p K m N)) =
      IsSubmoduleAbsLtPred2 p _ K (fun l => (ω l : ℝ)) (γ * N) ⊓ submoduleDef_258 p _ K N := submodule_eq_lem_38 _

private theorem matrix_linear_eq_lem_8880 {α L : Type} [Lattice L] (f : α → L) (x y : ArtinGaloisJoinNs α) :
    (x ⊔ y).eval f = x.eval f ⊔ y.eval f ∧ (x ⊓ y).eval f = x.eval f ⊓ y.eval f := ⟨rfl, rfl⟩

theorem matrix_linear_eq_lem_7740 {γ : ℝ} :
    matrix_linear_prop_lem_1924 p _ K N ((PolynomialRingsPointsNs.o γ).eval (zmodSubmoduleAbsDef p K m N)) = IsSubmoduleAbsLtPred6 p _ K (wittSubspaceDef_564 {6}) (γ * N) ⊓ submoduleDef_258 p _ K N := by
  rw [PolynomialRingsPointsNs.o, matrix_linear_eq_lem_5136, matrix_linear_eq_zero_lem_1016, witt_subspace_le_lem_392]

theorem matrix_linear_le_lem_1656 (v : Fin 3) (e : ℕ) :
    submoduleDef_180 p K m v e (5 * c.θ * N) ⊓ submoduleDef_258 p _ K N ≤ matrix_linear_prop_lem_1924 p _ K N ((c.a v e).eval (zmodSubmoduleAbsDef p K m N)) := by
  rintro Q ⟨h1, h2⟩
  simp only [submoduleDef_180, SetLike.mem_coe, Submodule.mem_iInf] at h1
  rw [PolynomialRingsPointsNs.a, matrix_linear_iff_of_submodule_lem_10]
  refine ⟨by rw [matrix_linear_eq_lem_5136]; exact ⟨h1 0, h2⟩, fun x hx => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rw [matrix_linear_eq_lem_5136]; exact ⟨h1 z, h2⟩

theorem matrix_linear_le_lem_332 (v : Fin 3) :
    submodulePrimeDef_12 p K m v (3 * (c.θ * N)) ⊓ submoduleDef_258 p _ K N ≤ matrix_linear_prop_lem_1924 p _ K N ((c.d v).eval (zmodSubmoduleAbsDef p K m N)) := by
  rintro Q ⟨h1, h2⟩
  simp only [submodulePrimeDef_12, SetLike.mem_coe, Submodule.mem_iInf] at h1
  rw [PolynomialRingsPointsNs.d, matrix_linear_iff_of_submodule_lem_10]
  refine ⟨by rw [matrix_linear_eq_lem_5136, mul_assoc]; exact ⟨h1 0, h2⟩, fun x hx => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rw [matrix_linear_eq_lem_5136, mul_assoc]; exact ⟨h1 z, h2⟩

theorem matrix_linear_prop_lem_610 {l T s ρ : ℝ} (hθ : 0 ≤ c.θ * N) (ha : c.val_fld_1590 ≤ 1) (hb : c.TensorLiouvilleStruct34 ≤ 1)
    (hT : 0 ≤ T * (l + s))
    (hg : ∀ e : ℕ, 1 ≤ e → e ≤ c.r₀ ^ 2 →
      (c.g e + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤
      T * ((e - 1) * l - s * e))
    (hγ : (c.val_fld_1590 + c.TensorLiouvilleStruct34) * (T * (l + s)) + 4 * (c.θ * N) < c.γ₁ * N)
    (hN : ((c.r₀ ^ 2 : ℕ) + 1) * (2 * (T * (l + s))) + ρ < N)
    {P : CoreArithmeticNs16 K (primeDef_54 2 (m + 1))} (hP : P ∈ TensorLiouvilleNs122 p K m (c.r₀ ^ 2) l T s) {R : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))}
    (h1 : R ∈ IsSubmoduleAbsLePred p _ K 1 ρ) (h2 : R ∈ IsSubmoduleAbsLtPred2 p _ K (wittSubspaceDef_564 {4, 5, 6}) (c.θ * N))
    (h3 : R ∈ IsSubmoduleAbsLePred p _ K (wittSubspaceDef_564 {0, 1}) (4 * (c.θ * N))) :
    IsCoreArithmeticEqPred10 p K m P * R ∈ matrix_linear_prop_lem_1924 p _ K N (c.k₁.eval (zmodSubmoduleAbsDef p K m N)) := by
  have hP1 := (witt_subspace_iff_lem_44.1 hP).1
  have hr : 0 ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) * (T * (l + s)) := mul_nonneg (Nat.cast_nonneg _) hT
  have h_prod_mem_hyp_44 : IsCoreArithmeticEqPred10 p K m P * R ∈ submoduleDef_258 p _ K N := matrix_linear_le_lem_540 (witt_subspace_mem_lem_190 (matrix_linear_prop_lem_1040 (ω := 1)
    (by convert witt_subspace_le_lem_594 hP using 2; ext i; fin_cases i <;> rfl)) h1) (by nlinarith)
  have hW : IsCoreArithmeticEqPred10 p K m P ∈ IsSubmoduleAbsLePred p _ K (fun l => (c.w₁ l : ℝ)) ((c.val_fld_1590 + c.TensorLiouvilleStruct34) * (T * (l + s))) := by
    refine matrix_linear_prop_lem_1040 (supp_iff_lem_50.2 fun a ha => ?_)
    have h0 := supp_iff_lem_50.1 (hP1 0) a ha; have h_eq_hyp_8490 := supp_iff_lem_50.1 (hP1 1) a ha
    rw [matrix_linear_eq_lem_1206]
    simp only [PolynomialRingsPointsNs.w₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [NNReal.coe_nonneg c.val_fld_1590, NNReal.coe_nonneg c.TensorLiouvilleStruct34]
  have h_step_hyp_32752 : R ∈ IsSubmoduleAbsLePred p _ K (fun l => (c.w₁ l : ℝ)) (4 * (c.θ * N)) := supp_iff_lem_50.2 fun a ha =>
    (sum_le_lem_1482 (fun l => by fin_cases l <;> simp [PolynomialRingsPointsNs.w₁, wittSubspaceDef_564] <;> assumption_mod_cast) a).trans
      (supp_iff_lem_50.1 h3 a ha)
  rw [PolynomialRingsPointsNs.k₁, matrix_linear_iff_of_submodule_lem_10, (matrix_linear_eq_lem_8880 _ _ _).1, submodule_eq_lem_64]
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [PolynomialRingsPointsNs.h, matrix_linear_eq_lem_5296, submodule_le_lem_4]; exact Submodule.mem_inf.2 ⟨by
      simpa only [zero_add] using (witt_subspace_mem_lem_596 (matrix_linear_prop_lem_1040 (ω := wittSubspaceDef_564 {4, 5, 6})
      (γ := 0) (supp_iff_lem_50.2 fun a _ => by rw [matrix_linear_eq_lem_1206]; simp [wittSubspaceDef_564])) h2), h_prod_mem_hyp_44⟩
  · rw [matrix_linear_eq_lem_5296]; exact ⟨matrix_linear_le_lem_540 (witt_subspace_mem_lem_190 hW h_step_hyp_32752) hγ, h_prod_mem_hyp_44⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  rw [Finset.mem_toList, PolynomialRingsPointsNs.types, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
  obtain ⟨⟨-, he1, matrix_linear_eq_lem_6442⟩, -⟩ := hq
  have he : (q.2 : ℝ) ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast matrix_linear_eq_lem_6442
  rw [(matrix_linear_eq_lem_8880 _ _ _).2, submodule_iff_lem_178]
  exact SetLike.le_def.1 (sup_le_sup (matrix_linear_le_lem_1656 c q.1 q.2) matrix_linear_eq_lem_7740.ge) (matrix_linear_mem_lem_156 he1
    ((witt_subspace_iff_lem_44.1 hP).2 q.1 q.2 he1 matrix_linear_eq_lem_6442) (witt_subspace_le_lem_594 hP) h1 (by linarith) (hg q.2 he1 matrix_linear_eq_lem_6442)
    (by nlinarith [mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 2 * (T * (l + s)))]))

theorem matrix_linear_prop_of_mvpoly_poly_lem_520 {l T s : ℝ} {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ}
    (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ G') (hG : δ + G ≤ 2 * G') (hc : IsPolynomialRingsExistsPred102 p _ K h ∈ IsSubmoduleAbsIffPred14 p K m (c.r₀ ^ 2) l T s δ)
    (hθ : 0 ≤ c.θ * N) (ha : c.val_fld_1590 ≤ 3 / 5) (hb : c.TensorLiouvilleStruct34 ≤ 3 / 5) (hT : 0 ≤ T * (l + s))
    (hg : ∀ e : ℕ, 1 ≤ e → e ≤ c.r₀ ^ 2 →
      (c.g e + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤
      T * ((e - 1) * l - s * e))
    (hγ : (c.val_fld_1590 + c.TensorLiouvilleStruct34) * (T * (l + s)) + 4 * (c.θ * N) < c.γ₁ * N)
    (hN : ((c.r₀ ^ 2 : ℕ) + 1) * (2 * (T * (l + s))) + (2 * G' + c.θ * N) < N)
    (hg₂ : (c.g₂ + 2 * c.θ) * N + 3 * (c.θ * N) < G) (h_step_hyp_56032 : 3 / 5 * (2 * G') + c.θ * N ≤ c.γ₂ * N)
    {Q : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))} (hQ : Q ∈ IsSubmoduleAbsLtPred2 p _ K 1 (c.θ * N)) :
    coreArithmeticDef_2528 p K m G' * Q ∈ matrix_linear_prop_lem_1924 p _ K N (c.k₂.eval (zmodSubmoduleAbsDef p K m N)) := by
  have hr : 0 ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) * (T * (l + s)) := mul_nonneg (Nat.cast_nonneg _) hT
  have ha' : (c.val_fld_1590 : ℝ) ≤ 3 / 5 := by exact_mod_cast ha
  have hb' : (c.TensorLiouvilleStruct34 : ℝ) ≤ 3 / 5 := by exact_mod_cast hb
  have hQ' : ∀ ω : Fin 7 → ℝ, (∀ l, ω l ≤ 1) → Q ∈ IsSubmoduleAbsLtPred2 p _ K ω (c.θ * N) := fun ω hω =>
    supp_iff_lem_40.2 fun a ha => (sum_le_lem_1482 hω a).trans_lt (supp_iff_lem_40.1 hQ a ha)
  have h_prod_mem_hyp_44 : coreArithmeticDef_2528 p K m G' * Q ∈ submoduleDef_258 p _ K N :=
    matrix_linear_mem_lem_2598 (witt_subspace_mem_lem_596 (matrix_linear_mem_lem_916 (ω := 1) (τ := 1) G' le_rfl le_rfl) hQ) (by nlinarith)
  rw [PolynomialRingsPointsNs.k₂, matrix_linear_iff_of_submodule_lem_10, (matrix_linear_eq_lem_8880 _ _ _).1, submodule_eq_lem_64]
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [PolynomialRingsPointsNs.h, matrix_linear_eq_lem_5296, submodule_le_lem_4]; exact Submodule.mem_inf.2 ⟨by
      simpa only [zero_mul, zero_add] using (witt_subspace_mem_lem_596 (matrix_linear_mem_lem_916
      (ω := wittSubspaceDef_564 {4, 5, 6}) (τ := 0) G' (by simp [wittSubspaceDef_564]) (by simp [wittSubspaceDef_564]))
      (hQ' _ fun l => by simp only [wittSubspaceDef_564]; split_ifs <;> norm_num)), h_prod_mem_hyp_44⟩
  · rw [matrix_linear_eq_lem_5296]; refine ⟨matrix_linear_mem_lem_2598 (witt_subspace_mem_lem_596 (matrix_linear_mem_lem_916 (τ := 3 / 5) G' (by simpa [PolynomialRingsPointsNs.w₂] using ha')
      (by simpa [PolynomialRingsPointsNs.w₂] using hb')) (hQ' _ fun l => ?_)) h_step_hyp_56032, h_prod_mem_hyp_44⟩
    fin_cases l <;> simp [PolynomialRingsPointsNs.w₂] <;> linarith
  obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := List.mem_map.1 hx
  have abs_sum_le_lem_246 : v ≠ 0 := by rintro rfl; simp at core_arithmetic_eq_lem_15176
  rw [(matrix_linear_eq_lem_8880 _ _ _).2, (matrix_linear_eq_lem_8880 _ _ _).2, submodule_iff_lem_178, submodule_iff_lem_178]
  exact SetLike.le_def.1 (sup_le_sup (sup_le_sup le_rfl (matrix_linear_le_lem_332 c v)) matrix_linear_eq_lem_7740.ge)
    (matrix_linear_prop_of_mvpoly_poly_lem_278 (μ := 2 * (T * (l + s))) (g := (c.g₂ + 2 * c.θ) * N) abs_sum_le_lem_246 h0 hh hδ hG hθ
      (by linarith) witt_subspace_le_lem_594 hc (fun P hP R h1 h2 h3 => matrix_linear_prop_lem_610 c hθ
        (by exact_mod_cast ha'.trans (by norm_num)) (by exact_mod_cast hb'.trans (by norm_num))
        hT hg hγ hN hP h1 h2 h3) hg₂ (by nlinarith) hQ)

omit [CharP K p] in
theorem finrank_le_of_submodule_lem_16 {b : Submodule K (SubmoduleStruct50 p (wittSubspaceDef_1006 (m + 1)) K N)} {F : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))}
    {y : ArtinGaloisNs1088 p (Fin 7) K} {θ : ℝ}
    (hF : ev K _ y F ≠ 0) (hb : ∀ Q ∈ IsSubmoduleAbsLtPred2 p _ K 1 θ, F * Q ∈ matrix_linear_prop_lem_1924 p _ K N b) :
    (Module.finrank K (IsSubmoduleAbsLtPred2 p (wittSubspaceDef_1006 (m + 1)) K 1 θ) : ℝ) ≤
      finrankSubmoduleDef_6 (poly_deriv_ne_zero_of_inf_place_finrank_lem p _ K N (submoduleDef_36 _ K y (wittSubspaceDef_564 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := fun h => hF (by rw [h, map_zero])
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun x y h => mul_left_cancel₀ hF0 h
  simp only [finrankSubmoduleDef_6]
  rw [le_sub_iff_add_le, (Submodule.equivMapOfInjective _ hinj (IsSubmoduleAbsLtPred2 p _ K 1 θ)).finrank_eq]
  norm_cast
  refine finrank_le_of_submodule_disjoint_lem (fun _ ⟨Q, hQ, e⟩ => e ▸ hb Q hQ) (Submodule.disjoint_def.2 ?_)
  rintro _ ⟨Q, hQ, rfl⟩ h
  rw [submodule_eq_lem_38] at h
  have e1 : wittSubspaceDef_564 (Finset.univ : Finset (Fin 7)) = 1 := funext fun l => by simp [wittSubspaceDef_564]
  have h2 := witt_subspace_mem_lem_258 hF (by rw [← e1]; exact h.1)
  have h4 : mvpoly_poly_eq_lem_4 _ K y Q = 0 :=
    MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => lt_asymm
      (supp_iff_lem_40.1 (witt_subspace_mem_lem_660 (fun _ => zero_le_one) y hQ) a ha)
      (supp_iff_lem_16.1 (id h2 : _ ∈ IsSubmoduleAbsLtPred6 p _ K 1 θ) a ha))
  have h5 := congrArg (mvpoly_poly_eq_lem_4 _ K (-y)) h4
  rw [← artin_galois_eq_zero_lem_142, neg_add_cancel, matrix_linear_eq_zero_lem_934, AlgHom.id_apply, map_zero] at h5
  simp [h5]

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048
