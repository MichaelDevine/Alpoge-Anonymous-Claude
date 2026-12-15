module
public import Proofs.PolynomialRings.CompleteVarietiesLePred22
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs504
open NumberField Module TopologicalSpace Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs

private theorem core_arithmetic_eq_lem_20810 {k F : Type} [Field k] [Field F] [Algebra k F] {V : SchemesCurvesPointsNs k} (P : V.CoreArithmeticNs62 F) {f : V.K}
    (hf : PolynomialRingsNs314 P.pt f) (n : ℕ) : P.value_2 (f ^ n) = P.value_2 f ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ← map_one (algebraMap k V.K), P.polynomial_rings_eq_zero_lem_12, map_one]
  | succ n ih => rw [pow_succ, pow_succ, P.core_arithmetic_ne_zero_lem_250 ((localRing P.pt).pow_mem hf n) hf, ih]

private theorem core_arithmetic_eq_lem_204 (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) (x : F) (n : ℕ) :
    w.norm (x ^ n) = w.norm x ^ n := by
  induction n with
  | zero =>
    have h := (hL F).1 w 1 1
    have h1 : w.norm 1 ≠ 0 := fun h0 => one_ne_zero (h.2.2.2.1.1 h0)
    have h2 := h.1
    rw [one_mul] at h2
    rw [pow_zero, pow_zero]
    exact mul_left_cancel₀ h1 (h2.symm.trans (mul_one _).symm)
  | succ n ih => rw [pow_succ, pow_succ, ((hL F).1 w _ _).1, ih]

private theorem witt_subspace_le_lem_1100 (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) {x : F} (hx : x ≠ 0) :
    0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x x).2.2.1 fun h => hx ((((hL F).1 w x x).2.2.2.1).1 h.symm)

private theorem prod_le_lem_124 (hL : WittSubspaceNs188) {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
    (w : Place F) (N : ι → ℕ+) (i : ι) : w.bound (N i) ≤ w.bound (∏ j, N j) := by
  rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ i), ((hL F).2.1 w _ _).2.1]
  exact le_mul_of_one_le_right (zero_le_one.trans ((hL F).2.1 w (N i) 1).1) ((hL F).2.1 w _ 1).1

theorem CoreArithmeticStruct92 (hL : WittSubspaceNs188) (hP : PolynomialRingsStruct262) {k : Type} [Field k] [NumberField k]
    {V : SchemesCurvesPointsNs k} {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s) (A : V.SchemesCurvesNs8) (a : Fin (q + 1) → V.K)
    (ha : ∀ i, A.IsSchemesCurvesMemPred18 (𝒜.U i) (a i)) (m : ℕ) (σ₀ : V.K) (hσ : A.AbelianHeightsNs520 m σ₀) (N : ℕ+) :
    ∃ N'' : ℕ+, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) (c : Place F → Fin (q + 1)),
      (∀ w, P.pt ∈ (𝒜.U (c w)).1) → P.pt ∉ A.supp_eventually_lem → IsUnitAt P.pt σ₀ →
      (∀ (w : Place F) j, w.norm (P.value_2 (𝒜.t (c w) j)) ≤ w.bound N) →
        (fun w : Place F ↦ -Real.log (w.norm (P.value_2 (a (c w))))).support.Finite ∧
          -(2 * finrank ℚ F * Real.log (N'' : ℕ)) ≤ m * ∑ᶠ w : Place F, -Real.log (w.norm (P.value_2 (a (c w)))) := by
  classical
  have hmem : ∀ i, σ₀ * a i ^ m ∈ Algebra.adjoin k (Set.range (𝒜.t i)) := fun i =>
    (𝒜.mvpolyPolyDef_1202 i _).1 fun x hx => by
      have he := A.schemes_curves_ne_zero_lem_142 x
      have h : σ₀ * a i ^ m = σ₀ * A.eqn x ^ m * (a i / A.eqn x) ^ m := by
        rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero m he)]
      rw [h]
      exact (localRing x).mul_mem (hσ x) ((localRing x).pow_mem (ha i x hx).2.1 m)
  choose N' hN' using fun i => hP k V (Fin s) (𝒜.t i) _ (hmem i) N
  refine ⟨∏ i, N' i, fun F _ _ _ P c hc hA h_step_hyp_49362 ht => ?_⟩
  have hunit : ∀ w, IsUnitAt P.pt (a (c w)) := fun w => by
    have h2 : IsUnitAt P.pt (A.eqn P.pt) := by
      by_contra h
      exact hA h
    have h3 := (ha (c w) P.pt (hc w)).mul h2
    rwa [div_mul_cancel₀ _ (A.schemes_curves_ne_zero_lem_142 _)] at h3
  have hx0 : P.value_2 σ₀ ≠ 0 := P.schemes_curves_iff_lem_154.2 h_step_hyp_49362
  have key : ∀ w : Place F, Real.log (w.norm (P.value_2 σ₀)) - Real.log (w.bound (∏ i, N' i)) ≤
      m * -Real.log (w.norm (P.value_2 (a (c w)))) := fun w => by
    have hreg : ∀ j, PolynomialRingsNs314 P.pt (𝒜.t (c w) j) := fun j =>
      (𝒜.mvpolyPolyDef_1202 (c w) _).2 (Algebra.subset_adjoin ⟨j, rfl⟩) _ (hc w)
    obtain ⟨-, hle⟩ := hN' (c w) F P w hreg (ht w)
    rw [P.core_arithmetic_ne_zero_lem_250 h_step_hyp_49362.2.1 ((localRing P.pt).pow_mem (hunit w).2.1 m), core_arithmetic_eq_lem_20810 P (hunit w).2.1,
      ((hL F).1 w _ _).1, core_arithmetic_eq_lem_204 hL] at hle
    have hx := witt_subspace_le_lem_1100 hL w hx0
    have hy := witt_subspace_le_lem_1100 hL w (P.schemes_curves_iff_lem_154.2 (hunit w))
    have h := Real.log_le_log (by positivity) (hle.trans (prod_le_lem_124 hL w N' (c w)))
    rw [Real.log_mul hx.ne' (by positivity), Real.log_pow] at h
    rw [mul_neg]
    linarith
  have h_step_hyp_22144 : ∀ i, {w : Place F | P.value_2 (a i) ≠ 0 ∧ w.norm (P.value_2 (a i)) ≠ 1}.Finite := fun i => by
    by_cases h : P.value_2 (a i) = 0
    · exact Set.finite_empty.subset fun w hw => hw.1 h
    · exact ((hL F).2.2.1 _ h).1.subset fun w hw => hw.2
  have hfin : (fun w : Place F ↦ -Real.log (w.norm (P.value_2 (a (c w))))).support.Finite := by
    refine (Set.finite_iUnion h_step_hyp_22144).subset fun w hw => Set.mem_iUnion.2 ⟨c w, ?_⟩
    refine ⟨P.schemes_curves_iff_lem_154.2 (hunit w), fun h1 => hw ?_⟩
    simp [h1]
  have h1 : (fun w : Place F ↦ Real.log (w.norm (P.value_2 σ₀))).support.Finite :=
    ((hL F).2.2.1 _ hx0).1.subset fun w hw h => hw (by simp [h])
  have val_fld_4070 : (((∏ i, N' i : ℕ+) : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (PNat.ne_zero _)
  have h2 : (fun w : Place F ↦ Real.log (w.bound (∏ i, N' i))).support.Finite :=
    ((hL F).2.2.1 _ val_fld_4070).1.subset fun w hw h => hw (by simp only [Place.bound, h, inv_one, max_self, Real.log_one])
  have hsum := finsum_le_finsum ((h1.union h2).subset (Function.support_sub _ _))
    (hfin.subset (Function.support_mul_subset_right _ _)) key
  rw [finsum_sub_distrib h1 h2, ((hL F).2.2.1 _ hx0).2, (hL F).2.2.2.1, ← mul_finsum] at hsum
  exact ⟨hfin, by linarith⟩

end Arithmetic2.CompleteVarieties.CoreArithmeticNs504
