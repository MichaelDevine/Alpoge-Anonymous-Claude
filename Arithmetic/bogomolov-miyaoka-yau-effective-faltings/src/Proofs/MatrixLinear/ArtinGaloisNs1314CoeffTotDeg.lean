import Proofs.ArtinGalois.Data2ArtinGalois50
import Proofs.MatrixLinear.Data2SumLe356

noncomputable section

namespace Arithmetic2.Parshin.Data2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem coeff_tot_deg_le_of_mvpoly_poly_lem_32 (cl : LinearRecurrenceNs64) (re : Regular2) {S : WittSubspaceNs8} {k K : Type} [Field k] [Field K] [Algebra k K]
    [MatrixLinearNs232 k K] {D : SchemesCurvesNs262 k K S} (hD : D.MatrixLinearNs1792) (ν : Fin S.g) (n : ℕ) (t : CoreArithmeticNs3794 S) :
    D.gen ν n t ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 ∧ ∀ j, ConvexMeasureNs74 (D.Q (S.σ j)) (D.gen ν n t) ((D.abelianHeightsDef_4 ν).complex_analytic_eq_lem_98 n j t) := by
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106⟩ := witt_subspace_le_lem_868 S.n₀ S.n₁
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  have mem (w hw i) := LinearRecurrenceNs4.convex_measure_mem_lem_12 (bas w hw) i
  have re := re k K D.X S.s D.b hD.branch
  have hg (j) : D.Q j ∈ measurableDef_6 D.X D.b S.L := hD.measurableDef_6.1.le ⟨j, rfl⟩
  have convex_measure_prop_lem_1812 {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : ConvexMeasureNs74 (D.Q j) φ ((D.Q j).val φ) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).1, rfl⟩
  have has_deriv_deriv_eq_of_diff_lem_12 {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : ConvexMeasureNs74 (D.Q j) (D.X.D φ) ((D.Q j).val (D.X.D φ)) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).2, rfl⟩
  have mul {w w' : ℕ} {φ ψ} (h : φ ∈ D.X.R w 0) (h' : ψ ∈ D.X.R w' 0) (e : w + w' = 2 * S.n₀ + S.n₁ + 1) :
    φ * ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 := e ▸ (re w φ h).1 w' ψ h'
  have e2 : 2 + (2 * S.n₀ + S.n₁ - 1) = 2 * S.n₀ + S.n₁ + 1 := by have := hD.low.2.1; omega
  rcases t with t | t | t
  · exact ⟨mul ((re _ _ (mem _ log_sum_prod_exists_lem _)).2.1 _ (mem _ log_sum_prod_exists_lem _)) (mem _ abelian_heights_eq_lem_2914 _) (by omega), fun j =>
      (((convex_measure_prop_lem_1812 (mem _ log_sum_prod_exists_lem _) _).mul cl (has_deriv_deriv_eq_of_diff_lem_12 (mem _ log_sum_prod_exists_lem _) _)).core_arithmetic_prop_lem_12 cl
        ((convex_measure_prop_lem_1812 (mem _ log_sum_prod_exists_lem _) _).mul cl (has_deriv_deriv_eq_of_diff_lem_12 (mem _ log_sum_prod_exists_lem _) _))).mul cl (convex_measure_prop_lem_1812 (mem _ abelian_heights_eq_lem_2914 _) _)⟩
  · simp only [SchemesCurvesNs262.gen, PolynomialRingsNs50.complex_analytic_eq_lem_98, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
    split_ifs
    · exact ⟨mul (mem _ m1 _) (mem _ val_fld_1812 _) e2, fun j => (convex_measure_prop_lem_1812 (mem _ m1 _) _).mul cl (convex_measure_prop_lem_1812 (mem _ val_fld_1812 _) _)⟩
    · exact ⟨zero_mem _, fun j => by simpa using ConvexMeasureNs74.const cl (y := D.Q (S.σ j)) 0⟩
  · exact ⟨Submodule.smul_mem _ _ (mem _ val_fld_5106 _), fun j => (convex_measure_prop_lem_1812 (mem _ val_fld_5106 _) _).smul cl _⟩

theorem matrix_linear_eq_lem_4740 (cl : LinearRecurrenceNs64) (core_arithmetic_eq_lem_17194 : LinearRecurrenceNs8.CoreArithmeticNs134) (re : Regular2) : IsSumIffPred := by
  intro S k K _ _ _ _ D hD v core_arithmetic_eq_lem_15176 ν n
  let g := D.gen ν n
  have g1 := coeff_tot_deg_le_of_mvpoly_poly_lem_32 cl re hD ν n
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106⟩ := witt_subspace_le_lem_868 S.n₀ S.n₁
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  have mem (w hw i) := LinearRecurrenceNs4.convex_measure_mem_lem_12 (bas w hw) i
  have re := re k K D.X S.s D.b hD.branch
  have hg (j) : D.Q j ∈ measurableDef_6 D.X D.b S.L := hD.measurableDef_6.1.le ⟨j, rfl⟩
  have convex_measure_prop_lem_1812 {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : ConvexMeasureNs74 (D.Q j) φ ((D.Q j).val φ) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).1, rfl⟩
  have has_deriv_deriv_eq_of_diff_lem_12 {w : ℕ} {φ} (h : φ ∈ D.X.R w 0) (j) : ConvexMeasureNs74 (D.Q j) (D.X.D φ) ((D.Q j).val (D.X.D φ)) :=
    ⟨((re w φ h).2.2.2 _ (hg j).1 (hg j).2.1).2, rfl⟩
  have mul {w w' : ℕ} {φ ψ} (h : φ ∈ D.X.R w 0) (h' : ψ ∈ D.X.R w' 0) (e : w + w' = 2 * S.n₀ + S.n₁ + 1) :
    φ * ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 := e ▸ (re w φ h).1 w' ψ h'
  have e2 : 2 + (2 * S.n₀ + S.n₁ - 1) = 2 * S.n₀ + S.n₁ + 1 := by have := hD.low.2.1; omega
  have inj {φ ψ} (h : φ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0) (h' : ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0)
      (e : ∀ j, (D.Q (S.σ j)).val φ = (D.Q (S.σ j)).val ψ) : φ = ψ := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp ((bas _ val_fld_5106).2.ge (sub_mem h h'))
    have : a = 0 := Matrix.eq_zero_of_vecMul_eq_zero hE (funext fun j => by
      have h1 := (ConvexMeasureNs74.core_arithmetic_prop_lem_8 cl Finset.univ fun i _ => (convex_measure_prop_lem_1812 (mem _ val_fld_5106 i) (S.σ j)).smul cl (a i)).2
      rw [ha, ((convex_measure_prop_lem_1812 h _).core_arithmetic_prop_lem_12 cl (convex_measure_prop_lem_1812 h' _)).2, e, sub_self] at h1
      exact h1.symm)
    rw [← sub_eq_zero, ← ha, this]
    simp
  have pos : 0 < detProdDef v ((D.abelianHeightsDef_4 ν).complex_analytic_eq_lem_98 n) 1 := by
    refine lt_of_lt_of_le ?_ (((core_arithmetic_eq_lem_17194.polynomial_rings_eq_lem_4394 k _ _ ((D.abelianHeightsDef_4 ν).complex_analytic_eq_lem_98 n)).2 v 1 fun _ => zero_le_one).2.1
      fun t => .inr (.inr t))
    have : ((D.abelianHeightsDef_4 ν).complex_analytic_eq_lem_98 n).submatrix id (fun t => .inr (.inr t)) =
      D.q ν • ((D.abelianHeightsDef_4 ν).E.submatrix id S.σ).transpose := rfl
    rw [this, Matrix.det_smul, Matrix.det_transpose]
    simpa using v.pos (mul_ne_zero (pow_ne_zero _ q0) hE)
  have one (t : CoreArithmeticNs3794 S) : ∃ c, (1 : CoreArithmeticNs3794 S → ℝ) t = v c := ⟨1, by simp⟩
  have c1 (t) : ∃ c, (D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v n t = v c := by
    obtain ⟨c, hc⟩ := (core_arithmetic_eq_lem_17194.val_fld_5158 k _ _ v ((D.abelianHeightsDef_4 ν).complex_analytic_eq_lem_98 n) 1 core_arithmetic_eq_lem_15176 one).1
    rcases t with t | t
    exacts [⟨1, by simp [PolynomialRingsNs50.artinGaloisDef_1142]⟩, ⟨c⁻¹, by simp [PolynomialRingsNs50.artinGaloisDef_1142, hc]⟩]
  refine ⟨c1, ?_, fun η => ?_⟩
  · refine lt_of_lt_of_le ?_ (((core_arithmetic_eq_lem_17194.polynomial_rings_eq_lem_4394 k _ _ ((D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 n)).2 v _ fun t =>
      (c1 t).elim fun c h => h ▸ v.nonneg c).2.1 Sum.inl)
    have : ((D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 n).submatrix id Sum.inl = 1 := by
      ext i j
      simp [PolynomialRingsNs50.IsSubmoduleAbsExistsPred66, Matrix.one_apply]
    simp [this, PolynomialRingsNs50.artinGaloisDef_1142]
  have key (a : Fin (dim S.g 2) → k) (j) : (∃ c : CoreArithmeticNs3794 S → k, (∀ t, v (c t) ≤ 1) ∧
      (∑ i, a i • D.G ν 2 i) * D.G ν _ j = ∑ t, c t • g t) ↔ ∀ σ i,
        v (∑ l, a l * (D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 n l (.inr (j, σ, i))) * (D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v n (.inr (j, σ, i)) ≤ 1 := by
    have h1 (l) := ((ConvexMeasureNs74.core_arithmetic_prop_lem_8 cl Finset.univ fun i _ => (convex_measure_prop_lem_1812 (mem _ m1 i) (S.σ l)).smul cl (a i)).mul cl
      (convex_measure_prop_lem_1812 (mem _ val_fld_1812 j) _)).2
    have h2 (c : CoreArithmeticNs3794 S → k) (l) := (ConvexMeasureNs74.core_arithmetic_prop_lem_8 cl Finset.univ fun t _ => ((g1 t).2 l).smul cl (c t)).2
    have h3 (c : CoreArithmeticNs3794 S → k) : (∀ l, (D.Q (S.σ l)).val ((∑ i, a i • D.G ν 2 i) * D.G ν _ j) =
        (D.Q (S.σ l)).val (∑ t, c t • g t)) ↔ (∑ i, a i • fun l => (D.abelianHeightsDef_4 ν).A i (S.σ l) * (D.abelianHeightsDef_4 ν).D j (S.σ l)) =
          ((D.abelianHeightsDef_4 ν).complex_analytic_eq_lem_98 n).mulVec c := by
      rw [funext_iff]
      refine forall_congr' fun l => ?_
      rw [h1, h2, Finset.sum_mul, Finset.sum_apply]
      exact Eq.congr (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
    refine Iff.trans (exists_congr fun c => and_congr_right fun _ => Iff.trans ⟨fun h l => by rw [h], inj
      (mul (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mem _ m1 i)) (mem _ val_fld_1812 j) e2)
      (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (g1 t).1)⟩ (h3 c))
      ((core_arithmetic_eq_lem_17194.span k _ _ v _ 1 core_arithmetic_eq_lem_15176 one pos _).trans (forall₂_congr fun σ i => ?_))
    rw [← Matrix.cramer_apply, map_sum, Finset.sum_apply, PolynomialRingsNs50.artinGaloisDef_1142, Sum.elim_inr, mul_inv_le_iff₀ pos, one_mul]
    simp only [Matrix.cramer_apply, Matrix.det_updateCol_smul]
    rfl
  have norm_sum_eq_lem_28 (a : Fin (dim S.g 2) → k) : norm_integral_eq_of_measurable_lem v ((D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 n) ((D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v n) a ≤ 1 ↔ (∀ i, v (a i) ≤ 1) ∧
      ∀ j σ i, v (∑ l, a l * (D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 n l (.inr (j, σ, i))) * (D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v n (.inr (j, σ, i)) ≤ 1 := by
    refine Iff.trans ⟨fun h t => (le_ciSup (Finite.bddAbove_range _) t).trans h, fun h => Real.iSup_le h zero_le_one⟩
      (Sum.forall.trans (and_congr ?_ ?_))
    · simp [PolynomialRingsNs50.IsSubmoduleAbsExistsPred66, PolynomialRingsNs50.artinGaloisDef_1142]
    · simp only [Prod.forall]
  have IsCoreArithmeticLtPred24 (φ) := sum_le_lem_356 core_arithmetic_eq_lem_15176 (g := g) (A := {φ | ∃ i i' l, φ = (D.G ν S.n₀ i * D.X.D (D.G ν S.n₀ i') -
      D.G ν S.n₀ i' * D.X.D (D.G ν S.n₀ i)) * D.G ν S.n₁ l} ∪ {φ | ∃ (i : Fin (dim S.g 2)) (l : _), n ≤ i ∧
        φ = D.G ν 2 i * D.G ν (2 * S.n₀ + S.n₁ - 1) l} ∪ .range fun i => D.q ν • D.G ν (2 * S.n₀ + S.n₁ + 1) i)
    (by
      rintro _ ((⟨i, i', l, rfl⟩ | ⟨i, l, h, rfl⟩) | ⟨i, rfl⟩)
      exacts [⟨.inl (i, i', l), rfl⟩, ⟨.inr (.inl (i, l)), if_pos h⟩, ⟨.inr (.inr i), rfl⟩])
    (by
      rintro (t | t | t)
      · exact .inl (.inl (.inl ⟨_, _, _, rfl⟩))
      · by_cases h : n ≤ t.1.1
        exacts [.inl (.inl (.inr ⟨_, _, h, if_pos h⟩)), .inr (if_neg h)]
      · exact .inl (.inr ⟨t, rfl⟩)) φ
  have core_arithmetic_eq_lem_4388 := sum_le_lem_356 core_arithmetic_eq_lem_15176 (g := D.G ν 2) (fun _ h => h) fun t => .inl ⟨t, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, rfl⟩ := (core_arithmetic_eq_lem_4388 η).mp h1
    exact ⟨a, (norm_sum_eq_lem_28 a).mpr ⟨ha, fun j => (key a j).mp ((IsCoreArithmeticLtPred24 _).mp (h2 j))⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(core_arithmetic_eq_lem_4388 _).mpr ⟨a, ((norm_sum_eq_lem_28 a).mp ha).1, rfl⟩, fun j => (IsCoreArithmeticLtPred24 _).mpr ((key a j).mpr (((norm_sum_eq_lem_28 a).mp ha).2 j))⟩

theorem matrix_linear_eq_lem_1806 (cl : LinearRecurrenceNs64) (re : Regular2) : IsArtinGaloisIffPred100 := by
  intro S k K _ _ _ _ D hD v ν n m
  obtain ⟨q0, hE, bas⟩ := hD.cell ν
  replace bas := bas _ (witt_subspace_le_lem_868 S.n₀ S.n₁).2.2.2.2
  have hg (j) : D.Q j ∈ measurableDef_6 D.X D.b S.L := hD.measurableDef_6.1.le ⟨j, rfl⟩
  have co (t) (c : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) → k) (h : D.gen ν n t = ∑ j, c j • D.G ν _ j) (j) :
      (D.abelianHeightsDef_4 ν).artinGaloisDef_50 n t j = c j := by
    have : (fun l => (D.abelianHeightsDef_4 ν).complex_analytic_eq_lem_98 n l t) = ∑ i, c i • (D.abelianHeightsDef_4 ν).E.submatrix id S.σ i := funext fun l => by
      rw [← ((coeff_tot_deg_le_of_mvpoly_poly_lem_32 cl re hD ν n t).2 l).2, h, Finset.sum_apply]
      exact (ConvexMeasureNs74.core_arithmetic_prop_lem_8 cl Finset.univ fun i _ => ConvexMeasureNs74.smul cl ⟨((re k K D.X S.s D.b hD.branch _ _
        (LinearRecurrenceNs4.convex_measure_mem_lem_12 bas i)).2.2.2 _ (hg _).1 (hg _).2.1).1, rfl⟩ (c i)).2
    rw [PolynomialRingsNs50.artinGaloisDef_50, this, Matrix.det_updateRow_sum, smul_eq_mul, mul_div_cancel_right₀ _ hE]
  have key (t) (ρ : ℕ → ℝ) (hρ : ∀ j, 0 < ρ j) (δ : ℝ) :
      ConvexMeasureNs240 v (D.G ν (2 * S.n₀ + S.n₁ + 1)) n (fun j => Real.exp δ * ρ j) (D.gen ν n t) ↔
        ∀ j : {j : Fin (dim S.g (2 * S.n₀ + S.n₁ + 1)) // j.1 < n},
          v ((D.abelianHeightsDef_4 ν).artinGaloisDef_50 n t j) * (ρ j.1)⁻¹ ≤ Real.exp δ := by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp (bas.2.ge (coeff_tot_deg_le_of_mvpoly_poly_lem_32 cl re hD ν n t).1)
    simp only [mul_inv_le_iff₀ (hρ _)]
    exact ⟨fun ⟨c, h1, h2⟩ j => by rw [co t c h1]; exact h2 j j.2,
      fun h => ⟨c, hc.symm, fun j hj => by rw [← co t c hc.symm]; exact h ⟨j, hj⟩⟩⟩
  have linear_recurrence_eq_lem_486 (t) := key (.inl t) _ fun j => pow_pos (v.pos q0) (m j)
  have linear_recurrence_eq_lem_500 (t) := key (.inr (.inl t)) _ fun _ => v.pos q0
  refine ⟨Real.log_nonneg (le_max_left _ _), fun δ hδ => ?_⟩
  rw [PolynomialRingsNs50.IsConvexMeasureLePred100, Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos), max_le_iff, and_iff_right (Real.one_le_exp hδ)]
  refine ⟨fun h => ?_, fun h => Real.iSup_le (fun ⟨t, j⟩ => ?_) (Real.exp_pos δ).le⟩
  · have h' (t j) := (le_ciSup (Finite.bddAbove_range _) (t, j)).trans h
    refine ⟨fun i i' l => (linear_recurrence_eq_lem_486 (i, i', l) δ).mpr (h' (.inl _)), fun i l hi => ?_⟩
    have := (linear_recurrence_eq_lem_500 (i, l) δ).mpr (h' (.inr (.inl _)))
    rwa [show D.gen ν n (.inr (.inl (i, l))) = _ from if_pos hi] at this
  rcases t with t | t | t
  · exact (linear_recurrence_eq_lem_486 t δ).mp (h.wr _ _ _) j
  · refine (linear_recurrence_eq_lem_500 t δ).mp ?_ j
    by_cases hi : n ≤ t.1.1
    · rw [show D.gen ν n (.inr (.inl t)) = _ from if_pos hi]
      exact h.sq _ _ hi
    · rw [show D.gen ν n (.inr (.inl t)) = _ from if_neg hi]
      exact ⟨0, by simp, fun _ _ => (map_zero v).trans_le (mul_pos (Real.exp_pos δ) (v.pos q0)).le⟩
  · exact (mul_zero _).trans_le (Real.exp_pos δ).le

end Arithmetic2.Parshin.Data2.ArtinGaloisNs1314
