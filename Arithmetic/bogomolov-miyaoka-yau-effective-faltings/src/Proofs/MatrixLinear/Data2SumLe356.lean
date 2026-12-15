import Proofs.ArtinGalois.Data2ConvexMeasureNs74

noncomputable section

namespace Arithmetic2.Parshin.Data2

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem sum_le_lem_356 {k K J : Type} [Field k] [Field K] [Algebra k K] [Fintype J] {v : AbsoluteValue k ℝ}
    (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) {A : Set K} {g : J → K} (h : ∀ a ∈ A, ∃ t, g t = a) (h' : ∀ t, g t ∈ A ∨ g t = 0)
    (φ : K) : φ ∈ polynomial_rings_mem_lem_2 v A ↔ ∃ c : J → k, (∀ t, v (c t) ≤ 1) ∧ φ = ∑ t, c t • g t := by
  constructor
  · rintro ⟨n, c, q, h1, rfl⟩
    refine Finset.sum_induction _ (fun φ => ∃ c : J → k, (∀ t, v (c t) ≤ 1) ∧ φ = ∑ t, c t • g t) ?_
      ⟨0, by simp, by simp⟩ fun i _ => ?_
    · rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
      exact ⟨c + c', fun t => (core_arithmetic_eq_lem_15176 _ _).trans (max_le (hc t) (hc' t)), by simp [add_smul, Finset.sum_add_distrib]⟩
    · obtain ⟨t, ht⟩ := h _ (h1 i).1
      refine ⟨fun t' => if t' = t then c i else 0, fun t' => ?_, by simp [ite_smul, ht]⟩
      beta_reduce
      split_ifs
      exacts [(h1 i).2, by simp]
  · rintro ⟨c, hc, rfl⟩
    let e := (Fintype.equivFin {t // g t ∈ A}).symm
    refine ⟨_, fun i => c (e i), fun i => g (e i), fun i => ⟨(e i).2, hc _⟩, ?_⟩
    rw [e.sum_comp fun t => c t • g t, ← Finset.sum_subtype (Finset.univ.filter fun t => g t ∈ A) (by simp)
      fun t => c t • g t]
    exact (Finset.sum_filter_of_ne fun t _ h => (h' t).resolve_right fun e => h (by rw [e, smul_zero])).symm

theorem core_arithmetic_eq_lem_6002 : CoreArithmeticNs720 := by
  intro cl core_arithmetic_eq_lem_17194 re _ S k K _ _ _ _ D hD v core_arithmetic_eq_lem_15176 ν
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
  let g : CoreArithmeticNs3794 S → K := Sum.elim (fun t => (D.G ν _ t.1 * D.X.D (D.G ν _ t.2.1) - D.G ν _ t.2.1 * D.X.D (D.G ν _ t.1)) *
    D.G ν _ t.2.2) (Sum.elim (fun t => if ν ≤ t.1.1 then D.G ν _ t.1 * D.G ν _ t.2 else 0) fun t => D.q ν • D.G ν _ t)
  have g1 (t) : g t ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0 ∧ ∀ j, ConvexMeasureNs74 (D.Q (S.σ j)) (g t) ((D.abelianHeightsDef_4 ν).complex_analytic_eq_lem_98 ν j t) := by
    rcases t with t | t | t
    · exact ⟨mul ((re _ _ (mem _ log_sum_prod_exists_lem _)).2.1 _ (mem _ log_sum_prod_exists_lem _)) (mem _ abelian_heights_eq_lem_2914 _) (by omega), fun j =>
        (((convex_measure_prop_lem_1812 (mem _ log_sum_prod_exists_lem _) _).mul cl (has_deriv_deriv_eq_of_diff_lem_12 (mem _ log_sum_prod_exists_lem _) _)).core_arithmetic_prop_lem_12 cl
          ((convex_measure_prop_lem_1812 (mem _ log_sum_prod_exists_lem _) _).mul cl (has_deriv_deriv_eq_of_diff_lem_12 (mem _ log_sum_prod_exists_lem _) _))).mul cl (convex_measure_prop_lem_1812 (mem _ abelian_heights_eq_lem_2914 _) _)⟩
    · simp only [g, PolynomialRingsNs50.complex_analytic_eq_lem_98, Matrix.of_apply, Sum.elim_inr, Sum.elim_inl]
      split_ifs
      · exact ⟨mul (mem _ m1 _) (mem _ val_fld_1812 _) e2, fun j => (convex_measure_prop_lem_1812 (mem _ m1 _) _).mul cl (convex_measure_prop_lem_1812 (mem _ val_fld_1812 _) _)⟩
      · exact ⟨zero_mem _, fun j => by simpa using ConvexMeasureNs74.const cl (y := D.Q (S.σ j)) 0⟩
    · exact ⟨Submodule.smul_mem _ _ (mem _ val_fld_5106 _), fun j => (convex_measure_prop_lem_1812 (mem _ val_fld_5106 _) _).smul cl _⟩
  have inj {φ ψ} (h : φ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0) (h' : ψ ∈ D.X.R (2 * S.n₀ + S.n₁ + 1 : ℕ) 0)
      (e : ∀ j, (D.Q (S.σ j)).val φ = (D.Q (S.σ j)).val ψ) : φ = ψ := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp ((bas _ val_fld_5106).2.ge (sub_mem h h'))
    have : a = 0 := Matrix.eq_zero_of_vecMul_eq_zero hE (funext fun j => by
      have h1 := (ConvexMeasureNs74.core_arithmetic_prop_lem_8 cl Finset.univ fun i _ => (convex_measure_prop_lem_1812 (mem _ val_fld_5106 i) (S.σ j)).smul cl (a i)).2
      rw [ha, ((convex_measure_prop_lem_1812 h _).core_arithmetic_prop_lem_12 cl (convex_measure_prop_lem_1812 h' _)).2, e, sub_self] at h1
      exact h1.symm)
    rw [← sub_eq_zero, ← ha, this]
    simp
  have pos : 0 < detProdDef v ((D.abelianHeightsDef_4 ν).complex_analytic_eq_lem_98 ν) 1 := by
    refine lt_of_lt_of_le ?_ (((core_arithmetic_eq_lem_17194.polynomial_rings_eq_lem_4394 k _ _ ((D.abelianHeightsDef_4 ν).complex_analytic_eq_lem_98 ν)).2 v 1 fun _ => zero_le_one).2.1
      fun t => .inr (.inr t))
    have : ((D.abelianHeightsDef_4 ν).complex_analytic_eq_lem_98 ν).submatrix id (fun t => .inr (.inr t)) =
      D.q ν • ((D.abelianHeightsDef_4 ν).E.submatrix id S.σ).transpose := rfl
    rw [this, Matrix.det_smul, Matrix.det_transpose]
    simpa using v.pos (mul_ne_zero (pow_ne_zero _ q0) hE)
  have one (t : CoreArithmeticNs3794 S) : ∃ c, (1 : CoreArithmeticNs3794 S → ℝ) t = v c := ⟨1, by simp⟩
  have c1 (t) : ∃ c, (D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v ν t = v c := by
    obtain ⟨c, hc⟩ := (core_arithmetic_eq_lem_17194.val_fld_5158 k _ _ v ((D.abelianHeightsDef_4 ν).complex_analytic_eq_lem_98 ν) 1 core_arithmetic_eq_lem_15176 one).1
    rcases t with t | t
    exacts [⟨1, by simp [PolynomialRingsNs50.artinGaloisDef_1142]⟩, ⟨c⁻¹, by simp [PolynomialRingsNs50.artinGaloisDef_1142, hc]⟩]
  refine ⟨c1, ?_, fun η => ?_⟩
  · refine lt_of_lt_of_le ?_ (((core_arithmetic_eq_lem_17194.polynomial_rings_eq_lem_4394 k _ _ ((D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 ν)).2 v _ fun t =>
      (c1 t).elim fun c h => h ▸ v.nonneg c).2.1 Sum.inl)
    have : ((D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 ν).submatrix id Sum.inl = 1 := by
      ext i j
      simp [PolynomialRingsNs50.IsSubmoduleAbsExistsPred66, Matrix.one_apply]
    simp [this, PolynomialRingsNs50.artinGaloisDef_1142]
  have key (a : Fin (dim S.g 2) → k) (j) : (∃ c : CoreArithmeticNs3794 S → k, (∀ t, v (c t) ≤ 1) ∧
      (∑ i, a i • D.G ν 2 i) * D.G ν _ j = ∑ t, c t • g t) ↔ ∀ σ i,
        v (∑ l, a l * (D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 ν l (.inr (j, σ, i))) * (D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v ν (.inr (j, σ, i)) ≤ 1 := by
    have h1 (l) := ((ConvexMeasureNs74.core_arithmetic_prop_lem_8 cl Finset.univ fun i _ => (convex_measure_prop_lem_1812 (mem _ m1 i) (S.σ l)).smul cl (a i)).mul cl
      (convex_measure_prop_lem_1812 (mem _ val_fld_1812 j) _)).2
    have h2 (c : CoreArithmeticNs3794 S → k) (l) := (ConvexMeasureNs74.core_arithmetic_prop_lem_8 cl Finset.univ fun t _ => ((g1 t).2 l).smul cl (c t)).2
    have h3 (c : CoreArithmeticNs3794 S → k) : (∀ l, (D.Q (S.σ l)).val ((∑ i, a i • D.G ν 2 i) * D.G ν _ j) =
        (D.Q (S.σ l)).val (∑ t, c t • g t)) ↔ (∑ i, a i • fun l => (D.abelianHeightsDef_4 ν).A i (S.σ l) * (D.abelianHeightsDef_4 ν).D j (S.σ l)) =
          ((D.abelianHeightsDef_4 ν).complex_analytic_eq_lem_98 ν).mulVec c := by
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
  have norm_sum_eq_lem_28 (a : Fin (dim S.g 2) → k) : norm_integral_eq_of_measurable_lem v ((D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 ν) ((D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v ν) a ≤ 1 ↔ (∀ i, v (a i) ≤ 1) ∧
      ∀ j σ i, v (∑ l, a l * (D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 ν l (.inr (j, σ, i))) * (D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v ν (.inr (j, σ, i)) ≤ 1 := by
    refine Iff.trans ⟨fun h t => (le_ciSup (Finite.bddAbove_range _) t).trans h, fun h => Real.iSup_le h zero_le_one⟩
      (Sum.forall.trans (and_congr ?_ ?_))
    · simp [PolynomialRingsNs50.IsSubmoduleAbsExistsPred66, PolynomialRingsNs50.artinGaloisDef_1142]
    · simp only [Prod.forall]
  have IsCoreArithmeticLtPred24 (φ) := sum_le_lem_356 core_arithmetic_eq_lem_15176 (g := g) (A := {φ | ∃ i i' l, φ = (D.G ν S.n₀ i * D.X.D (D.G ν S.n₀ i') -
      D.G ν S.n₀ i' * D.X.D (D.G ν S.n₀ i)) * D.G ν S.n₁ l} ∪ {φ | ∃ (i : Fin (dim S.g 2)) (l : _), (ν : ℕ) ≤ i ∧
        φ = D.G ν 2 i * D.G ν (2 * S.n₀ + S.n₁ - 1) l} ∪ .range fun i => D.q ν • D.G ν (2 * S.n₀ + S.n₁ + 1) i)
    (by
      rintro _ ((⟨i, i', l, rfl⟩ | ⟨i, l, h, rfl⟩) | ⟨i, rfl⟩)
      exacts [⟨.inl (i, i', l), rfl⟩, ⟨.inr (.inl (i, l)), if_pos h⟩, ⟨.inr (.inr i), rfl⟩])
    (by
      rintro (t | t | t)
      · exact .inl (.inl (.inl ⟨_, _, _, rfl⟩))
      · by_cases h : ν ≤ t.1.1
        exacts [.inl (.inl (.inr ⟨_, _, h, if_pos h⟩)), .inr (if_neg h)]
      · exact .inl (.inr ⟨t, rfl⟩)) φ
  have core_arithmetic_eq_lem_4388 := sum_le_lem_356 core_arithmetic_eq_lem_15176 (g := D.G ν 2) (fun _ h => h) fun t => .inl ⟨t, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha, rfl⟩ := (core_arithmetic_eq_lem_4388 η).mp h1
    exact ⟨a, (norm_sum_eq_lem_28 a).mpr ⟨ha, fun j => (key a j).mp ((IsCoreArithmeticLtPred24 _).mp (h2 j))⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(core_arithmetic_eq_lem_4388 _).mpr ⟨a, ((norm_sum_eq_lem_28 a).mp ha).1, rfl⟩, fun j => (IsCoreArithmeticLtPred24 _).mpr ((key a j).mpr (((norm_sum_eq_lem_28 a).mp ha).2 j))⟩

end Arithmetic2.Parshin.Data2
