import Proofs.PolynomialRings.PolynomialRingsNs180PolynomialRingsExists

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix PolynomialRingsNs1366

namespace PolynomialRingsNs180

variable {g k r m : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ}

noncomputable def mvpolyPolyAbsDef (X : PolynomialRingsNs1366 g k Γ) (r : ℕ) (b : MatrixLinearNs1568 (Fin g) (r * k)) : V (Fin g) → ℂ :=
  open Classical in if IsSubmoduleMatrixExistsPred2 X.lattice r (polynomialRingsDef_1072 b) then wittSubspaceDef_16 X.Ω r (polynomialRingsDef_1072 b) else 0

theorem matrix_linear_prop_lem_1684 (hr : Even r) (b : MatrixLinearNs1568 (Fin g) (r * k)) :
    MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) (mvpolyPolyAbsDef X r b) := by
  unfold mvpolyPolyAbsDef
  split_ifs with h
  · exact matrix_linear_prop_lem_704 hr h
  · exact (submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2)).zero_mem

theorem sum_eq_lem_2518 (r₀ : r ≠ 0) (hr : Even r) (F : submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2)) :
    ∃ c : MatrixLinearNs1568 (Fin g) (r * k) → ℂ, F = ∑ b, c b • (⟨mvpolyPolyAbsDef X r b, matrix_linear_prop_lem_1684 hr b⟩ : submoduleMatrixDef_4 _ _ _) := by
  obtain ⟨c, hc, sum, -⟩ := sum_eq_lem_1220 r₀ hr F.2
  refine ⟨c, Subtype.ext (sum.trans ?_)⟩
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Submodule.coe_smul]
  show _ = c b • mvpolyPolyAbsDef X r b
  unfold mvpolyPolyAbsDef
  split_ifs with d
  · rfl
  · rw [hc b d, zero_smul, zero_smul]

theorem polynomial_rings_exists_lem_4 (r₀ : r ≠ 0) (hr : Even r) (x : V (Fin g)) :
    ∃ F, MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F ∧ F x ≠ 0 := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (abs_ne_zero_lem_314 X.absDef_314 hr r₀ ((r : ℝ) • x))
  let w : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => (b.1 i : ℤ), fun i => (b.2 i : ℤ))
  let t : PolynomialRingsStruct384 (Fin g) := (r : ℚ)⁻¹ • coreArithmeticDef_1954 w
  have ht : IsSubmoduleMatrixExistsPred2 X.lattice r t := fun l hl => by
    obtain ⟨z, hz⟩ := core_arithmetic_eq_lem_9014 (inj_mem_lem_12 w) (X.le hl)
    refine ⟨z, ?_⟩
    rw [← hz, ← core_arithmetic_eq_lem_14402, core_arithmetic_eq_lem_6752 r₀]
  have h_step_hyp_27274 : linear_recurrence_eq_of_computable_lem t = IsConvexMeasureExistsPred2 b := by
    ext i <;> simp [t, w, linear_recurrence_eq_of_computable_lem, IsConvexMeasureExistsPred2, coreArithmeticDef_1954, div_eq_inv_mul]
  refine ⟨wittSubspaceDef_16 X.Ω r t, matrix_linear_prop_lem_704 hr ht, ?_⟩
  rw [wittSubspaceDef_16, h_step_hyp_27274]
  rwa [witt_subspace_ne_zero_lem_248 X.absDef_314] at hb

theorem sum_eq_lem_428 {ρ : Γ →* AddMonoid.End (submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2))}
    (hρ : ∀ σ (c : ℂ) F, ρ σ (c • F) = σ.1 c • ρ σ F) {ι : Type} [Fintype ι]
    {G : ι → submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2)} (hG : ∀ F, ∃ c : ι → ℂ, F = ∑ i, c i • G i) (σ : Γ)
    (F : submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2)) : ∃ c : ι → ℂ, F = ∑ i, c i • ρ σ (G i) := by
  obtain ⟨c, hc⟩ := hG (ρ σ⁻¹ F)
  refine ⟨fun i => σ.1 (c i), ?_⟩
  have e : F = ρ σ (ρ σ⁻¹ F) := by
    change F = (ρ σ * ρ σ⁻¹) F
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [e, hc, map_sum]
  simp only [hρ]

variable {σ : Γ} {ψ ψ' : Fin m → V (Fin g) → ℂ} {f : (Fin g → ℂ) → Fin m → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {D C : Matrix (Fin m) (Fin m) ℂ}

theorem matrix_linear_prop_lem_2000 (E : ComplexAnalyticNs28 f Λ) (hΛ : ∀ a, convex_measure_exists_lem_240 X.Ω a ∈ Λ ↔ a ∈ X.matrixMatrixDef_12)
    (hκ : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ (ψ · a) = κ • f (convex_measure_exists_lem_240 X.Ω a))
    (hD : ∀ x, (ψ' · x) = D *ᵥ (ψ · x)) (hC : ∀ x, (ψ · x) = C *ᵥ (ψ' · x))
    (hψ : ∀ j, MatrixLinearNs1424 X.Ω X.lattice (16 ^ 2) (ψ j)) (hψ' : ∀ j, MatrixLinearNs1424 X.Ω X.lattice (16 ^ 2) (ψ' j))
    (h_step_hyp_31174 : ∀ j, CoreArithmeticNs1308 σ.1 (X.action σ) (ψ j) (ψ' j)) (r₀ : r ≠ 0) (hr : Even r) (a : V (Fin g)) :
    ∃ u, (∃ c : ℂ, (fun j => σ.1 (ψ j a)) = c • (ψ' · u)) ∧ ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F F',
      MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F → MatrixLinearNs1424 X.Ω X.lattice (r ^ 2) F' →
        CoreArithmeticNs1308 σ.1 (X.action σ) F F' → σ.1 (F a) = κ * F' u := by
  obtain ⟨ρ, h_eq_hyp_7532, hρ⟩ := X.matrix_linear_eq_lem_12966 r₀ hr
  let G : MatrixLinearNs1568 (Fin g) (r * k) → submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2) := fun b => ⟨mvpolyPolyAbsDef X r b, matrix_linear_prop_lem_1684 hr b⟩
  have span : ∀ F, ∃ c : MatrixLinearNs1568 (Fin g) (r * k) → ℂ, F = ∑ b, c b • G b := sum_eq_lem_2518 r₀ hr
  have h_eq_hyp_4174 := sum_eq_lem_428 hρ span σ
  have val {ι : Type} [Fintype ι] {H : submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2)} {c : ι → ℂ}
      {K : ι → submoduleMatrixDef_4 X.Ω X.lattice (r ^ 2)} (h : H = ∑ i, c i • K i) (x : V (Fin g)) :
      H.1 x = ∑ i, c i * (K i).1 x := by
    rw [h, Submodule.coe_sum]
    simp [Finset.sum_apply]
  have ne' : ∀ x, ∃ b, (ρ σ (G b)).1 x ≠ 0 := fun x => by
    obtain ⟨F, hF, SchemesCurvesNs450⟩ := polynomial_rings_exists_lem_4 r₀ hr x
    obtain ⟨c, hc⟩ := h_eq_hyp_4174 ⟨F, hF⟩
    by_contra! h
    exact SchemesCurvesNs450 (by simpa [h] using val hc x)
  obtain ⟨b₀, hb₀⟩ : ∃ b, (G b).1 a ≠ 0 := by
    obtain ⟨F, hF, SchemesCurvesNs450⟩ := polynomial_rings_exists_lem_4 r₀ hr a
    obtain ⟨c, hc⟩ := span ⟨F, hF⟩
    by_contra! h
    exact SchemesCurvesNs450 (by simpa [h] using val hc a)
  obtain ⟨u, c, hc⟩ := mvpoly_poly_ne_zero_lem_8 (Φ := fun b => (G b).1) (Φ' := fun b => (ρ σ (G b)).1) E hΛ hκ hD hC hψ hψ' h_step_hyp_31174
    (fun b => (G b).2) (fun b => (ρ σ (G b)).2) (fun b => h_eq_hyp_7532 σ (G b)) ne' a
  obtain ⟨j₀, prop_fld_236⟩ : ∃ j, ψ j a ≠ 0 := by
    obtain ⟨κ, inf_place_fld_8, e⟩ := hκ a
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (E.ne_zero (convex_measure_exists_lem_240 X.Ω a))
    refine ⟨j, ?_⟩
    rw [show ψ j a = (κ • f (convex_measure_exists_lem_240 X.Ω a)) j from congrFun e j, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero inf_place_fld_8 hj
  have h_step_hyp_19982 : σ.1 (ψ j₀ a) ≠ 0 := by simpa using prop_fld_236
  have combinatoricsGraphDef_66 : σ.1 ((G b₀).1 a) ≠ 0 := by simpa using hb₀
  refine ⟨u, ⟨c * (ρ σ (G b₀)).1 u / σ.1 ((G b₀).1 a), funext fun j => ?_⟩, c * ψ' j₀ u / σ.1 (ψ j₀ a), ?_,
    fun F F' hF hF' cF => ?_⟩
  · have := hc j b₀
    rw [map_mul] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination this
  · intro o
    have := hc j₀ b₀
    rw [map_mul] at this
    rcases div_eq_zero_iff.1 o with o | o
    · exact mul_ne_zero h_step_hyp_19982 combinatoricsGraphDef_66 (by rw [this, ← mul_assoc, o, zero_mul])
    · exact h_step_hyp_19982 o
  · obtain ⟨d, hd⟩ := span ⟨F, hF⟩
    have e₁ : F' = (ρ σ ⟨F, hF⟩).1 := core_arithmetic_eq_lem_19078 hF' (ρ σ ⟨F, hF⟩).2 cF (h_eq_hyp_7532 σ ⟨F, hF⟩)
    have e₂ : ρ σ ⟨F, hF⟩ = ∑ b, σ.1 (d b) • ρ σ (G b) := by
      rw [hd, map_sum]
      simp only [hρ]
    rw [e₁, val e₂ u, show F a = _ from val hd a, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have := hc j₀ b
    rw [map_mul] at this
    rw [map_mul]
    field_simp
    linear_combination σ.1 (d b) * this

end PolynomialRingsNs180

open PolynomialRingsNs180 in
theorem matrix_linear_eq_lem_1464 : MatrixLinearNs1206 → PolynomialRingsNs180 := by
  intro hE g k Γ X σ a
  obtain ⟨m, ψ, f, Λ, span, E, hΛ, hκ⟩ := hE g k Γ X
  obtain ⟨ρ, h_eq_hyp_7532, hρ⟩ := X.matrix_linear_eq_lem_12966 (r := 16) (by norm_num) (by decide)
  have mem (j) : ψ j ∈ submoduleMatrixDef_4 X.Ω X.lattice (16 ^ 2) := by
    rw [← span]
    exact Submodule.subset_span ⟨j, rfl⟩
  let Ψ : Fin m → submoduleMatrixDef_4 X.Ω X.lattice (16 ^ 2) := fun j => ⟨ψ j, mem j⟩
  have h_exists_hyp_232 : ∀ F, ∃ c : Fin m → ℂ, F = ∑ j, c j • Ψ j := fun F => by
    have : F.1 ∈ Submodule.span ℂ (Set.range ψ) := by
      rw [span]
      exact F.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 this
    exact ⟨c, Subtype.ext (by rw [Submodule.coe_sum]; simpa [Ψ] using hc.symm)⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin m) (Fin m) ℂ, ∀ x, (fun j => (ρ σ (Ψ j)).1 x) = D *ᵥ (ψ · x) := by
    choose D hD using fun j => h_exists_hyp_232 (ρ σ (Ψ j))
    refine ⟨Matrix.of D, fun x => funext fun j => ?_⟩
    have := congrArg (fun F : submoduleMatrixDef_4 X.Ω X.lattice (16 ^ 2) => F.1 x) (hD j)
    simpa [mulVec, dotProduct, Finset.sum_apply, Ψ] using this
  obtain ⟨C, hC⟩ : ∃ C : Matrix (Fin m) (Fin m) ℂ, ∀ x, (ψ · x) = C *ᵥ (fun j => (ρ σ (Ψ j)).1 x) := by
    choose C hC using fun j => sum_eq_lem_428 hρ h_exists_hyp_232 σ (Ψ j)
    refine ⟨Matrix.of C, fun x => funext fun j => ?_⟩
    have := congrArg (fun F : submoduleMatrixDef_4 X.Ω X.lattice (16 ^ 2) => F.1 x) (hC j)
    simpa [mulVec, dotProduct, Finset.sum_apply, Ψ] using this
  have step (r : ℕ) (r₀ : r ≠ 0) (hr : Even r) := matrix_linear_prop_lem_2000 (ψ' := fun j => (ρ σ (Ψ j)).1) E hΛ hκ hD hC
    mem (fun j => (ρ σ (Ψ j)).2) (fun j => h_eq_hyp_7532 σ (Ψ j)) r₀ hr a
  obtain ⟨u₀, ⟨c₀, hc₀⟩, -⟩ := step 2 two_ne_zero even_two
  refine ⟨u₀, fun r r₀ hr => ?_⟩
  obtain ⟨u, ⟨c, hc⟩, κ, inf_place_fld_8, h_finrank_le_hyp_86⟩ := step r r₀ hr
  have coprime_ne_zero_lem_8 : c ≠ 0 := by
    rintro rfl
    obtain ⟨κ', h_step_hyp_20888, e⟩ := hκ a
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (E.ne_zero (convex_measure_exists_lem_240 X.Ω a))
    have h₁ := congrFun hc j
    have h₂ := congrFun e j
    simp only [Pi.smul_apply, smul_eq_mul, zero_mul] at h₁ h₂
    have h₃ : ψ j a = 0 := by simpa using h₁
    rw [h₂] at h₃
    exact mul_ne_zero h_step_hyp_20888 hj h₃
  have h_mem_hyp_1482 : u - u₀ ∈ X.matrixMatrixDef_12 := polynomial_rings_mem_lem_206 E hΛ hκ hD hC coprime_ne_zero_lem_8 (hc.symm.trans hc₀)
  obtain ⟨l, hl, el⟩ := PolynomialRingsNs1366.matrix_iff_lem_8.1 h_mem_hyp_1482
  obtain ⟨e, e₀, he⟩ := PolynomialRingsNs180.polynomial_rings_ne_zero_lem_254 (X := X) (r ^ 2) hl u₀
  refine ⟨κ * e, mul_ne_zero inf_place_fld_8 e₀, fun F F' hF hF' cF => ?_⟩
  rw [h_finrank_le_hyp_86 F F' hF hF' cF, show u = u₀ + linear_recurrence_eq_of_computable_lem l by rw [el]; abel, he F' hF', mul_assoc]

end CoreArithmeticNs2522.AbelianHeightsNs4
