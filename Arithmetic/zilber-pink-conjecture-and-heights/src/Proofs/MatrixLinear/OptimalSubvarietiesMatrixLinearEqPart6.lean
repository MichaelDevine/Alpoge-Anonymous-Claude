import Proofs.PolynomialRings.OptimalSubvarietiesPolynomialRings280

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

theorem matrix_linear_eq_lem_2482 {κ : Type} {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) (c k : κ) : y k / y c = x k / x c := by
  obtain ⟨s, hs, rfl⟩ := h
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hs]
theorem core_arithmetic_ne_zero_lem_678 {κ : Type} {x y : κ → ℂ} (h : ConvexMeasureNs1122 x y) {c : κ} (h0 : x c ≠ 0) : y c ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  exact mul_ne_zero hs h0
theorem mvpoly_poly_iff_lem_160 {A κ : Type} (θ : A → κ → ℂ) {c : κ} {a : A} (h0 : θ a c ≠ 0) : ConvexMeasureNs1122 (θ a) (F.linear_recurrence_le_lem θ c a) :=
  ⟨_, inv_ne_zero h0, convex_measure_prop_of_zmod_lem_308 θ c a⟩
theorem MatrixLinearNs1980.convex_measure_mem_lem_12 {ι : Type} {K : Subfield ℂ} {f : (ι → ℂ) → ℂ} (h : MatrixLinearNs1980 K f) {x : ι → ℂ} (hx : ∀ i, x i ∈ K) : f x ∈ K := by
  obtain ⟨P, o, e⟩ := h
  rw [e, eval_eq]
  exact sum_mem fun m _ => mul_mem (o m) (prod_mem fun i _ => pow_mem (hx i) _)
theorem matrix_linear_mem_of_matrix_det_lem_2 {n : Type} [Fintype n] [DecidableEq n] {E : Subfield ℂ} {σ A B : Matrix n n ℂ} (h : σ * B = A)
    (hd : B.det ≠ 0) (hA : ∀ i j, A i j ∈ E) (hB : ∀ i j, B i j ∈ E) (i j : n) : σ i j ∈ E := by
  let A' : Matrix n n E := Matrix.of fun i j => ⟨A i j, hA i j⟩
  let B' : Matrix n n E := Matrix.of fun i j => ⟨B i j, hB i j⟩
  have eA : E.subtype.mapMatrix A' = A := rfl
  have eB : E.subtype.mapMatrix B' = B := rfl
  have d' : B'.det ≠ 0 := fun e => hd (by rw [← eB, ← RingHom.map_det, e, map_zero])
  have e1 : B * E.subtype.mapMatrix B'⁻¹ = 1 := by rw [← eB, ← map_mul, mul_nonsing_inv _ (Ne.isUnit d'), map_one]
  have : σ = E.subtype.mapMatrix (A' * B'⁻¹) := by rw [map_mul, eA, ← h, Matrix.mul_assoc, e1, Matrix.mul_one]
  rw [this]; exact ((A' * B'⁻¹) i j).2
theorem matrix_linear_eq_lem_13278 {M n ω : ℕ} {𝒥 : MatrixLinearNs166 g r M} (K : Subfield ℂ) (ε : Bool) (i j : Fin (g + r)) :
    MatrixLinearNs1980 K fun x : ContainsSpecialLinear 𝒥 n ω → ℂ => matrix_linear_prop_of_mvpoly_poly_lem_16 x ε i j := (MatrixLinearNs1980.polynomialRingsDef_42 _).add (MatrixLinearNs1980.core_arithmetic_prop_lem_8 _ fun _ => (MatrixLinearNs1980.polynomialRingsDef_42 _).mul (MatrixLinearNs1980.polynomialRingsDef_42 _))
theorem deriv_sum_eq_zero_lem_8 {G : ℕ} {α : AbelianHeightsNs14 G ℚ} {𝔩 h_step_hyp_27536 𝔨 h_step_hyp_25170 : Lie G} (h : CoreArithmeticNs3204 α 𝔩 h_step_hyp_27536) (h' : CoreArithmeticNs3204 α 𝔨 h_step_hyp_25170) : CoreArithmeticNs3204 α (𝔩 ⊓ 𝔨) (h_step_hyp_27536 ⊓ h_step_hyp_25170) :=
  fun A => and_congr (h A) (h' A)

theorem artin_galois_exists_lem_190 (k : CoreArithmeticStruct312) {M n ω : ℕ} {𝒥 : MatrixLinearNs166 g r M} {x : ContainsSpecialLinear 𝒥 n ω → ℂ}
    (tan : ∀ P, Over 𝒥.k₀ P → eval (fun k => x (inl k)) P = 0 → ∀ j,
      ∑ k, eval (fun k => x (inl k)) (pderiv k P) * Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) k = 0)
    (inv : ∀ j j', ∑ k, x (inr (inr (inr (j, k)))) * x (inr (inl (j', inr (inl k)))) = if j = j' then 1 else 0) :
    ∃ (MatrixLinearRingNs4 : Fin n → Derivation ℚ ℂ ℂ) (C : Subfield ℂ), (∀ t, t ∈ C ↔ ∀ j, MatrixLinearRingNs4 j t = 0) ∧ IsAlgClosed C ∧ 𝒥.k₀ ≤ C ∧
      (∀ j i, MatrixLinearRingNs4 j (x (inl (inl i))) = x (inr (inl (j, i)))) ∧ (∀ e, x (inl (inr e)) ∈ C) ∧
      LinearIndependent ℂ (fun j i => MatrixLinearRingNs4 j (x (inl (inl (inr (inl i)))))) ∧
      n ≤ IsAbsExistsPred332 C (fun i => x (inl (inl (inr (inl i))))) ∧
      ∀ (y : ℂ) (Q : MvPolynomial (Option (tensorLiouvilleDef_74 g r M)) ℂ), Over F.AlgebraicNumbers Q →
        eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) Q = 0 → ∀ j,
        eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (pderiv none Q) * MatrixLinearRingNs4 j y +
          ∑ i, eval (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (pderiv (some i) Q) *
            x (inr (inl (j, inr (inl i)))) = 0 := by
  choose MatrixLinearRingNs4 d1 d2 using fun j => k.val_fld_5256.1 _ 𝒥.k₀ _ _ fun P o h => tan P o h j
  obtain ⟨C, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := k.val_fld_5256.2 n MatrixLinearRingNs4
  have d3 : ∀ j i, MatrixLinearRingNs4 j (x (inl (inl i))) = x (inr (inl (j, i))) := fun j i => d2 j (inl i)
  have li : LinearIndependent ℂ (fun j i => MatrixLinearRingNs4 j (x (inl (inl (inr (inl i)))))) :=
    matrix_linear_eq_of_lin_indep_lem.2 ⟨fun j i => x (inr (inr (inr (j, i)))), fun j j' => by simp only [d3]; exact inv j j'⟩
  refine ⟨MatrixLinearRingNs4, C, c1, c2, fun t ht => (c1 t).2 fun j => d1 j t ht, d3, fun e => (c1 _).2 fun j => d2 j (inr e), li,
    combinatoricsGraphDef_634 _ _ li, fun y Q o h j => ?_⟩
  have := matrix_linear_eq_lem_12938 _ Q (fun o => o.elim y fun i => x (inl (inl (inr (inl i))))) (o.mono (artin_galois_le_lem_1376 C)) j
  rw [h, map_zero, Fintype.sum_option] at this
  simp only [Option.elim_none, Option.elim_some, d3] at this
  exact this.symm

set_option maxHeartbeats 800000 in
theorem core_arithmetic_eq_lem_3566 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) (h_step_hyp_20772 : IsMatrixLinearExistsPred96) (witt_tendsto_eq_lem : IsMatrixLinearExistsPred488) (artinGaloisDef_1108 : IsMvpolyPolyAnalyticEventuallyPred) : IsDisjointCardExistsPred := by
  intro g
  refine ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_284 g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_5582 g) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (b.val_fld_638 g) (h_step_hyp_20772 g)))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, al, pr, as⟩ r 𝔲 D 𝔮 𝒰 p z hu z0 hp
  obtain ⟨𝒮, h_step_hyp_28782, h_step_hyp_35206, matrix_eq_lem_1374⟩ := as r
  obtain ⟨S, S1, CoreArithmeticNs2740, MatrixLinearNs2454⟩ := sum_eq_zero_of_finrank_lem 𝔲
  have hs : D.Spec := (al r 𝔲 D).1
  have coreArithmeticDef_2492 := b.val_fld_5832 g r M c 𝒯 hg
  have core_arithmetic_eq_lem_23704 := b.val_fld_6416 g r M c 𝒯 hg
  obtain ⟨⟨h_step_hyp_59978, hm⟩, hd⟩ := b.val_fld_2890 g r M c 𝒯 hg
  have pl := fun p : ℕ → ArtinGaloisNs1088 (g + r) => witt_tendsto_eq_lem g r M c 𝒯 hg F.AlgebraicNumbers 𝒰 p inferInstance le_rfl
  have h_step_hyp_49436 : ∀ 𝔲 (D : TensorLiouvilleNs16 g r M 𝔲), ∀ T ∈ absDef_574 g r, D.mvpolyPolyIdealDef_142 T = artinGaloisDef_56 F.AlgebraicNumbers (D.θ T) := fun 𝔲 D T hT =>
    (((core_arithmetic_eq_lem_23704 𝔲 D).2.1 F.AlgebraicNumbers).2.2 T hT).2.2.1 inferInstance
  have pc : ∀ γ ∈ artin_galois_eq_lem_4852 g r M, ∀ T ∈ absDef_574 g r, ConvexMeasureNs1122 (co M T) (co M (arithmeticAction γ.1 T)) := fun γ h => ((coreArithmeticDef_2492.mem γ).1 h).2
  obtain ⟨𝒥, h_measurable_hyp_16, ev⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun 𝒥 m => ∃ ω ∈ Set.Iic (finrankDef_12 𝔮 (p 0)),
      ∃ T x, Germ D 𝔮 (p m) 𝒥.k₀ 𝒥 z ω S T x) h_step_hyp_28782).1 (Eventually.of_forall fun m => by
    have := artinGaloisDef_1108 hg hs hu matrix_eq_lem_1374 S1 MatrixLinearNs2454 (hp m).1
    rwa [(hp m).2, (hp 0).1.submodule_mem_lem_382 l (hp m).1] at this)
  obtain ⟨ω, -, ev⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic _)).1 ev
  obtain ⟨X, hT, subsetLogPrice⟩ := artin_galois_eventually_lem_126 (α := ArtinGaloisNs1088 (g + r) × (ContainsSpecialLinear 𝒥 (z + Module.finrank ℚ 𝔲) ω → ℂ)) (P := fun y => y.1 ∈ absDef_574 g r)
    (Q := fun m y => Germ D 𝔮 (p m) 𝒥.k₀ 𝒥 z ω S y.1 y.2) (ev.mono fun m ⟨T, x, h⟩ => ⟨(T, x), h.adm.1, h⟩)
  obtain ⟨T, x, rfl⟩ : ∃ (T : ℕ → _) (x : ℕ → _), X = fun m => (T m, x m) := ⟨fun m => (X m).1, fun m => (X m).2, rfl⟩
  simp only at hT subsetLogPrice
  clear ev
  have h_eq_hyp_6208 := 𝒥.card_le_of_mvpoly_poly_lem_20.2
  have convexMeasureDef_152 : ∀ᶠ m in (𝒰 : Filter ℕ), (fun i => x m (inl (inl (inr (inl i))))) = F.linear_recurrence_le_lem (co M) 𝒥.c₀ (T m) :=
    subsetLogPrice.mono fun m h => funext fun i => h.val _
  have lc : ∀ᶠ m in (𝒰 : Filter ℕ), D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (T m) = D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (p m) ∧
      artinGaloisDef_56 F.AlgebraicNumbers (co M (T m)) ≤ z + Module.finrank ℚ 𝔲 := (subsetLogPrice.and convexMeasureDef_152).mono fun m ⟨h, e⟩ => by
    obtain ⟨-, C, -, c2, -, -, -, -, matrix_linear_prop_lem_1382, -⟩ := artin_galois_exists_lem_190 k h.tan h.inv
    have n0 := (𝒥.op _ h.mem).2.1
    rw [e] at matrix_linear_prop_lem_1382
    have r1 := matrix_linear_prop_lem_1382.trans (matrix_linear_le_lem_2348 k.hRK C n0)
    have r2 := ((k.hRK _ _ F.AlgebraicNumbers _ _ (hm.ne _ (hT m)) (hm.ne _ (hT m))).2.2.2 C (artin_galois_le_lem_1376 C)).1
    have matrix_linear_le_lem_238 := (((core_arithmetic_eq_lem_23704 𝔲 D).2.1 F.AlgebraicNumbers).2.2 _ (hT m)).2.1
    have sub : D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (T m) ⊆ D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (p m) := abs_eq_lem_836 (core_arithmetic_mem_lem_608 _ _ _ _) h.loc
    have matrix_linear_le_lem_1950 : D.mvpolyPolyIdealDef_142 (T m) ≤ D.mvpolyPolyIdealDef_142 (p m) := D.tensor_liouville_le_lem_152 G sub
    have val_fld_864 := h_step_hyp_49436 _ D _ (hT m)
    have prop_fld_2136 := (hp m).2
    refine ⟨?_, by omega⟩
    by_contra coeff_ne_zero_of_val_lem
    have BinaryPolynomial := (G.f.val_fld_3504 _ _ _ D.θ D.𝒯 D.model).2 (core_arithmetic_eq_lem_23704 𝔲 D).1 F.AlgebraicNumbers inferInstance
    have : D.mvpolyPolyIdealDef_142 (T m) < D.mvpolyPolyIdealDef_142 (p m) := ((G.f.val_fld_2810 _ _ _ (D.polynomial_rings_prop_lem_686 G)).2.2.2.2 _ (BinaryPolynomial _ (hT m)).1).2 _ (BinaryPolynomial _ (hp m).1.1).1
      (sub.ssubset_of_ne coeff_ne_zero_of_val_lem)
    omega
  obtain ⟨⟨ξ, hξ⟩, artin_galois_eq_lem_8862⟩ := k.val_fld_2644 _ 𝒥.k₀ 𝒰 x 𝒥.card_le_of_mvpoly_poly_lem_20.1
  obtain ⟨MatrixLinearRingNs4, C, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164, -, matrix_linear_prop_lem_1058⟩ := artin_galois_exists_lem_190 k (x := ξ) (fun P o h j =>
    ((MatrixLinearNs1980.core_arithmetic_prop_lem_8 _ fun i => (MatrixLinearNs1980.ev (o.mvpoly_poly_eq_of_computable_lem i) fun _ => MatrixLinearNs1980.polynomialRingsDef_42 _).mul
      (f' := fun x => Sum.elim (fun k => x (inr (inl (j, k)))) (fun _ => 0) i)
      (by cases i; exacts [MatrixLinearNs1980.polynomialRingsDef_42 _, MatrixLinearNs1980.const (zero_mem _)])).convexMeasureDef_2 hξ).2
      ((subsetLogPrice.and (((MatrixLinearNs1980.ev o fun _ => MatrixLinearNs1980.polynomialRingsDef_42 _).convexMeasureDef_2 hξ).1 h)).mono fun m y => y.1.tan P o y.2 j))
    fun j j' => (((MatrixLinearNs1980.core_arithmetic_prop_lem_8 _ fun _ => (MatrixLinearNs1980.polynomialRingsDef_42 _).mul (MatrixLinearNs1980.polynomialRingsDef_42 _)).eq (MatrixLinearNs1980.const (by
      split_ifs; exacts [one_mem _, zero_mem _])) hξ).2 (subsetLogPrice.mono fun m y => y.inv j j'))
  obtain ⟨T₁, m1, e1, 𝔫, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, ⟨T₀, polynomial_rings_lt_lem_158, t0⟩, polynomial_rings_le_lem_1756⟩ := h_step_hyp_35206 𝒥 h_measurable_hyp_16 _ (fun i => ξ (inl (inl i))) MatrixLinearRingNs4 C c1 matrix_linear_eq_lem_12938 (by omega)
    (fun P o hP j => by
      simp only [combinatoricsGraphDef_634]
      refine ((MatrixLinearNs1980.ev o (e := fun x => Sum.elim (fun i => x (inl (inl i))) fun i => x (inr (inl (j, i))))
        fun i => by cases i <;> exact MatrixLinearNs1980.polynomialRingsDef_42 _).convexMeasureDef_2 hξ).2 (subsetLogPrice.mono fun m y => ?_)
      obtain ⟨Δ, core_arithmetic_le_lem_1694, y2⟩ := y.matrix_det_ne_zero_of_mvpoly_poly_lem_10 j
      simp only [y.val, y2]
      exact hP _ y.mem Δ core_arithmetic_le_lem_1694) polynomial_rings_prop_lem_1164
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, -⟩ := 𝒥.op _ m1
  have h_step_hyp_42636 : ArtinGaloisNs3122 F.AlgebraicNumbers 𝒰 (fun m => F.linear_recurrence_le_lem (co M) 𝒥.c₀ (T m)) (F.linear_recurrence_le_lem (co M) 𝒥.c₀ T₁) := fun P o => by
    rw [e1, hξ.comp (fun i => inl (inl (inr (inl i)))) P (o.mono h_eq_hyp_6208)]
    exact eventually_congr (convexMeasureDef_152.mono fun m e => by simp only [e])
  have L1 := ((pl T hT).2 𝔲 D).1 T₁ matrix_linear_le_lem_2040 _ polynomial_rings_le_lem_1078 h_step_hyp_42636
  have cS := TensorLiouvilleNs16.tensor_liouville_prop_lem_214 G hs (⟨𝔮, p 0, (hp 0).1, hu, rfl⟩ : D.PolynomialRingsNs272 _)
  obtain ⟨γ, hγ, 𝔟, val_lt_lem_128, le, artin_galois_le_lem_2152⟩ := polynomial_rings_le_lem_1756 𝔮 (p 0) (hp 0).1 (abs_eq_lem_836 (polynomial_rings_prop_lem_1004 (artin_galois_le_lem_1376 C)
    ((((core_arithmetic_eq_lem_23704 𝔲 D).2.1 F.AlgebraicNumbers).2.1 _).1 cS).1) (L1.convex_measure_mem_lem_12 cS (subsetLogPrice.mono fun m y => artin_galois_mem_lem_1248 _ ((hp 0).1.artin_galois_iff_lem_678.2 y.adm))))
  have h_step_hyp_32914 := tensor_liouville_eq_lem_816 l hγ
  obtain ⟨-, t1, t2⟩ := matrix_linear_dvd_lem_14 G l h_step_hyp_32914 val_lt_lem_128
  obtain ⟨matrix_linear_le_lem_2088, -, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402⟩ := t2 T₁ matrix_linear_le_lem_2040
  choose Δ h_step_hyp_33834 h_step_hyp_40612 using polynomial_rings_not_lem_24
  obtain ⟨Λ, l1, sqrtNormIntegralDef⟩ := matrix_linear_eq_zero_lem_178 b.hB1 coreArithmeticDef_2492 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078
  have hp' : (Real.pi * I : ℂ) ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero
  have matrix_linear_exists_of_matrix_lem_28 : subsetEqualIndicator g 𝔲 ≤ 𝔫 := fun A hA => by
    obtain ⟨Y, hY, rfl⟩ := ((l.val_fld_388 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, matrix_linear_eq_lem_13958⟩ := CoreArithmeticNs2740 Y hY
    refine (l.val_fld_546 g r 𝔫 T₁ n1).2.2.2.2 Y ?_
    rw [matrix_linear_eq_lem_13958]
    change matrixLinearDef_1476 g r _ ∈ _
    rw [map_sum]
    refine sum_mem fun i _ => ?_
    have IsMatrixSumEqPred2 : (IsMatrixCoeffMatrixEqZeroPred g ((Real.pi * I : ℂ)⁻¹ • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (S i)))).IsSymm := by
      simpa using (matrix_linear_mem_lem_2696 l matrix_linear_le_lem_2040 (S := (Real.pi * I : ℂ)⁻¹ • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (S i)))
        ((((D.symm _ (S1 i)).map _).map _).smul _)).1.1.sub matrix_linear_le_lem_2040.1
    have := sqrtNormIntegralDef _ ((matrix_linear_eq_lem_10366 l n1 (h_step_hyp_33834 (Fin.natAdd z i))).sub IsMatrixSumEqPred2) (by
      rw [map_sub, ← l1, ← l1, h_step_hyp_40612, sub_eq_zero]
      ext j
      rw [matrix_linear_eq_lem_10318 l b.hB1 matrix_linear_le_lem_2040 _ (D.symm _ (S1 i)), e1, combinatoricsGraphDef_634]
      exact ((MatrixLinearNs1980.polynomialRingsDef_42 _).eq ((MatrixLinearNs1980.const (SubfieldClass.ratCast_mem _ _)).mul (MatrixLinearNs1980.polynomialRingsDef_42 _)) hξ).2 (subsetLogPrice.mono fun m y => y.artin_galois_exists_lem_268 i j))
    have e : matrixLinearDef_1476 g r (a i • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (S i))) = (a i * (Real.pi * I)) • Δ (Fin.natAdd z i) := by
      rw [sub_eq_zero.1 this]
      change _ = _ • matrixLinearDef_1476 g r _
      rw [← map_smul, smul_smul, mul_inv_cancel_right₀ hp']
    rw [e]; exact Submodule.smul_mem _ _ (h_step_hyp_33834 _)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : z + Module.finrank ℚ 𝔲 ≤ finrankDef_12 𝔫 T₁ := by
    have : LinearIndependent ℂ fun j => (⟨Δ j, h_step_hyp_33834 j⟩ : submodule_abs_mem_lem_20 𝔫 T₁) :=
      LinearIndependent.of_comp (Λ ∘ₗ (submodule_abs_mem_lem_20 𝔫 T₁).subtype) (by
        convert polynomial_rings_prop_lem_1164 using 1
        exact funext fun j => (l1 _).symm.trans (h_step_hyp_40612 j))
    have := this.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this
  have abelian_heights_le_lem_112 : IsAbsExistsPred332 C (fun e : EuclideanPlaneR2 (g + r) => ξ (inl (inl (inl e)))) ≤ ω :=
    matrix_linear_le_lem_2162 k.hRK (t := fun s => ξ (inr (inr (inl s)))) fun E hE ht e => by
      have lm : ∀ ε i j, matrix_linear_prop_of_mvpoly_poly_lem_16 ξ ε i j ∈ E := fun ε i j =>
        add_mem (hE (combinatoricsGraphDef_290 _)) (sum_mem fun s _ => mul_mem (ht s) (hE (combinatoricsGraphDef_290 _)))
      refine matrix_linear_mem_of_matrix_det_lem_2 (σ := Matrix.of fun i j => ξ (inl (inl (inl (i, j))))) ?_
        (((MatrixLinearNs1980.det (matrix_linear_eq_lem_13278 _ true)).matrix_linear_ne_zero_of_matrix_lem_2 hξ).2 (subsetLogPrice.mono fun m y => y.det)) (lm false) (lm true) e.1 e.2
      ext i j
      refine ((MatrixLinearNs1980.core_arithmetic_prop_lem_8 Finset.univ fun a => (MatrixLinearNs1980.polynomialRingsDef_42 (inl (inl (inl (i, a))))).mul (matrix_linear_eq_lem_13278 _ true a j)).eq
        (matrix_linear_eq_lem_13278 _ false i j) hξ).2 (subsetLogPrice.mono fun m y => ?_)
      simp only [y.val]
      exact congrFun (congrFun y.rel i) j
  have polynomialRingsDef_1072 := pc γ hγ T₁ matrix_linear_le_lem_2040
  have abelianHeightsDef_260 : arithmeticAction γ.1 T₀ ∈ submoduleAbsDef 𝔟 (arithmeticAction γ.1 T₁) := matrix_linear_lt_lem_352 ▸ Set.mem_image_of_mem _ polynomial_rings_lt_lem_158
  have h_eq_hyp_3670 : ∀ c i, co M (arithmeticAction γ.1 T₀) i / co M (arithmeticAction γ.1 T₀) c ∈ C := fun c i => by
    rw [matrix_linear_eq_lem_2482 (pc γ hγ T₀ polynomial_rings_lt_lem_158.1)]; exact t0 c i
  have L2 := L1.matrix_linear_eq_of_matrix_lem_4 artin_galois_le_lem_2152.1 (D.combinatorics_graph_prop_lem_1018 G l hγ matrix_linear_le_lem_2040)
  have nb := matrix_linear_le_lem_2088 n1
  generalize arithmeticAction γ.1 T₀ = T₂ at abelianHeightsDef_260 h_eq_hyp_3670
  generalize arithmeticAction γ.1 T₁ = q at artin_galois_le_lem_2152 matrix_linear_eq_lem_12402 polynomialRingsDef_1072 abelianHeightsDef_260 L2 nb
  have ub := t1 𝔲 matrix_linear_exists_of_matrix_lem_28
  have h_eq_hyp_4064 := artin_galois_le_lem_2152.tensor_liouville_le_lem_206 l nb
  refine ⟨𝔟, q, ub, le, h_eq_hyp_4064, L2.congr (lc.mono fun m y => ⟨by rw [y.1]; exact artin_galois_mem_lem_1320 _ _ (hp m).1.1,
    by rw [← y.1]; exact artin_galois_mem_lem_1320 _ _ (hT m)⟩), by omega, fun val_fld_1926 val_fld_1400 D₁ s => ?_⟩
  obtain ⟨q', matrixLinearDef_1020, h_step_hyp_59112, alg⟩ : ∃ q' ∈ submoduleAbsDef 𝔟 q, ConvexMeasureNs1540 val_fld_1926 q' ∧ IsComplexAnalyticEqPred292 ⊥ (D₁.θ q') (co M q') := by
    obtain ⟨q₀, x1, core_arithmetic_le_lem_5742, -⟩ := s.ex q h_eq_hyp_4064
    obtain ⟨⟨𝒵, -, matrix_linear_mem_lem_1776⟩, matrix_linear_ne_zero_lem_38⟩ := b.val_fld_2866 g r M c 𝒯 hg val_fld_1400 D₁
    obtain ⟨Z, -, IsConvexMeasureExistsPred82⟩ := matrix_linear_mem_lem_1776 q₀ core_arithmetic_le_lem_5742.1
    obtain ⟨s1, -, -, Sf, -, witt_subspace_le_lem_560⟩ := matrix_linear_ne_zero_lem_38 Z q₀ IsConvexMeasureExistsPred82
    obtain ⟨core_arithmetic_eq_lem_5898, val_mem_lem_44⟩ := witt_subspace_le_lem_560.self_of_nhdsWithin core_arithmetic_le_lem_5742.1
    have y : q₀ + IsMatrixCoeffMatrixEqZeroPred g (Matrix.of (Sf q₀)) ∈ submoduleAbsDef (subsetEqualIndicator g val_fld_1400) q₀ := by
      rw [(((l.val_fld_3830 g r).2.2 _ core_arithmetic_le_lem_5742.1).2.2.2.2.2 val_fld_1400 D₁.symm).2.2.2]; exact ⟨_, core_arithmetic_eq_lem_5898, rfl⟩
    exact ⟨_, ((l.val_fld_546 g r 𝔟 q nb).2.1 q₀ x1).2.1 ▸ submodule_exists_lem_20 (s.le.2.2.2.trans inf_le_right) _ y,
      core_arithmetic_le_lem_5742.artin_galois_iff_lem_678.1 (submodule_exists_lem_20 (s.le.2.2.2.trans inf_le_left) _ y), (matrix_linear_ne_zero_lem_38 Z _ (s1 y)).2.2.1 val_mem_lem_44⟩
  have chain : ∀ E : Subfield ℂ, IsAlgClosed E → ∀ a ∈ submoduleAbsDef 𝔟 q, ∀ c, co M a c ≠ 0 → (∀ i, co M a i / co M a c ∈ E) →
      (∀ i i', D₁.θ q' i' / D₁.θ q' i ∈ E) ∧ ∀ c i, co M q' i / co M q' c ∈ E := fun E hE a ha c h0 h => by
    have x1 := (pr r _ _ val_fld_1926 val_fld_1400 a q' s (h_eq_hyp_4064.artin_galois_iff_lem_678.1 (submodule_exists_lem_20 s.le.1 _ ha))
      (((l.val_fld_546 g r 𝔟 q nb).2.1 a ha).2.1.symm ▸ matrixLinearDef_1020) h_step_hyp_59112).1 𝔲 D D₁ ub
    have core_arithmetic_le_lem_5742 : ∀ i i', D₁.θ q' i' / D₁.θ q' i ∈ E := fun i i' =>
      artin_galois_mem_lem_1392 (artin_galois_le_lem_2018 (matrix_linear_ne_zero_lem_408 (artin_galois_le_lem_1376 E) (matrix_linear_mem_lem_1638 D h0 h)) (x1 i i'))
    exact ⟨core_arithmetic_le_lem_5742, fun c i => artin_galois_mem_lem_1392 (artin_galois_le_lem_2018 (matrix_linear_ne_zero_lem_408 bot_le core_arithmetic_le_lem_5742) (alg c i))⟩
  obtain ⟨c₂, h₂⟩ := Function.ne_iff.1 (hm.ne T₂ abelianHeightsDef_260.1)
  obtain ⟨h_step_hyp_31266, h_step_hyp_61646⟩ := chain C c2 T₂ abelianHeightsDef_260 c₂ h₂ (h_eq_hyp_3670 c₂)
  have core_arithmetic_le_lem_226 : finrankDef_12 𝔟 q + D₁.mvpolyPolyIdealDef_142 q' + z ≤ ω + D.mvpolyPolyIdealDef_142 q := by
    have r1 := matrix_linear_eq_lem_2142 C polynomialRingsDef_1072
    have r2 := (((core_arithmetic_eq_lem_23704 𝔲 D).2.1 C).2.2 q artin_galois_le_lem_2152.1).2.1
    have matrix_linear_le_lem_238 := ((k.hRK _ _ (polynomialRingsDef_528 F.AlgebraicNumbers (D₁.θ q')) _ _ (D.matrix_linear_ne_zero_of_matrix_lem_2 artin_galois_le_lem_2152.1) (D.matrix_linear_ne_zero_of_matrix_lem_2 artin_galois_le_lem_2152.1)).2.2.2 C (matrix_linear_ne_zero_lem_408 (artin_galois_le_lem_1376 C) h_step_hyp_31266)).1
    obtain ⟨-, matrix_linear_le_lem_1950, val_fld_864, -⟩ := k.hRK _ _ F.AlgebraicNumbers _ _ (D.matrix_linear_ne_zero_of_matrix_lem_2 artin_galois_le_lem_2152.1) (D₁.matrix_linear_ne_zero_of_matrix_lem_2 h_step_hyp_59112.1)
    have prop_fld_2136 := val_fld_864.1 ((pr r _ _ val_fld_1926 val_fld_1400 q q' s h_eq_hyp_4064 matrixLinearDef_1020 h_step_hyp_59112).1 𝔲 D D₁ ub)
    have prop_fld_1418 := h_step_hyp_49436 _ D _ artin_galois_le_lem_2152.1
    have prop_fld_2338 := h_step_hyp_49436 _ D₁ _ h_step_hyp_59112.1
    have h_step_hyp_53632 : finrankDef_12 𝔫 T₁ + (z + Module.finrank ℚ 𝔲) ≤ ω + artinGaloisDef_56 C (co M T₁) := convexMeasureDef_106.trans (Nat.add_le_add_right abelian_heights_le_lem_112 _)
    omega
  obtain ⟨c₁, h₁⟩ := Function.ne_iff.1 (hm.ne q' h_step_hyp_59112.1)
  obtain ⟨U, hU, u0⟩ := hm.polynomial_rings_prop_of_mvpoly_poly_lem_412 q' h_step_hyp_59112.1
  have q0 := core_arithmetic_ne_zero_lem_678 polynomialRingsDef_1072 polynomial_rings_le_lem_1078
  have tot_deg_exists_of_mvpoly_poly_lem_8 : ∀ i, co M q i / co M q 𝒥.c₀ = ξ (inl (inl (inr (inl i)))) := fun i =>
    (matrix_linear_eq_lem_2482 polynomialRingsDef_1072 _ _).trans (congrFun e1 i)
  obtain ⟨y, hy⟩ := (artin_galois_eq_lem_8862 ξ hξ).2 _ (F.linear_recurrence_le_lem (co M) c₁ q') fun i => mem_algebraicClosure_iff.1
    ((chain (algebraicClosure ↥(𝒥.k₀ ⊔ Subfield.closure (Set.range ξ)) ℂ).toSubfield
      (algebraicClosure.isAlgClosure _ ℂ).isAlgClosed q (matrix_linear_mem_lem_1500 _ artin_galois_le_lem_2152.1) _ q0 fun i => by
        rw [tot_deg_exists_of_mvpoly_poly_lem_8]
        exact mem_algebraicClosure_iff.2 (artin_galois_prop_lem_440 (SetLike.le_def.1 le_sup_right
          (Subfield.subset_closure ⟨_, rfl⟩)))).2 c₁ i)
  have deriv_norm_eventually_lem := ((k.val_fld_2644 _ 𝒥.k₀ 𝒰 y 𝒥.card_le_of_mvpoly_poly_lem_20.1).2 _ (hy.comp inr)).1
  obtain ⟨a'', matrix_eq_lem_2602, matrix_linear_eq_lem_13958⟩ := artin_galois_eventually_lem_126 (𝒰 := 𝒰) (P := fun a => a ∈ absDef_574 g r)
    (Q := fun m a => co M a c₁ ≠ 0 ∧ F.linear_recurrence_le_lem (co M) c₁ a = y m) (by
      filter_upwards [deriv_norm_eventually_lem, ((MatrixLinearNs1980.polynomialRingsDef_42 c₁).eq (MatrixLinearNs1980.const (one_mem _)) (hy.comp inr)).1 (div_self h₁),
        ((MatrixLinearNs1980.sum_prod_mem_of_mvpoly_poly_lem U fun i => MatrixLinearNs1980.polynomialRingsDef_42 i).matrix_linear_ne_zero_of_matrix_lem_2 (hy.comp inr)).1 (Finset.prod_ne_zero_iff.2 fun i hi =>
          div_ne_zero (Finset.prod_ne_zero_iff.1 u0 i hi) h₁)] with m x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916
      exact tensor_liouville_exists_of_mvpoly_poly_lem hm hd core_arithmetic_le_lem_5742 ⟨U, hU, core_arithmetic_le_lem_5916⟩ fun e P core_arithmetic_le_lem_1694 y2 h_val_hyp_172 => x1 P (y2.mono h_eq_hyp_6208) (by
        change eval (F.linear_recurrence_le_lem (co M) c₁ q') P = 0
        rw [convex_measure_prop_of_zmod_lem_308, artin_galois_eq_zero_of_mvpoly_poly_lem_26 core_arithmetic_le_lem_1694, h_val_hyp_172 _ h_step_hyp_59112.1, mul_zero]))
  have ArtinGaloisNs1838 := ((pl a'' matrix_eq_lem_2602).2 val_fld_1400 D₁).1 q' h_step_hyp_59112.1 c₁ h₁ fun P o =>
    (hy.comp inr P (o.mono h_eq_hyp_6208)).trans (eventually_congr (matrix_linear_eq_lem_13958.mono fun m e => by simp only [e.2, Sum.elim_inr]))
  obtain ⟨-, 𝒬, CoreArithmeticNs1878, IsValProdExistsPred⟩ := pr r _ _ val_fld_1926 val_fld_1400 q q' s h_eq_hyp_4064 matrixLinearDef_1020 h_step_hyp_59112
  have rel : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ P ∈ 𝒬, eval (fun e => x m (inl (inl (inr (inl e.1)))) * y m e.2) P = 0 :=
    (eventually_all_finset 𝒬).2 fun P hP => by
      obtain ⟨o, e, he⟩ := CoreArithmeticNs1878 P hP
      refine ((MatrixLinearNs1980.ev (Over.mono o h_eq_hyp_6208) (e := fun v e => v (inl (inl (inl (inr (inl e.1))))) * v (inr e.2))
        fun _ => (MatrixLinearNs1980.polynomialRingsDef_42 _).mul (MatrixLinearNs1980.polynomialRingsDef_42 _)).convexMeasureDef_2 hy).1 ?_
      simp only [Sum.elim_inl, Sum.elim_inr, ← tot_deg_exists_of_mvpoly_poly_lem_8, F.linear_recurrence_le_lem]
      rw [tensor_liouville_eq_of_mvpoly_poly_lem_4 he, (IsValProdExistsPred q artin_galois_le_lem_2152.1 q' h_step_hyp_59112.1).2 ⟨1, one_mem _, 1, one_mem _, by rwa [core_arithmetic_eq_lem_248], by rwa [core_arithmetic_eq_lem_248],
        by rwa [core_arithmetic_eq_lem_248, core_arithmetic_eq_lem_248]⟩ P hP, mul_zero]
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun i => mvpoly_poly_deriv_ne_zero_lem_10 k.val_fld_5256 (K := F.AlgebraicNumbers) (x := fun i => ξ (inl (inl (inr (inl i)))))
    (y := F.linear_recurrence_le_lem (co M) c₁ q' i) fun E hE _ hx => (chain E hE q (matrix_linear_mem_lem_1500 _ artin_galois_le_lem_2152.1) _ q0 fun i => (tot_deg_exists_of_mvpoly_poly_lem_8 i).symm ▸ hx i).2 c₁ i
  have combinatorics_graph_eq_lem_5482 : ∀ i {P : MvPolynomial (Option (tensorLiouvilleDef_74 g r M)) ℂ}, Over F.AlgebraicNumbers P → MatrixLinearNs1980 𝒥.k₀
      fun v : ContainsSpecialLinear 𝒥 (z + Module.finrank ℚ 𝔲) ω ⊕ tensorLiouvilleDef_74 g r M → ℂ =>
        eval (fun o => o.elim (v (inr i)) fun j => v (inl (inl (inl (inr (inl j)))))) P := fun i P o =>
    MatrixLinearNs1980.ev (o.mono h_eq_hyp_6208) fun o => by cases o <;> exact MatrixLinearNs1980.polynomialRingsDef_42 _
  have h_eq_hyp_6448 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ i, y m i ∈ F.AlgebraicNumbers := by
    filter_upwards [subsetLogPrice, convexMeasureDef_152, lc, matrix_linear_eq_lem_13958, eventually_all.2 fun i => ((combinatorics_graph_eq_lem_5482 i (witt_subspace_eq_lem_336 i)).convexMeasureDef_2 hy).1 (core_arithmetic_exists_lem_182 i),
      eventually_all.2 fun i => ((combinatorics_graph_eq_lem_5482 i ((witt_subspace_eq_lem_336 i).mvpoly_poly_eq_of_computable_lem none)).matrix_linear_ne_zero_of_matrix_lem_2 hy).1 (matrix_linear_ne_zero_lem_334 i),
      eventually_all.2 fun i => eventually_all.2 fun j => ((MatrixLinearNs1980.core_arithmetic_prop_lem_8 Finset.univ fun a => (combinatorics_graph_eq_lem_5482 i ((witt_subspace_eq_lem_336 i).mvpoly_poly_eq_of_computable_lem (some a))).mul
        (MatrixLinearNs1980.polynomialRingsDef_42 (inl (inr (inl (j, inr (inl a))))))).convexMeasureDef_2 hy).1 (by
          have := matrix_linear_prop_lem_1058 _ _ (witt_subspace_eq_lem_336 i) (core_arithmetic_exists_lem_182 i) j
          rwa [show MatrixLinearRingNs4 j (F.linear_recurrence_le_lem (co M) c₁ q' i) = 0 from (c1 _).1 (h_step_hyp_61646 c₁ i) j, mul_zero, zero_add] at this)]
      with m h e x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306
    obtain ⟨AbelianHeightsNs490, CoreArithmeticNs782, d1, d2, -, -, -, -, h_eq_hyp_9174, h_step_hyp_39832⟩ := artin_galois_exists_lem_190 k h.tan h.inv
    have n0 := (𝒥.op _ h.mem).2.1
    have core_arithmetic_le_lem_1694 : y m c₁ = 1 := by rw [← x1.2]; exact div_self x1.1
    have sumDef_200 : y m ≠ 0 := fun e => one_ne_zero (core_arithmetic_le_lem_1694.symm.trans (congrFun e c₁))
    have core_arithmetic_lt_lem_398 : ∀ i, y m i ∈ CoreArithmeticNs782 := fun i => (d1 _).2 fun j => by
      have := h_step_hyp_39832 (y m i) _ (witt_subspace_eq_lem_336 i) (core_arithmetic_le_lem_5742 i) j
      have IsWittSubspaceLtPred50 := core_arithmetic_le_lem_306 i j
      simp only [Sum.elim_inl, Sum.elim_inr] at IsWittSubspaceLtPred50
      rw [IsWittSubspaceLtPred50, add_zero] at this
      exact (mul_eq_zero.1 this).resolve_left (core_arithmetic_le_lem_5916 i)
    have wittSubspaceDef_750 : ∀ i, IsAlgebraic (polynomialRingsDef_528 F.AlgebraicNumbers (co M (T m))) (y m i) := fun i =>
      matrix_linear_prop_of_mvpoly_poly_lem_424 k.val_fld_5256 (x := fun i => x m (inl (inl (inr (inl i))))) (fun j => by
        rw [congrFun e j]; exact matrix_linear_mem_lem_1694 _ _ _ _) ((witt_subspace_eq_lem_336 i).mono le_sup_left) (core_arithmetic_le_lem_5742 i) (core_arithmetic_le_lem_5916 i)
    obtain ⟨-, matrix_linear_le_lem_1950, val_fld_864, -⟩ := k.hRK _ _ F.AlgebraicNumbers _ _ (hm.ne _ (hT m)) sumDef_200
    have prop_fld_2136 := val_fld_864.1 fun c i => by rw [div_eq_mul_inv]; exact (wittSubspaceDef_750 i).mul (wittSubspaceDef_750 c).inv
    rw [e] at h_eq_hyp_9174
    have r1 := h_eq_hyp_9174.trans (matrix_linear_le_lem_2348 k.hRK CoreArithmeticNs782 n0)
    have r2 := ((k.hRK _ _ (polynomialRingsDef_528 F.AlgebraicNumbers (y m)) _ _ (hm.ne _ (hT m)) (hm.ne _ (hT m))).2.2.2 CoreArithmeticNs782
      (matrix_linear_ne_zero_lem_408 (artin_galois_le_lem_1376 CoreArithmeticNs782) fun c i => div_mem (core_arithmetic_lt_lem_398 i) (core_arithmetic_lt_lem_398 c))).1
    have matrix_linear_le_lem_238 := x0.2
    intro i
    simpa [core_arithmetic_le_lem_1694] using (artin_galois_iff_lem_814 (K := F.AlgebraicNumbers) k.hRK sumDef_200).1 (by omega) c₁ i
  have euclid_norm_eq_lem_8 : ∀ T', ConvexMeasureNs1540 val_fld_1926 T' → ArtinGaloisNs1668 𝔟 T' := fun T' h =>
    (((l.val_fld_3830 g r).2.2 T' h.1).2.2.2.1 𝔟 nb.2.1).2 ((h.matrix_linear_le_lem_1848 l).trans (s.le.2.2.1.trans s.le.2.1))
  obtain ⟨A, -, hA⟩ := artin_galois_eventually_lem_126 (𝒰 := 𝒰) (α := ArtinGaloisNs1088 (g + r) × ArtinGaloisNs1088 (g + r)) (P := fun _ => True)
    (Q := fun m A => D₁.core_arithmetic_eq_lem_236 F.AlgebraicNumbers A.2 = D₁.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (a'' m) ∧ D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers A.1 = D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (p m) ∧ A.2 ∈ submoduleAbsDef 𝔟 A.1 ∧
      ArtinGaloisNs1668 𝔟 A.1 ∧ ConvexMeasureNs1540 val_fld_1926 A.2 ∧ D₁.mvpolyPolyIdealDef_142 A.2 = 0 ∧ finrankDef_12 𝔟 q + D₁.mvpolyPolyIdealDef_142 q' + z ≤ finrankDef_12 (𝔟 ⊓ tensorLiouvilleDef_70 𝔲 A.1) A.1 + D.mvpolyPolyIdealDef_142 q) (by
      filter_upwards [subsetLogPrice, convexMeasureDef_152, lc, matrix_linear_eq_lem_13958, rel, h_eq_hyp_6448] with m h e x0 x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916
      obtain ⟨_, ⟨⟨δ, δ'⟩, ⟨core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩, rfl⟩, ⟨a, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩, h_eq_hyp_5448⟩ := h.min
        ((fun d : IsMultiplicativeSpectrumPoint (g + r) × IsMultiplicativeSpectrumPoint (g + r) => arithmeticAction d.1.1 '' submoduleAbsDef 𝔟 (arithmeticAction d.2.1 (a'' m))) ''
          {d | d.1 ∈ artin_galois_eq_lem_4852 g r M ∧ d.2 ∈ artin_galois_eq_lem_4852 g r M ∧ ConvexMeasureNs1540 val_fld_1926 (arithmeticAction d.2.1 (a'' m))}) ((Set.to_countable _).image _) (by
          rintro _ ⟨d, ⟨core_arithmetic_le_lem_1694, -, h_val_hyp_172⟩, rfl⟩
          obtain ⟨𝔩, h_step_hyp_18054⟩ := matrix_linear_exists_lem_996 G d.1 𝔟
          obtain ⟨matrix_linear_mem_lem_1776, -, matrix_linear_ne_zero_lem_38, -⟩ := (matrix_linear_dvd_lem_14 G l (tensor_liouville_eq_lem_816 l core_arithmetic_le_lem_1694) h_step_hyp_18054).2.2 _ h_val_hyp_172.1
          exact ⟨𝔩, _, matrix_linear_mem_lem_1776 (euclid_norm_eq_lem_8 _ h_val_hyp_172), matrix_linear_ne_zero_lem_38⟩) fun T' hT' n' hf => by
          obtain ⟨δ, core_arithmetic_le_lem_1694, δ', y2, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := (IsValProdExistsPred T' hT' _ (matrix_eq_lem_2602 m)).1 fun P hP => by
            obtain ⟨o, d, hd⟩ := CoreArithmeticNs1878 P hP
            have := hf _ (MatrixLinearNs1980.ev (Over.mono o h_eq_hyp_6208) (e := fun v e => v e.1 * y m e.2)
              fun e => (MatrixLinearNs1980.polynomialRingsDef_42 _).mul (MatrixLinearNs1980.const (h_eq_hyp_6208 (core_arithmetic_le_lem_5916 _)))) (by rw [← e]; exact core_arithmetic_le_lem_5742 P hP)
            rw [← x1.2] at this
            exact (mul_eq_zero.1 ((tensor_liouville_eq_of_mvpoly_poly_lem_4 hd _ _ _ _).symm.trans this)).resolve_left
              (pow_ne_zero _ (inv_ne_zero (mul_ne_zero n' x1.1)))
          refine ⟨_, ⟨(δ⁻¹, δ'), ⟨inv_mem core_arithmetic_le_lem_1694, y2, matrix_linear_ne_zero_lem_38⟩, rfl⟩, arithmeticAction δ.1 T', ⟨matrix_linear_mem_lem_1776.1, ?_⟩, matrix_linear_eq_lem_4446 G l (tensor_liouville_eq_lem_816 l core_arithmetic_le_lem_1694) hT'⟩
          simpa using neg_mem matrix_linear_mem_lem_616.2
      simp only at core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsWittSubspaceLtPred50 h_eventually_hyp_96 h_eq_hyp_5448
      obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := (l.val_fld_546 g r 𝔟 _ (euclid_norm_eq_lem_8 _ h_val_hyp_172)).2.1 a IsWittSubspaceLtPred50
      obtain ⟨𝔩, h_step_hyp_18054⟩ := matrix_linear_exists_lem_996 G δ 𝔟
      obtain ⟨matrix_linear_mem_lem_616, -, polynomialRingsDef_754, -⟩ := (matrix_linear_dvd_lem_14 G l (tensor_liouville_eq_lem_816 l core_arithmetic_le_lem_1694) h_step_hyp_18054).2.2 _ IsWittSubspaceLtPred50.1
      have h_step_hyp_15942 := ((matrix_linear_dvd_lem_14 G l (tensor_liouville_eq_lem_816 l core_arithmetic_le_lem_1694) (deriv_sum_eq_zero_lem_8 h_step_hyp_18054 (tensor_liouville_prop_lem_220 G l (tensor_liouville_eq_lem_816 l core_arithmetic_le_lem_1694) 𝔲 IsWittSubspaceLtPred50.1))).2.2 _ IsWittSubspaceLtPred50.1).2.2.2
      rw [h_eventually_hyp_96] at matrix_linear_mem_lem_616 polynomialRingsDef_754 h_step_hyp_15942
      have h_norm_hyp_106 := h_eq_hyp_5448 𝔩 (matrix_linear_mem_lem_616 matrix_linear_mem_lem_1776) (by rw [← matrix_linear_ne_zero_lem_38, polynomialRingsDef_754])
      have h_step_hyp_48712 : D₁.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (arithmeticAction δ'.1 (a'' m)) = D₁.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (a'' m) := artin_galois_eq_lem_7520 _ (D₁.combinatorics_graph_prop_lem_1018 G l y2 (matrix_eq_lem_2602 m))
      have h_eq_hyp_6650 : D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers (T m) = D.core_arithmetic_eq_lem_236 F.AlgebraicNumbers a := by rw [← h_eventually_hyp_96]; exact artin_galois_eq_lem_7520 _ (D.combinatorics_graph_prop_lem_1018 G l core_arithmetic_le_lem_1694 IsWittSubspaceLtPred50.1)
      have h_eq_hyp_4998 : D₁.mvpolyPolyIdealDef_142 (a'' m) = 0 := by
        rw [h_step_hyp_49436 _ D₁ _ (matrix_eq_lem_2602 m)]
        exact (artin_galois_iff_lem_814 k.hRK (D₁.matrix_linear_ne_zero_of_matrix_lem_2 (matrix_eq_lem_2602 m))).2 (matrix_linear_mem_lem_1638 D₁ x1.1 fun i => by
          have := core_arithmetic_le_lem_5916 i
          rw [← x1.2] at this
          exact this)
      refine ⟨(a, arithmeticAction δ'.1 (a'' m)), trivial, h_step_hyp_48712, h_eq_hyp_6650.symm.trans x0.1, matrix_linear_ne_zero_lem_38.symm ▸ matrix_linear_mem_lem_1500 _ h_val_hyp_172.1, matrix_linear_mem_lem_1776, h_val_hyp_172, ?_, ?_⟩
      · rw [← h_eq_hyp_4998]; unfold TensorLiouvilleNs16.mvpolyPolyIdealDef_142; simp only [h_step_hyp_48712]
      · simp only; omega)
  exact ⟨fun m => (A m).1, fun m => (A m).2, q', matrixLinearDef_1020, h_step_hyp_59112, ArtinGaloisNs1838.congr (hA.mono fun m y =>
    ⟨by rw [← y.1]; exact artin_galois_mem_lem_1320 _ _ y.2.2.2.2.1.1, by rw [y.1]; exact artin_galois_mem_lem_1320 _ _ (matrix_eq_lem_2602 m)⟩), hA.mono fun m y => y.2⟩
end OptimalSubvarieties
