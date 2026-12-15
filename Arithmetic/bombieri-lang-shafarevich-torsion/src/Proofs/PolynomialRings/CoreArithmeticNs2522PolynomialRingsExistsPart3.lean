import Proofs.PolynomialRings.CombinatoricsGraphNs334TripleProdExists28
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522CombinatoricsGraph1610

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights NumberField Module MvPolynomial

variable {g M k : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

open CombinatoricsGraphNs334 Filter Topology

private theorem polynomial_rings_exists_lem_268 {ι : Type} [Finite ι] {L : ℕ} (hL : L ≠ 0) (h₂ : Even L) {p : ι → V (Fin g)}
    (hp : ∀ x, CoreArithmeticNs22 L (p x) 0) : ∃ (S : Type) (_ : Fintype S) (δ : S → CombinatoricsGraphNs704 (Fin g)), (∀ s, (δ s).CoreArithmeticNs44) ∧
      ∀ γ : CombinatoricsGraphNs704 (Fin g), γ.CoreArithmeticNs44 → ∃ s, ∀ Ω, MatrixLinearNs1282 Ω → ∀ x, γ.absProdMatrixDef Ω (p x) none = (δ s).absProdMatrixDef Ω (p x) none := by
  let Φ (γ : CombinatoricsGraphNs704 (Fin g)) (x : ι) (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // MatrixLinearNs1282 Ω}) : ℂ := γ.absProdMatrixDef Ω (p x) none
  have fin : (Φ '' {γ | γ.CoreArithmeticNs44}).Finite := by
    refine (Set.Finite.pi' fun _ : ι => Set.finite_range
      fun (q : MatrixLinearNs1568 (Fin g) L × Polynomial.nthRootsFinset (4 * L) (1 : ℂ))
        (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // MatrixLinearNs1282 Ω}) => q.2 * mvpoly_poly_ideal_eq_zero_lem_10 Ω.1 (IsConvexMeasureExistsPred2 q.1) none).subset ?_
    rintro _ ⟨γ, -, rfl⟩ x
    obtain ⟨b, η, hη, h⟩ := γ.matrix_linear_exists_lem_158 core_arithmetic_eq_lem_21238 hL h₂ (hp x)
    exact ⟨(b, ⟨η, (Polynomial.mem_nthRootsFinset (by omega) 1).2 hη⟩), funext fun Ω => (h Ω Ω.2 none).symm⟩
  refine ⟨_, fin.fintype, fun s => s.2.choose, fun s => s.2.choose_spec.1, fun γ hγ => ⟨⟨Φ γ, γ, hγ, rfl⟩, ?_⟩⟩
  intro Ω h_step_hyp_61992 x
  exact (congrFun (congrFun (Exists.choose_spec (⟨γ, hγ, rfl⟩ : Φ γ ∈ Φ '' {γ | γ.CoreArithmeticNs44})).2 x) ⟨Ω, h_step_hyp_61992⟩).symm

private theorem CombinatoricsGraphNs704.CoreArithmeticNs3616.polynomial_rings_ne_zero_of_matrix_lem_6 {γ : CombinatoricsGraphNs704 (Fin g)} {W : Matrix (Fin g) (Fin g) ℂ} (h : γ.CoreArithmeticNs3616 Ω W)
    (hW : MatrixLinearNs1282 W) : ∃ c : ℂ, c ≠ 0 ∧ ∀ a, CoreArithmeticNs1748 Ω a = c * γ.absProdMatrixDef W a none := by
  obtain ⟨c, hc, h, -⟩ := h
  exact ⟨c, hc, fun a => by rw [h, CombinatoricsGraphNs704.absProdMatrixDef, (core_arithmetic_eq_lem_21238 g W hW _).1, mul_assoc]⟩

private theorem polynomial_rings_ne_zero_of_matrix_lem_2 {γ δ : CombinatoricsGraphNs704 (Fin g)} {W Z : Matrix (Fin g) (Fin g) ℂ} (h : γ.CoreArithmeticNs3616 Ω W)
    (hW : MatrixLinearNs1282 W) (h' : δ.CoreArithmeticNs3616 Ω Z) (IsConvexMeasureExistsPred82 : MatrixLinearNs1282 Z) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ a, γ.absProdMatrixDef W a none = c * δ.absProdMatrixDef Z a none := by
  obtain ⟨c, hc, e⟩ := h.polynomial_rings_ne_zero_of_matrix_lem_6 hW
  obtain ⟨d, hd, e'⟩ := h'.polynomial_rings_ne_zero_of_matrix_lem_6 IsConvexMeasureExistsPred82
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, fun a => by rw [mul_assoc, ← e', e, inv_mul_cancel_left₀ hc]⟩

private theorem CombinatoricsGraphNs704.norm_exists_lem_196 (γ : CombinatoricsGraphNs704 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) (b : MatrixLinearNs1568 (Fin g) M) :
    ∃ (a : MatrixLinearNs1568 (Fin g) M) (η : ℂ), ‖η‖ = 1 ∧ ∀ Ω, MatrixLinearNs1282 Ω → γ.absProdMatrixDef Ω (IsConvexMeasureExistsPred2 a) none = η * CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b) := by
  obtain ⟨a, ha⟩ := γ.core_arithmetic_prop_lem_3702 hM h₂ (matrix_linear_eq_lem_5776 hM dvd_rfl b)
  obtain ⟨η, hη, -, h⟩ := ha.norm_eq_lem_52 core_arithmetic_eq_lem_21238
  exact ⟨a, γ.phase (IsConvexMeasureExistsPred2 a) * η, by rw [norm_mul, γ.matrix_norm_ne_zero_lem, hη, one_mul], fun Ω h_step_hyp_61992 => by
    rw [CombinatoricsGraphNs704.absProdMatrixDef, h Ω h_step_hyp_61992, (core_arithmetic_eq_lem_21238 g Ω h_step_hyp_61992 _).1, mul_assoc]⟩

private theorem CombinatoricsGraphNs704.abs_exists_lem_350 (γ : CombinatoricsGraphNs704 (Fin g)) {L : ℕ} (hL : L ≠ 0) (h₂ : Even L) {a : V (Fin g)}
    (ha : CoreArithmeticNs22 L a 0) : ∃ B, CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef L ξ)} B fun ξ => γ.absProdMatrixDef (matrixSumDef L ξ) a none := by
  obtain ⟨b, η, hη, h⟩ := γ.matrix_linear_exists_lem_158 core_arithmetic_eq_lem_21238 hL h₂ ha
  refine ⟨_, ((combinatorics_graph_eq_lem_328 g L b none).combinatorics_graph_eq_lem_8 (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * L, by omega, hη⟩)).congr
    fun ξ hξ => ?_⟩
  rw [h _ hξ, Option.elim, one_mul]

private theorem CombinatoricsGraphNs704.polynomial_rings_exists_lem_32 (γ : CombinatoricsGraphNs704 (Fin g)) {χ : MatrixLinearNs1568 (Fin g) 2 → MatrixLinearNs1568 (Fin g) M} (hχ : PolynomialRingsNs452 χ) :
    ∃ c, CoreArithmeticNs22 2 (γ.map (IsConvexMeasureExistsPred2 (χ c))) (core_arithmetic_eq_lem_118 4 (1, 0)) := by
  obtain ⟨c, hc⟩ := hχ (γ.map.symm (core_arithmetic_eq_lem_118 4 (1, 0))) <| (γ.prop_fld_1958 _ _ _).1 <| by
    rw [Equiv.apply_symm_apply]
    exact (core_arithmetic_iff_lem_168.2 ⟨_, rfl⟩).trans (γ.map_zero.polynomial_rings_eq_lem_88 four_ne_zero (by norm_num)).symm
  exact ⟨c, by simpa only [Equiv.apply_symm_apply] using (γ.prop_fld_1958 _ _ _).2 hc⟩

theorem matrix_abs_eq_lem_10 (hL : coreArithmeticDef_1530 g ≤ M) (h₄ : 4 ∣ M) (hk : k ≠ 0) (r : MatrixLinearNs1568 (Fin g) (M * k)) :
    PolynomialRingsNs454 {d : Matrix (Fin g) (Fin g) ℂ × ℂˣ | MatrixLinearNs1282 d.1} (fun d a => d.2 * matrixMatrixDef_44 M d.1 a)
      fun d => d.2 * matrixMatrixDef_44 (M * k) d.1 r := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  have convexMeasureDef_642 : M * k ≠ 0 := mul_ne_zero hM hk
  have l₂ : Even (M * k) := h₂.mul_right k
  have p₁ (a : MatrixLinearNs1568 (Fin g) M) : CoreArithmeticNs22 (M * k) (IsConvexMeasureExistsPred2 a) 0 := matrix_linear_eq_lem_5776 convexMeasureDef_642 (dvd_mul_right M k) a
  have p₂ (b : MatrixLinearNs1568 (Fin g) (M * k)) : CoreArithmeticNs22 (M * k) (IsConvexMeasureExistsPred2 b) 0 := matrix_linear_eq_lem_5776 convexMeasureDef_642 dvd_rfl b
  obtain ⟨S, _, δ, mod, all⟩ := polynomial_rings_exists_lem_268 (p := Sum.elim IsConvexMeasureExistsPred2 IsConvexMeasureExistsPred2) convexMeasureDef_642 l₂ (Sum.rec p₁ p₂)
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (g + 1).factorial := ⟨_, rfl⟩
  have MatrixLinearNs1918 : R ≠ 0 := by rw [hR]; positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs10 Ω → MatrixLinearNs242 (2 / R) Ω := hR ▸ (matrix_abs_prop_lem g).val_fld_1818
  let X : AbelianHeightsNs104 (Sym2 (Fin g)) (MatrixLinearNs1568 (Fin g) M) (MatrixLinearNs1568 (Fin g) (M * k)) S 1 :=
    { domain := {ξ | MatrixLinearNs1282 (matrixSumDef (M * k) ξ)}
      reduced := {ξ | CombinatoricsGraphNs10 (matrixSumDef (M * k) ξ)}
      null := fun s ξ a => (δ s).absProdMatrixDef (matrixSumDef (M * k) ξ) (IsConvexMeasureExistsPred2 a) none
      form := fun s ξ b => (δ s).absProdMatrixDef (matrixSumDef (M * k) ξ) (IsConvexMeasureExistsPred2 b) none
      size := fun ξ => matrixSumMatrixDef_2 (matrixSumDef (M * k) ξ)
      isOpen := cont_abs_eq_lem_4
      isPreconnected := convex_abs_eq_lem_2
      val_fld_4358 := fun ξ hξ => CombinatoricsGraphNs10.absDef_314 hξ
      abelian_heights_mem_lem_42 := fun ξ hξ t ht => matrix_linear_le_lem_154 hξ ht
      abs_exists_lem_484 := fun s a => (δ s).abs_exists_lem_350 convexMeasureDef_642 l₂ (p₁ a)
      card_abs_exists_lem_10 := fun s b => (δ s).abs_exists_lem_350 convexMeasureDef_642 l₂ (p₂ b)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := (mod s').1 Ω h₁
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 convexMeasureDef_642 k₁.1
        obtain ⟨c, hc, e⟩ := polynomial_rings_ne_zero_of_matrix_lem_2 h₃ hξ k₃ k₁
        exact ⟨val_fld_48, k₁, c, hc, funext fun a => e _, funext fun b => by rw [pow_one]; exact e _⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem h₁
        obtain ⟨γ, k₃, k₄⟩ := abs_eq_lem_796 g Ω W h₁ k₂
        obtain ⟨t, ht⟩ := all γ k₃
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 convexMeasureDef_642 k₁.symm
        obtain ⟨c, hc, e⟩ := polynomial_rings_ne_zero_of_matrix_lem_2 h₃ hξ k₄ k₁.absDef_314
        refine ⟨t, val_fld_48, k₁, c, hc, funext fun a => (e _).trans (congrArg (c * ·) (ht _ k₁.absDef_314 (.inl a))),
          funext fun b => ?_⟩
        rw [pow_one]
        exact (e _).trans (congrArg (c * ·) (ht _ k₁.absDef_314 (.inr b)))
      upper := by
        refine ⟨(M * k) ^ 2 * (2 * g + 2) * R, (10 * R) ^ (g + 1), {ξ | MatrixLinearNs242 (1 / R) (matrixSumDef (M * k) ξ)},
          fun ξ hξ x => le_trans ?_ (im _ hξ x), fun ξ hξ => MatrixLinearNs242.sumDef_8 (by positivity) hξ,
          fun ξ hξ B hB t ht => (im _ hξ).shift MatrixLinearNs1918 hB ht, fun s ξ hξ => ?_⟩
        · exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        have IsMvpolyPolyCardExistsPred10 (a) : ‖(δ s).absProdMatrixDef (matrixSumDef (M * k) ξ) a none‖ ≤ (10 * R) ^ (g + 1) := by
          rw [CombinatoricsGraphNs704.absProdMatrixDef, norm_mul, (δ s).matrix_norm_ne_zero_lem, one_mul]
          exact core_arithmetic_le_lem_2936 g R _ MatrixLinearNs1918 hξ _ _
        exact ⟨fun a => IsMvpolyPolyCardExistsPred10 _, fun b => IsMvpolyPolyCardExistsPred10 _⟩
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := CombinatoricsGraphNs10.norm_exists_lem_194 hξ hL
        obtain ⟨a, η, hη, e⟩ := (δ s).norm_exists_lem_196 hM h₂ b
        exact ⟨a, by rwa [e _ (CombinatoricsGraphNs10.absDef_314 hξ), norm_mul, hη, one_mul]⟩
      compact := fun t => ⟨_, compact_abs_mem_of_matrix_lem convexMeasureDef_642 (compact_abs_le_lem_2 g t), fun ξ hξ => hξ.1.absDef_314,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      prop_fld_526 := fun s ξ hξ u v hd => by
        refine matrix_linear_ne_zero_lem_468 convexMeasureDef_642 (CombinatoricsGraphNs10.combinatorics_graph_eq_zero_of_has_deriv_lem_2 hξ hL (matrix_linear_eq_lem_8514 v) (c := u) fun b => ?_)
        obtain ⟨a, η, hη, e⟩ := (δ s).norm_exists_lem_196 hM h₂ b
        have val_fld_3528 : η ≠ 0 := norm_ne_zero_iff.1 (hη.trans_ne one_ne_zero)
        have line : ContinuousAt (fun t : ℂ => ξ + t • v) 0 := by fun_prop
        have sum_ne_zero_of_abs_lem : ∀ᶠ t : ℂ in 𝓝 0, MatrixLinearNs1282 (matrixSumDef (M * k) (ξ + t • v)) :=
          line.eventually (cont_abs_eq_lem_4.mem_nhds (by simpa using CombinatoricsGraphNs10.absDef_314 hξ))
        have k := (hd a).const_mul η⁻¹
        rw [e _ (CombinatoricsGraphNs10.absDef_314 hξ), mul_left_comm u, inv_mul_cancel_left₀ val_fld_3528] at k
        refine k.congr_of_eventuallyEq (sum_ne_zero_of_abs_lem.mono fun t ht => ?_)
        simp only [e _ ht, inv_mul_cancel_left₀ val_fld_3528, ← matrix_lt_lem_158] }
  by_cases h_step_hyp_61992 : ∃ Ω : Matrix (Fin g) (Fin g) ℂ, MatrixLinearNs1282 Ω
  swap
  · exact ⟨1, Polynomial.monic_one, fun d hd => (h_step_hyp_61992 ⟨_, hd⟩).elim⟩
  obtain ⟨Ω, h_step_hyp_61992⟩ := h_step_hyp_61992
  obtain ⟨γ, hγ, -⟩ := abs_eq_lem_796 g Ω Ω h_step_hyp_61992 .refl
  obtain ⟨s, -⟩ := all γ hγ
  have back (Ω) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) : ∃ ξ, MatrixLinearNs1282 (matrixSumDef (M * k) ξ) ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ a, CoreArithmeticNs1748 Ω a = c * (δ s).absProdMatrixDef (matrixSumDef (M * k) ξ) a none := by
    obtain ⟨W, hW, h⟩ := (mod s).1 Ω h_step_hyp_61992
    obtain ⟨ξ, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 convexMeasureDef_642 hW.1
    exact ⟨ξ, hW, h.polynomial_rings_ne_zero_of_matrix_lem_6 hW⟩
  obtain ⟨χ, hχ, prop_fld_28⟩ := core_arithmetic_ne_zero_lem_420 core_arithmetic_eq_lem_21238 core_arithmetic_eq_lem_9618 hM h₄ h_step_hyp_61992
  have decay : X.IsExpNormExistsPred4 χ (Real.pi / (32 * (g + 1).factorial)) := by
    refine ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩
    obtain ⟨c, hc⟩ := (δ t).polynomial_rings_exists_lem_32 hχ
    refine ⟨c, le_trans (le_of_eq ?_) (CombinatoricsGraphNs10.exp_norm_le_lem_34 hξ hc)⟩
    change ‖(δ t).absProdMatrixDef _ _ none‖ = _
    rw [CombinatoricsGraphNs704.absProdMatrixDef, norm_mul, (δ t).matrix_norm_ne_zero_lem, one_mul, (core_arithmetic_eq_lem_21238 g _ (CombinatoricsGraphNs10.absDef_314 hξ) _).1]
  refine (X.polynomial_rings_eq_of_card_norm_lem one_ne_zero decay (by positivity) s ?_ r).transfer MvPolynomial.X fun d hd => ?_
  · obtain ⟨ξ, hξ, c, -, e⟩ := back Ω h_step_hyp_61992
    exact ⟨ξ, hξ, fun a => right_ne_zero_of_mul (e _ ▸ prop_fld_28 a)⟩
  · obtain ⟨ξ, hξ, c, hc, e⟩ := back d.1 hd
    refine ⟨(ξ, d.2 * Units.mk0 c hc), hξ, ?_, fun a => ?_⟩
    · simp only [X, matrixMatrixDef_44, e, pow_one, Units.val_mul, Units.val_mk0, mul_assoc]
    · simp only [X, matrixMatrixDef_44, e, aeval_X, Units.val_mul, Units.val_mk0, mul_assoc]

end CoreArithmeticNs2522
