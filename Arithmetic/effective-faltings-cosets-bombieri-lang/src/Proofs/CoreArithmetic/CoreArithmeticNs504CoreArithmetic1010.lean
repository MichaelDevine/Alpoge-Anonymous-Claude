module
public import Proofs.CoreArithmetic.CoreArithmeticNs504CoreArithmeticExists
public import Proofs.CoreArithmetic.CoreArithmeticNs504ProdLe92
public import Proofs.PolynomialRings.CoreArithmeticNs504CoeffLeMvpoly
public import Proofs.MatrixLinear.CoreArithmeticNs504MatrixLinear276
public import Proofs.CoreArithmetic.CoreArithmeticNs504CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs504CoreArithmeticLog

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs504
open NumberField Module TopologicalSpace Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs

private theorem core_arithmetic_prop_lem_1010 {τ R : Type} [CommRing R] {g g' : ℕ} {y : τ → R} {x : R} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem log_exists_lem_42 {ι : Type} [Fintype ι] (b : ι → ℕ) (n : ℕ) : ∃ g, n ≤ g ∧ ∀ i, b i ≤ g :=
  ⟨n + Finset.univ.sup b, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (by omega)⟩

private theorem log_exp_le_lem_26 (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F) {N₁ N₂ : ℕ+}
    (h : N₁ ∣ N₂) : Real.log (w.bound N₁) ≤ Real.log (w.bound N₂) := by
  obtain ⟨c, rfl⟩ := h
  have h₁ := (hL F).2.1 w N₁ c
  have h₂ := ((hL F).2.1 w c N₁).1
  rw [h₁.2.1]
  exact Real.log_le_log (by linarith [h₁.1]) (le_mul_of_one_le_right (by linarith [h₁.1]) h₂)

private theorem core_arithmetic_prop_lem_2066 {k : Type} [Field k] {V : SchemesCurvesPointsNs k} {D : V.SchemesCurvesNs8} {U : V.X.affineOpens}
    {f : V.K} (hf : D.IsSchemesCurvesMemPred18 U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.supp_eventually_lem) : IsUnitAt x f := by
  have hu : IsUnitAt x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.schemes_curves_ne_zero_lem_142 x)] at h

private theorem log_supp_eq_lem_2 (hL : WittSubspaceNs188) {k : Type} [Field k] {V : SchemesCurvesPointsNs k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, IsUnitAt P.pt (f i))
    (c : Place F → Fin (q + 1)) : (fun w : Place F => -Real.log (w.norm (P.value_2 (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i => ((hL F).2.2.1 _ ((P.schemes_curves_iff_lem_154).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ => hw ?_⟩
  simp [h₁]

theorem witt_subspace_exists_lem_6 (hL : WittSubspaceNs188) (h_le_hyp_8720 : PolynomialRingsStruct268) (val_fld_6034 : PolynomialRingsStruct338) (h_step_hyp_15350 : AbelianHeightsStruct226)
    (h_step_hyp_62882 : SchemesCurvesNs884) (formHeight : InjStruct16) (h_step_hyp_8452 : PolynomialRingsStruct262) (h_step_hyp_36902 : LogAbsStruct2)
    (h_step_hyp_30178 : SchemesCurvesNs120) {G₀ : ℕ → ℕ} (h_step_hyp_24266 : IsCoreArithmeticLePred46 G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (hAB : IsCoreArithmeticLePred134 e err) (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (K A : V.SchemesCurvesNs8) (p : ℕ)
    (D : Fin p → V.SchemesCurvesNs8) (hK : K.WittSubspaceNs614) (hA : A.MatrixLinearNs2662) (hD : ∀ i, (D i).IsClosedExistsPred2) (ε : ℝ)
    (hε : 0 < ε) : ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (h_step_hyp_62784 abelianHeightsDef_64 : V.SchemesCurvesNs790) (discrLogAbsDef_6 : Fin p → V.SchemesCurvesNs790), K.IsLogAbsExistsPred14 h_step_hyp_62784 → A.IsLogAbsExistsPred14 abelianHeightsDef_64 →
        (∀ i, (D i).IsLogAbsExistsPred14 (discrLogAbsDef_6 i)) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
          (P : V.CoreArithmeticNs62 F), P.pt ∉ Z → e g (finrank ℚ F) ∈ E → ∀ (T : Finset (Place F)) (j : T → Fin p),
            h_step_hyp_62784.height_2 P + (∑ w : T, (discrLogAbsDef_6 (j w) F P w - w.1.logNorm)) / finrank k F ≤
              err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * abelianHeightsDef_64.height_2 P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := val_fld_6034 k V A hA
  let h_step_hyp_51750 : Option (Option (Fin p)) → V.SchemesCurvesNs8 := fun o => o.elim K fun o' => o'.elim A D
  obtain ⟨q, s, 𝒜, coeff_ne_zero_of_val_lem, heq⟩ := h_le_hyp_8720 k V (Option (Option (Fin p))) h_step_hyp_51750
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := matrix_linear_prop_lem_276 h_step_hyp_62882 h_step_hyp_15350 formHeight K hK 𝒜.τ 𝒜.independent
  choose sz log_height_finrank_log_le_lem_8 using (h_step_hyp_15350 k V 𝒜.τ 𝒜.independent).1
  obtain ⟨g, hg₀, hgb⟩ := log_exists_lem_42
    (Sum.elim (fun x : Fin (q + 1) × Fin s => sz (𝒜.t x.1 x.2))
      (Sum.elim (fun x : Option (Option (Fin p)) × Fin (q + 1) => sz (f x.1 x.2)) fun l : Fin (V.dim + 1) =>
        sz (σ l))) (q + s + m + sz φ + ⌈1 / ε⌉₊)
  have h_step_hyp_17684 : 𝒜.PolynomialRingsNs10 g := ⟨by omega, fun i j => core_arithmetic_prop_lem_1010 (hgb (.inl (i, j))) (log_height_finrank_log_le_lem_8 _)⟩
  have h_surj_hyp_32 : AlgOfSize g 𝒜.τ φ := core_arithmetic_prop_lem_1010 (by omega) (log_height_finrank_log_le_lem_8 φ)
  have matrix_eq_lem_1888 : ∀ o i, AlgOfSize g 𝒜.τ (f o i) := fun o i => core_arithmetic_prop_lem_1010 (hgb (.inr (.inl (o, i)))) (log_height_finrank_log_le_lem_8 _)
  have h_ne_zero_hyp_1246 : ∀ l, AlgOfSize g 𝒜.τ (σ l) := fun l => core_arithmetic_prop_lem_1010 (hgb (.inr (.inr l))) (log_height_finrank_log_le_lem_8 _)
  have ideal_iff_lem_88 : m ≤ g := by omega
  have h_step_hyp_19706 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  refine ⟨g, fun E => ?_⟩
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_eq_hyp_3170⟩ := polynomial_rings_ne_lem_18 h_step_hyp_30178 𝒜 coeff_ne_zero_of_val_lem (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) h_step_hyp_51750
  refine ⟨Z, IsConvexMeasureExistsPred82, fun h_step_hyp_62784 abelianHeightsDef_64 discrLogAbsDef_6 h_eq_hyp_1922 h_step_hyp_25724 h_le_hyp_15032 => ?_⟩
  let N : ℕ+ := factorial_2 (G₀ g)
  obtain ⟨DerivStruct22, val_fld_532⟩ := LogAbsStruct4 hL h_step_hyp_36902 𝒜 K h_step_hyp_62784 (f none) h_eq_hyp_1922 (hf none) N
  obtain ⟨CombinatoricsGraphGenNs, h_mem_hyp_2742⟩ := LogAbsStruct4 hL h_step_hyp_36902 𝒜 A abelianHeightsDef_64 (f (some none)) h_step_hyp_25724 (hf (some none)) N
  choose WittSubspaceNs386 h_eq_hyp_3928 using fun i => LogAbsStruct4 hL h_step_hyp_36902 𝒜 (D i) (discrLogAbsDef_6 i) (f (some (some i))) (h_le_hyp_15032 i)
    (hf (some (some i))) N
  obtain ⟨N'', h_ne_zero_hyp_1820⟩ := CoreArithmeticStruct92 hL h_step_hyp_8452 𝒜 A (f (some none)) (hf (some none)) m (σ 0) (hσ.2.2.1 0) N
  let CombinatoricsGraphNs734 : ℕ+ := DerivStruct22 * CombinatoricsGraphGenNs * ∏ i, WittSubspaceNs386 i
  have h_det_mem_hyp : DerivStruct22 ∣ CombinatoricsGraphNs734 := dvd_mul_of_dvd_left (dvd_mul_right DerivStruct22 CombinatoricsGraphGenNs) _
  have h_sum_le_hyp_20 : CombinatoricsGraphGenNs ∣ CombinatoricsGraphNs734 := dvd_mul_of_dvd_left (dvd_mul_left CombinatoricsGraphGenNs DerivStruct22) _
  have h_le_hyp_12744 : ∀ i, WittSubspaceNs386 i ∣ CombinatoricsGraphNs734 := fun i => dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (CombinatoricsGraphNs734 : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P h_le_hyp_2190 hE T j => ?_⟩
  obtain ⟨core_arithmetic_eq_lem_7230, hunit, hsupp, h_not_hyp_4⟩ := h_eq_hyp_3170 F P h_le_hyp_2190
  have h_eq_hyp_7024 := (h_step_hyp_24266 g k V q s 𝒜 h_step_hyp_17684 F P core_arithmetic_eq_lem_7230).resolve_left
    (h_not_hyp_4 _ (Finset.mem_insert_self _ _))
  choose c hc using fun w => core_arithmetic_exists_lem_534 𝒜 P ⟨0, core_arithmetic_eq_lem_7230 0⟩ w
  have h_step_hyp_46074 : ∀ (w : Place F) j, w.norm (P.value_2 (𝒜.t (c w) j)) ≤ w.bound N := fun w => h_eq_hyp_7024 w (c w) (hc w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f none) (f (some none)) m σ h_step_hyp_17684 hφ h_surj_hyp_32
    (fun i => ⟨hf none i, matrix_eq_lem_1888 none i⟩) hσ ideal_iff_lem_88 h_ne_zero_hyp_1246 (fun i => ⟨hf (some none) i, matrix_eq_lem_1888 (some none) i⟩) F P core_arithmetic_eq_lem_7230).resolve_left
    (h_not_hyp_4 _ (Finset.mem_insert_of_mem hE))) c T (fun w => D (j w)) (fun w => f (some (some (j w))) (c w)) hc
    (fun w => ⟨hD (j w), hf (some (some (j w))) (c w), matrix_eq_lem_1888 _ _⟩)
  obtain ⟨h_le_hyp_13528, h_norm_hyp_30⟩ : ∃ u : Place F → ℝ, ∀ w (h : w ∈ T), u w = discrLogAbsDef_6 (j ⟨w, h⟩) F P w :=
    ⟨fun w => if h : w ∈ T then discrLogAbsDef_6 (j ⟨w, h⟩) F P w else 0, fun w h => by simp [h]⟩
  obtain ⟨artinGaloisDef_540, h_prime_spectrum_val_lt_hyp⟩ : ∃ u : Place F → ℝ, ∀ w (h : w ∈ T),
      u w = -Real.log (w.norm (P.value_2 (f (some (some (j ⟨w, h⟩))) (c w)))) :=
    ⟨fun w => if h : w ∈ T then -Real.log (w.norm (P.value_2 (f (some (some (j ⟨w, h⟩))) (c w)))) else 0,
      fun w h => by simp [h]⟩
  have h_sum_hyp_326 : ∑ w : T, (discrLogAbsDef_6 (j w) F P w - w.1.logNorm) = ∑ w ∈ T, (h_le_hyp_13528 w - w.logNorm) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [h_norm_hyp_30 w w.2]
  have h_sum_hyp_160 : ∑ w : T, (-Real.log (w.1.norm (P.value_2 (f (some (some (j w))) (c w)))) - w.1.logNorm) =
      ∑ w ∈ T, (artinGaloisDef_540 w - w.logNorm) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ => by rw [h_prime_spectrum_val_lt_hyp w w.2]
  have h_le_hyp_9416 : ∀ w : Place F, |h_step_hyp_62784 F P w - -Real.log (w.norm (P.value_2 (f none (c w))))| ≤ Real.log (w.bound CombinatoricsGraphNs734) :=
    fun w => by
      rw [sub_neg_eq_add]
      exact (val_fld_532 F P w (c w) (hc w).1 (hsupp none) (h_step_hyp_46074 w)).trans (log_exp_le_lem_26 hL w h_det_mem_hyp)
  have h_log_hyp_526 : ∀ w : Place F, |abelianHeightsDef_64 F P w - -Real.log (w.norm (P.value_2 (f (some none) (c w))))| ≤
      Real.log (w.bound CombinatoricsGraphNs734) := fun w => by
    rw [sub_neg_eq_add]
    exact (h_mem_hyp_2742 F P w (c w) (hc w).1 (hsupp (some none)) (h_step_hyp_46074 w)).trans (log_exp_le_lem_26 hL w h_sum_le_hyp_20)
  have h_step_hyp_52604 : ∀ w ∈ T, h_le_hyp_13528 w ≤ artinGaloisDef_540 w + Real.log (w.bound CombinatoricsGraphNs734) := fun w hw => by
    rw [h_norm_hyp_30 w hw, h_prime_spectrum_val_lt_hyp w hw]
    have h₁ := (le_abs_self _).trans
      (h_eq_hyp_3928 (j ⟨w, hw⟩) F P w (c w) (hc w).1 (hsupp (some (some (j ⟨w, hw⟩)))) (h_step_hyp_46074 w))
    have h₂ := log_exp_le_lem_26 hL w (h_le_hyp_12744 (j ⟨w, hw⟩))
    linarith
  have hfK := log_supp_eq_lem_2 hL P (f none)
    (fun i => core_arithmetic_prop_lem_2066 (hf none i) (core_arithmetic_eq_lem_7230 i) (hsupp none)) c
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_ne_zero_hyp_1820 F P c (fun w => (hc w).1) (hsupp (some none)) (hunit _ (Finset.mem_singleton_self _)) h_step_hyp_46074
  have hest := core_arithmetic_prop_of_log_supp_lem hL CombinatoricsGraphNs734 N'' (fun w => h_step_hyp_62784 F P w) (fun w => abelianHeightsDef_64 F P w)
    (fun w => -Real.log (w.norm (P.value_2 (f none (c w)))))
    (fun w => -Real.log (w.norm (P.value_2 (f (some none) (c w))))) h_le_hyp_13528 artinGaloisDef_540 T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 h_step_hyp_19706 hfK polynomial_rings_le_of_mvpoly_poly_lem_152.1 h_le_hyp_9416 h_log_hyp_526 h_step_hyp_52604
    (by rw [← h_sum_hyp_160]; exact hineq) polynomial_rings_le_of_mvpoly_poly_lem_152.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have IsPolyCoeffNatDegLePred6 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [h_sum_hyp_326] at ⊢
  unfold SchemesCurvesNs790.height_2
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [IsPolyCoeffNatDegLePred6] at hest
  linarith [hest]

end Arithmetic2.CompleteVarieties.CoreArithmeticNs504
