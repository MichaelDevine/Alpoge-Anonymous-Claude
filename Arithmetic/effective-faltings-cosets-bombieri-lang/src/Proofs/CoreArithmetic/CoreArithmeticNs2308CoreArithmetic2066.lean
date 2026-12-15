module
public import Proofs.PolynomialRings.CoreArithmeticNs2308ArtinGalois3028
public import Proofs.CoreArithmetic.CoreArithmeticNs504CoreArithmeticExists
public import Proofs.CoreArithmetic.CoreArithmeticNs504ProdLe92
public import Proofs.PolynomialRings.CoreArithmeticNs504CoeffLeMvpoly
public import Proofs.MatrixLinear.CoreArithmeticNs504MatrixLinear276
public import Proofs.CoreArithmetic.CoreArithmeticNs504CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs504CoreArithmeticLog

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.CoreArithmeticNs2308
open NumberField Module TopologicalSpace Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties SchemesCurvesPointsNs
open Arithmetic2.CompleteVarieties.CoreArithmeticNs504 (polynomial_rings_ne_lem_18 CoreArithmeticStruct92 core_arithmetic_prop_of_log_supp_lem core_arithmetic_exists_lem_534 matrix_linear_prop_lem_276)

theorem core_arithmetic_prop_lem_2066 {k : Type} [Field k] {V : SchemesCurvesPointsNs k} {D : V.SchemesCurvesNs8} {U : V.X.affineOpens}
    {f : V.K} (hf : D.IsSchemesCurvesMemPred18 U f) {x : V.X} (hx : x ∈ U.1) (hs : x ∉ D.supp_eventually_lem) : IsUnitAt x f := by
  have hu : IsUnitAt x (D.eqn x) := by
    by_contra h
    exact hs h
  have h := (hf x hx).mul hu
  rwa [div_mul_cancel₀ _ (D.schemes_curves_ne_zero_lem_142 x)] at h

theorem log_supp_eq_lem_2 (hL : WittSubspaceNs188) {k : Type} [Field k] {V : SchemesCurvesPointsNs k} {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F) {q : ℕ} (f : Fin (q + 1) → V.K) (hf : ∀ i, IsUnitAt P.pt (f i))
    (c : Place F → Fin (q + 1)) : (fun w : Place F ↦ -Real.log (w.norm (P.value_2 (f (c w))))).support.Finite := by
  refine (Set.finite_iUnion fun i ↦ ((hL F).2.2.1 _ ((P.schemes_curves_iff_lem_154).2 (hf i))).1).subset ?_
  intro w hw
  refine Set.mem_iUnion.2 ⟨c w, fun h₁ ↦ hw ?_⟩
  simp [h₁]

theorem witt_subspace_exists_lem_6 (hL : WittSubspaceNs188) (h_le_hyp_8720 : PolynomialRingsStruct268) (val_fld_6034 : PolynomialRingsStruct338) (h_step_hyp_15350 : AbelianHeightsStruct226)
    (h_step_hyp_62882 : SchemesCurvesNs884) (formHeight : InjStruct16) (h_step_hyp_8452 : PolynomialRingsStruct262) (h_step_hyp_36902 : CompleteVarieties.LogAbsStruct2)
    (h_step_hyp_30178 : SchemesCurvesNs120) (h_step_hyp_20206 : SchemesCurvesNs508) (h_step_hyp_894 : CoreArithmeticNs2554.LogAbsStruct2) {G₀ : ℕ → ℕ}
    (h_step_hyp_24266 : IsCoreArithmeticLePred46 G₀) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (hAB : CoreArithmeticNs2554.IsCoreArithmeticLePred134 e err)
    (k : Type) [Field k] [NumberField k] (V : SchemesCurvesPointsNs k) (K A : V.SchemesCurvesNs8) (p : ℕ)
    (Y W : Fin p → V.X.IdealSheafData) (c : Fin p → ℚ≥0) (hK : K.WittSubspaceNs614) (hA : A.MatrixLinearNs2662)
    (hYW : ∀ i, IsIdealValProdExistsPred (Y i) (c i) (W i)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℕ, ∀ E : Finset ℕ, ∃ Z : Closeds V.X, Z ≠ ⊤ ∧
      ∀ (h_step_hyp_62784 abelianHeightsDef_64 : V.SchemesCurvesNs790) (val_fld_2586 ideal_mem_lem_64 : Fin p → V.SchemesCurvesNs790), K.IsLogAbsExistsPred14 h_step_hyp_62784 → A.IsLogAbsExistsPred14 abelianHeightsDef_64 →
        (∀ i, IsLogAbsExistsPred14 (Y i) (val_fld_2586 i)) → (∀ i, IsLogAbsExistsPred14 (W i) (ideal_mem_lem_64 i)) → ∃ C : ℝ,
          ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.CoreArithmeticNs62 F), P.pt ∉ Z →
            e g (finrank ℚ F) ∈ E → ∀ (T : Finset (Place F)) (j : T → Fin p),
              h_step_hyp_62784.height_2 P + (∑ w : T, ((c (j w) : ℝ) * val_fld_2586 (j w) F P w - ideal_mem_lem_64 (j w) F P w - w.1.logNorm)) /
                  finrank k F ≤
                err g (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank k F + ε * abelianHeightsDef_64.height_2 P + C := by
  classical
  obtain ⟨m, σ, hσ⟩ := val_fld_6034 k V A hA
  let h_step_hyp_51750 : Bool → V.SchemesCurvesNs8 := fun b ↦ cond b A K
  obtain ⟨q, s, 𝒜, coeff_ne_zero_of_val_lem, heq⟩ := h_le_hyp_8720 k V Bool h_step_hyp_51750
  choose f hf using heq
  obtain ⟨φ, hφ⟩ := matrix_linear_prop_lem_276 h_step_hyp_62882 h_step_hyp_15350 formHeight K hK 𝒜.τ 𝒜.independent
  choose sz log_height_finrank_log_le_lem_8 using (h_step_hyp_15350 k V 𝒜.τ 𝒜.independent).1
  let I : Fin p ⊕ Fin p → V.X.IdealSheafData := Sum.elim Y W
  choose artinGaloisDef_232 hI hI0 h_step_hyp_18044 using fun o ↦ core_arithmetic_mem_lem_502 h_step_hyp_20206 𝒜 (I o)
  obtain ⟨n₀, hn₀⟩ := abelian_heights_exists_lem_134 artinGaloisDef_232
  obtain ⟨g₁, hg₁⟩ := abelian_heights_exists_lem_134 fun x : Fin (q + 1) × Fin s ↦ sz (𝒜.t x.1 x.2)
  obtain ⟨g₂, hg₂⟩ := abelian_heights_exists_lem_134 fun x : Bool × Fin (q + 1) ↦ sz (f x.1 x.2)
  obtain ⟨g₃, hg₃⟩ := abelian_heights_exists_lem_134 fun l : Fin (V.dim + 1) ↦ sz (σ l)
  obtain ⟨g₄, hg₄⟩ := abelian_heights_exists_lem_134 fun x : (Fin p ⊕ Fin p) × Fin (q + 1) × Fin n₀ ↦ sz (hI x.1 x.2.1 x.2.2)
  obtain ⟨h_step_hyp_45706, h_le_hyp_11012⟩ := abelian_heights_exists_lem_134 fun i : Fin p ↦ (c i).num + (c i).den
  obtain ⟨M₀, h_step_hyp_8892⟩ := abelian_heights_exists_lem_134 fun i : Fin p ↦ ⌈((c i : ℚ≥0) : ℝ)⌉₊
  set g : ℕ := g₁ + g₂ + g₃ + g₄ + h_step_hyp_45706 + q + s + m + sz φ + ⌈1 / ε⌉₊ + n₀ + 1 with hg
  have h_step_hyp_17684 : 𝒜.PolynomialRingsNs10 g := ⟨by omega, fun i j ↦ artin_galois_prop_lem_3028 (by have : sz (𝒜.t i j) ≤ g₁ := hg₁ (i, j); omega) (log_height_finrank_log_le_lem_8 _)⟩
  have h_surj_hyp_32 : AlgOfSize g 𝒜.τ φ := artin_galois_prop_lem_3028 (by omega) (log_height_finrank_log_le_lem_8 φ)
  have matrix_eq_lem_1888 : ∀ b i, AlgOfSize g 𝒜.τ (f b i) := fun b i ↦ artin_galois_prop_lem_3028 (by have : sz (f b i) ≤ g₂ := hg₂ (b, i); omega) (log_height_finrank_log_le_lem_8 _)
  have h_ne_zero_hyp_1246 : ∀ l, AlgOfSize g 𝒜.τ (σ l) := fun l ↦ artin_galois_prop_lem_3028 (by have := hg₃ l; omega) (log_height_finrank_log_le_lem_8 _)
  have ideal_iff_lem_88 : m ≤ g := by omega
  have h_step_hyp_19706 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h₁ := Nat.le_ceil (1 / ε)
    have h₂ : (⌈1 / ε⌉₊ : ℝ) ≤ g := by exact_mod_cast (by omega : ⌈1 / ε⌉₊ ≤ g)
    exact (one_div_le (by positivity) hε).2 (by linarith)
  let H : (Fin p ⊕ Fin p) → Fin (q + 1) → Fin g → V.K := fun o a l ↦ hI o a l
  have h_eq_hyp_8924 : ∀ o a, IsSumIffPred4 (I o) (𝒜.U a) (H o a) := fun o a ↦
    h_step_hyp_18044 o a g (by have := hn₀ o; omega)
  have hHs : ∀ o a l, AlgOfSize g 𝒜.τ (H o a l) := by
    intro o a l
    by_cases hl : (l : ℕ) < n₀
    · exact artin_galois_prop_lem_3028 (by have : sz (H o a l) ≤ g₄ := hg₄ (o, a, ⟨l, hl⟩); omega) (log_height_finrank_log_le_lem_8 _)
    · have h0 : H o a l = 0 := hI0 o a l (by have := hn₀ o; omega)
      rw [h0]
      exact matrix_linear_le_lem_1434 _ (by omega)
  have hcg : ∀ i, (c i).num + (c i).den ≤ g := fun i ↦ by have := h_le_hyp_11012 i; omega
  have hcM : ∀ i, ((c i : ℚ≥0) : ℝ) ≤ M₀ := fun i ↦
    (Nat.le_ceil _).trans (by exact_mod_cast h_step_hyp_8892 i)
  refine ⟨g, fun E ↦ ?_⟩
  obtain ⟨Z₁, h_step_hyp_40950, h_step_hyp_57788⟩ := polynomial_rings_ne_lem_18 h_step_hyp_30178 𝒜 coeff_ne_zero_of_val_lem (insert (G₀ g) E) {σ 0}
    (by simpa [eq_comm] using hσ.2.1) h_step_hyp_51750
  have h_nonempty_hyp_8 : ∀ o, (I o).support ≠ ⊤ := by
    rintro (i | i)
    · exact (h_step_hyp_20206 k V (Y i)).1 (hYW i).1
    · exact (h_step_hyp_20206 k V (W i)).1 (hYW i).2.1
  let h_step_hyp_17728 : Option (Fin p ⊕ Fin p) → Closeds V.X := fun o ↦ o.elim Z₁ fun o' ↦ (I o').support
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_prod_le_hyp_14⟩ := (h_step_hyp_30178 k V).2.2 _ h_step_hyp_17728 (by rintro (_ | o); exacts [h_step_hyp_40950, h_nonempty_hyp_8 o])
  refine ⟨Z, IsConvexMeasureExistsPred82, fun h_step_hyp_62784 abelianHeightsDef_64 val_fld_2586 ideal_mem_lem_64 h_eq_hyp_1922 h_step_hyp_25724 h_eq_hyp_1020 h_le_hyp_15380 ↦ ?_⟩
  let N : ℕ+ := factorial_2 (G₀ g)
  obtain ⟨DerivStruct22, val_fld_532⟩ := CoreArithmeticNs504.LogAbsStruct4 hL h_step_hyp_36902 𝒜 K h_step_hyp_62784 (f false) h_eq_hyp_1922 (hf false) N
  obtain ⟨CombinatoricsGraphGenNs, h_mem_hyp_2742⟩ := CoreArithmeticNs504.LogAbsStruct4 hL h_step_hyp_36902 𝒜 A abelianHeightsDef_64 (f true) h_step_hyp_25724 (hf true) N
  let artinGaloisDef_906 : Fin p ⊕ Fin p → V.SchemesCurvesNs790 := Sum.elim val_fld_2586 ideal_mem_lem_64
  have h_step_hyp_28514 : ∀ o, IsLogAbsExistsPred14 (I o) (artinGaloisDef_906 o) := by
    rintro (i | i)
    exacts [h_eq_hyp_1020 i, h_le_hyp_15380 i]
  choose MatrixLinearNs1992 h_exp_le_hyp_28 using fun o ↦ LogAbsStruct4 hL h_step_hyp_894 𝒜 (I o) (artinGaloisDef_906 o) (H o) (h_step_hyp_28514 o) (h_eq_hyp_8924 o) N
  obtain ⟨N'', h_ne_zero_hyp_1820⟩ := CoreArithmeticStruct92 hL h_step_hyp_8452 𝒜 A (f true) (hf true) m (σ 0) (hσ.2.2.1 0) N
  let CombinatoricsGraphNs734 : ℕ+ := DerivStruct22 * CombinatoricsGraphGenNs * ∏ o, MatrixLinearNs1992 o
  let NT : ℕ+ := CombinatoricsGraphNs734 ^ (M₀ + 1)
  have h_det_mem_hyp : DerivStruct22 ∣ CombinatoricsGraphNs734 := dvd_mul_of_dvd_left (dvd_mul_right DerivStruct22 CombinatoricsGraphGenNs) _
  have h_sum_le_hyp_20 : CombinatoricsGraphGenNs ∣ CombinatoricsGraphNs734 := dvd_mul_of_dvd_left (dvd_mul_left CombinatoricsGraphGenNs DerivStruct22) _
  have h_step_hyp_5394 : ∀ o, MatrixLinearNs1992 o ∣ CombinatoricsGraphNs734 := fun o ↦ dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ o)) _
  have h_step_hyp_60940 : CombinatoricsGraphNs734 ∣ NT := dvd_pow_self CombinatoricsGraphNs734 (Nat.succ_ne_zero M₀)
  refine ⟨2 * finrank ℚ k * ((2 + ε) * Real.log (NT : ℕ) + ε * Real.log (N'' : ℕ)),
    fun F _ _ _ P h_le_hyp_2190 hE T j ↦ ?_⟩
  have hoff : ∀ o, P.pt ∉ (h_step_hyp_17728 o : Set V.X) := fun o h ↦ h_le_hyp_2190 (h_prod_le_hyp_14 o h)
  obtain ⟨core_arithmetic_eq_lem_7230, hunit, hsupp, h_not_hyp_4⟩ := h_step_hyp_57788 F P (hoff none)
  have h_step_hyp_45402 : ∀ o, P.pt ∉ (I o).support := fun o ↦ hoff (some o)
  have h_eq_hyp_7024 := (h_step_hyp_24266 g k V q s 𝒜 h_step_hyp_17684 F P core_arithmetic_eq_lem_7230).resolve_left
    (h_not_hyp_4 _ (Finset.mem_insert_self _ _))
  choose b hb using fun w ↦ core_arithmetic_exists_lem_534 𝒜 P ⟨0, core_arithmetic_eq_lem_7230 0⟩ w
  have h_step_hyp_46074 : ∀ (w : Place F) l, w.norm (P.value_2 (𝒜.t (b w) l)) ≤ w.bound N := fun w ↦ h_eq_hyp_7024 w (b w) (hb w)
  have hineq := ((hAB g k V q s 𝒜 K A φ (f false) (f true) m σ h_step_hyp_17684 hφ h_surj_hyp_32
    (fun i ↦ ⟨hf false i, matrix_eq_lem_1888 false i⟩) hσ ideal_iff_lem_88 h_ne_zero_hyp_1246 (fun i ↦ ⟨hf true i, matrix_eq_lem_1888 true i⟩) F P core_arithmetic_eq_lem_7230).resolve_left
    (h_not_hyp_4 _ (Finset.mem_insert_of_mem hE))) b T (fun w ↦ Y (j w)) (fun w ↦ W (j w)) (fun w ↦ c (j w))
    (fun w ↦ H (.inl (j w)) (b w)) (fun w ↦ H (.inr (j w)) (b w)) hb
    (fun w ↦ ⟨hYW (j w), hcg (j w), h_eq_hyp_8924 (.inl (j w)) (b w), h_eq_hyp_8924 (.inr (j w)) (b w),
      fun i ↦ ⟨hHs _ _ i, hHs _ _ i⟩⟩)
  obtain ⟨h_le_hyp_13528, h_norm_hyp_30⟩ : ∃ u : Place F → ℝ, ∀ w (h : w ∈ T),
      u w = (c (j ⟨w, h⟩) : ℝ) * val_fld_2586 (j ⟨w, h⟩) F P w - ideal_mem_lem_64 (j ⟨w, h⟩) F P w :=
    ⟨fun w ↦ if h : w ∈ T then (c (j ⟨w, h⟩) : ℝ) * val_fld_2586 (j ⟨w, h⟩) F P w - ideal_mem_lem_64 (j ⟨w, h⟩) F P w else 0,
      fun w h ↦ by simp [h]⟩
  obtain ⟨artinGaloisDef_540, h_prime_spectrum_val_lt_hyp⟩ : ∃ u : Place F → ℝ, ∀ w (h : w ∈ T),
      u w = -(c (j ⟨w, h⟩) : ℝ) * Real.log (⨆ i, w.norm (P.value_2 (H (.inl (j ⟨w, h⟩)) (b w) i))) +
        Real.log (⨆ i, w.norm (P.value_2 (H (.inr (j ⟨w, h⟩)) (b w) i))) :=
    ⟨fun w ↦ if h : w ∈ T then
        -(c (j ⟨w, h⟩) : ℝ) * Real.log (⨆ i, w.norm (P.value_2 (H (.inl (j ⟨w, h⟩)) (b w) i))) +
          Real.log (⨆ i, w.norm (P.value_2 (H (.inr (j ⟨w, h⟩)) (b w) i))) else 0,
      fun w h ↦ by simp [h]⟩
  have h_sum_hyp_326 : ∑ w : T, ((c (j w) : ℝ) * val_fld_2586 (j w) F P w - ideal_mem_lem_64 (j w) F P w - w.1.logNorm) =
      ∑ w ∈ T, (h_le_hyp_13528 w - w.logNorm) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [h_norm_hyp_30 w w.2]
  have h_sum_hyp_160 : ∑ w : T, (-(c (j w) : ℝ) * Real.log (⨆ i, w.1.norm (P.value_2 (H (.inl (j w)) (b w) i))) +
        Real.log (⨆ i, w.1.norm (P.value_2 (H (.inr (j w)) (b w) i))) - w.1.logNorm) =
      ∑ w ∈ T, (artinGaloisDef_540 w - w.logNorm) := by
    rw [← Finset.sum_coe_sort T]
    exact Finset.sum_congr rfl fun w _ ↦ by rw [h_prime_spectrum_val_lt_hyp w w.2]
  have h_step_hyp_33600 : ∀ w : Place F, 0 ≤ Real.log (w.bound CombinatoricsGraphNs734) := fun w ↦ Real.log_nonneg ((hL F).2.1 w CombinatoricsGraphNs734 1).1
  have h_step_hyp_44056 : ∀ w : Place F, ((M₀ : ℝ) + 1) * Real.log (w.bound CombinatoricsGraphNs734) = Real.log (w.bound NT) := fun w ↦ by
    rw [log_eq_lem_230 hL w CombinatoricsGraphNs734 (M₀ + 1)]
    push_cast
    ring
  have h_le_hyp_9416 : ∀ w : Place F, |h_step_hyp_62784 F P w - -Real.log (w.norm (P.value_2 (f false (b w))))| ≤ Real.log (w.bound NT) :=
    fun w ↦ by
      rw [sub_neg_eq_add]
      exact ((val_fld_532 F P w (b w) (hb w).1 (hsupp false) (h_step_hyp_46074 w)).trans (log_le_lem_946 hL w h_det_mem_hyp)).trans
        (log_le_lem_946 hL w h_step_hyp_60940)
  have h_log_hyp_526 : ∀ w : Place F, |abelianHeightsDef_64 F P w - -Real.log (w.norm (P.value_2 (f true (b w))))| ≤ Real.log (w.bound NT) :=
    fun w ↦ by
      rw [sub_neg_eq_add]
      exact ((h_mem_hyp_2742 F P w (b w) (hb w).1 (hsupp true) (h_step_hyp_46074 w)).trans (log_le_lem_946 hL w h_sum_le_hyp_20)).trans
        (log_le_lem_946 hL w h_step_hyp_60940)
  have h_step_hyp_52604 : ∀ w ∈ T, h_le_hyp_13528 w ≤ artinGaloisDef_540 w + Real.log (w.bound NT) := fun w hw ↦ by
    rw [h_norm_hyp_30 w hw, h_prime_spectrum_val_lt_hyp w hw, ← h_step_hyp_44056 w]
    set i := j ⟨w, hw⟩
    have hY : |val_fld_2586 i F P w + Real.log (⨆ l, w.norm (P.value_2 (H (.inl i) (b w) l)))| ≤ Real.log (w.bound (MatrixLinearNs1992 (.inl i))) :=
      h_exp_le_hyp_28 (.inl i) F P w (b w) (hb w).1 (h_step_hyp_45402 (.inl i)) (h_step_hyp_46074 w)
    have hW : |ideal_mem_lem_64 i F P w + Real.log (⨆ l, w.norm (P.value_2 (H (.inr i) (b w) l)))| ≤ Real.log (w.bound (MatrixLinearNs1992 (.inr i))) :=
      h_exp_le_hyp_28 (.inr i) F P w (b w) (hb w).1 (h_step_hyp_45402 (.inr i)) (h_step_hyp_46074 w)
    have hY' := (le_abs_self _).trans (hY.trans (log_le_lem_946 hL w (h_step_hyp_5394 (.inl i))))
    have hW' := (neg_le_abs _).trans (hW.trans (log_le_lem_946 hL w (h_step_hyp_5394 (.inr i))))
    have hc0 : (0 : ℝ) ≤ c i := by positivity
    have h_exp_le_hyp_126 := mul_le_mul_of_nonneg_left hY' hc0
    have hcM' : (c i : ℝ) * Real.log (w.bound CombinatoricsGraphNs734) ≤ M₀ * Real.log (w.bound CombinatoricsGraphNs734) :=
      mul_le_mul_of_nonneg_right (hcM i) (h_step_hyp_33600 w)
    nlinarith
  have hfK := log_supp_eq_lem_2 hL P (f false)
    (fun i ↦ core_arithmetic_prop_lem_2066 (hf false i) (core_arithmetic_eq_lem_7230 i) (hsupp false)) b
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_ne_zero_hyp_1820 F P b (fun w ↦ (hb w).1) (hsupp true) (hunit _ (Finset.mem_singleton_self _)) h_step_hyp_46074
  have hest := core_arithmetic_prop_of_log_supp_lem hL NT N'' (fun w ↦ h_step_hyp_62784 F P w) (fun w ↦ abelianHeightsDef_64 F P w)
    (fun w ↦ -Real.log (w.norm (P.value_2 (f false (b w)))))
    (fun w ↦ -Real.log (w.norm (P.value_2 (f true (b w))))) h_le_hyp_13528 artinGaloisDef_540 T m g ε
    (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) hσ.1 h_step_hyp_19706 hfK polynomial_rings_le_of_mvpoly_poly_lem_152.1 h_le_hyp_9416 h_log_hyp_526 h_step_hyp_52604
    (by rw [← h_sum_hyp_160]; exact hineq) polynomial_rings_le_of_mvpoly_poly_lem_152.2
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have IsPolyCoeffNatDegLePred6 : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  rw [h_sum_hyp_326]
  unfold SchemesCurvesNs790.height_2
  rw [← add_div, div_le_iff₀ hd, add_mul, add_mul, div_mul_cancel₀ _ hd.ne', mul_assoc ε,
    div_mul_cancel₀ _ hd.ne']
  rw [IsPolyCoeffNatDegLePred6] at hest
  linarith [hest]

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.CoreArithmeticNs2308
