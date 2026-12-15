module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois780
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLe688
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart35
public import Proofs.CoreArithmetic.ConvexMeasureNs1894CoreArithmeticLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNePart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart3
public import Proofs.WittSubspace.PlacedTensorLiouvilleMvpolyPolyEqPart2
public import Proofs.ConvexMeasure.FieldIntegrableEq136

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ConvexMeasureNs1894
variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]

def sum_le_lem_4 {c c₁ : ℕ} (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers) (hcc : c₁ ≤ c) (hY : 0 ≤ sc.Y)
    (h_mem_hyp_3552 : 1 ≤ g.β * sc.T) (hT : 1 ≤ sc.T) : ArtinGaloisNs2146 w sc g c₁ σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers :=
  { MatrixLinearNs2022 with
    prop_fld_1736 := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552 hcc) (pow_nonneg hY _))
      (MatrixLinearNs2022.prop_fld_1736 γ).1, (MatrixLinearNs2022.prop_fld_1736 γ).2⟩
    val_fld_5894 := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hcc) (Nat.cast_nonneg _)) MatrixLinearNs2022.val_fld_5894.1,
      MatrixLinearNs2022.val_fld_5894.2⟩ }

def core_arithmetic_prop_lem_18 {c c₁ : ℕ} {MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers} {hcc : c₁ ≤ c} {hY : 0 ≤ sc.Y}
    {h_mem_hyp_3552 : 1 ≤ g.β * sc.T} {hT : 1 ≤ sc.T} {F : Finset (𝓞 L)} (CurveReduction : ArtinGaloisStruct100 (sum_le_lem_4 MatrixLinearNs2022 hcc hY h_mem_hyp_3552 hT) F) :
    ArtinGaloisStruct100 MatrixLinearNs2022 F :=
  { CurveReduction with }

end ConvexMeasureNs1894

theorem wittSubspaceDef_454 (hH : IsExpGaloisExistsPred L) : IsPrimeCardExistsPred6 L := by
  classical
  obtain ⟨c₁, hc₁⟩ := artin_galois_prop_lem_780 hH
  refine ⟨max c₁ 1000, ?_⟩
  intro w sc g h_card_lt_hyp σ₀ σ₁ _ _ _ _ h_step_hyp_47426 h_step_hyp_44734 _ _ _ _ N _ AlgebraicNumbers _ MatrixLinearNs2022 p hpT lo hi h_le_hyp_10894 hlh h_le_hyp_12334 h_eq_hyp_4880 h_le_hyp_860 u u' hu hu'
    h_log_height_hyp_38 h_step_hyp_20226 V₀ V₀' h_step_hyp_53970 h_step_hyp_17568 h_step_hyp_2350 h_step_hyp_59372 x x' hx hx'
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_61750 : sc.T ^ (max c₁ 1000) ≤ g.β := h_card_lt_hyp.1.2.2.2.1
  have h_step_hyp_23530 : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ val_fld_5822 (by omega)) h_step_hyp_61750
  have h_le_hyp_2972 : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans h_step_hyp_61750
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_mem_hyp_2608 : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := ConvexMeasureNs10.prime_sum_le_lem_28 sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.computable_exists_lem_38 P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  obtain ⟨h_step_hyp_16060⟩ := hc₁ w sc g (CombinatoricsGraphNs232.ArtinGaloisNs1530.mono w (le_max_left _ _) h_card_lt_hyp) σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers
    (ConvexMeasureNs1894.sum_le_lem_4 MatrixLinearNs2022 (le_max_left _ _) h_mem_hyp_2608 h_le_hyp_5008 val_fld_5822) {MatrixLinearNs2022.τ • u, MatrixLinearNs2022.τ • u'} Finset.card_le_two
  let CurveReduction : ArtinGaloisStruct100 MatrixLinearNs2022 {MatrixLinearNs2022.τ • u, MatrixLinearNs2022.τ • u'} := ConvexMeasureNs1894.core_arithmetic_prop_lem_18 h_step_hyp_16060
  clear hc₁ hH
  have h_le_hyp_890 : sc.T ^ 60 ≤ (CurveReduction.k : ℝ) := by rw [CurveReduction.hk]; exact Nat.le_ceil _
  have core_arithmetic_eq_lem_1694 : 2 ≤ CurveReduction.k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ val_fld_5822 (by norm_num)
    have : (2 : ℝ) ≤ CurveReduction.k := by linarith
    exact_mod_cast this
  have h_step_hyp_13324 : ∀ v, MatrixLinearNs2022.τ • u ≠ ((CurveReduction.cN v : ℤ) : 𝓞 L) := fun v h => CurveReduction.prop_fld_2258 v (h ▸ by simp)
  have h_ne_hyp_52 : ∀ v, MatrixLinearNs2022.τ • u' ≠ ((CurveReduction.cN v : ℤ) : 𝓞 L) := fun v h => CurveReduction.prop_fld_2258 v (h ▸ by simp)
  have h_log_height_hyp_12 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
  have core_arithmetic_eq_lem_3242 := CurveReduction.prop_fld_1014 u h_step_hyp_13324 (h_log_height_hyp_38.trans h_log_height_hyp_12) V₀ h_step_hyp_53970 h_step_hyp_2350 x hx
  have has_deriv_eq_lem_62 := CurveReduction.prop_fld_1014 u' h_ne_hyp_52 (h_step_hyp_20226.trans h_log_height_hyp_12) V₀' h_step_hyp_17568 h_step_hyp_59372 x' hx'
  have zmodZmodDef_144 : ∀ a : 𝓞 L, (∀ v, a ≠ ((CurveReduction.cN v : ℤ) : 𝓞 L)) → CurveReduction.D.MatrixLinearNs2764 (algebraMap (𝓞 L) L a, 1) := by
    intro a ha
    refine ⟨by simp [Prod.ext_iff], fun v core_arithmetic_eq_lem_15176 => ha v ?_⟩
    have h_step_hyp_49946 : CurveReduction.D.g v 0 0 = 1 := by rw [CurveReduction.hg]; simp [toF, coreArithmeticDef_198]
    have matrix_linear_le_lem_662 : CurveReduction.D.g v 0 1 = -algebraMap (𝓞 L) L ((CurveReduction.cN v : ℤ) : 𝓞 L) := by rw [CurveReduction.hg]; simp [toF, coreArithmeticDef_198]
    simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] at core_arithmetic_eq_lem_15176
    rw [h_step_hyp_49946, matrix_linear_le_lem_662] at core_arithmetic_eq_lem_15176
    have h2 : algebraMap (𝓞 L) L a = algebraMap (𝓞 L) L ((CurveReduction.cN v : ℤ) : 𝓞 L) := by linear_combination core_arithmetic_eq_lem_15176
    exact FaithfulSMul.algebraMap_injective (𝓞 L) L h2
  have h_step_hyp_24928 : MatrixLinearNs2022.τ • u - MatrixLinearNs2022.τ • u' ∈ p.1.prime_eventually_lem := by
    rw [Pair.prime_eventually_lem, RingHom.mem_ker, map_sub, hu, hu', sub_zero]
  obtain ⟨core_arithmetic_eq_lem_23704, h_step_hyp_6440⟩ : ∃ core_arithmetic_eq_lem_23704 : ℕ, core_arithmetic_eq_lem_23704 = ⌈g.β / sc.T ^ 10⌉₊ := ⟨_, rfl⟩
  have h_le_hyp_14990 : 1 ≤ g.β / sc.T ^ 10 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ val_fld_5822 (by norm_num)) h_step_hyp_23530
  have h_le_hyp_1168 : g.β / sc.T ^ 10 ≤ core_arithmetic_eq_lem_23704 := h_step_hyp_6440 ▸ Nat.le_ceil _
  have h_le_hyp_14566 : (core_arithmetic_eq_lem_23704 : ℝ) ≤ g.β / sc.T ^ 10 + 1 := h_step_hyp_6440 ▸ (Nat.ceil_lt_add_one (by linarith only [h_le_hyp_14990])).le
  have h_step_hyp_9328 : 1 ≤ core_arithmetic_eq_lem_23704 := by
    have : (1 : ℝ) ≤ core_arithmetic_eq_lem_23704 := by linarith only [h_le_hyp_1168, h_le_hyp_14990]
    exact_mod_cast this
  have matrix_eq_lem_1888 := TensorLiouvilleNs6.zmod_le_lem_38 (w.core_arithmetic_eq_lem_17920 p) (w.res p) CurveReduction.D core_arithmetic_eq_lem_1694 (R₀ := MatrixLinearNs2022.R₀) (fun v => (CurveReduction.hR v).le) h_step_hyp_9328 h_step_hyp_24928
    (zmodZmodDef_144 _ h_step_hyp_13324) (zmodZmodDef_144 _ h_ne_hyp_52)
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.prop.ne_zero⟩
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.prop⟩
  have h_step_hyp_30738 : ∀ n : ℤ, MatrixLinearNs2022.τ • (n : 𝓞 L) = n := fun n =>
    map_intCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) MatrixLinearNs2022.τ) n
  have h_step_hyp_27856 : ∀ n : ℤ, p.1.ι (n : 𝓞 L) = n := fun n => map_intCast _ _
  let ul : ZMod (p.1.P : ℕ) → 𝓞 L := fun v => (((v.val : ℕ) : ℤ) : 𝓞 L)
  have hul : Function.Injective fun v => p.1.ι (MatrixLinearNs2022.τ • ul v) := by
    intro v v' h
    simp only [ul] at h
    rw [h_step_hyp_30738, h_step_hyp_30738, h_step_hyp_27856, h_step_hyp_27856] at h
    push_cast at h
    have h' : algebraMap (ZMod (p.1.P : ℕ)) (PrimeZmodPrimeStruct p.1.P) v = algebraMap (ZMod (p.1.P : ℕ)) (PrimeZmodPrimeStruct p.1.P) v' := by
      rw [← ZMod.natCast_zmod_val v, ← ZMod.natCast_zmod_val v', map_natCast, map_natCast]
      exact h
    exact (algebraMap (ZMod (p.1.P : ℕ)) (PrimeZmodPrimeStruct p.1.P)).injective h'
  have h_ne_hyp_322 : ∀ v v', MatrixLinearNs2022.τ • ul v ≠ ((CurveReduction.cN v' : ℤ) : 𝓞 L) := by
    intro v v' h
    rw [h_step_hyp_30738] at h
    have h2 : (((v.val : ℕ) : ℤ) : L) = ((CurveReduction.cN v' : ℤ) : L) := by
      have := congrArg (algebraMap (𝓞 L) L) h
      rwa [map_intCast, map_intCast] at this
    have h3 : ((v.val : ℕ) : ℤ) = CurveReduction.cN v' := by exact_mod_cast h2
    have := (CurveReduction.prop_fld_1922 v').2
    omega
  have h_step_hyp_20788 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
    intro v
    have h2 : (v.val : ℝ) ≤ sc.T := le_trans (by exact_mod_cast (ZMod.val_lt v).le) hpT
    have h3 : sc.T ≤ sc.T ^ 62 := le_self_pow₀ val_fld_5822 (by norm_num)
    show NumberField.house ((((v.val : ℕ) : ℤ) : 𝓞 L) : L) ≤ _
    generalize v.val = m at h2 ⊢
    rw [show ((((m : ℕ) : ℤ) : 𝓞 L) : L) = (((m : ℕ) : ℤ) : L) from map_intCast (algebraMap (𝓞 L) L) _,
      NumberField.house_intCast]
    calc _ = (m : ℝ) := by simp
      _ ≤ sc.T ^ 62 := h2.trans h3
  have h_eq_hyp_636 : ∀ v, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (w.zmodDef_188 1 MatrixLinearNs2022.X (fun o => ul v * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o)) o ≠
      w.artinGaloisDef_1058 1 MatrixLinearNs2022.X o + ul v * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o) ≤ (sc.T ^ 901)⁻¹ :=
    fun v => ConvexMeasureNs1894.artin_galois_ne_lem_88 MatrixLinearNs2022 (le_max_right _ _) hpT (ZMod.val_lt v).le
  have hC : (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) ≤ sc.T := by rw [ZMod.card]; exact hpT
  have h_mem_hyp_3296 : hi / lo ≤ (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) * (1 - 1 / sc.T) := by
    rw [ZMod.card]; exact h_eq_hyp_4880
  have h_eq_hyp_2228 := artin_galois_prop_of_inj_card_lem_6 CurveReduction (le_max_right _ _) h_card_lt_hyp p hC ul hul h_ne_hyp_322 h_step_hyp_20788 h_eq_hyp_636 h_le_hyp_10894 hlh h_le_hyp_12334 h_le_hyp_860 h_mem_hyp_3296 0 core_arithmetic_eq_lem_23704
  have matrix_linear_exists_lem_288 : (p.1.ι (MatrixLinearNs2022.τ • ul 0) : OnePoint (PrimeZmodPrimeStruct p.1.P)) = (p.1.ι (MatrixLinearNs2022.τ • u) : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by
    rw [hu]; simp [ul, h_step_hyp_30738, h_step_hyp_27856]
  rw [matrix_linear_exists_lem_288] at h_eq_hyp_2228
  have h_le_hyp_8592 : (MatrixLinearNs2022.R₀ : ℝ) ≤ 3 * g.β * sc.T ^ 6 := by
    have h_le_hyp_13260 : 0 ≤ MatrixLinearNs2022.MatrixLinearNs298 := le_trans (by linarith) MatrixLinearNs2022.prop_fld_398
    have h0 : 0 ≤ 2 * MatrixLinearNs2022.MatrixLinearNs298 * sc.T ^ 4 := by positivity
    have h1 : (MatrixLinearNs2022.R₀ : ℝ) ≤ 2 * MatrixLinearNs2022.MatrixLinearNs298 * sc.T ^ 4 + 5 := by
      unfold ArtinGaloisNs2146.R₀
      push_cast
      have := Nat.ceil_lt_add_one h0
      linarith
    have h2 : 2 * MatrixLinearNs2022.MatrixLinearNs298 * sc.T ^ 4 ≤ 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 := by
      gcongr
      exact MatrixLinearNs2022.prop_fld_672
    have h3 : sc.T ≤ sc.T ^ 6 := le_self_pow₀ val_fld_5822 (by norm_num)
    have h4 : sc.T ^ 6 ≤ g.β * sc.T ^ 6 := le_mul_of_one_le_left (by positivity) h_le_hyp_2972
    have h5 : 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 = 2 * (g.β * sc.T ^ 6) := by ring
    linarith
  have hnum := ConvexMeasureNs1894.core_arithmetic_le_lem_1102 hT h_step_hyp_23530 h_le_hyp_890 h_le_hyp_1168 h_le_hyp_14566 (Nat.cast_nonneg _) h_le_hyp_8592
    ((w.res p).mono_zmod_le_lem _ _ _) h_eq_hyp_2228
  have h_step_hyp_34894 : dist ((w.norm_iff_lem p).nu_2 ((CurveReduction.k : ℝ≥0)⁻¹ • (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (((MatrixLinearNs2022.τ • u : 𝓞 L) : L), 1)).matrix_linear_eq_lem_3254))
      ((w.norm_iff_lem p).nu_2 ((CurveReduction.k : ℝ≥0)⁻¹ • (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (((MatrixLinearNs2022.τ • u' : 𝓞 L) : L), 1)).matrix_linear_eq_lem_3254)) ≤
      √(4 * (8 * core_arithmetic_eq_lem_23704 * MatrixLinearNs2022.R₀ + 4 * (MatrixLinearNs2022.R₀ + 1) *
        (w.res p).CoreArithmeticNs28 CurveReduction.D.matrixLinearDef_38 (p.1.ι (MatrixLinearNs2022.τ • u) : OnePoint (PrimeZmodPrimeStruct p.1.P)) core_arithmetic_eq_lem_23704 / (core_arithmetic_eq_lem_23704 * CurveReduction.k) + 20 * (MatrixLinearNs2022.R₀ + 1))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt matrix_eq_lem_1888)
  have e1 : dist ((w.norm_iff_lem p).nu_2 (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x))
      ((w.norm_iff_lem p).nu_2 ((CurveReduction.k : ℝ≥0)⁻¹ • (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (((MatrixLinearNs2022.τ • u : 𝓞 L) : L), 1)).matrix_linear_eq_lem_3254)) ≤ g.β / sc.T ^ 9 :=
    (PlacedTensorLiouville.Place.core_arithmetic_le_lem_6818 (w.norm_iff_lem p) _ _).trans ((dist_comm _ _).le.trans core_arithmetic_eq_lem_3242)
  have e2 : dist ((w.norm_iff_lem p).nu_2 ((CurveReduction.k : ℝ≥0)⁻¹ • (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (((MatrixLinearNs2022.τ • u' : 𝓞 L) : L), 1)).matrix_linear_eq_lem_3254))
      ((w.norm_iff_lem p).nu_2 (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x')) ≤ g.β / sc.T ^ 9 :=
    (PlacedTensorLiouville.Place.core_arithmetic_le_lem_6818 (w.norm_iff_lem p) _ _).trans has_deriv_eq_lem_62
  calc dist ((w.norm_iff_lem p).nu_2 (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x)) ((w.norm_iff_lem p).nu_2 (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x'))
      ≤ dist ((w.norm_iff_lem p).nu_2 (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x))
          ((w.norm_iff_lem p).nu_2 ((CurveReduction.k : ℝ≥0)⁻¹ • (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (((MatrixLinearNs2022.τ • u : 𝓞 L) : L), 1)).matrix_linear_eq_lem_3254)) +
        dist ((w.norm_iff_lem p).nu_2 ((CurveReduction.k : ℝ≥0)⁻¹ • (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (((MatrixLinearNs2022.τ • u : 𝓞 L) : L), 1)).matrix_linear_eq_lem_3254))
          ((w.norm_iff_lem p).nu_2 ((CurveReduction.k : ℝ≥0)⁻¹ • (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (((MatrixLinearNs2022.τ • u' : 𝓞 L) : L), 1)).matrix_linear_eq_lem_3254)) +
        dist ((w.norm_iff_lem p).nu_2 ((CurveReduction.k : ℝ≥0)⁻¹ • (CurveReduction.D.matrixLinearDef_38.convex_measure_eq_lem_120 (((MatrixLinearNs2022.τ • u' : 𝓞 L) : L), 1)).matrix_linear_eq_lem_3254))
          ((w.norm_iff_lem p).nu_2 (MatrixLinearNs2022.MatrixLinearNs298.toNNReal • x')) := dist_triangle4 _ _ _ _
    _ ≤ g.β / sc.T := by linarith

end AnalyticZeroFree.Field.Quantitative
