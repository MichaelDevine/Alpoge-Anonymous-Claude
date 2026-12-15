import Proofs.AbelianHeights.CoreArithmeticNs2522CombinatoricsGraphEq
import Proofs.ArtinGalois.CoreArithmeticNs2522SumProdNePart2
import Proofs.ArtinGalois.CoreArithmeticNs2522CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixMatrix264Part2
import Proofs.AbelianHeights.CoreArithmeticNs2522CoreArithmeticDvd
import Proofs.TensorLiouville.CoreArithmeticNs120WittPrime

section

open ExplicitBounds ExplicitBounds.AbelianVariety ExplicitBounds.SchemesCurvesGaloisNs ExplicitBounds.PolynomialRingsNs24 ExplicitBounds.TorusFourierNs22 ExplicitBounds.ArtinGaloisNs2628
namespace CoreArithmeticNs2522.CoreArithmeticNs120

section
open Matrix Module Height

theorem log_height_finrank_matrix_ne_zero_lem : ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : WittSubspaceNs800 g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 →
      finrank ℚ L ≤ n → ComplexAnalyticNs12 W →
      AbelianHeightsNs294 n W → CoreArithmeticNs3030 z.Ω W k → logHeight z.y ≤ abelianHeightsDef_622 n := by
  unfold abelianHeightsDef_622
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.sum_prod_exists_lem_2 k₀ hM z.absDef_314 hW
  obtain ⟨μ, μ₀, hμ⟩ := z.core_arithmetic_prop_of_matrix_lem_110
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => abelian_heights_ne_zero_of_matrix_lem_6 hW (M := 8) (by decide) (by
    decide) (funext fun b => by
    rw [sum_eq_lem_86 hW, e, q, Pi.zero_apply, mul_zero])
  have inf_place_fld_8 := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := log_height_finrank_le_of_sum_prod_lem (δ := CoreArithmeticStruct10 (Fin h) 2) (ε := CoreArithmeticStruct10 (Fin g)
    (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • matrixMatrixDef_44 (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero inf_place_fld_8) (abelian_heights_ne_zero_of_matrix_lem_6 hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h)
      (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := sum_exists_lem_96 hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib,
        Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) :
    Fintype.card (CoreArithmeticStruct10 (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by
    omega, card _ _ _ (by omega) le_rfl two_pos]

theorem finrank_matrix_ne_zero_lem : ∀ (g h k n : ℕ) (L : schemesCurvesDef_174) [NumberField L]
    (z : WittSubspaceNs800 g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → finrank ℚ L ≤ n →
      ComplexAnalyticNs12 W →
    AbelianHeightsNs294 n W → CoreArithmeticNs3030 z.Ω W k → AbelianHeightsNs294 (artinGaloisDef_1064 n) z.Ω := by
  have bound := log_height_finrank_matrix_ne_zero_lem
  unfold artinGaloisDef_1064
  generalize abelianHeightsDef_622 = H at bound ⊢
  rintro g h k n L _ z W hn k₀ hL hW ⟨L', _, i', w, κ, e, d, hw⟩ s
  exact z.witt_subspace_prop_of_log_height_finrank_lem (by decide) dvd_rfl (hL.trans le_add_self) ((bound g h k 8 (n + 8) L z W (by
    omega) k₀ (by decide)
    (hL.trans le_self_add) hW ⟨L', ‹_›, i', w, κ, e, d.trans le_self_add,
      hw.trans (Nat.cast_le.2 le_self_add)⟩
      s).trans (Nat.cast_le.2 le_self_add))

end

variable {β n S : ℕ}

open Matrix in
def AbelianHeightsNs130 (β n S : ℕ) : Prop :=
  IsDiscrFinrankLePred β n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  MatrixLinearNs2824 Λ Ω ∧ AbelianHeightsNs294 S Ω ∧ MatrixLinearNs2484 (matrixMatrixDef_136 Ω) j ∧ CoreArithmeticNs2872 j (-J _ ℤ) S

section
open Matrix NumberField Module

theorem abelian_heights_prop_lem_706 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : IsWittSubspaceNeZeroPred26 M C) (level : ∀ g,
    polynomialRingsDef_776 g ∣ M g) {E : ℕ}
    (p : artinGaloisDef_1416 M C β ≤ E) : AbelianHeightsNs130 β n (abelianHeightsDef_378 β n E) := by
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have hm := fun g (o : g ≤ 32 * β) => s (f := M) o
  simp only [artinGaloisDef_1416, abelianHeightsDef_378] at p ⊢
  generalize ∑ g ∈ .range (32 * β + 1), M g = m at hm p
  generalize hD : ArtinGaloisNs2628.IsFinrankNeZeroPred (coreArithmeticDef_1242 β + m) = D at p
  have q := fun g (o : g ≤ 32 * β) => ((s o).trans le_add_self).trans p
  have hc := fun g o d (o' : d ≤ D) => ((s o').trans le_add_self).trans (q g o)
  have he := fun g o => le_self_add.trans (q g o)
  have hE : D ≤ E := le_self_add.trans p
  have τ : ArtinGaloisNs2628.towerConst D ≤ ArtinGaloisNs2628.towerConst E := by
    have : D ^ D ≤ E ^ E := E.eq_zero_or_pos.elim (fun o => by rw [o, show D = 0 by omega])
      fun o => (Nat.pow_le_pow_left hE _).trans (Nat.pow_le_pow_right o hE)
    unfold ArtinGaloisNs2628.towerConst
    generalize D ^ D = u, E ^ E = v at this ⊢
    gcongr
  generalize y : ArtinGaloisNs2628.towerConst E * _ = Y
  clear p
  intro K _ A σ U t u hb hA hK good x
  have g₁ : 8 * schemesCurvesDef_674 A ≤ 32 * β := by omega
  have g₄ : 8 * schemesCurvesDef_674 A * 4 ≤ 32 * β := by omega
  obtain ⟨Ω, factor, own, k⟩ := abelian_heights_exists_of_discr_finrank_lem_2 β n K A σ U t u hb hA hK good x
  obtain ⟨j, convex_measure_exists_lem_240, pr⟩ := matrix_linear_exists_of_matrix_lem_58 factor.1
  refine ⟨Ω, j, factor, ?_, convex_measure_exists_lem_240, ?_⟩
  · obtain ⟨M₀, h_dvd_hyp_98, θ⟩ := h (8 * schemesCurvesDef_674 A)
    obtain ⟨L, _, z, rfl, deg, matrix_linear_eq_lem_10600⟩ := own _ (coreArithmeticDef_1242 β + m) M₀ h_dvd_hyp_98
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg matrix_linear_eq_lem_10600
    have le : n ≤ IsDiscrFinrankMatrixExistsPred8 β n := le_add_right le_add_self
    exact (z.witt_subspace_prop_of_log_height_finrank_lem M₀ h_dvd_hyp_98 (le_add_left (deg.trans hE)) (θ.log_height_le_of_discr_finrank_lem z (hc _ g₁ _ deg)
      (matrix_linear_eq_lem_10600.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h_dvd_hyp_98, θ⟩ := h (8 * schemesCurvesDef_674 A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (discr_finrank_matrix_iff_lem (b := coreArithmeticDef_1242 β + m) M₀ h_dvd_hyp_98 le_self_add
    (le_add_left (hm _ g₄)))
  refine (wittPrimeDef _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr
    (convex_measure_exists_lem_240.power_2.core_arithmetic_prop_of_finrank_lem (H := 3 ^ (E * (1 + Y) + E)) M₀ h_dvd_hyp_98 (level _) (le_add_right ?_)
      fun V ⟨hV, N, hN, polynomial_rings_ne_zero_of_matrix_abs_lem⟩ => ?_)).mono le_self_add
  · rw [IsFinrankExistsPred2, ← abelianHeightsDef_184]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, matrix_linear_eq_lem_10600⟩ :=
    p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [polynomial_rings_ne_zero_of_matrix_abs_lem, ← matrix_linear_eq_of_matrix_lem_554, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg matrix_linear_eq_lem_10600
  exact ⟨L, ‹_›, z, rfl, (le_add_left (deg.trans hE)).trans (Nat.lt_pow_self (by decide)).le,
    log_height_finrank_ne_zero_lem_10 (θ.log_height_le_of_discr_finrank_lem z (hc _ g₄ _ deg)
      (matrix_linear_eq_lem_10600.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))⟩

theorem AbelianHeightsNs130.abelian_heights_eq_lem_1204 (s : AbelianHeightsNs130 β n S) (k : ℕ) :
    IsDiscrFinrankLePred β n fun Λ => ∀ Ω, CombinatoricsGraphNs90 Λ Ω k.factorial → AbelianHeightsNs294 (abelianHeightsDef_268 β S k) Ω := by
  obtain ⟨f, q⟩ := And.intro matrix_le_lem_88 finrank_matrix_ne_zero_lem
  unfold abelianHeightsDef_268
  generalize abelianHeightsDef_538 = F, artinGaloisDef_1064 = Q at f q ⊢
  intro K _ A σ U t u hb hA hK good x Ω ⟨h_step_hyp_61992, N, hN, ker, exp⟩
  obtain ⟨W, j, factor, low, convex_measure_exists_lem_240, span⟩ := s K A σ U t u hb hA hK good x
  have inside := f _ _ (S + 16 * β + k) _ W j Ω (by omega) factor convex_measure_exists_lem_240 (span.mono (by omega))
    ⟨h_step_hyp_61992, N, hN, ker, fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S + 16 * β))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v core_arithmetic_eq_lem_15176) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := coprime_exists_of_sum_lem K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ :=
    AbelianHeightsNs338.schemes_curves_prop_of_matrix_lem_4 (A := AbelianHeightsNs338.matrixDef_248 A) (g := schemesCurvesDef_674 A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_hyp_61992 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ :=
    core_arithmetic_prop_of_finrank_matrix_lem_4 (n := β + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by
      omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
        (B.artin_galois_eq_lem_5934 k₀ r)
    (by omega) k₀ le_add_self fun _ => B.artin_galois_eq_lem_5018 k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self))
      (eq.symm ▸ inside)

end

section
open Matrix

theorem AbelianHeightsNs130.abelian_heights_exists_lem_86 (s : AbelianHeightsNs130 β n S) {t : ℕ} (ht : S + 16 * β ≤ t) :
    IsDiscrFinrankMatrixLePred β n fun F =>
    CoreArithmeticNs522 F.complex (abelianHeightsDef_206 t).factorial ∧
      ∃ E, MatrixLinearNs780 F.complex E (abelianHeightsDef_206 t).factorial := by
  unfold abelianHeightsDef_206
  intro K _ A e g F hb hd hK good
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, convex_measure_exists_lem_240, span⟩ := s K A _ _ _ _ hb hd hK good F.val_fld_6328
  obtain ⟨j', schemes_curves_exists_of_inj_lem, pr⟩ := matrix_linear_exists_of_matrix_lem_58 fac.1
  obtain rfl : j = j' := convex_measure_exists_lem_240.witt_subspace_prop_lem_2 (convex_measure_exists_lem_240.1.trans schemes_curves_exists_of_inj_lem.1.symm)
  have card : Fintype.card (Fin (8 * schemesCurvesDef_674 A) ⊕ Fin (8 * schemesCurvesDef_674 A)) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  replace span : CoreArithmeticNs2872 j (-J _ ℤ) t := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (by
      omega)))) h.2⟩
  exact ⟨(MatrixLinearNs2824.core_arithmetic_prop_of_card_lem_40 fac F.val_fld_1082 F.kernel convex_measure_exists_lem_240
    (MatrixLinearNs54.core_arithmetic_prop_of_card_lem_40 pr card span)).polynomial_rings_eq_lem_88
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (CoreArithmeticNs2958.core_arithmetic_exists_of_matrix_lem
      (fac.matrix_linear_prop_of_matrix_lem_76 convex_measure_exists_lem_240 (Nat.factorial_ne_zero _) (MatrixCardStruct _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.val_fld_1082 F.kernel).imp
      fun E h => h.polynomial_rings_eq_lem_88 (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem AbelianHeightsNs130.abelian_heights_exists_lem_138 (s : AbelianHeightsNs130 β n S) : IsDiscrFinrankMatrixLePred β n fun F => ∀ χ, MatrixLinearNs316 χ →
    ∃ P, MatrixLinearNs780 F.complex P (abelianHeightsDef_578 β S).factorial ∧ ∀ s,
      MatrixLinearNs1224 (F.law s) (χ s) P P := by
  intro K _ A e g F hb hg hK good χ hχ
  obtain ⟨hd, E, hE⟩ := s.abelian_heights_exists_lem_86 le_rfl K A e g F hb hg hK good
  unfold abelianHeightsDef_578
  generalize abelianHeightsDef_206 _ = H at hd hE ⊢
  have hdvd : H.factorial ∣ (H + 2 * β).factorial :=
    Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact MatrixCardStruct4 _ _ F.complex F.law χ E _ (by simp; omega) (hd.polynomial_rings_eq_lem_88 hdvd) (hE.polynomial_rings_eq_lem_88 hdvd)
    (matrix_linear_eq_lem_11408 K A e g F χ hχ E _ hE) fun s a ha => (core_arithmetic_eq_lem_21912 K A A e g F F a ha).1 s

end

open Matrix Module NumberField Height

theorem AbelianHeightsNs130.abelian_heights_eq_zero_lem_152 (s : AbelianHeightsNs130 β n S) (t : ℕ) : IsDiscrFinrankMatrixLePred β n fun {_ _ _ g} F =>
    ∀ k M (X : CombinatoricsGraphNs30 g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.AbelianHeightsNs8 X → ∃ c ω : ℂ, c ≠ 0 ∧
      X.CombinatoricsGraphNs2 M (abelianHeightsDef_336 β n S t) ω ∧ ∀ b,
        X.MatrixLinearNs2268 M (abelianHeightsDef_336 β n S t) (c • X.matrix_linear_prop_lem_16 b) ∧
        ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 →
          σ (c * X.matrix_linear_prop_lem_16 b x) = c * X.matrix_linear_prop_lem_16 b x := by
  obtain ⟨h, q⟩ := And.intro (s.abelian_heights_eq_lem_1204 t) log_height_finrank_matrix_ne_zero_lem
  simp only [abelianHeightsDef_336]
  generalize abelianHeightsDef_268 β S t = H, abelianHeightsDef_622 = Q at h q ⊢
  generalize hD : (((16 * t) ^ 2) ^ (2 * β)).factorial * β + (16 * t) ^ 2 = D
  generalize b : D + _ + _ + (H + _) = B
  clear s
  intro K _ A e g F hb hg hK good k M X M₀ CoreArithmeticNs1920 d c
  obtain ⟨L', _, deg_tot_deg_le_lem_6, h_step_hyp_8020, fix⟩ := F.artin_galois_prop_of_discr_finrank_lem_2 c (N := (16 * M) ^ 2) (D := D) (by
    positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans CoreArithmeticNs1920
  have h_dvd_hyp_98 : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have schemes_curves_exists_of_inj_lem (m : ConvexMeasureNs60 (schemesCurvesDef_674 A) → ℤ) :
      matrixDef_640 X.Ω (wittSubspaceDef_170 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j =>
        (m j : ℂ) := by
    simp [fromCols_mulVec, matrixDef_640]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : ConvexMeasureNs60 (schemesCurvesDef_674 A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.absDef_314.complex_analytic_eq_lem_676
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (schemes_curves_exists_of_inj_lem (Sum.elim l.1 l.2))⟩
  have exp (m : ConvexMeasureNs60 (schemesCurvesDef_674 A) → ℤ) :
    k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← schemes_curves_exists_of_inj_lem, ← map, ← map_nsmul, X.exponent]
  have low := h K A _ _ _ _ hb hg hK good F.val_fld_6328 X.Ω ⟨X.absDef_314, N, hN, fun z o =>
    (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨_, out, size⟩ := coprime_exists_of_sum_lem K n
  obtain ⟨e', ε, _, _, Y, ρ, abs_lt_lem_418, eq', -, r⟩ :=
    AbelianHeightsNs338.schemes_curves_prop_of_matrix_lem_4 (A := AbelianHeightsNs338.matrixDef_248 A) (g := schemesCurvesDef_674 A)
    (u := F.exp) rfl
    ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩ X.absDef_314 hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, matrix_linear_eq_lem_10600⟩ :=
    core_arithmetic_prop_of_finrank_matrix_lem_4 (n := β + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left CoreArithmeticNs1920) h_dvd_hyp_98 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i)
      (abs_lt_lem_418.artin_galois_eq_lem_5934 X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => abs_lt_lem_418.artin_galois_eq_lem_5018 X.ne_zero r
  replace matrix_linear_eq_lem_10600 := core_arithmetic_le_of_log_abs_lem_4 hK size matrix_linear_eq_lem_10600
  replace eq := eq.trans eq'
  have finrankDef_12 := eq' ▸ Y.finrankDef_12
  generalize 3 ^ (ArtinGaloisNs2628.towerConst D * _) = x₁, 3 ^ (ArtinGaloisNs2628.towerConst _ * _) = x₂,
    ArtinGaloisNs2628.IsFinrankNeZeroPred _ = x₃ at b deg matrix_linear_eq_lem_10600 h_step_hyp_8020
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.absDef_314 (eq ▸ low.mono (by
    omega)) (combinatorics_graph_eq_of_matrix_lem_60 _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := artin_galois_eq_of_discr_finrank_lem z.i hL (matrix_linear_eq_lem_10600.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ :=
    artin_galois_eq_of_discr_finrank_lem (B := B) (e.comp (algebraMap L' artinGaloisDef_782)) (deg_tot_deg_le_lem_6.trans (by omega))
    (h_step_hyp_8020.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := matrix_linear_eq_of_ncard_lem o₁ o₂
  obtain ⟨b₀, n₀⟩ :=
    Function.ne_iff.1 (abelian_heights_ne_zero_of_matrix_lem_6 X.absDef_314 (even_iff_two_dvd.2 (.trans (by decide) h_dvd_hyp_98)) M₀)
  have val := fun a x => X.log_height_exists_lem_8 M₀ d z eq b₀ a (x := x)
  refine ⟨(matrixMatrixDef_44 M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀,
    ⟨(l₁.add ((prod_eq_lem_232 s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by
      omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩,
      fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.artin_galois_prop_lem_704 M₀ d finrankDef_12 n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end CoreArithmeticNs2522.CoreArithmeticNs120

end

section

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522.CoreArithmeticNs120

open NumberField Module Height in
theorem computable_exists_lem_8 : ∀ (n : ℕ) (K : schemesCurvesDef_174) [NumberField K] (G : Type) [Monoid G]
    [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
    ∃ S : Finset (primeDef_36 K →* G), S.card ≤ abelianHeightsDef_542 n ∧ ∀ ρ : primeDef_36 K →* G,
      (∃ Z : Finset ArtinGaloisStruct462, ∀ s : primeDef_36 K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
      (∀ (w : primeSpectrumDef_50 K) (E : IsWittSubspaceExistsPred246 w) (s : primeDef_36 K), n < E.p →
        IsPrimePropPred28 E.e 1 s.1 → ρ s = 1) → ρ ∈ S := by
  classical
  unfold abelianHeightsDef_542
  intro n K _ G _ _ hK hG
  obtain ⟨Z, c, m⟩ := sum_iff_lem_92 (IsWittSubspaceLePred60 ((IsFinrankCardExistsPred4 n * IsFinrankCardExistsPred4 n) ^ IsFinrankCardExistsPred4 n *
    2 ^ IsFinrankCardExistsPred4 n * IsFinrankCardExistsPred4 n ^ IsFinrankCardExistsPred4 n) (IsFinrankCardExistsPred4 n + 1))
  rw [← abelianHeightsDef_184] at c
  let ι : ArtinGaloisStruct462 →+* ℂ := (IsAlgClosed.lift : ArtinGaloisStruct462 →ₐ[ℚ] ℂ)
  let P (x : ℂ × (Z → G)) (ρ : primeDef_36 K →* G) : Prop :=
    ∃ a, ι a = x.1 ∧ ∀ s : primeDef_36 K, ∃ z : Z, ι (s.1 a) = z ∧ ρ s = x.2 z
  refine ⟨(Z ×ˢ Finset.univ).image fun x => if h : ∃ ρ, P x ρ then h.choose else 1,
    Finset.card_image_le.trans ?_, fun ρ h u => ?_⟩
  · rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
    exact Nat.mul_le_mul c ((Nat.pow_le_pow_left hG _).trans (Nat.pow_le_pow_right
      (finrank_pos.trans_le hK.1) c))
  obtain ⟨L, _, a, d, l, k⟩ := artin_galois_eq_of_discr_finrank_lem_2 hK hG h u
  have mem (s : primeDef_36 K) : ι (s.1 a) ∈ Z := by
    obtain ⟨q, p, o, r⟩ :=
      witt_subspace_exists_of_finrank_lem_2 (ι.comp (s.1.toRingHom.comp (algebraMap L ArtinGaloisStruct462))) d l
    exact m _ q p o r
  have p : P (ι a, fun z => if h : ∃ s : primeDef_36 K,
    ι (s.1 a) = z then ρ h.choose else 1) ρ :=
    ⟨a, rfl, fun s => ⟨⟨_, mem s⟩, rfl, by
      have h : ∃ t : primeDef_36 K, ι (t.1 a) = ι (s.1 a) := ⟨s, rfl⟩
      dsimp only
      rw [dite_eq_left h]
      exact k _ _ (ι.injective h.choose_spec).symm⟩⟩
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨mem 1, Finset.mem_univ _⟩,
    (dite_eq_left ⟨ρ, p⟩).trans (MonoidHom.ext fun s => ?_)⟩
  obtain ⟨b, hb, q⟩ := (⟨ρ, p⟩ : ∃ ρ, P _ ρ).choose_spec
  obtain ⟨b', hb', q'⟩ := p
  obtain ⟨z, z₁, z₂⟩ := q s
  obtain ⟨z', z₃, h_le_hyp_1426⟩ := q' s
  rw [z₂, h_le_hyp_1426, Subtype.ext (z₁.symm.trans ((ι.injective (hb.trans hb'.symm) ▸ rfl : ι (s.1 b) = ι
    (s.1 b')).trans z₃))]

open Matrix

variable {β n S : ℕ}

theorem AbelianHeightsNs130.matrix_card_exists_lem_2 (s : AbelianHeightsNs130 β n S) (k : ℕ) :
    ∃ R : ∀ g, Finset (Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℝ × Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) ℤ),
      (∀ g, (R g).card ≤ sumDef_202 β S k) ∧ IsDiscrFinrankMatrixLePred β n fun {_ _ _ g} F =>
        ∀ E, MatrixLinearNs780 F.complex E k.factorial → ∃ x ∈ R g, ∃ a, IsUnit a ∧
          CombinatoricsGraphNs14 F.complex x.1 a ∧
          aᵀ * x.2 * a = E := by
  classical
  obtain ⟨low, q⟩ := And.intro (s.abelian_heights_eq_lem_1204 k) log_height_finrank_matrix_ne_zero_lem
  obtain ⟨M, e, M₀, h_dvd_hyp_98, level⟩ : ∃ M : ℕ → ℕ, (∀ g, 8 * polynomialRingsDef_776 g = M g) ∧ (∀ g, M g ≠ 0) ∧
    (∀ g, 8 ∣ M g) ∧
      ∀ g, polynomialRingsDef_776 g ∣ M g :=
    ⟨_, fun _ => rfl, fun g => by unfold polynomialRingsDef_776; positivity, fun _ => dvd_mul_right _ _,
      fun _ => dvd_mul_left _ _⟩
  obtain ⟨Y, y⟩ : ∃ Y : ℕ → ℕ, ∀ g,
    computableDef_24 (β + M g + k.factorial) + abelianHeightsDef_268 β S k + (g + g + 1 + M g) = Y g :=
      ⟨_, fun _ => rfl⟩
  have sum : ∀ g ≤ β, IsFinrankExistsPred2 g (M g) (3 ^ (abelianHeightsDef_622 (Y g) + Y g)) * 2 ^ k.factorial ^ (g + g)
    ≤
      sumDef_202 β S k := fun g o => by
    simp only [sumDef_202, e, y]
    exact Finset.single_le_sum (f := fun g => IsFinrankExistsPred2 g (M g) (3 ^ (abelianHeightsDef_622 (Y g) + Y g)) *
      2 ^ k.factorial ^ (g + g)) (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  generalize sumDef_202 β S k = B, abelianHeightsDef_268 β S k = G, abelianHeightsDef_622 = Q at low q y sum ⊢
  clear s
  have k₀ := k.factorial_ne_zero
  have := NeZero.mk k₀
  choose R c m using fun g =>
    finrank_matrix_card_exists_lem (M₀ g) (h_dvd_hyp_98 g) (level g) (3 ^ (Q (Y g) + Y g))
  choose S' c' m' using fun g => abelian_heights_exists_lem_192 (R g ×ˢ Finset.univ)
    fun x y t => CombinatoricsGraphNs910.convex_measure_mem_lem_14 (g := g) (x := x) (y := y) (t := t) k₀
  refine ⟨fun g => if g ≤ β then S' g else ∅, fun g => ?_, fun K _ A σ g F hb hg hK good E hE => ?_⟩
  · beta_reduce
    split_ifs with hg
    · refine (c' g).trans (le_trans ?_ (sum g hg))
      rw [Finset.card_product]
      exact Nat.mul_le_mul (c g) (by simp)
    · exact Nat.zero_le _
  obtain rfl := F.dim_eq
  obtain ⟨Ω, N, X, s, d, convex_measure_exists_lem_240, f⟩ := matrix_det_exists_lem_32 F.val_fld_1082 hE.alternating hE.positive
  obtain ⟨E', h_exp_le_hyp_114⟩ := hE.exponent
  have i : E' * (Xᵀ * -J _ ℤ) * X = k.factorial • 1 := by rw [Matrix.mul_assoc, f, h_exp_le_hyp_114]
  have cast (m : ConvexMeasureNs60 _ → ℤ) :
      (F.period *ᵥ fun i => (m i : ℂ)) = N *ᵥ matrixMatrixDef_136 Ω *ᵥ fun i => ((X *ᵥ m) i : ℂ) := by
    rw [← convex_measure_exists_lem_240, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  have cover : CombinatoricsGraphNs90 F.exp.ker Ω k.factorial := by
    refine ⟨s, N, d, fun v q => ((F.kernel _).1 q).elim fun m q => ⟨X *ᵥ m, Eq.symm
      (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m)))⟩,
        ?_⟩
    rintro _ ⟨v, rfl⟩
    refine (F.kernel _).2 ⟨(E' * (Xᵀ * -J _ ℤ)) *ᵥ v, ?_⟩
    rw [cast, mulVec_mulVec v, det_ne_zero_of_matrix_lem_2 k₀ i, smul_mulVec, one_mulVec, ← mulVec_smul]
    exact congrArg _ (map_nsmul ((matrixMatrixDef_136 Ω).mulVecLin.toAddMonoidHom.comp
      ((Int.castAddHom ℂ).compLeft _)) _ v).symm
  have small := low K A _ _ _ _ hb hg hK good F.val_fld_6328 Ω cover
  obtain ⟨L, _, z, rfl, deg⟩ :=
    cover.coeff_eq_zero_of_mvpoly_poly_lem_50 k₀ (M₀ (schemesCurvesDef_674 A)) (h_dvd_hyp_98 _) hb hg good F.val_fld_6328
  replace deg := y _ ▸ le_add_right (le_add_right deg)
  obtain ⟨Ω, mem, T, U, t, u⟩ := m _ L z ((le_add_left deg).trans (Nat.lt_pow_self (by decide)).le)
    (log_height_finrank_ne_zero_lem_10 ((q _ _ 1 _ _ L z _ (y _ ▸ le_add_left le_rfl) one_ne_zero
      (M₀ _) deg z.absDef_314
      (small.mono (y _ ▸ le_add_right le_add_self)) (combinatorics_graph_eq_of_matrix_lem_60 _)).trans
        (Nat.cast_le.2 le_self_add)))
  simp only [hg, ite_true]
  exact m' _ (F.complex, E) _ (Finset.mem_product.2 ⟨mem, Finset.mem_univ _⟩)
    (combinatorics_graph_prop_of_matrix_det_lem_6 d (convex_measure_exists_lem_240 ▸ F.val_fld_1082) f i t u)

theorem AbelianHeightsNs130.coreArithmeticDef_80 (s : AbelianHeightsNs130 β n S) :
    ∀ g ≤ β, CoreArithmeticNs2442 g (min β n) n (abelianHeightsDef_6 β n S) := by
  classical
  unfold abelianHeightsDef_6
  intro g hg K _ A hd hD hA good
  obtain ⟨h_eq_hyp_6626, hd⟩ := le_min_iff.1 hd
  obtain ⟨⟨χ, hχ⟩, f⟩ := matrix_linear_eq_lem_10028 K
  let e : ArtinGaloisStruct462 →+* ℂ := (IsAlgClosed.lift (R := ℚ) (S := ArtinGaloisStruct462) (M := ℂ)).toRingHom
  have F : ∀ i, SchemesCurvesNs684 (A i) e g := fun i => hA i ▸ (f (A i) e).1.some
  obtain ⟨R, hS, p⟩ := s.matrix_card_exists_lem_2 (abelianHeightsDef_578 β S)
  have hn : n + 3 ≤ 3 ^ (2 * β * (2 * β)) + n + 3 := Nat.add_le_add_right (Nat.le_add_left _ _) _
  obtain ⟨U, hU, t⟩ :=
    computable_exists_lem_8 (3 ^ (2 * β * (2 * β)) + n + 3) K (Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) (ZMod (3 : ℕ+)))
    ⟨hd.trans (le_of_add_le_left hn), hD.trans (le_of_add_le_left hn)⟩ (by
      have : Fintype.card (Matrix (ConvexMeasureNs60 g) (ConvexMeasureNs60 g) (ZMod (3 : ℕ+))) = 3 ^ ((g + g) * (g + g)) := by
        rw [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_zmod]
        simp
      rw [this, add_assoc]
      exact (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by
        omega))).trans (Nat.le_add_right _ _))
  choose E hE hinv using fun i => s.abelian_heights_exists_lem_138 K (A i) e g (F i) h_eq_hyp_6626 hg ⟨hd, hD⟩ (good i) χ hχ
  choose x hx a ha matrixLinearDef_1242 h_witt_le_hyp using fun i => p K (A i) e g (F i) h_eq_hyp_6626 hg ⟨hd,
    hD⟩ (good i) (E i) (hE i)
  choose b hb using fun i => (ha i).exists_right_inv
  have hmem : ∀ i, mvpoly_poly_nat_deg_le_lem (F i).law 3 (hb i) ∈ U := fun i => t _
    (((f (A i) e).2 g (F i) 3).imp fun Z IsConvexMeasureExistsPred82 s hs => combinatorics_graph_eq_of_matrix_lem_70 (hb i) (IsConvexMeasureExistsPred82 s hs))
    fun w E s hp hs => combinatorics_graph_eq_of_matrix_lem_70 (hb i) (SchemesCurvesNs684.combinatorics_graph_eq_lem_4798 (F i) E
      (good i w E ((le_of_add_le_left hn).trans_lt hp)) (N := 3)
        ((le_of_add_le_right hn).trans_lt hp) hs)
  obtain ⟨i, -, i', -, coeff_ne_zero_of_val_lem, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ) (t := R g ×ˢ U)
    (f := fun i => (x i, mvpoly_poly_nat_deg_le_lem (F i).law 3 (hb i)))
    (by rw [Finset.card_product, Finset.card_fin]; exact Nat.lt_succ_of_le (Nat.mul_le_mul
      (hS g) hU))
    fun i _ => Finset.mem_coe.2 (Finset.mem_product.2 ⟨hx i, hmem i⟩)
  obtain ⟨hxx, h_ne_hyp_304⟩ := Prod.mk.inj heq
  have lin : CombinatoricsGraphNs14 (F i).complex (F i').complex (b i' * a i) :=
    CombinatoricsGraphNs14.mul (CombinatoricsGraphNs14.core_arithmetic_eq_lem_90 (matrixLinearDef_1242 i') (hb i')) (hxx ▸ matrixLinearDef_1242 i)
  have inv : b i * a i' * (b i' * a i) = 1 := by
    rw [mul_assoc, ← mul_assoc (a i'), hb i', one_mul, mul_eq_one_comm.1 (hb i)]
  have keep : (b i' * a i)ᵀ * E i' * (b i' * a i) = E i := by
    calc _ = (a i)ᵀ * ((a i' * b i')ᵀ * (x i').2 * (a i' * b i')) * a i := by
          simp only [← h_witt_le_hyp i', transpose_mul, mul_assoc]
      _ = E i := by rw [hb i', transpose_one, one_mul, mul_one, ← hxx, h_witt_le_hyp i]
  obtain ⟨conj, iso⟩ := core_arithmetic_eq_lem_21912 K (A i) (A i') e g (F i) (F i') _ lin
  obtain ⟨u, φ, hφ, -⟩ := iso (IsUnit.of_mul_eq_one_right _ inv) fun s => by
    obtain ⟨f', h_step_hyp_60564, cf'⟩ := conj s
    rwa [combinatorics_graph_eq_of_matrix_lem_42 (hE i) (Nat.factorial_ne_zero _) inv lin h_step_hyp_60564 keep ((Group.isUnit s).map
      (F i).law)
      (hinv i s) (hinv i' s) cf' (N := 3) le_rfl (combinatorics_graph_eq_of_matrix_lem (hb i) (hb i') h_ne_hyp_304 s)] at cf'
  exact ⟨i, i', coeff_ne_zero_of_val_lem, u, φ, hφ⟩

end CoreArithmeticNs2522.CoreArithmeticNs120

end

section

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522.CoreArithmeticNs120

open NumberField Module

theorem AbelianHeightsNs130.core_arithmetic_eq_lem_270 {β n S : ℕ} (s : AbelianHeightsNs130 β n S) : Bounded2 β n S := by
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : ArtinGaloisStruct462 →+* ℂ := (IsAlgClosed.lift : ArtinGaloisStruct462 →ₐ[ℚ] ℂ)
  have key (K : schemesCurvesDef_174) [NumberField K] (A : SchemesCurvesStruct128 K) (hd : finrank ℚ K ≤ min β n)
    (matrix_linear_eq_lem_10600 : (discr K).natAbs ≤ n)
      (good : IsArtinGaloisLePred30 β n A) (F : SchemesCurvesNs684 A e (schemesCurvesDef_674 A)) :=
    have ⟨d₁, d₃⟩ := le_min_iff.1 hd
    have ⟨χ, hχ⟩ := (matrix_linear_eq_lem_10028 K).1
    have ⟨_, hE, inv⟩ := s.abelian_heights_exists_lem_138 K A e _ F d₁ good.1 ⟨d₃, matrix_linear_eq_lem_10600⟩ good.2 χ hχ
    show ∃ X, F.AbelianHeightsNs8 X ∧
      _ from (F.core_arithmetic_prop_lem_2340 hχ hE (Nat.factorial_ne_zero _) inv).imp fun X cover => ⟨cover,
      s.abelian_heights_eq_zero_lem_152 (abelianHeightsDef_582 β (abelianHeightsDef_578 β S).factorial) K A e _ F d₁ good.1 ⟨d₃,
        matrix_linear_eq_lem_10600⟩ good.2 _
        (abelianHeightsDef_582 (schemesCurvesDef_674 A) (abelianHeightsDef_578 β S).factorial) X (by
          unfold abelianHeightsDef_582 wittSubspaceDef_174; positivity)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (abelian_heights_le_lem_1034 (by
          positivity) good.1)))
        ((dvd_mul_right _ _).mul_right _) cover⟩
  refine ⟨s.abelian_heights_exists_lem_138, fun K _ A hd matrix_linear_eq_lem_10600 good => ?_, fun K _ A hn hd matrix_linear_eq_lem_10600 good => ?_, s.coreArithmeticDef_80⟩
  all_goals
    obtain ⟨F⟩ := ((matrix_linear_eq_lem_10028 K).2 A e).1
    obtain ⟨X, cover, c, ω, c₀, h, low⟩ := key K A hd matrix_linear_eq_lem_10600 good F
  · unfold abelianHeightsDef_748
    exact cover.log_height_le_of_finrank_lem_10 matrix_linear_eq_lem_10028 core_arithmetic_eq_lem_21912 good.1 (le_min_iff.1 hd).2 c₀ h low
  · obtain ⟨m, C, p, q, u, -⟩ :=
      core_arithmetic_prop_of_discr_finrank_lem matrix_linear_eq_lem_10028 core_arithmetic_eq_lem_21912 core_arithmetic_eq_lem_18782 submodule_sum_ne_zero_lem cover good.1 hn
      (le_min_iff.1 hd).2 ((artin_galois_eq_lem_8414 K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
        (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans matrix_linear_eq_lem_10600)) ⟨le_rfl,
          good.2⟩ c₀ h low rfl rfl
    simp only [abelianHeightsDef_838]
    exact ⟨m, C, p, q, u⟩

theorem core_arithmetic_lt_lem_824 (b S : ℕ) : 9 ∣ (abelianHeightsDef_578 b S).factorial := by
  unfold abelianHeightsDef_578 abelianHeightsDef_264 abelianHeightsDef_176
  generalize abelianHeightsDef_206 _ + _ = t
  have : 0 < (16 ^ t) ^ t := by positivity
  exact Nat.dvd_factorial (by decide) (le_trans (by omega) ((Nat.self_le_factorial _).trans
    (Nat.le_mul_of_pos_left _ (by positivity))))

theorem core_arithmetic_eq_lem_3582 : IsAbelianHeightsLePred82 := fun e _ h _ _ _ p =>
  (abelian_heights_prop_lem_706 (core_arithmetic_eq_lem_20786 h) (core_arithmetic_dvd_lem_66 e) p).core_arithmetic_eq_lem_270

end CoreArithmeticNs2522.CoreArithmeticNs120

end
