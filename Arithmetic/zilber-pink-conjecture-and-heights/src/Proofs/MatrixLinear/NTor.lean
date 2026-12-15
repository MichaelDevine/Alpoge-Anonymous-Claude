import Proofs.CoreArithmetic.ArtinGaloisNs896CoreArithmeticNs1144
import Proofs.ArtinGalois.ArtinGaloisNs678ArtinGaloisExists
import Proofs.MatrixLinear.ArtinGaloisNs678ArtinGalois222

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs678.N
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Module Filter
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (CoreArithmeticNs226 CoreArithmeticNs3798)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open A (norm_iff_lem_82 norm_le_lem_68 det_norm_iff_lem artin_galois_exists_of_submodule_lem submodule_iff_lem_76 matrix_le_lem_102 norm_le_lem_690)
variable {n l p : ℕ} [Fact l.Prime] {L : MatrixMatrixSumStruct n} {κ : ℚ_[l] →+* ℂ} {e g₀ ω : CoreArithmeticNs1920 n ℂ} {g g' W : CoreArithmeticNs1920 n ℚ_[l]} {U : MatrixLinearNs1520 n}
  {a b : IsPolynomialRingsEqPred490 n ℚ_[l]} {𝔰 h_step_hyp_22976 h_step_hyp_39968 : CoreArithmeticNs2466 n ℂ}
variable {D : PolynomialRingsNs280} {𝔱 V : MatrixLinearNs1520 D.n} {N d E : ℕ} {z t : IsPolynomialRingsEqPred490 D.n ℤ} {f : Polynomial ℤ} {C : D.LinearRecurrenceNs6} {k : AlgClosureLoc10} {y x : IsPolynomialRingsEqPred490 D.n ℝ}
variable {v : ArtinGaloisNs2550 p} {w : ℕ → matrixLinearDef_768 D.n} {δ₀ : CoreArithmeticNs1920 D.n ℚ} {e : CoreArithmeticNs1920 D.n ℂ}
theorem tor (ta : combinatoricsGraphDef_604) (D : PolynomialRingsNs280) : ∃ c, ∀ {C : D.LinearRecurrenceNs6} {y V t p} {v : ArtinGaloisNs2550 p} {E x w 𝔱 δ₀}, IsArtinGaloisPropPred68 C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ coreArithmeticDef_62 D V ⊔ D.cen V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ MatrixLinearNs862 D 𝔱 N z f d := (ta D).imp fun c h _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => matrix_linear_iff_lem_1120.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
theorem core_arithmetic_eq_lem_236 (abs_exists_lem_148 : IsPrimeExistsPred94) (st : IsAbsMemPred40) (mvpolyPolySuppDef_90 : PolynomialRingsNs1888) (R : ArtinGaloisNs2828 C k y) {σ : IsPolynomialRingsEqPred380 k} (G : CoreArithmeticNs4008 D y V t N) (artin_galois_iff_lem_86 : IsMatrixLinearExistsPred124 D (coreArithmeticDef_62 D V)) (F : CoreArithmeticNs638 D V e)
    (s : v.σ = σ) (h : IsArtinGaloisPropPred68 C y V t v E x w 𝔱 δ₀) (ne : l ≠ p) (κ : ℚ_[l] →+* ℂ) : ∃ W, PolynomialRingsNs402 p w W ∧ ArtinGaloisNs636 D.L κ e W ∧
      W ∈ artin_galois_exists_of_submodule_lem (sumDef_80 l (coreArithmeticDef_62 D V)) ∧ (∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ matrix_linear_eq_lem_11738 a = W *ᵥ matrix_linear_eq_lem_11738 a) ∧ ∀ M, ConvexMeasureSitesNs p M → ArtinGaloisNs636 D.L κ e (core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (w M).1)) ∧
        (l ^ 2 ∣ M → ‖W - core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (w M).1)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) := by
  obtain ⟨core_arithmetic_ne_zero_lem_70, r₀, γ, c, e', δ, m, k, u⟩ := h
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, -, -, complexAnalyticDef_128⟩ := abs_exists_lem_148 D C _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ core_arithmetic_ne_zero_lem_70 (s ▸ m) k l ne
  have hm := fun M q => ((card_abs_eq_lem_4 D 3).2 _ (((card_abs_eq_lem_4 D 3).1 _).1 (k.core_arithmetic_ne_zero_lem_468 M q).1).1).2.2.1
  have h1 : ∀ M, ConvexMeasureSitesNs p M → ∀ a ∈ coreArithmeticDef_62 D V, matrixMatrixDef_106 (w M).1 *ᵥ a ∈ coreArithmeticDef_62 D V := fun M q => by
    rw [← ((mvpolyPolySuppDef_90 D).choose_spec y V t N G artin_galois_iff_lem_86).2.2.1]
    refine (Submodule.span_le (p := (D.deriv_sum_eq_of_coeff_lem _).comap (matrixMatrixDef_106 (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (u.2.2.1 M q).2 a i, _, (u.2.2.1 M q).2 b j, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (hm M q) a b⟩
  have h2 : ∀ M, ConvexMeasureSitesNs p M → ArtinGaloisNs636 D.L κ e (core_arithmetic_eq_lem_218 (matrixMatrixDef_106 (w M).1)) := fun M q => ⟨det_norm_iff_lem.2 ⟨matrix_eq_lem_1494 (Rat.castHom ℚ_[l]) (hm M q), sum_eq_lem_1310 _, _,
    (map_mul (coeff_deg_sum_mem_lem ℚ_[l]) _ _).symm.trans ((congrArg _ (matrix_linear_eq_lem_8980 (w M)).1).trans (map_one _)), sum_eq_lem_1310 _⟩, show Commute (Matrix.map _ κ) e by
      rw [B.matrix_le_of_prime_lem]; exact ((st D V y G.IsSumPrimeExistsPred2.1.1).2.2 e F).2.2.2.2.2 _ (k.core_arithmetic_ne_zero_lem_468 M q).1 (h1 M q)⟩
  exact ⟨W, abelianHeightsDef_260, ⟨complexAnalyticDef_38, matrix_linear_mem_lem_1012 abelianHeightsDef_260 v.hp.1 core_arithmetic_ne_zero_lem_70 ne _ fun M q => (h2 M q).2⟩, matrix_linear_mem_lem_1012 abelianHeightsDef_260 v.hp.1 core_arithmetic_ne_zero_lem_70 ne _ fun M q => matrix_linear_mem_lem_340 (h1 M q), complexAnalyticDef_128,
    fun M q => ⟨h2 M q, fun d => ((norm_iff_lem_82 (norm_nonneg _)).1 (abelianHeightsDef_260 M q)).trans (norm_le_lem_902 d)⟩⟩
end PureShimura.ArtinGaloisNs896.ArtinGaloisNs678.N
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs678.N
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Module Filter NumberField
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (CoreArithmeticNs226 CoreArithmeticNs3798)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open A (norm_iff_lem_82 norm_le_lem_68 det_norm_iff_lem artin_galois_exists_of_submodule_lem submodule_iff_lem_76 abs_sum_iff_lem_2 matrix_le_lem_102 norm_le_lem_690)
open B (linear_recurrence_iff_lem_16 sum_exists_of_lin_indep_lem)
variable {l : ℕ} [Fact l.Prime] {D : PolynomialRingsNs280} {𝔱 V : MatrixLinearNs1520 D.n} {N d : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℤ} {f : Polynomial ℤ}
theorem witt_subspace_eq_of_fin_place_val_lem {C : D.LinearRecurrenceNs6} {y t p} {v : ArtinGaloisNs2550 p} {E x w δ₀} (st : IsAbsMemPred40) (G : CoreArithmeticNs4008 D y V t N) (h : IsArtinGaloisPropPred68 C y V t v E x w 𝔱 δ₀) :
    𝔱 ⊔ coreArithmeticDef_62 D V = coreArithmeticDef_62 D V ⊔ prod_eq_of_matrix_sum_lem D V t ∧ ∀ a ∈ 𝔱, ∀ b ∈ coreArithmeticDef_62 D V, ad D.L ℚ a *ᵥ b ∈ coreArithmeticDef_62 D V := by
  obtain ⟨-, _, _, _, _, _, -, k, u⟩ := h
  obtain ⟨s1, s2, -⟩ := st D V y G.IsSumPrimeExistsPred2.1.1
  refine ⟨le_antisymm (sup_le u.2.1 le_sup_left) (sup_le le_sup_right (le_sup_of_le_left fun c m => (k.tor.2.1 c).2 fun a i => ?_)),
    fun a i b j => ?_⟩ <;> obtain ⟨s, p, c', q, rfl⟩ := Submodule.mem_sup.1 (u.2.1 i) <;> rw [matrix_linear_eq_lem_7480, add_mulVec]
  · rw [matrix_linear_iff_lem_1120.1 (s2.ge m.1) s p, G.core_arithmetic_eq_lem_13896.2.2 c' q c m.2, add_zero]
  · rw [matrix_eq_lem_1910 c', matrix_linear_iff_lem_1120.1 (s2.ge q.1) b j, neg_zero, add_zero]; exact s1.1.2.1 s p b j

end PureShimura.ArtinGaloisNs896.ArtinGaloisNs678.N
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs678.N
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Module Filter NumberField
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (CoreArithmeticNs226 CoreArithmeticNs3798)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open A (norm_iff_lem_82 norm_le_lem_68 det_norm_iff_lem artin_galois_exists_of_submodule_lem submodule_iff_lem_76 abs_sum_iff_lem_2 matrix_le_lem_102 norm_le_lem_690)
open B (linear_recurrence_iff_lem_16 sum_exists_of_lin_indep_lem)
variable {l : ℕ} [Fact l.Prime] {D : PolynomialRingsNs280} {𝔱 V : MatrixLinearNs1520 D.n} {N d : ℕ} {z : IsPolynomialRingsEqPred490 D.n ℤ} {f : Polynomial ℤ}
theorem matrix_linear_eq_lem_192 (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (abs_exists_lem_148 : IsPrimeExistsPred94) (mvpolyPolySuppDef_90 : PolynomialRingsNs1888) (st : IsAbsMemPred40) (matrix_linear_eq_lem_9946 : IsDiffLePred) (witt_subspace_eq_lem_654 : IsFinrankNormExistsPred) {C : D.LinearRecurrenceNs6} {k K : AlgClosureLoc10} {y} (R : ArtinGaloisNs2828 C k y) {U t B e ω}
    (G : CoreArithmeticNs4008 D y U t B) (artin_galois_iff_lem_86 : IsMatrixLinearExistsPred124 D (coreArithmeticDef_62 D U)) (F : CoreArithmeticNs638 D U e) {p p'} {v : ArtinGaloisNs2550 p} {v' : ArtinGaloisNs2550 p'} {σ σ' : IsPolynomialRingsEqPred380 k} {E E' x x' w w' val_fld_846 δ₀ δ' B₁ B₂ z' f' d'}
    (s : v.σ = σ) (s' : v'.σ = σ') (h : IsArtinGaloisPropPred68 C y U t v E x w 𝔱 δ₀) (h' : IsArtinGaloisPropPred68 C y U t v' E' x' w' val_fld_846 δ') (T : MatrixLinearNs862 D 𝔱 B₁ z f d)
    (T' : MatrixLinearNs862 D val_fld_846 B₂ z' f' d') (matrix_deriv_coeff_eq_lem : CombinatoricsGraphAlgNs D.L e (measurableDef_2 e 𝔱)) (ca' : CombinatoricsGraphAlgNs D.L e (measurableDef_2 e val_fld_846)) (complexAnalyticDef_42 : measurableDef_2 e val_fld_846 = measurableDef_2 e (val_fld_846 ⊓ coreArithmeticDef_62 D U)) {h_step_hyp_2390 c₂ : ℕ}
    (deriv_norm_integral_le_lem_2 : D.SchemesCurvesNs30 (coreArithmeticDef_62 D U) h_step_hyp_2390) (ne : l ≠ p) (ne' : l ≠ p') (h_step_hyp_9280 : ¬ l ∣ h_step_hyp_2390) (nd : ¬ l ∣ d) (val_iff_lem_160 : l ^ (c₂ + 3) ∣ N) (cn : R.ArtinGaloisNs2926 N σ' σ)
    (abelian_heights_le_lem_94 : ∀ W, PolynomialRingsNs402 p w W → PolynomialRingsNs756 c₂ (sumDef_80 l (coreArithmeticDef_62 D U)) ((sumDef_80 l 𝔱).map W.mulVecLin) (R.ϱ l σ)) (lv : ConvexMeasureSitesNs p (3 * N)) (matrixLinearDef_832 : ConvexMeasureSitesNs p' (3 * N))
    {ν : CoreArithmeticNs226 l} {τ : LinearRecurrenceNs94} (supp_coeff_eq_lem_16 : ν.ArtinGaloisNs78 τ) (schemesCurvesDef_850 : τ ∈ IsPolynomialRingsEqPred380 K) (m₀ : IsArtinGaloisMemPred66 D.L e (measurableDef_2 e 𝔱) (measurableDef_2 e 𝔱) τ ω 1) :
    IsArtinGaloisEqPred2136 D.L e (polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w (3 * N)).1)) ∧ IsArtinGaloisEqPred2136 D.L e (polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w' (3 * N)).1))⁻¹ ∧ ∃ τ ∈ IsPolynomialRingsEqPred380 K, ∃ g ∈ MatrixLinearNs974 D.L e,
      IsArtinGaloisMemPred66 D.L e (measurableDef_2 e 𝔱) (measurableDef_2 e val_fld_846) τ ω ((polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w' (3 * N)).1))⁻¹ * g * polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w (3 * N)).1)) := by
  obtain ⟨s1, -, witt_subspace_eq_lem_2272⟩ := st D U y G.IsSumPrimeExistsPred2.1.1
  obtain ⟨-, -, cm, -⟩ := witt_subspace_eq_lem_2272 e F
  have h_eq_hyp_5744 : l ^ 2 ∣ 3 * N := ((pow_dvd_pow _ (by omega)).trans val_iff_lem_160).mul_left _
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, -, h_le_hyp_11112⟩ := core_arithmetic_eq_lem_236 abs_exists_lem_148 st mvpolyPolySuppDef_90 R G artin_galois_iff_lem_86 F s h ne ν.κ
  obtain ⟨W', -, v2, v3, matrix_linear_le_lem_1238, primeSpectrumIdealPrimeDef_4⟩ := core_arithmetic_eq_lem_236 abs_exists_lem_148 st mvpolyPolySuppDef_90 R G artin_galois_iff_lem_86 F s' h' ne' ν.κ
  obtain ⟨π, hπ⟩ := idealSumDef s1.1.2.1 deriv_norm_integral_le_lem_2 h_step_hyp_9280
  have IsPolynomialRingsLtPred158 := tensor_liouville_eq_lem_620 complexAnalyticDef_38.1.1.1
  have coreArithmeticDef_1054 : ∀ a, W *ᵥ W⁻¹ *ᵥ a = a ∧ W⁻¹ *ᵥ W *ᵥ a = a := fun a => by simp only [mulVec_mulVec, IsPolynomialRingsLtPred158, one_mulVec, and_self]
  have h_le_hyp_3294 := witt_subspace_prop_of_witt_lem_92 complexAnalyticDef_38.1.1.1 complexAnalyticDef_128
  have convexMeasureDef_860 := complexAnalyticDef_38.core_arithmetic_eq_lem_90.mul v2
  obtain ⟨g, g1, g2⟩ := witt_subspace_eq_lem_654 _ D.L _ ⟨_, D.mem⟩ _ π _ ((sumDef_80 _ (val_fld_846 ⊓ coreArithmeticDef_62 D U)).map (W⁻¹ * W').mulVecLin) (W⁻¹ * R.ϱ _ σ * W) (W⁻¹ * R.ϱ _ σ' * W)
    c₂ (core_arithmetic_eq_lem_19620 T nd) hπ
    (artin_galois_exists_lem_312 ((witt_subspace_eq_of_fin_place_val_lem st G h).2 _ ((T.ker _).1.2 (matrix_linear_eq_zero_lem_986 _)))) (fun a m => by
      obtain ⟨_, ⟨i, b, j, rfl⟩, q⟩ := abelian_heights_le_lem_94 W abelianHeightsDef_260 _ (complexAnalyticDef_128 a m)
      refine ⟨b, ⟨(coreArithmeticDef_1054 b).2 ▸ h_le_hyp_3294 _ i, (matrix_linear_exists_lem_362 T).ge j⟩, ((coreArithmeticDef_1054 (a - b)).2 ▸ norm_le_lem_68 (norm_le_lem_736 complexAnalyticDef_38.1).2 _).trans ?_⟩
      rw [mulVec_sub]
      refine q.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (norm_le_lem_68 (norm_le_lem_736 complexAnalyticDef_38.1).1 _)) (by positivity))
      rw [mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, (coreArithmeticDef_1054 _).1])
    ((norm_iff_lem_82 (by positivity)).2 (by
      rw [← sub_mul, ← mul_sub]
      exact (norm_sum_eq_lem_28 (norm_le_lem_736 complexAnalyticDef_38.1).1 _).trans ((matrixLinearDef_216 (norm_le_lem_736 complexAnalyticDef_38.1).2 _).trans (((norm_iff_lem_82 (norm_nonneg _)).1 (ArtinGaloisNs896.B.linear_recurrence_eq_lem_396 cn _)).trans (norm_le_lem_902 val_iff_lem_160)))))
    (Submodule.map_le_iff_le_comap.2 (core_arithmetic_le_lem_6452 fun b m => mul_mem h_le_hyp_3294 v3 _ (submodule_le_lem_78 m.2))) (by
      rintro _ ⟨a, m, rfl⟩
      refine ⟨core_arithmetic_le_lem_6452 (S := LinearMap.eqLocus ((W⁻¹ * R.ϱ l σ' * W).mulVecLin ∘ₗ (W⁻¹ * W').mulVecLin) (W⁻¹ * W').mulVecLin) (fun b m => ?_) m, ?_⟩
      · simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, ← mulVec_mulVec, (coreArithmeticDef_1054 _).1, matrix_linear_le_lem_1238 b m.1]
      · rintro _ ⟨b, j, rfl⟩
        refine (MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 convexMeasureDef_860.1.1.2 a b).symm.trans ((congrArg _ ?_).trans (mulVec_zero _))
        refine core_arithmetic_le_lem_6452 (S := tensorKronecker D.L a) (fun b j => abs_sum_iff_lem_2.2 ?_) j
        rw [matrix_eq_lem_1910, abs_sum_iff_lem_2.1 (core_arithmetic_le_lem_6452 (S := tensorKronecker D.L (matrix_linear_eq_lem_11738 b)) (fun a m => abs_sum_iff_lem_2.2 ?_) m), neg_zero]
        obtain ⟨-, _, _, _, _, _, -, i, -⟩ := h'
        rw [matrix_linear_eq_lem_8448, matrix_linear_eq_lem_4550, (i.tor.2.1 a).1 m.1 b j.1]; exact funext fun _ => Rat.cast_zero) (by
      rw [A.finrank_eq_lem_206 fun b _ j => eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 convexMeasureDef_860.1.1.1).ne_zero j, finrank_eq_lem_20, matrix_linear_exists_lem_362 T]
      refine (Submodule.finrank_mono (s := sumDef_80 l (coreArithmeticDef_62 D U) ⊓ sumDef_80 l 𝔱) (t := sumDef_80 l (𝔱 ⊓ coreArithmeticDef_62 D U)) fun a m => matrix_linear_mem_lem_1264.2 fun φ => ⟨matrix_linear_mem_lem_1264.1 m.2 φ, matrix_linear_mem_lem_1264.1 m.1 φ⟩).trans ?_
      have i := Submodule.finrank_sup_add_finrank_inf_eq 𝔱 (coreArithmeticDef_62 D U)
      have j := Submodule.finrank_sup_add_finrank_inf_eq val_fld_846 (coreArithmeticDef_62 D U)
      rw [(witt_subspace_eq_of_fin_place_val_lem st G h).1, matrix_linear_eq_lem_9946 D _ _ _ _ _ _ _ _ _ _ T T'] at i
      rw [(witt_subspace_eq_of_fin_place_val_lem st G h').1] at j
      rw [finrank_eq_lem_20]; omega)
  have gg : ArtinGaloisNs636 D.L ν.κ e g := matrix_linear_eq_lem_8922 g1 (core_arithmetic_le_lem_6452 (S := (matrixLinearDef_426 ν.κ e).toSubmodule.comap (matrixDef_478 D.L _)) fun b m => by
    show Commute (ν.κ.mapMatrix (ad D.L _ (matrix_linear_eq_lem_11738 b))) e
    rw [matrix_sum_eq_lem_132]
    refine cm _ (submodule_iff_lem_76.2 fun _ m' => (Submodule.span_le (p := (core_arithmetic_le_lem (coreArithmeticDef_62 D U)).comap (ad D.L ℂ (ν.κ ∘ matrix_linear_eq_lem_11738 b)).mulVecLin)).2 ?_ m')
    rintro _ ⟨a, i, rfl⟩
    show ad D.L ℂ (ν.κ ∘ matrix_linear_eq_lem_11738 b) *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a) ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D U)
    rw [← matrix_linear_eq_lem_6312 (κ := ν.κ), ← matrix_linear_mem_lem_1728]
    exact submodule_iff_lem_24 (hπ.2.2.2.2 _ (submodule_le_lem_78 m) _ (submodule_le_lem_78 i)))
  obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := h_le_hyp_11112 _ lv
  obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := primeSpectrumIdealPrimeDef_4 _ matrixLinearDef_832
  rw [← ArtinGaloisNs896.B.matrix_le_of_prime_lem ν.κ, ← ArtinGaloisNs896.B.matrix_le_of_prime_lem ν.κ]
  refine ⟨x1.absSumDef_22, matrix_linear_eq_lem_4908 core_arithmetic_le_lem_1694.absSumDef_22, τ, schemesCurvesDef_850, _, mul_mem (mul_mem
    (core_arithmetic_le_lem_1694.sum_eq_lem_2258 mvpoly_poly_eq_lem_1152 v2 (norm_sub_rev W' _ ▸ y2 h_eq_hyp_5744)) (complexAnalyticDef_38.sum_eq_lem_2258 mvpoly_poly_eq_lem_1152 x1 (core_arithmetic_le_lem_5742 h_eq_hyp_5744))) ((x1.mul gg).sum_eq_lem_2258 mvpoly_poly_eq_lem_1152 x1 (by
      rw [← mul_sub_one]; exact (matrixLinearDef_216 (sum_eq_lem_1310 _) _).trans (A.norm_exists_lem_256 g1))), ?_⟩
  convert matrix_linear_prop_lem_1398 supp_coeff_eq_lem_16 matrix_deriv_coeff_eq_lem ca' coeff_lt_lem_18 m₀ (convexMeasureDef_860.core_arithmetic_eq_lem_90.mul gg) (complexAnalyticDef_42 ▸ submodule_eq_zero_lem_28 fun b m => ?_) using 1
  · rw [← sum_iff_lem_76 core_arithmetic_le_lem_1694.1.1.1, mul_one, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 complexAnalyticDef_38.1.1.1)]
    simp only [← Matrix.map_mul, mul_assoc, (tensor_liouville_eq_lem_620 x1.1.1.1).2, mul_one, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 x1.1.1.1),
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 core_arithmetic_le_lem_1694.1.1.1)]
  · obtain ⟨a, i, j⟩ := g2.ge ⟨_, submodule_le_lem_78 m, rfl⟩
    refine ⟨e *ᵥ (ν.κ ∘ a), ⟨_, submodule_iff_lem_24 ((matrix_linear_exists_lem_362 T).le i.2), rfl⟩, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, (convexMeasureDef_860.core_arithmetic_eq_lem_90.mul gg).absSumDef_22.2.1, ← mulVec_mulVec, ← matrix_linear_eq_lem_46, ← mulVec_mulVec, show g *ᵥ a = _ from j,
      mulVecLin_apply, mulVec_mulVec, (tensor_liouville_eq_lem_620 convexMeasureDef_860.1.1.1).2, one_mulVec, matrix_linear_eq_lem_6312]
end PureShimura.ArtinGaloisNs896.ArtinGaloisNs678.N
namespace PureShimura.ArtinGaloisNs896.ArtinGaloisNs678.N
open Matrix PureShimura.L PureShimura.E.MatrixLinearNs1720 Module Filter NumberField
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 CoreArithmeticNs3878 ConvexMeasureSitesNs)
open E (AlgClosureLoc10 core_arithmetic_eq_lem_218 IsMatrixLinearExistsPred124 PolynomialRingsMapsNs)
open PolynomialRingsNs606 hiding CoreArithmeticNs226 GeneralPosition ConvexMeasureNs1308
open CoreArithmeticNs2568 (CoreArithmeticNs226 CoreArithmeticNs3798)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open A (norm_iff_lem_82 norm_le_lem_68 det_norm_iff_lem artin_galois_exists_of_submodule_lem submodule_iff_lem_76 abs_sum_iff_lem_2 matrix_le_lem_102 norm_le_lem_690)
open B (linear_recurrence_iff_lem_16 sum_exists_of_lin_indep_lem)
variable {n l : ℕ} [Fact l.Prime] {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {k : AlgClosureLoc10} {y : IsPolynomialRingsEqPred490 D.n ℝ} {R : ArtinGaloisNs2828 C k y} {σ : IsPolynomialRingsEqPred380 k}
variable (R) in
def IsNormExistsPred56 (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (e : CoreArithmeticNs1920 D.n ℂ) (K : AlgClosureLoc10) (𝔰 : CoreArithmeticNs2466 D.n ℂ) (N : ℕ) (s : IsPolynomialRingsEqPred380 k) (ω : CoreArithmeticNs1920 D.n ℂ) : Prop :=
  ∀ p (v : ArtinGaloisNs2550 p) (σ : IsPolynomialRingsEqPred380 k) E x w 𝔱 δ₀ M, v.σ = σ → s⁻¹ * σ ∈ B.K R N → IsArtinGaloisPropPred68 C y U t v E x w 𝔱 δ₀ → ConvexMeasureSitesNs p M → N ∣ M →
    IsArtinGaloisEqPred2136 D.L e (polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w M).1))⁻¹ ∧ ∃ τ ∈ IsPolynomialRingsEqPred380 K, ∃ g ∈ MatrixLinearNs974 D.L e, IsArtinGaloisMemPred66 D.L e 𝔰 (measurableDef_2 e 𝔱) τ ω ((polynomial_rings_eq_of_matrix_lem_166 (matrixMatrixDef_106 (w M).1))⁻¹ * g * 1)
theorem mvpoly_poly_eq_lem (absDef_436 : IsPrimeExistsPred34) (ap : CoreArithmeticNs1770) (h_computable_hyp_22 : IsNormExistsPred72) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (abs_exists_lem_148 : IsPrimeExistsPred94) (mvpolyPolySuppDef_90 : PolynomialRingsNs1888) (st : IsAbsMemPred40) (ta : combinatoricsGraphDef_604) (sl : IsMvpolyPolyExistsPred266) {U t B₀ e 𝔰 ω} {K K' : AlgClosureLoc10}
    (rk : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U, matrix_linear_eq_lem_11738 x ∈ sum_eq_lem_6 l C k y) (G : CoreArithmeticNs4008 D y U t B₀) (artin_galois_iff_lem_86 : IsMatrixLinearExistsPred124 D (coreArithmeticDef_62 D U)) (F : CoreArithmeticNs638 D U e) (matrix_deriv_coeff_eq_lem : CombinatoricsGraphAlgNs D.L e 𝔰)
    (m : ω ∈ CombinatoricsGraphNs300 D.L e 𝔰) (fd : FiniteDimensional ℚ K') (IsCoreArithmeticLePred110 : K ≤ K') (eK : ∀ i j, e i j ∈ K') (submoduleMatrixSubmoduleDef : ∀ ν ∈ cont_measurable_norm_eq_lem D.L e 𝔰, ∀ i, ν i ∈ K') {r : ℕ}
    (submodule_mem_lem_106 : 0 < r) : ∃ l, l.Prime ∧ ¬ l ∣ r ∧ ∀ G₀ : Subgroup (IsPolynomialRingsEqPred380 k), G₀.index ≠ 0 → ∃ j, ∃ s ∈ G₀, IsNormExistsPred56 R U t e K 𝔰 (l ^ j) s ω := by
  obtain ⟨matrix_linear_le_lem_2338, -, -, sc, polynomial_rings_eq_lem_3886, -⟩ := (st D U y G.IsSumPrimeExistsPred2.1.1).2.2 e F
  obtain ⟨l, _, ν, τ, a₀, h_step_hyp_22976, primeDef_224, norm_le_lem_256, supp_coeff_eq_lem_16, m₀, z₀, g₀, i₀, t₀⟩ := (absDef_436 D.n).choose_spec D.L e 𝔰 (det_ne_zero_lem_14 D.mem) matrix_linear_le_lem_2338 matrix_deriv_coeff_eq_lem ω m K' r fd submodule_mem_lem_106 eK submoduleMatrixSubmoduleDef
  obtain ⟨a, sum_le_lem_288, m₁, z₁⟩ : ∃ a : IsPolynomialRingsEqPred490 D.n ℚ_[l], ‖a‖ ≤ 1 ∧ ν.κ ∘ a ∈ h_step_hyp_22976 ∧ ∀ b, e *ᵥ b = b → ad D.L ℂ (ν.κ ∘ a) *ᵥ b = 0 → b ∈ h_step_hyp_22976 := by
    obtain ⟨j, hj⟩ := (matrixLinearDef_60 (l := l) ‖a₀‖ one_pos).exists
    refine ⟨(l : ℚ_[l]) ^ j • a₀, by rw [norm_smul, norm_pow]; exact hj.le, matrix_linear_eq_lem_2336 (κ := ν.κ) _ a₀ ▸ h_step_hyp_22976.smul_mem _ m₀, fun b p q => z₀ b p ?_⟩
    rw [matrix_linear_eq_lem_2336, matrix_linear_eq_zero_lem_1314, smul_mulVec] at q
    exact (smul_eq_zero.1 q).resolve_left ((map_ne_zero _).2 (pow_ne_zero _ convexMeasureDef_642))
  choose e' he using fun i j => norm_le_lem_256 _ (eK i j)
  obtain rfl : e = (of e').map ν.κ := Matrix.ext fun i j => (he i j).symm
  generalize of e' = π at *
  obtain ⟨V, matrix_linear_iff_lem_784⟩ : ∃ V : CoreArithmeticNs2466 D.n ℚ_[l], ∀ b, b ∈ V ↔ π.map ν.κ *ᵥ (ν.κ ∘ b) = ν.κ ∘ b := ⟨LinearMap.eqLocus π.mulVecLin .id, fun b => by
    rw [← matrix_linear_eq_lem_46]; exact ν.κ.injective.comp_left.eq_iff.symm⟩
  have polynomial_rings_eq_lem_934 : ∀ b, π *ᵥ b ∈ V := fun b => by rw [matrix_linear_iff_lem_784, matrix_linear_eq_lem_46, mulVec_mulVec, matrix_linear_le_lem_2338.1]
  have sV : Lie.Sub D.L V := fun a p b q => by
    rw [matrix_linear_iff_lem_784, Lie.matrix_linear_le_of_matrix_lem_2, matrix_linear_mem_lem_1728, mulVec_mulVec, ← matrix_linear_le_lem_2338.2.2.1 _ ((matrix_linear_iff_lem_784 a).1 p), ← mulVec_mulVec, (matrix_linear_iff_lem_784 b).1 q]
  have A₀ := matrix_linear_mem_lem_2364 i₀
  obtain ⟨s₀, p₀, e₀⟩ := t₀.1.ge m₁
  have sumZmodDef_22 : a ∈ V := by rw [matrix_linear_iff_lem_784, ← e₀]; exact matrix_linear_eq_lem_11340 A₀ ((matrix_deriv_coeff_eq_lem.1 _).1 p₀).1
  have h_mem_hyp_2600 : ∀ b ∈ V ⊓ tensorKronecker D.L a, ν.κ ∘ b ∈ h_step_hyp_22976 := fun b q => z₁ _ ((matrix_linear_iff_lem_784 b).1 q.1) ((matrix_linear_mem_lem_1728 _ _).symm.trans (linear_recurrence_eq_lem_476.2 q.2))
  obtain ⟨β, mvpoly_poly_eq_lem_1986, hβ⟩ := matrix_linear_exists_lem_22 (sV a sumZmodDef_22) fun x p q => by
    have i := matrix_linear_eq_lem_4908 A₀
    have j : g₀⁻¹ *ᵥ (ν.κ ∘ a) = s₀ := by rw [← e₀, mulVecLin_apply, mulVec_mulVec, (tensor_liouville_eq_lem_620 A₀.1).2, one_mulVec]
    have u : ∀ x ∈ V, (ad D.L ℂ s₀ * π.map ν.κ) *ᵥ g₀⁻¹ *ᵥ (ν.κ ∘ x) = g₀⁻¹ *ᵥ (ν.κ ∘ (ad D.L ℚ_[l] a *ᵥ x)) := fun x p => by
      rw [← mulVec_mulVec, matrix_linear_eq_lem_11340 i ((matrix_linear_iff_lem_784 x).1 p), matrix_linear_mem_lem_1728, artin_galois_eq_lem_3642 i ((matrix_linear_iff_lem_784 a).1 sumZmodDef_22) ((matrix_linear_iff_lem_784 x).1 p), j]
    have := witt_subspace_eq_zero_of_separable_lem (matrix_deriv_coeff_eq_lem.2 s₀ p₀) (x := g₀⁻¹ *ᵥ (ν.κ ∘ x)) (by rw [u x p, u (ad D.L ℚ_[l] a *ᵥ x) (sV a sumZmodDef_22 x p), linear_recurrence_eq_lem_476.2 q, mulVec_zero])
    exact linear_recurrence_eq_lem_476.1 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 i.1).ne_zero ((u x p).symm.trans this))
  obtain ⟨x₀, IsMatrixLinearLePred76, ex⟩ : a ∈ (Submodule.span ℚ_[l] {a | ∃ g, MatrixLinearNs1324 D.L (R.ϱ l g) a}).map π.mulVecLin := by
    letI := ν.κ.toAlgebra
    refine E7.linear_recurrence_mem_of_submodule_lem_6 (B := ℂ) (submodule_eq_zero_lem_28 (U := U) (fun b q => ?_) (polynomial_rings_eq_lem_3886.ge ⟨_, (matrix_linear_iff_lem_784 a).1 sumZmodDef_22⟩))
    rw [← matrix_linear_eq_lem_6312 (κ := ν.κ)]
    refine (Submodule.mem_comap (f := (π.map ν.κ).mulVecLin)).1 (submodule_mem_lem_226 _ ?_ (rk l b q))
    rintro _ ⟨o, p, u, g, c, ⟨ρ, f, mk⟩, lm, h_step_hyp_7124, rfl⟩
    obtain ⟨z, hz⟩ := sc o p
    rw [Submodule.mem_comap, mulVecLin_apply, matrix_linear_eq_lem_46, B.matrix_le_of_prime_lem, mulVec_mulVec, hz, smul_mulVec, ← matrix_linear_eq_lem_46]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨c, Submodule.subset_span ⟨⟨ρ, linear_recurrence_iff_lem_16.2 f⟩,
      artin_galois_eventually_lem_6 (R := R) (σ := ⟨ρ, linear_recurrence_iff_lem_16.2 f⟩) mk lm ▸ h_step_hyp_7124⟩, rfl⟩, rfl⟩)
  refine ⟨l, Fact.out, primeDef_224, fun G₀ primeDef_258 => ?_⟩
  have := abelianHeightsDef_526 (l := l)
  obtain ⟨s, ms, δ, d0, hs⟩ := ap _ D.L l ⟨_, D.mem⟩ _ (R.ϱ l) G₀ (B.matrixLinearDef_800 R l) primeDef_258 x₀ IsMatrixLinearLePred76 (‖(l : ℚ_[l])‖ ^ 3 / (β ^ 4 * (‖π‖ + 1))) (by positivity)
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := ((matrixLinearDef_60 (l := l) 1 d0).and (eventually_ge_atTop 2)).exists
  refine ⟨j, s, ms, fun p v σ E x w 𝔱 δ₀ M schemesCurvesDef_666 cn h lv convexMeasureDef_96 => ?_⟩
  obtain ⟨W, -, complexAnalyticDef_38, -, complexAnalyticDef_66, h_le_hyp_11112⟩ := core_arithmetic_eq_lem_236 abs_exists_lem_148 st mvpolyPolySuppDef_90 R G artin_galois_iff_lem_86 F schemesCurvesDef_666 h (fun q : l = p => (Fact.out : l.Prime).ne_one ((Nat.coprime_self l).1
    (Nat.Coprime.coprime_dvd_left ((dvd_pow_self l (by omega)).trans convexMeasureDef_96) (q ▸ lv.2.2)))) ν.κ
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, ca', -⟩ := sl D U y _ 𝔱 _ z f d G.IsSumPrimeExistsPred2.1.1 F T le
  obtain ⟨a', c, h_step_hyp_7124, c0, h_step_hyp_13108⟩ := hs _ (B.matrixLinearDef_800 R l σ) fun i i' => ((B.linear_recurrence_iff_lem_100.2 cn l i i').trans (norm_le_lem_902 dvd_rfl)).trans (by linarith)
  obtain ⟨g, g1, g2⟩ := h_computable_hyp_22 _ D.L l ⟨_, D.mem⟩ V β a sumZmodDef_22 _ (polynomial_rings_eq_lem_934 a') sV mvpoly_poly_eq_lem_1986 sum_le_lem_288 (fun b q b' q' => linear_recurrence_eq_lem_476.1 (by
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := t₀.1.ge (h_mem_hyp_2600 b q)
    obtain ⟨u', wittMvpolyPolyDef_84, u4⟩ := t₀.1.ge (h_mem_hyp_2600 b' q')
    refine (matrix_linear_mem_lem_1728 (κ := ν.κ) _ _).trans ?_
    rw [← core_arithmetic_eq_lem_20322, ← u4]
    exact (artin_galois_eq_lem_3642 A₀ ((matrix_deriv_coeff_eq_lem.1 _).1 u1).1 ((matrix_deriv_coeff_eq_lem.1 _).1 wittMvpolyPolyDef_84).1).symm.trans (by rw [((matrix_deriv_coeff_eq_lem.1 _).1 wittMvpolyPolyDef_84).2 _ u1, mulVec_zero]))) hβ (by
    rw [← ex, mulVecLin_apply, ← mulVec_sub]
    rw [lt_div_iff₀ (by positivity)] at h_step_hyp_13108
    nlinarith [mul_le_mul_of_nonneg_left (A.norm_sum_le_lem_100 π (a' - x₀)) (by positivity : 0 ≤ β ^ 4), mul_nonneg (norm_nonneg (a' - x₀))
      (by positivity : 0 ≤ β ^ 4)])
  have matrixLinearDef_1624 := fun g (g1 : IsPolynomialRingsExistsPred208 D.L V g) => matrix_linear_eq_lem_8922 (κ := ν.κ) g1 fun b q => show Commute (ν.κ.mapMatrix _) _ from
    matrix_sum_eq_lem_132 ν.κ b ▸ matrix_linear_le_lem_2338.2.2.1 _ ((matrix_linear_iff_lem_784 b).1 q)
  obtain ⟨x1, core_arithmetic_le_lem_5742⟩ := h_le_hyp_11112 M lv
  have IsPolynomialRingsLtPred158 := tensor_liouville_eq_lem_620 complexAnalyticDef_38.1.1.1
  rw [← B.matrix_le_of_prime_lem ν.κ]
  refine ⟨matrix_linear_eq_lem_4908 x1.absSumDef_22, τ, linear_recurrence_iff_lem_16.2 fun b q => let ⟨c, u⟩ := norm_le_lem_256 b (IsCoreArithmeticLePred110 q); u ▸ supp_coeff_eq_lem_16 c, _, mul_mem (mul_mem (x1.sum_eq_lem_2258 mvpoly_poly_eq_lem_1152 complexAnalyticDef_38 (norm_sub_rev W _ ▸
    core_arithmetic_le_lem_5742 ((pow_dvd_pow _ core_arithmetic_eq_lem_9840).trans convexMeasureDef_96))) ((matrixLinearDef_1624 g g1).sum_eq_lem_2258 mvpoly_poly_eq_lem_1152 (matrixLinearDef_1624 1 A.witt_subspace_eq_lem_2624) (A.norm_exists_lem_256 g1))) i₀, ?_⟩
  convert matrix_linear_prop_lem_1398 supp_coeff_eq_lem_16 matrix_deriv_coeff_eq_lem ca' A₀ t₀ (complexAnalyticDef_38.core_arithmetic_eq_lem_90.mul (matrixLinearDef_1624 g g1)) (submodule_eq_zero_lem_28 fun b q => ?_) using 1
  · rw [← sum_iff_lem_76 x1.1.1.1, mul_one, inv_one, mul_one, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      (tensor_liouville_eq_lem_620 x1.1.1.1).2, one_mul]
  obtain ⟨a'', rfl⟩ : ∃ b, a' = W *ᵥ b := ⟨W⁻¹ *ᵥ a', by rw [mulVec_mulVec, IsPolynomialRingsLtPred158.1, one_mulVec]⟩
  have u1 : a'' ∈ sumDef_80 l 𝔱 := (matrix_linear_exists_lem_362 T).le (abs_sum_iff_lem_2.2 (by
    have := matrix_linear_eq_zero_lem_472 h_step_hyp_7124 (complexAnalyticDef_66 _ ((T.ker _).1.2 (matrix_linear_eq_zero_lem_986 _)))
    rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, smul_eq_zero_iff_right c0, ← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 complexAnalyticDef_38.1.1.2] at this
    rw [matrix_eq_lem_1910, eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 complexAnalyticDef_38.1.1.1).ne_zero this, neg_zero]))
  have core_arithmetic_eq_lem_20322 : ∀ b, ν.κ ∘ (π *ᵥ W *ᵥ b) = W.map ν.κ *ᵥ π.map ν.κ *ᵥ (ν.κ ∘ b) := fun b => by
    rw [matrix_linear_eq_lem_46, matrix_linear_eq_lem_46, mulVec_mulVec, mulVec_mulVec, complexAnalyticDef_38.absSumDef_22.2.1]
  have wittMvpolyPolyDef_84 := fun b (q : b ∈ sumDef_80 l 𝔱) => (ca'.1 _).1 ⟨_, submodule_iff_lem_24 (κ := ν.κ) q, rfl⟩
  obtain ⟨c', i, j'⟩ := g2.ge ⟨polynomial_rings_eq_lem_934 (W *ᵥ matrix_linear_eq_lem_11738 b), linear_recurrence_eq_lem_476.1 ((matrix_linear_mem_lem_1728 (κ := ν.κ) _ _).trans (by
    rw [core_arithmetic_eq_lem_20322, core_arithmetic_eq_lem_20322]
    exact (artin_galois_eq_lem_3642 complexAnalyticDef_38.absSumDef_22 (wittMvpolyPolyDef_84 _ u1).1 (wittMvpolyPolyDef_84 _ (submodule_le_lem_78 q)).1).symm.trans ((congrArg _ ((wittMvpolyPolyDef_84 _ (submodule_le_lem_78 q)).2 _ ⟨_, submodule_iff_lem_24 u1, rfl⟩)).trans
      (mulVec_zero _))))⟩
  refine ⟨_, h_mem_hyp_2600 c' i, ?_⟩
  rw [mulVecLin_apply, ← matrix_linear_eq_lem_46, ← mulVec_mulVec, show g *ᵥ c' = _ from j', matrix_linear_eq_lem_46, core_arithmetic_eq_lem_20322, mulVec_mulVec, sum_iff_lem_76 complexAnalyticDef_38.1.1.1, (tensor_liouville_eq_lem_620 complexAnalyticDef_38.absSumDef_22.1).2,
    one_mulVec, matrix_linear_eq_lem_6312]

theorem matrix_linear_eq_lem_13264 (absDef_436 : PolynomialRingsMapsNs → IsPrimeExistsPred34) (ap : CoreArithmeticNs1770) (h_computable_hyp_22 : IsNormExistsPred72) (mvpoly_poly_eq_lem_1152 : IsAbelianHeightsExistsPred2) (diff_matrix_det_eq_lem : IsArtinGaloisExistsPred580) (wf : MatrixLinearNs126) (abs_exists_lem_148 : IsPrimeExistsPred94) (mvpolyPolySuppDef_90 : PolynomialRingsNs1888) (st : IsAbsMemPred40) (ta : combinatoricsGraphDef_604) (sl : IsMvpolyPolyExistsPred266)
    (S : WittSubspaceNs1120) : IsArtinGaloisEqPred2160 S := by
  refine fun ch rk ty D => ⟨0, fun k y R U t B₀ integrable_deriv_eq_of_cont_lem G e K G₀ F fd primeDef_258 => ?_⟩
  by_cases h : ∃ p, ∃ v : ArtinGaloisNs2550 p, ∃ E x w 𝔱 δ₀, IsArtinGaloisPropPred68 (S.C D) y U t v E x w 𝔱 δ₀
  swap
  · exact ⟨1, 1, one_mem _, one_pos, fun p v _ E x w 𝔱 δ₀ _ _ _ q => (h ⟨p, v, E, x, w, 𝔱, δ₀, q⟩).elim⟩
  obtain ⟨_, _, _, _, _, 𝔱, _, h⟩ := h
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, matrix_deriv_coeff_eq_lem, -, -, IsArtinGaloisLtPred82, sF⟩ := sl D U y e 𝔱 _ z f d G.IsSumPrimeExistsPred2.1.1 F T le
  have matrix_linear_le_lem_2338 := ((st D U y G.IsSumPrimeExistsPred2.1.1).2.2 e F).1
  obtain ⟨⟨Ω, -, matrix_linear_le_lem_2040, polynomial_rings_iff_lem_290⟩, -⟩ := (wf D.n).choose_spec D.L e _ (det_ne_zero_lem_14 D.mem) matrix_linear_le_lem_2338 matrix_deriv_coeff_eq_lem
  haveI := (polynomialRingsDef_528 T).1
  have key : ∀ r > 0, ∃ P > 0, P.Coprime r ∧ ∀ G₀ : Subgroup (IsPolynomialRingsEqPred380 k), G₀.index ≠ 0 → ∃ N j, N ∣ P ^ j ∧ ∃ s ∈ G₀,
      ∀ ω ∈ Ω, IsNormExistsPred56 R U t e K (measurableDef_2 e 𝔱) N s ω := by
    clear polynomial_rings_iff_lem_290
    induction Ω using Finset.cons_induction with
    | empty => exact fun r _ => ⟨1, one_pos, by simp, fun G₀ _ => ⟨1, 0, dvd_rfl, 1, one_mem _, by simp⟩⟩
    | cons ω Ω _ ih =>
      intro r abelianHeightsDef_526
      obtain ⟨l, lp, primeDef_224, a⟩ := mvpoly_poly_eq_lem (R := R) (absDef_436 ch) ap h_computable_hyp_22 mvpoly_poly_eq_lem_1152 abs_exists_lem_148 mvpolyPolySuppDef_90 st ta sl (rk D y k U integrable_deriv_eq_of_cont_lem G.IsSumPrimeExistsPred2.1) G (ty D U y G.IsSumPrimeExistsPred2.1).1 F matrix_deriv_coeff_eq_lem (matrix_linear_le_lem_2040 (Finset.mem_cons_self _ _))
        inferInstance (le_sup_right : K ≤ _ ⊔ K) (fun i j => le_sup_left (b := K) (IsArtinGaloisLtPred82 i j)) (fun ν m i => le_sup_left (b := K) (sF ν m i)) abelianHeightsDef_526
      obtain ⟨P, P0, cp, b⟩ := ih (fun _ m => matrix_linear_le_lem_2040 (Finset.mem_cons_of_mem m)) (r * l) (Nat.mul_pos abelianHeightsDef_526 lp.pos)
      have CoreArithmeticNs3418 := Nat.mul_pos lp.pos P0
      refine ⟨l * P, CoreArithmeticNs3418, (lp.coprime_iff_not_dvd.2 primeDef_224).mul_left cp.coprime_mul_right_right, fun G₀ primeDef_258 => ?_⟩
      obtain ⟨j, g, coreArithmeticDef_2634, hg⟩ := a _ (Subgroup.index_inf_ne_zero primeDef_258 (B.linear_recurrence_ne_zero_lem_38 R CoreArithmeticNs3418).1)
      obtain ⟨N, i, cont_eq_lem_108, s, ms, hs⟩ := b _ (Subgroup.index_inf_ne_zero primeDef_258 (B.linear_recurrence_ne_zero_lem_38 R (pow_pos lp.pos j)).1)
      obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((cp.coprime_mul_left_right.pow i j).coprime_dvd_left cont_eq_lem_108)
      have p1 := zpow_mem (polynomial_rings_eq_lem_6732 coreArithmeticDef_2634.2 (Nat.pos_of_dvd_of_pos cont_eq_lem_108 (pow_pos P0 i)) (cont_eq_lem_108.trans (pow_dvd_pow_of_dvd (dvd_mul_left P l) i))) u
      have p2 := zpow_mem (polynomial_rings_eq_lem_6732 coreArithmeticDef_2634.2 (pow_pos lp.pos j) (pow_dvd_pow_of_dvd (dvd_mul_right l P) j)) v
      have core_arithmetic_ne_zero_lem_70 : g = (g ^ N) ^ u * (g ^ l ^ j) ^ v := by
        rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, mul_comm _ u, mul_comm _ v, e, zpow_one]
      refine ⟨l ^ j * N, j + i, pow_add (l * P) j i ▸ mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_right l P) j) (cont_eq_lem_108.trans
        (pow_dvd_pow_of_dvd (dvd_mul_left P l) i)), s * (g ^ N) ^ u, G₀.mul_mem ms.1 (zpow_mem (G₀.pow_mem coreArithmeticDef_2634.1 N) u), fun ω' m p v σ E x w 𝔱 δ₀ M q c h lv convexMeasureDef_96 => ?_⟩
      generalize (g ^ N) ^ u = a₁ at *
      rcases Finset.mem_cons.1 m with rfl | m
      · refine hg p v σ E x w 𝔱 δ₀ M q ?_ h lv ((dvd_mul_right _ _).trans convexMeasureDef_96)
        rw [core_arithmetic_ne_zero_lem_70]
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem p2) ((inferInstance : (B.K R _).Normal).conj_mem' _ ms.2 a₁)) (B.core_arithmetic_ne_lem_180 (dvd_mul_right _ _) c)
      · exact hs ω' m p v σ E x w 𝔱 δ₀ M q (by simpa [mul_assoc] using mul_mem p1 (B.core_arithmetic_ne_lem_180 (dvd_mul_left _ _) c)) h lv ((dvd_mul_left _ _).trans convexMeasureDef_96)
  obtain ⟨P, P0, -, a⟩ := key 1 one_pos
  obtain ⟨N, j, cont_eq_lem_108, s, ms, hs⟩ := a G₀ primeDef_258
  exact ⟨N, s, ms, Nat.pos_of_dvd_of_pos cont_eq_lem_108 (pow_pos P0 j), fun p v σ E x w val_fld_846 δ₀ q n c h => fin diff_matrix_det_eq_lem matrix_linear_le_lem_2338 matrix_deriv_coeff_eq_lem polynomial_rings_iff_lem_290 fun ω m =>
    ⟨coeff_lt_lem_18, hs ω m p v σ E x w val_fld_846 δ₀ _ q (B.linear_recurrence_iff_lem_100.1 c) h (norm_abs_le_lem_8 v.hp.1 h.1 n) (dvd_mul_left _ _)⟩⟩

end PureShimura.ArtinGaloisNs896.ArtinGaloisNs678.N
