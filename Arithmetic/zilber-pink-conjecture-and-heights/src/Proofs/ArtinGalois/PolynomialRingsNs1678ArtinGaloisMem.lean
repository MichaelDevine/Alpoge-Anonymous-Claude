import Proofs.ArtinGalois.PolynomialRingsNs1678NormLeMatrix
import Proofs.MatrixLinear.MatrixLinearNs1352PolynomialRingsLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.PolynomialRingsNs1678
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K PureShimura.L PureShimura.CoreArithmeticNs1968.Q Filter Topology
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open Lie (MatrixLinearNs34)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : PolynomialRingsNs1658} {E : MatrixLinearNs718 s D} {q c : CoreArithmeticNs1920 s.s.N ℂ} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {Z a z : IsPolynomialRingsEqPred490 s.s.N ℂ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l}
  {U : MatrixLinearNs1520 D.n} {t : IsPolynomialRingsEqPred490 D.n ℤ} {N M : ℕ} {θ : CoreArithmeticNs1920 D.n ℚ} {K : IntermediateField ℚ ℂ} {g : CoreArithmeticNs3762.MatrixDetStruct4 C s.s K N} {ξ : g.R →+* ℂ}
open W (CombinatoricsGraphNs186)
open MatrixLinearNs1352 (card_eq_lem_560 core_arithmetic_eq_lem_16788 matrix_linear_eq_lem_13628 matrix_linear_eq_lem_3742)

theorem artin_galois_mem_lem_1026 (ch : PureShimura.N.PolynomialRingsMapsNs) (p : PolynomialRingsNs8 s E 0 y) (e : E *ᵥ mvpoly_poly_eq_lem_10 y = coeff_eq_lem_2 s)
    (h : ∀ Z, AbelianHeightsNs112 s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) : a = 0 := by
  have G := tac_step_4 s
  have h : ∀ Z, AbelianHeightsNs112 s.H s.μ ⊤ Z → MatrixLinearNs16 s.H s.μ ℂ *ᵥ ex s.H Z *ᵥ a = 0 := fun Z l => funext fun i => by
    rw [MatrixLinearNs16, mulVec_diagonal]; split_ifs with b <;> simp [h Z l i, *]
  have lo : ∀ v, AbelianHeightsNs112 s.H s.μ ⊤ (MatrixLinearNs16 s.H s.μ ℂ *ᵥ v) := fun v => matrix_linear_eq_lem_9566 (by rw [mulVec_mulVec, CoreArithmeticNs170]) fun _ _ => trivial
  have pm : ∀ v : IsPolynomialRingsEqPred490 s.s.N ℂ, LinearRecurrenceNs128 s.H {w | w ⬝ᵥ s.μ ≤ -1} v → MatrixLinearNs16 s.H s.μ ℂ *ᵥ v = v := fun v b => matrix_linear_eq_zero_lem_504 (Λ := ⊤) fun i e =>
    ⟨le_antisymm (b i e) (abs_le.1 (G.w i)).1, trivial⟩
  have du : ∀ u, (∀ Z, AbelianHeightsNs112 s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ u = 0) → ad s.H.L ℂ u * MatrixLinearNs16 s.H s.μ ℂ = 0 ∧
      MatrixLinearNs16 s.H (-s.μ) ℂ * ad s.H.L ℂ u = 0 := fun u b => by
    have c : ad s.H.L ℂ u * MatrixLinearNs16 s.H s.μ ℂ = 0 := Matrix.ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, matrix_eq_lem_1910, b _ (lo _), neg_zero, zero_mulVec]
    exact ⟨c, transpose_eq_zero.1 (((isUnit_iff_isUnit_det _).2 G.k).mul_left_eq_zero.1 (by
      rw [transpose_mul, mul_assoc, matrix_eq_zero_lem_24, ← mul_assoc, matrix_linear_eq_lem_290, neg_mul, mul_assoc, c, mul_zero, neg_zero]))⟩
  have abs_lt_lem_58 : PolynomialRingsNs1498 s.H s.μ ℂ = MatrixLinearNs16 s.H (-s.μ) ℂ - MatrixLinearNs16 s.H s.μ ℂ := by
    rw [PolynomialRingsNs1498, MatrixLinearNs16, MatrixLinearNs16, diagonal_sub]
    refine congrArg _ (funext fun i => ?_)
    have := abs_le.1 (G.w i)
    rcases (by omega : s.H.wt i ⬝ᵥ s.μ = -1 ∨ s.H.wt i ⬝ᵥ s.μ = 0 ∨ s.H.wt i ⬝ᵥ s.μ = 1) with b | b | b <;> simp [b]
  have h0 := h 0 fun _ b => (b rfl).elim
  rw [core_arithmetic_eq_zero_lem_780, one_mulVec] at h0
  have h1 : ∀ Z, AbelianHeightsNs112 s.H s.μ ⊤ Z → MatrixLinearNs16 s.H s.μ ℂ *ᵥ ad s.H.L ℂ Z *ᵥ a = 0 ∧ ad s.H.L ℂ Z *ᵥ ad s.H.L ℂ Z *ᵥ a = 0 := fun Z l => by
    have b := h Z l
    have b' := h _ (complex_analytic_eq_lem_12 l)
    rw [← pm _ ((ArtinGaloisNs636.lo l).matrix_linear_eq_lem_120 ((ArtinGaloisNs636.lo l).matrix_linear_eq_lem_120 (T := {w | w ⬝ᵥ s.μ ≤ 1}) (U := {w | w ⬝ᵥ s.μ ≤ 0}) (x := a) (fun i _ => (abs_le.1 (G.w i)).2)
      fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ ≤ 1) => (add_dotProduct u v s.μ).trans_le (by omega))
      fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ ≤ 0) => (add_dotProduct u v s.μ).trans_le (by omega))]
    simp only [ex, matrix_linear_eq_lem_11984, neg_sq, add_mulVec, mulVec_add, one_mulVec, h0, neg_mulVec, mulVec_neg, smul_mulVec, mulVec_smul,
      Ring.inverse_eq_inv'] at b b'
    rw [pow_two, ← mulVec_mulVec] at b b'
    exact ⟨by linear_combination (norm := module) (2 : ℂ)⁻¹ • (b - b'), by linear_combination (norm := module) b + b'⟩
  have h2 : ∀ Z', AbelianHeightsNs112 s.H s.μ ⊤ Z' → ∀ Z, AbelianHeightsNs112 s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ ad s.H.L ℂ Z' *ᵥ a = 0 := fun Z' l' Z l => by
    have b := (h1 _ (core_arithmetic_eq_lem_20374 l l')).2
    rw [matrix_linear_eq_lem_7480, add_mulVec, add_mulVec, mulVec_add, mulVec_add, (h1 Z l).2, (h1 Z' l').2, L.matrix_linear_eq_lem_128 Z' Z, G.matrixLinearDef_184 l' l, sum_eq_zero_lem_176, zero_mulVec] at b
    linear_combination (norm := module) (2 : ℂ)⁻¹ • b
  have h3 : MatrixLinearNs16 s.H (-s.μ) ℂ *ᵥ a = 0 := G.core_arithmetic_eq_of_tendsto_lem fun v => by
    obtain ⟨b, b'⟩ := du _ (h2 _ (lo v))
    have := matrix_linear_eq_lem_12614 (L := s.H.L) (ad s.H.L ℂ (MatrixLinearNs16 s.H s.μ ℂ *ᵥ v) *ᵥ a) G.h
    rw [G.linear_recurrence_eq_lem_392, abs_lt_lem_58, mul_sub, b, sub_zero, trace_mul_comm, b', trace_zero, matrix_eq_lem_1910, neg_dotProduct, matrix_eq_lem_1636, neg_neg, matrix_eq_lem_1910, G.linear_recurrence_eq_lem_392, abs_lt_lem_58,
      sub_mulVec, h0, sub_zero, mulVec_neg, dotProduct_neg, neg_eq_zero, matrix_linear_eq_lem_2948, mulVec_mulVec, ← matrix_eq_zero_lem_24, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, CoreArithmeticNs170] at this
    rwa [matrix_linear_eq_lem_2948]
  have a0 : LinearRecurrenceNs128 s.H {w | w ⬝ᵥ s.μ = 0} a := fun i b => by
    have := congrFun (show PolynomialRingsNs1498 s.H s.μ ℂ *ᵥ a = 0 by rw [abs_lt_lem_58, sub_mulVec, h0, h3, sub_zero]) i
    simpa [PolynomialRingsNs1498, mulVec_diagonal, b] using this
  have h4 : ∀ Z, AbelianHeightsNs112 s.H s.μ ⊤ Z → ad s.H.L ℂ Z *ᵥ a = 0 := fun Z l => (pm _ ((ArtinGaloisNs636.lo l).matrix_linear_eq_lem_120 a0
    fun u (b : u ⬝ᵥ s.μ = -1) v (c : v ⬝ᵥ s.μ = 0) => (add_dotProduct u v s.μ).trans_le (by omega))).symm.trans (h1 Z l).1
  obtain ⟨S, u⟩ := (mvpoly_poly_eq_lem_294.1 p).2.1
  refine (u.sum_eq_lem_1098 a).symm.trans ((u.ker _).2 fun x m => ?_)
  obtain ⟨l, b⟩ := artin_galois_eq_lem_7100 ch p e m
  generalize E *ᵥ D.co y x = Z at l b
  have b := matrix_linear_eq_lem_9566 (Λ := ⊤) (core_arithmetic_le_lem_5026.1 (mvpoly_poly_eq_lem_294.1 (matrix_iff_lem_108.2 b)).2.2) fun _ _ => trivial
  have b : ad s.H.L ℂ a *ᵥ (coeff_eq_lem_2 s - (ex s.H (-Z) * E) *ᵥ mvpoly_poly_eq_lem_10 x) = 0 := by
    rw [← matrix_linear_eq_zero_lem_504 (μ := -s.μ) (Λ := ⊤) fun i e => ⟨a0.ad.matrix_linear_eq_lem_120 (U := {w | w ⬝ᵥ (-s.μ) = -1}) (T := {w | w ⬝ᵥ (-s.μ) = -1}) (fun i e => (b i e).1)
      (fun u (b : _ = _) v (c : _ = _) => show _ = _ by rw [add_dotProduct, c, dotProduct_neg, b]; rfl) i e, trivial⟩, mulVec_mulVec,
      (du a h4).2, zero_mulVec]
  rw [mulVec_sub, coeff_eq_lem_2, mulVec_smul, matrix_eq_lem_1910, G.linear_recurrence_eq_lem_392, abs_lt_lem_58, sub_mulVec, h0, h3, sub_zero, neg_zero, smul_zero, zero_sub, neg_eq_zero,
    ← mulVec_mulVec, ← show ex s.H (-Z) *ᵥ a = a by simp [ex, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h4 _ (complex_analytic_eq_lem_12 l)],
    ← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (G.linear_recurrence_eq_lem_116 (complex_analytic_eq_lem_12 l)).1.2, (mulVec_injective_of_isUnit (G.linear_recurrence_eq_lem_116 (complex_analytic_eq_lem_12 l)).1.1).eq_iff' (mulVec_zero _)] at b
  rw [PolynomialRingsNs280.artinGaloisDef_152, u.as, matrix_eq_lem_1910, b, neg_zero, mulVec_zero]
theorem artin_galois_eq_zero_lem_436 (p : PolynomialRingsNs8 s E 0 y) : IsPolynomialRingsEqPred386 s ⊤ 0 y ⊤ E := by
  have z : submoduleDef_248 (0 : IsPolynomialRingsEqPred490 D.n ℤ) = 0 := funext fun _ => Int.cast_zero
  obtain ⟨S, u⟩ := (mvpoly_poly_eq_lem_294.1 p).2.1
  refine ⟨⟨⟨p.1, fun _ _ _ _ => trivial, L.matrix_linear_mem_lem_2534⟩, trivial, fun _ _ => by rw [z, sum_eq_zero_lem_176, zero_mulVec], fun a _ h b _ => h b trivial, 0,
    trivial, fun _ _ => trivial⟩, p, Set.ext fun v => ⟨fun _ _ _ => trivial, fun _ => ⟨_, ⟨by
      rw [show (fun i => ((0 : IsPolynomialRingsEqPred490 D.n ℤ) i : ℂ)) = 0 from funext fun _ => Int.cast_zero, sum_eq_zero_lem_176, zero_mulVec], fun x _ => ?_⟩, u.sum_eq_lem_1098 v⟩⟩⟩
  rw [pi_eq_sum_univ' (D.pm x *ᵥ _)]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, L.matrix_linear_mem_lem_2534, funext fun j => by
    simp only [mvpoly_poly_eq_lem_10, Pi.single_apply]; split_ifs <;> simp⟩)
section
variable {X a b : ℝ} {i j : ℕ} (h : 2 ≤ X)
include h
theorem artin_galois_le_lem_252 (u : a ≤ X ^ i) (l : i ≤ j) : a ≤ X ^ j := u.trans (pow_le_pow_right₀ (by linarith) l)
theorem core_arithmetic_eq_lem_14088 (u : a ≤ X ^ i) (v : b ≤ X ^ j) : a + b ≤ X ^ (i + j + 1) := by
  have := artin_galois_le_lem_252 h u (Nat.le_add_right i j)
  have := artin_galois_le_lem_252 h v (Nat.le_add_left j i)
  rw [pow_succ]; nlinarith [pow_pos (show 0 < X by linarith) (i + j)]
omit h in
theorem matrix_linear_mem_lem_62 (a0 : 0 ≤ a) (u : a ≤ X ^ i) : a ^ j ≤ X ^ (i * j) := pow_mul X i j ▸ pow_le_pow_left₀ a0 u j
end
theorem abelian_heights_le_lem_14 (c₁ c₂ c₃ : ℕ) : ∃ c : ℕ, 0 < c ∧ ∀ (X a : ℝ) (B n : ℕ), 2 ≤ X → 0 ≤ a → a + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    (a + (B + n + (B + 3 * n ^ 2 + 2) ^ c₂ : ℕ) + 2) ^ c₃ ≤ X ^ c :=
  ⟨_, Nat.succ_pos _, fun X a B n h a0 u v w => artin_galois_le_lem_252 h (matrix_linear_mem_lem_62 (by positivity) ((show _ = a + 2 + (B + n + (B + (n ^ 2 + n ^ 2 + n ^ 2) + 2) ^ c₂) by
    push_cast; ring).trans_le (core_arithmetic_eq_lem_14088 h (u.trans_eq (pow_one X).symm) (core_arithmetic_eq_lem_14088 h (core_arithmetic_eq_lem_14088 h (v.trans_eq (pow_one X).symm) w) (matrix_linear_mem_lem_62 (by positivity)
      (core_arithmetic_eq_lem_14088 h (core_arithmetic_eq_lem_14088 h (v.trans_eq (pow_one X).symm) (core_arithmetic_eq_lem_14088 h (core_arithmetic_eq_lem_14088 h (matrix_linear_mem_lem_62 n.cast_nonneg w) (matrix_linear_mem_lem_62 n.cast_nonneg w)) (matrix_linear_mem_lem_62 n.cast_nonneg w)))
        (h.trans_eq (pow_one X).symm))))))) (Nat.le_succ _)⟩
open MvPowerSeries in
theorem matrix_linear_prop_of_matrix_lem {S : WittSubspaceNs1120} (ExpStruct28 : PolynomialRingsNs606.IsCardExistsPred134 S) (zmodZmodDef_192 : PolynomialRingsNs606.artinGaloisDef_446) (matrixLinearDef_580 : IsPolynomialRingsEventuallyPred30) (matrixLinearDef_166 : IsMatrixLinearExistsPred574) (fl : IsInjCoeffExistsPred) (core_arithmetic_eq_lem_13294 : IsPolynomialRingsLePred8) (cr : CoreArithmeticNs3740.ArtinGaloisNs72 D)
    (g : CoreArithmeticNs3762.MatrixDetStruct4 (S.C D) s.s K N) (fd : FiniteDimensional ℚ K) (c₁ : ℕ) : ∃ c₂ : ℕ, ∀ ξ y (E : MatrixLinearNs718 s D) k η U t Λ
    (q c : CoreArithmeticNs1920 s.s.N ℂ) (B n : ℕ) θ (X : ℝ),
    g.ArtinGaloisNs2186 ξ y E → (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → IsPolynomialRingsEqPred386 s U t y Λ (q * E) → D.SchemesCurvesNs30 U B → MatrixLinearNs34 s.H.L q → CoreArithmeticNs3732 s.H s.μ q →
    ArtinGaloisNs3002 D D n θ → mvpoly_poly_eq_lem_4 θ y = y → E * coeff_deg_sum_mem_lem θ = c * E → Module.finrank ℚ k + η + 2 ≤ X → B ≤ X → n ≤ X ^ c₁ →
    ∃ W W' Z : IsPolynomialRingsEqPred490 s.s.N (MvPowerSeries (Fin (matrixDef_2 s Λ)) ℂ), AbelianHeightsNs112 s.H s.μ ⊤ W ∧ AbelianHeightsNs112 s.H s.μ ⊤ W' ∧ AbelianHeightsNs112 s.H s.μ Λ Z ∧
      (∀ i, (W i).constantCoeff = 0) ∧ Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec ∧
      CoreArithmeticNs3732 s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ CoreArithmeticNs3732 s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
      ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → ArtinGaloisNs2100 (X ^ c₂) ((W i).coeff ν) ∧ ArtinGaloisNs2100 (X ^ c₂) ((W' i).coeff ν) := by
  obtain ⟨c₃, ExpStruct28⟩ := ExpStruct28 D cr
  obtain ⟨c₂, zmodZmodDef_192⟩ := zmodZmodDef_192 D cr
  obtain ⟨c₄, c0, nu⟩ := abelian_heights_le_lem_14 c₁ c₂ c₃
  choose ce matrixLinearDef_166 using fun d => matrixLinearDef_166 d 3
  choose val_lt_lem_128 core_arithmetic_eq_lem_13294 using fun d => core_arithmetic_eq_lem_13294 D _ s K N g d 3 fd
  refine ⟨∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * val_lt_lem_128 d,
    fun ξ y E k η U t Λ q c B n θ X on hi ho A de witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 hk f e x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 => ?_⟩
  obtain ⟨I, ψ, ψ', W, W', Z, m, m', hI, l, inj, f1, f2, hR⟩ := fl D _ s K N g ξ y E Λ q c n θ on witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 hk f e
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38, -⟩ := matrixLinearDef_580 D s U t y Λ _ A
  obtain ⟨n0, hf⟩ := artin_galois_ne_zero_lem_332 on
  have val_fld_3528 := ho.1
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have PolynomialRingsNs1210 : 2 ≤ X := by linarith
  have PolynomialRingsNs1846 : X ≤ X ^ c₄ := le_self_pow₀ (by linarith) c0.ne'
  have nu := nu X _ B n PolynomialRingsNs1210 (add_nonneg linear_recurrence_eq_lem_476 val_fld_3528) x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916
  have p := hk.1
  have ExpStruct28 := ExpStruct28 y k η U θ (B + n + (B + 3 * n ^ 2 + 2) ^ c₂) B n ((B + 3 * n ^ 2 + 2) ^ c₂) g.i g.i
  rw [← complexAnalyticDef_38] at ExpStruct28
  have key : ∀ o (ν : _ →₀ ℕ), ν.degree ≤ 3 → ArtinGaloisNs2100 ((X ^ c₄) ^ (ce (matrixDef_2 s Λ) + 1)) ((Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f) o).coeff ν) := fun o ν d => by
    classical
    let J : Option (Fin (matrixDef_2 s Λ)) → _ := (·.elim o fun i => .inl (I i))
    obtain ⟨P, P0, PolynomialRingsNs244, BinaryPolynomial, MatrixLinearNs1854⟩ := ExpStruct28 (fun i => .X (J (finSuccEquiv _ i))) hi ho (abelian_heights_eq_lem_404 A.1.1) de hk.2.1 ⟨p, (isUnit_det_of_right_inverse
      (core_arithmetic_eq_lem_13728 hk)).ne_zero, let ⟨_, _, _, _, ⟨A, a⟩, B, b⟩ := complex_analytic_iff_lem_66.1 hk; ⟨A, B, a, b⟩⟩ (zmodZmodDef_192 y U B _ A.1.1 de A.1.2.2.2.2 (by positivity)
      (dvd_mul_right _ _)) le_rfl fun i => ⟨by rw [MvPolynomial.totalDegree_X]; omega, fun μ => by
        rw [MvPolynomial.coeff_X']; split_ifs <;> simp only [abs_one, abs_zero] <;> omega⟩
    have r := hR (.X (.inl g.i) * .X (.inr g.i) * P.rename fun i => J (finSuccEquiv _ i)) fun Z w l L => L.2.mono fun z h => by
      show MvPolynomial.eval _ _ = 0
      rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, MvPolynomial.eval_rename, mul_eq_zero, or_iff_not_imp_left]
      intro b
      have := MatrixLinearNs1854 _ (abelianHeightsDef_260 ⟨_, complex_analytic_eq_lem_994 l z, h⟩) (div_ne_zero_iff.1 (left_ne_zero_of_mul b)).1 (div_ne_zero_iff.1 (right_ne_zero_of_mul b)).1
      simp only [MvPolynomial.aeval_X] at this
      exact this
    have u : ∀ {ψ W}, LinearRecurrenceNs106 (d := matrixDef_2 s Λ) s g ξ ψ W → ψ (g.f g.i) ≠ 0 := fun m e => by simpa [e, hf, n0] using m.pt.1 (g.f g.i)
    simp only [map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, Function.comp, mul_eq_zero, u m, u m', false_or,
      MvPolynomial.aeval_rename] at r
    obtain ⟨a, a0, ha⟩ := ho.2
    refine card_eq_lem_560 (matrixLinearDef_166 _ _ (fun i => ξ (g.f (I i))) _ (P.rename (finSuccEquiv _)) (PolynomialRingsNs1210.trans PolynomialRingsNs1846) ((map_ne_zero_iff _
      (MvPolynomial.rename_injective _ (Equiv.injective _))).2 P0) (((Nat.cast_le.2 (P.totalDegree_rename_le _)).trans PolynomialRingsNs244).trans nu)
      (fun μ => ?_) (fun i => card_eq_lem_560 ⟨_, mul_ne_zero a0 n0, (ha _).2, by
        rw [hf, mul_assoc, mul_div_cancel₀ _ n0]; exact (ha _).2⟩ (by linarith)) ?_ ν d) (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
    · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (finSuccEquiv _).surjective μ
      rw [MvPolynomial.coeff_rename_mapDomain _ (Equiv.injective _)]; exact PureShimura.W.MatrixLinearNs852.mono (BinaryPolynomial μ) nu
    · rw [MvPolynomial.aeval_rename, ← r]
      refine congrArg (MvPolynomial.aeval · P) (funext fun i => ?_)
      simp only [Function.comp]
      cases finSuccEquiv _ i
      exacts [rfl, (hI _).symm]
  have b : ((X ^ c₄) ^ (ce (matrixDef_2 s Λ) + 1)) ^ val_lt_lem_128 (matrixDef_2 s Λ) ≤ X ^ ∑ d ∈ Finset.range (s.s.N + 1), c₄ * (ce d + 1) * val_lt_lem_128 d := by
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact pow_le_pow_right₀ (by linarith) (Finset.single_le_sum (f := fun d => c₄ * (ce d + 1) * val_lt_lem_128 d) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans_eq (Nat.card_fin _)))))
  have core_arithmetic_eq_lem_13294 := fun ψ W => core_arithmetic_eq_lem_13294 (matrixDef_2 s Λ) _ ξ ψ W ((PolynomialRingsNs1210.trans PolynomialRingsNs1846).trans (le_self_pow₀ (by linarith) (ce (matrixDef_2 s Λ)).succ_ne_zero)) ((g.all ξ).1 ⟨y, E, on⟩)
  exact ⟨W, W', Z, m.low.1, m'.low.1, l, m.low.2, inj, f1, f2, fun i ν d => ⟨card_eq_lem_560 (core_arithmetic_eq_lem_13294 _ _ m (fun j => key (.inl j)) i ν d) b,
    card_eq_lem_560 (core_arithmetic_eq_lem_13294 _ _ m' (fun j => key (.inr j)) i ν d) b⟩⟩
theorem cont_eq_zero_lem {A : Type} [CommRing A] (G : ArtinGaloisNs636 s.H s.μ A) {k : CoreArithmeticNs1920 s.s.N A} {Z Z' : IsPolynomialRingsEqPred490 s.s.N A} (a : IsArtinGaloisNeZeroPred6 s.H ⊤ k) (l : AbelianHeightsNs112 s.H s.μ ⊤ Z)
    (l' : AbelianHeightsNs112 s.H s.μ ⊤ Z') (f : CoreArithmeticNs3732 s.H s.μ (ex s.H (-Z) * k)) (f' : CoreArithmeticNs3732 s.H s.μ (ex s.H (-Z') * k)) : Z = Z' := by
  have n : ∀ {Z : IsPolynomialRingsEqPred490 s.s.N A}, AbelianHeightsNs112 s.H s.μ ⊤ Z → AbelianHeightsNs112 s.H s.μ ⊤ (-Z) := fun l i e => l i (neg_ne_zero.1 e)
  have b : AbelianHeightsNs112 s.H s.μ ⊤ (-Z + Z') := LinearRecurrenceNs128.add (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ (⊤ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l)}) (n l) l'
  have := G.matrix_linear_eq_zero_lem_1332 (linear_recurrence_eq_of_det_lem_2 (k := ex s.H (-Z + Z')) f' (det_eq_of_matrix_lem_126 (linear_recurrence_eq_lem_954 (G.linear_recurrence_eq_lem_116 (n l')) a)).isRegular (by
    rwa [← mul_assoc, ← G.artin_galois_eq_lem_10166 b (n l'), add_neg_cancel_right]))
  rwa [G.linear_recurrence_eq_lem_610 b, mulVec_add, G.matrix_linear_eq_zero_lem_1294, matrix_linear_eq_zero_lem_504 b, zero_add, neg_add_eq_zero] at this

theorem affineHeight (ch : PureShimura.N.PolynomialRingsMapsNs) : IsArtinGaloisEqPred2254 := by
  intro S ExpStruct28 zmodZmodDef_192 ta _ matrixLinearDef_580 subsetLogPrice gt matrixLinearDef_166 fl core_arithmetic_eq_lem_13294 li D G _ cr
  have convexMeasureDef_662 := G.tac_step_26.2.2.2
  obtain ⟨c₁, ta⟩ := ta D
  choose c₂ co using fun g => matrix_linear_prop_of_matrix_lem (s := G.toPolynomialRingsNs1658) ExpStruct28 zmodZmodDef_192 matrixLinearDef_580 matrixLinearDef_166 fl core_arithmetic_eq_lem_13294 cr g convexMeasureDef_662.fin.2.1 c₁
  obtain ⟨c₃, polynomial_rings_eq_lem_3516⟩ := (convexMeasureDef_662.fin.1.image c₂).bddAbove
  obtain ⟨c₄, li⟩ := li G.toPolynomialRingsNs1658 fun a h => by
    obtain ⟨g, -, ξ, E, on⟩ := convexMeasureDef_662.gen D.y₀ (mem_connectedComponentIn D.mem)
    obtain ⟨n, l, f, e, -⟩ := prod_mem_of_submodule_lem_12 (artin_galois_ne_zero_lem_16 (s := G.toPolynomialRingsNs1658) on)
    have a := (tac_step_4 _).mvpoly_poly_eq_lem_14.linear_recurrence_eq_lem_116 l
    exact artin_galois_mem_lem_1026 ch (complex_analytic_eq_lem_24 (artin_galois_ne_zero_lem_16 on) (linear_recurrence_eq_lem_872 a).1 (det_eq_lem f (det_eq_of_matrix_lem_126 a))) (by
      rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (det_eq_of_matrix_lem_126 a), one_mulVec]) h
  refine ⟨(c₃ + 1) * c₄ + 0 + 1, fun g hg ξ y E k η U t B on hi ho ge de tb => ?_⟩
  have p := artin_galois_ne_zero_lem_16 (s := G.toPolynomialRingsNs1658) on
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, Λ, A⟩ := subsetLogPrice D _ E y p U t ge
  have witt_subspace_eq_lem_336 := complex_analytic_eq_lem_578 witt_subspace_eq_lem_336
  obtain ⟨θ, n, n1, T⟩ := ta y p.1 t B tb (mvpoly_poly_coeff_ne_zero_lem_2 ge)
  obtain ⟨f, c, c1, c2, e, hc⟩ := mvpolyPolyDef_720 T p (mvpoly_poly_coeff_ne_zero_lem_2 ge)
  have val_fld_3528 := ho.1
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have constantZero : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have n1 : (n : ℝ) ≤ (Module.finrank ℚ k + η + B + 2) ^ c₁ :=
    (show (n : ℝ) ≤ (B + 2) ^ c₁ by exact_mod_cast n1).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  obtain ⟨W, _, Z, abelianHeightsDef_260, -, matrix_linear_mem_lem_1776, complexAnalyticDef_38, matrix_linear_ne_zero_lem_38, f1, -, h1⟩ := co g ξ y E k η U t Λ q c B n θ _ on hi ho A de witt_subspace_eq_lem_336.1 core_arithmetic_exists_lem_182 T.1 f e (by linarith)
    (by linarith) n1
  obtain ⟨V, V', Y, v1, v2, core_arithmetic_le_lem_1694, v3, y2, f2, linear_recurrence_eq_lem_228, h2⟩ := co g ξ y E k η ⊤ 0 ⊤ c c 1 n θ _ on hi ho (artin_galois_eq_zero_lem_436 (complex_analytic_eq_lem_24 p c1 c2))
    ⟨one_pos, fun a => ⟨a, trivial, fun _ _ => by simp⟩⟩ c1 c2 T.1 f e (by linarith) (by push_cast; linarith) n1
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ Module.finrank ℚ k + η + B + 2 := by linarith
  generalize (Module.finrank ℚ k + η + B + 2 : ℝ) = X at h1 h2 PolynomialRingsNs1210 ⊢
  have b := artin_galois_le_lem_252 PolynomialRingsNs1210 le_rfl ((polynomial_rings_eq_lem_3516 ⟨g, hg, rfl⟩).trans c₃.le_succ)
  have WittSubspaceNs1126 := PolynomialRingsNs1210.trans (le_self_pow₀ (by linarith) c₃.succ_ne_zero)
  have c0 : ∀ {d Λ q} {W Z : IsPolynomialRingsEqPred490 G.s.N (MvPowerSeries (Fin d) ℂ)}, MatrixLinearNs34 G.H.L q → CoreArithmeticNs3732 G.H G.μ q → AbelianHeightsNs112 G.H G.μ Λ Z →
      (∀ i, (W i).constantCoeff = 0) → CoreArithmeticNs3732 G.H G.μ (ex G.H (-Z) * q.map MvPowerSeries.C * ex G.H W) →
      ∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0 := fun {d Λ q W Z} a b l w f i => ⟨w i, by
    have G' := (tac_step_4 G.toPolynomialRingsNs1658).map (MvPowerSeries.C (σ := Fin d))
    have f := IsCoreArithmeticEqPred1214 f MvPowerSeries.constantCoeff
    rw [Matrix.map_mul, Matrix.map_mul, G'.linear_recurrence_eq_lem_504, G'.linear_recurrence_eq_lem_504, show _ ∘ W = 0 from funext w, core_arithmetic_eq_zero_lem_780, mul_one] at f
    exact congrFun (cont_eq_zero_lem (Z := MvPowerSeries.constantCoeff ∘ Z) (Z' := 0) (tac_step_4 _) (polynomial_rings_exists_lem_10 a) (fun i e => ⟨(l i fun z => e (by simp [z])).1, trivial⟩)
      (fun _ e => (e rfl).elim) f (by rwa [neg_zero, core_arithmetic_eq_zero_lem_780, one_mul])) i⟩
  have G' := (tac_step_4 G.toPolynomialRingsNs1658).map (MvPowerSeries.C (σ := Fin (matrixDef_2 G.toPolynomialRingsNs1658 ⊤)))
  obtain rfl := cont_eq_zero_lem G' (linear_recurrence_eq_lem_954 (polynomial_rings_prop_lem_392 (polynomial_rings_exists_lem_10 c1) _) (G'.linear_recurrence_eq_lem_116 v1)) core_arithmetic_le_lem_1694 v2 (mul_assoc _ _ (ex G.H V) ▸ f2) (mul_assoc _ _ (ex G.H V) ▸ linear_recurrence_eq_lem_228)
  obtain ⟨L, l1, sqrtNormIntegralDef⟩ := (li _ Λ q W Z WittSubspaceNs1126 witt_subspace_eq_lem_336.1 abelianHeightsDef_260 matrix_linear_mem_lem_1776 (c0 witt_subspace_eq_lem_336.1 core_arithmetic_exists_lem_182 matrix_linear_mem_lem_1776 complexAnalyticDef_38 f1) matrix_linear_ne_zero_lem_38 f1 fun i ν d => card_eq_lem_560 (h1 i ν d).1 b).1
  have convexMeasureDef_642 := (li _ ⊤ c V Y WittSubspaceNs1126 c1 v1 core_arithmetic_le_lem_1694 (c0 c1 c2 core_arithmetic_le_lem_1694 v3 f2) y2 f2 fun i ν d => card_eq_lem_560 (h2 i ν d).1 b).2 rfl
    fun i ν d => card_eq_lem_560 (h2 i ν d).2 b
  rw [← pow_mul] at convexMeasureDef_642 l1
  refine ⟨![c - 1, L], Fin.forall_fin_two.2 ⟨fun i j => ?_, fun i j => card_eq_lem_560 (l1 i j) (artin_galois_le_lem_252 PolynomialRingsNs1210 le_rfl (Nat.le_succ _))⟩, fun z => by
    rw [matrix_linear_mem_of_submodule_lem_186 gt A witt_subspace_eq_lem_336.1, hc, sqrtNormIntegralDef]; exact Fin.forall_fin_two (p := fun l => ![c - 1, L] l *ᵥ z = 0).symm⟩
  refine card_eq_lem_560 (sub_eq_add_neg (c i j) _ ▸ core_arithmetic_eq_lem_16788 (B' := 0) (convexMeasureDef_642 i j) (matrix_linear_eq_lem_13628 (matrix_linear_eq_lem_3742 ⟨?_, fun σ => ?_⟩ le_rfl)))
    ((add_zero (X ^ _)).symm ▸ core_arithmetic_eq_lem_14088 PolynomialRingsNs1210 le_rfl (pow_zero X).ge) <;> rw [one_apply] <;> split_ifs <;>
    simp [isIntegral_one, isIntegral_zero]

end PureShimura.CoreArithmeticNs1968.PolynomialRingsNs1678
