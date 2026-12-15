import Proofs.LinearRecurrence.CoreArithmeticNs300CoreArithmeticNs930
import Proofs.MatrixLinear.CoreArithmeticNs300MatrixLinearMvpoly
import Proofs.MatrixLinear.MatrixLinearNs1292LinearRecurrenceNs94
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.CoreArithmetic.MatrixLinearNs2644NormIntegralEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs300
open Matrix Finset PureShimura.L
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred CoreArithmeticNs4008 Pair IsMatrixMatrixExistsPred24 IsMatrixPrimeNormExistsPred4 WittSubspaceNs304)
open CoreArithmeticNs3740 (matrixMatrixDef_106 MatrixLinearNs974 ArtinGaloisNs2300 MatrixStruct80 polynomial_rings_eq_of_matrix_lem_166 matrix_linear_eq_lem_5424 ConvexMeasureCellNs6 CoreArithmeticNs466 CutOutInWeight SchemesCurvesNs922)
open CoreArithmeticNs3740.A MatrixLinearNs1676 MatrixLinearNs1676.MatrixLinearNs2072
open MatrixLinearNs1676.CoreArithmeticNs170 hiding M
open PureShimuraBounds (MatrixLinearNs1734 PolynomialRingsNs410 AbelianHeightsNs252)

def IsMatrixLinearLePred46 : Prop := ∀ D₀ m₀ ρ₀ h_eq_hyp_6376 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ n R, PureShimuraBounds.ContainsSpecialLinear R → n ≤ R → m₀ ≤ R → PolynomialRingsNs280.n D₀ ≤ R →
  (∀ k, MatrixLinearNs1734 R (ρ₀ k)) → MatrixLinearNs1734 R a₀ → MatrixLinearNs1734 R φ₀ → MatrixLinearNs1734 R φ₁ → ArtinGaloisNs2300 (D := D₀) (m := m₀) ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀ →
  MatrixStruct80 D₀ (t₀ i) H₀ φ₀ c₀ → CutOutInWeight H₀ y' s₀ → MatrixStruct80 H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ ConvexMeasureCellNs6 ρ₀ a₀ φ₀, b * polynomial_rings_eq_of_matrix_lem_166 e₁ = polynomial_rings_eq_of_matrix_lem_166 e₁ * b) →
  PureShimuraBounds.MatrixLinearNs1292.ArtinGaloisNs2990 R ρ₀ h_eq_hyp_6376 a₀ (coreArithmeticDef_224 φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∃ c ≤ PureShimuraBounds.A 23 R, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l', D.n ≤ n →
    IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → CoreArithmeticNs3162 (m := m) ρ ψ a z (coreArithmeticDef_224 ι y₀) t e X q → PolynomialRingsNs1332 ρ ψ a z ι ρ₀ h_eq_hyp_6376 a₀ z₀ e₀ e X → MatrixLinearNs974 D X α →
    l * α = α * t i → SchemesCurvesNs116 ρ ψ a (artin_galois_iff_lem_86 α) (e i) e' → IsMatrixMatrixExistsPred24 X e' → MatrixStruct80 D l H φ (coreArithmeticDef_224 (α * ι) c₀) → IsMatrixMatrixExistsPred24 1 φ → φ * ι' = α * ι * φ₀ →
    IsMatrixPrimeNormExistsPred4 H₀ H ι' X X → WittSubspaceNs304 H ι' s₀ s → SchemesCurvesNs922 H X (s j) l' → ∃ d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) (g : CoreArithmeticNs1920 m ℤ) A, 0 < N →
      A = (fun x => coreArithmeticDef_224 φ x + coreArithmeticDef_224 (α * ι) c₀) '' W.SchemesCurvesNs450 H (artin_galois_iff_lem_86 l') → ∀ x ∈ A, ∀ x' ∈ A, MatrixLinearNs774 (d * N) g 1 → (PolynomialRingsNs1684.matrixMatrixDef_106 g)ᵀ * ψ * PolynomialRingsNs1684.matrixMatrixDef_106 g = ψ →
      PolynomialRingsNs1684.matrixMatrixDef_106 g * (1 - e') = 1 - e' → artin_galois_iff_lem_86 (PolynomialRingsNs1684.matrixMatrixDef_106 g) * (matrixDef_326 ρ z x * artin_galois_iff_lem_86 e') = matrixDef_326 ρ z x' * artin_galois_iff_lem_86 e' * artin_galois_iff_lem_86 (PolynomialRingsNs1684.matrixMatrixDef_106 g) →
      ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ ∧ arithmeticAction γ '' A = A ∧ arithmeticAction γ x = x' ∧
        ∀ y, coreArithmeticDef_224 l y = y → artin_galois_iff_lem_86 (PolynomialRingsNs1684.matrixMatrixDef_106 g) * (matrixDef_326 ρ z y * artin_galois_iff_lem_86 e') = matrixDef_326 ρ z (arithmeticAction γ y) * artin_galois_iff_lem_86 e' * artin_galois_iff_lem_86 (PolynomialRingsNs1684.matrixMatrixDef_106 g)

theorem matrix_linear_eq_lem_12876 {R : ℕ} {q : ℚ} (h : PolynomialRingsNs410 R q) : AbelianHeightsNs252 R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, PureShimuraBounds.K.MatrixLinearNs2644.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := PureShimuraBounds.K.MatrixLinearNs2644.core_arithmetic_eq_lem_90 p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ PureShimuraBounds.K.MatrixLinearNs2644.den p1 c' e']
theorem IsPolynomialRingsLePred180 (k R : ℕ) : CoreArithmeticNs1418.E k R ≤ PureShimuraBounds.A k R := by
  have t : ∀ x j, CoreArithmeticNs1418.absDef_436 j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [CoreArithmeticNs1418.artin_galois_eq_lem_8892, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [CoreArithmeticNs1418.core_arithmetic_eq_lem_20330, PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_eq_lem_4466]
    refine ((t _ _).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 _))).trans (ack_mono_right 6 i)
    rw [ack_succ_succ 4]
    exact ack_mono_right 4 (le_trans (show _ ≤ ack 2 (CoreArithmeticNs1418.E k R) by rw [ack_two]; omega) (ack_mono_left _ (by norm_num : 2 ≤ 5)))
theorem matrix_linear_le_lem_1464 {Q c n m : ℕ} (g : PureShimuraBounds.ContainsSpecialLinear Q) (h : c ≤ CoreArithmeticNs1418.E 22 Q) (u : n ≤ Q) (v : m ≤ Q) :
    (c.factorial + Q.factorial + 2 * (m * n) + 2 + 2) * (n + 9) * 2 * c * 13 ≤ PureShimuraBounds.A 23 Q :=
  (CoreArithmeticNs1418.matrix_linear_eq_lem_192 g (CoreArithmeticNs1418.Le.mono (j := 10) (.mul (.mul (.mul (.mul (.add (.add (.add (.add (.core_arithmetic_eq_lem_178 (.coreArithmeticDef_56 h)) (.core_arithmetic_eq_lem_178 (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 22 Q))))
    (.mul .abelian_heights_le_lem_14 (.mul (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 22 v)) (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 22 u))))) .abelian_heights_le_lem_14) .abelian_heights_le_lem_14) (.add (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 22 u)) .abelian_heights_le_lem_14)) .abelian_heights_le_lem_14) (.coreArithmeticDef_56 h))
    .abelian_heights_le_lem_14))).trans (IsPolynomialRingsLePred180 23 Q)
section
variable {D H H' : PolynomialRingsNs280} {m Q : ℕ} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a f : CoreArithmeticNs1920 m ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {Ψ h_step_hyp_19362 : CoreArithmeticNs1920 m (MvPolynomial (Fin m × Fin m) ℚ)}
variable (ρ ψ a f φ φ') in
abbrev matrixLinearDef_1296 := MatrixLinearNs2076 ψ a f (Algebra.adjoin ℚ (PolynomialRingsNs1066 ρ a φ)) (Subalgebra.centralizer ℚ (PolynomialRingsNs1066 ρ a (φ * φ'))) ![LinearMap.range (core_arithmetic_le_lem_4244 ρ),
  LinearMap.range (core_arithmetic_le_lem_4244 ρ ∘ₗ (φ * φ').mulVecLin)]
def IsMvpolyPolyCardExistsPred10 {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
theorem matrix_linear_eq_lem_2852 {y : IsPolynomialRingsEqPred490 D.n ℝ} (F : matrixLinearDef_1296 ρ ψ a f φ φ' h_step_hyp_19362) (hΨ : IsMvpolyPolyCardExistsPred10 (fun U : CoreArithmeticNs466 ρ ψ a y (φ * φ') f => U.ext) Ψ) : matrixLinearDef_1296 ρ ψ a f φ φ' Ψ := by
  refine ⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, fun g g1 g2 coreArithmeticDef_2204 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364 => ?_⟩
  have sk := F.fx.sk
  have polynomial_rings_eq_lem_3538 := F.complexAnalyticDef_42.2.2
  have cm : ∀ {H : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {b}, b ∈ Subalgebra.centralizer ℚ (PolynomialRingsNs1066 ρ a φ) ↔ polynomial_rings_eq_of_matrix_lem_166 b ∈ ConvexMeasureCellNs6 ρ a φ :=
    (forall₂_congr fun s _ => ⟨fun r => Commute.map r (up ℂ), Commute.of_map matrix_inj_eq_lem_44⟩).trans convex_measure_iff_lem_92.symm
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := hΨ g _ rfl (sk.threeSiteGhzOrWittVar.2 g1) g2 (fun b r => (Submodule.span_le (p := LinearMap.eqLocus
    (LinearMap.mulRight ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (polynomial_rings_eq_of_matrix_lem_166 f, polynomial_rings_eq_of_matrix_lem_166 f)) (LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (polynomial_rings_eq_of_matrix_lem_166 f, polynomial_rings_eq_of_matrix_lem_166 f)))).2
    (by
      rintro _ ⟨b, r, rfl⟩
      simpa only [map_mul] using! (coreArithmeticDef_2204 _ (mul_mem (mul_mem polynomial_rings_eq_lem_3538 r) polynomial_rings_eq_lem_3538) (by simp only [← mul_assoc, F.complexAnalyticDef_42.1, mul_assoc _ f f])).eq)
    (submodule_mem_lem_80 (convex_measure_iff_lem_92.1 r))) artin_galois_eq_lem_10278 artin_galois_eq_lem_1364
  refine ⟨h1, h2, sk.threeSiteGhzOrWittVar.1 h3, fun b r => h4 _ (cm.1 r), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> rintro _ ⟨x, rfl⟩
  · obtain ⟨x', r⟩ := h5 (polynomial_rings_eq_of_matrix_lem_166 1 *ᵥ fun i => x i)
    rw [matrix_linear_eq_lem_6662, one_mulVec] at r
    exact ⟨_, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, core_arithmetic_mem_lem_652 i⟩, rfl⟩), r⟩
  obtain ⟨x', r⟩ := core_arithmetic_eq_lem_23628 fun i => x i
  rw [matrix_linear_eq_lem_6662] at r
  exact ⟨_, sum_mem_of_submodule_lem_6 (ρ := ρ) (φ := φ * φ') (fun i => by exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩) x', r⟩
theorem matrix_linear_eq_lem_2332 (lin : MatrixCardStruct8) (g : PureShimuraBounds.ContainsSpecialLinear Q) (mQ : m ≤ Q) (logSumDef_26 : D.n ≤ Q) (hQ : H.n ≤ Q) (hQ' : H'.n ≤ Q) (h_eq_hyp_4360 : ∀ k, MatrixLinearNs1734 Q (ρ k)) (polynomialRingsDef_692 : MatrixLinearNs1734 Q a)
    (h_mem_hyp_3732 : MatrixLinearNs1734 Q φ) (h_step_hyp_2890 : MatrixLinearNs1734 Q φ') (polynomial_rings_eq_lem_2330 : MatrixLinearNs1734 Q f) (h_eq_hyp_6174 : ∀ i j, PureShimuraBounds.PolynomialRingsNs8 Q (Ψ i j)) (F : matrixLinearDef_1296 ρ ψ a f φ φ' Ψ)
    (hS : B a = Algebra.adjoin ℚ (insert a (Set.range ρ))) : ∃ c ≤ CoreArithmeticNs1418.E 22 Q, IsMvpolyPolyCardExistsPred10 (fun _ : True => matrix_linear_exists_lem_772 F hS) c := by
  replace g : CoreArithmeticNs1418.ContainsSpecialLinear Q := g
  have z : ∀ {α β : Type} {x : Matrix α β ℚ}, MatrixLinearNs1734 Q x → MatrixLinearNs1188 0 Q x := fun h i j => matrix_linear_eq_lem_12876 (h i j)
  have s : ∀ {H : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}, MatrixLinearNs1188 1 Q φ → ∀ i, MatrixLinearNs1188 4 Q (core_arithmetic_le_lem_4244 ρ (φ *ᵥ Pi.single i 1)) := fun h i => by
    rw [mulVec_single_one]
    exact (abs_sum_ne_zero_lem g logSumDef_26 fun k => abs_sum_eq_lem_10 g (PureShimuraBounds.B.MatrixLinearNs206.smul (h.artinGaloisDef_8 k i) ((z (h_eq_hyp_4360 k)).mono (l := 1)).artinGaloisDef_8)).mono
  have log_sum_prod_exists_lem : CoreArithmeticNs1418.Le 1 Q (m * m) := .mul (.coreArithmeticDef_56 mQ) (.coreArithmeticDef_56 mQ)
  have polynomial_rings_le_lem_1608 : m * m ≤ CoreArithmeticNs1418.E 4 Q := CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 g log_sum_prod_exists_lem.mono)
  have polynomial_rings_le_lem_1128 : MatrixLinearNs1188 4 Q a := (z polynomialRingsDef_692).mono
  have e : PolynomialRingsNs1066 ρ a (φ * φ') = Set.range fun o : Option (Fin H'.n) => o.elim a fun i => core_arithmetic_le_lem_4244 ρ ((φ * φ') *ᵥ Pi.single i 1) := by
    rw [Option.range_eq]; rfl
  rw [← CoreArithmeticNs1418.abs_le_lem_1444 18 4]
  refine linear_recurrence_exists_of_submodule_coeff_lem (g.E 4) polynomial_rings_le_lem_1608 lin F hS (Set.forall_mem_insert.2 ⟨polynomial_rings_le_lem_1128, Set.forall_mem_range.2 fun k => (z (h_eq_hyp_4360 k)).mono (l := 4)⟩)
    (Set.forall_mem_insert.2 ⟨polynomial_rings_le_lem_1128, Set.forall_mem_range.2 (s (z h_mem_hyp_3732).mono)⟩) ?_ ((z polynomial_rings_eq_lem_2330).mono (l := 4)) fun i j k =>
      CoreArithmeticNs1418.core_arithmetic_le_lem_5026 4 (matrix_linear_eq_lem_12876 ((h_eq_hyp_6174 i j).2 k)).2
  rw [e]
  exact fun x => submodule_abs_mem_of_card_lem (g.E 4) polynomial_rings_le_lem_1608 lin (CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 g (CoreArithmeticNs1418.Le.mono (j := 2) (.mul (by
    rw [Fintype.card_option, Fintype.card_fin]; exact .add (.coreArithmeticDef_56 hQ') .abelian_heights_le_lem_14) log_sum_prod_exists_lem))))
    (by exact Option.forall.2 ⟨polynomial_rings_le_lem_1128, s (schemes_curves_eq_lem_22 g ((Fintype.card_fin _).trans_le hQ) (z h_mem_hyp_3732) (z h_step_hyp_2890))⟩)
end

set_option maxHeartbeats 1000000 in
theorem matrix_linear_eq_lem_13472 (lin : MatrixCardStruct8) (pos : MatrixStruct18) (ld : IsMatrixLinearExistsPred356) : IsMatrixLinearLePred46 := by
  rintro D₀ m₀ ρ₀ h_eq_hyp_6376 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ n Q g₀ h_eq_hyp_8096 mQ logSumDef_26 h_eq_hyp_4360 polynomialRingsDef_692 h_mem_hyp_3732 h_step_hyp_2890 d₀ σ₀ cut σ₁ complexAnalyticDef_42 hc ⟨U, polynomial_rings_eq_lem_2330, Ψ, h_eq_hyp_6174, hΨ⟩
  have p₀ := d₀.pair.1
  have U₀ := (artin_galois_le_lem_2990 σ₀).comp (artin_galois_le_lem_2990 σ₁)
  obtain ⟨y₁, -, hy₁⟩ := σ₁.IsAbsExistsPred156.superset ⟨cut.matrix_linear_eq_lem_14106.2.2.2, (cut.inv j).2.2.2⟩
  obtain ⟨⟨_, f⟩, hS, iso, fa⟩ := polynomial_rings_eq_lem_7266 d₀ (pos _ _ _ _ _ _ _ _ _ d₀) (artin_galois_le_lem_2990 σ₀) (σ₀.IsAbsExistsPred156.subset ⟨y', cut.matrix_linear_eq_lem_14106.2.2.2, rfl⟩).1 hc U
  replace f := matrix_linear_eq_lem_2852 (y := y₀) f hΨ
  have h0 : H₀.n ≤ Q := σ₀.hom.2.1.ge.trans ((rank_le_height φ₀).trans logSumDef_26)
  obtain ⟨c, IsSumEqPred54, c0, core⟩ := matrix_linear_eq_lem_2332 lin g₀ mQ logSumDef_26 h0 (σ₁.hom.2.1.ge.trans ((rank_le_height φ₁).trans h0)) h_eq_hyp_4360 polynomialRingsDef_692 h_mem_hyp_3732 h_step_hyp_2890 polynomial_rings_eq_lem_2330 h_eq_hyp_6174 f hS
  obtain ⟨_, _, ld⟩ := ld H₀ (s₀ j) H₁ φ₁ c₁ cut.matrix_linear_eq_lem_14106.1 (cut.inv j).1 (cut.inv j).2.1 σ₁ n
  obtain ⟨artin_galois_eq_lem_276, h_lt_hyp_1014, hda, h_step_hyp_59932⟩ : ∃ artin_galois_eq_lem_276 : ℕ, 0 < artin_galois_eq_lem_276 ∧ (∀ i : Fin m₀ × Fin m₀, ∃ z : ℤ, artin_galois_eq_lem_276 • a₀ i.1 i.2 = z) ∧ artin_galois_eq_lem_276 = Q.factorial :=
    ⟨_, Q.factorial_pos, fun i => abs_exists_lem_184 (matrix_linear_eq_lem_12876 (polynomialRingsDef_692 _ _)).2, rfl⟩
  have CoreArithmeticNs2008 := f.le.2.1
  have polynomialRingsDef_244 : e₀ i ∈ Subalgebra.centralizer ℚ (PolynomialRingsNs1066 ρ₀ a₀ (φ₀ * φ₁)) := Set.forall_mem_insert.2 ⟨(p₀.inv i).2.2.2.2.2.1,
    Set.forall_mem_range.2 fun k => ((p₀.inv i).2.2.2.2.2.2 _).1 (by rw [mulVec_mulVec, ← Matrix.mul_assoc, matrix_linear_eq_zero_lem_1166 σ₀])⟩
  refine ⟨(c.factorial + artin_galois_eq_lem_276 + 2 * (m₀ * n) + 2 + 2) * (n + 9) * 2 * c * 13, h_step_hyp_59932 ▸ matrix_linear_le_lem_1464 g₀ IsSumEqPred54 h_eq_hyp_8096 mQ, ?_⟩
  clear g₀ IsSumEqPred54 h_step_hyp_59932
  rintro D ι X t m ρ ψ a z e q₁ α l e' H φ ι' s l' hn complexAnalyticDef_134 ex R ⟨inf_place_fld_8, hκ, hm⟩ ⟨h_step_hyp_27438, h_step_hyp_57498, -⟩ hl ⟨A, abelianHeightsDef_64, eA⟩ de σ h_diff_hyp_18 hφ h_eq_hyp_7434 ex' ⟨β, h_step_hyp_13022, hβ⟩
  have p := R.pair.1
  have sk := matrix_linear_eq_lem_6374 p
  obtain ⟨H', φ', ι'', σ', -, hφ', h_step_hyp_51036, -⟩ := ld H ι' X (s j) X β l' σ.hom.1 (σ.hom.2.1.ge.trans ((rank_le_height φ).trans hn)) h_eq_hyp_7434
    (fun _ => ex' j) h_step_hyp_13022 hβ
  have U' := (artin_galois_le_lem_2990 σ).comp (artin_galois_le_lem_2990 σ')
  obtain ⟨h, polyDef_88, A', matrix_linear_le_lem_612, hh, coreArithmeticDef_2748⟩ := matrix_linear_eq_lem_78 p (artin_galois_le_lem_2990 σ) _ h_step_hyp_13022.2.1
  have artinGaloisDef_1300 := matrix_linear_eq_lem_102 matrix_linear_le_lem_612 abelianHeightsDef_64
  have coreArithmeticDef_222 : A * up ℝ (e i) * matrix_linear_le_lem_12 ψ A = up ℝ e' := (congrArg (· * _) eA.symm).trans (by rw [mul_assoc, (matrix_linear_eq_lem_13618 p abelianHeightsDef_64).2.1, mul_one]; rfl)
  have cr := coreArithmeticDef_222 ▸ matrix_linear_le_lem_170 p h_step_hyp_27438 hl abelianHeightsDef_64
  have MatrixLinearNs776 : A' * A * up ℝ (e i) * matrix_linear_le_lem_12 ψ (A' * A) = up ℝ e' := by
    rw [sk.mul, mul_assoc A', mul_assoc A', ← mul_assoc _ (matrix_linear_le_lem_12 ψ A), coreArithmeticDef_222, ← mul_assoc,
      ← (coreArithmeticDef_2748 _ fun v => (cr _).1 (by rw [mulVec_mulVec, ← matrix_eq_lem_2850, matrix_linear_eq_zero_lem_1166 σ])).eq, mul_assoc, (matrix_linear_eq_lem_13618 p matrix_linear_le_lem_612).2.1, mul_one]
  generalize A' * A = P at artinGaloisDef_1300 MatrixLinearNs776
  obtain ⟨PolynomialRingsNs244, BinaryPolynomial, MatrixLinearNs1854⟩ := matrix_linear_eq_lem_13618 p artinGaloisDef_1300
  obtain ⟨κ, IsNormNormLePred, convexMeasureDef_372⟩ : ∃ κ : CoreArithmeticNs1920 m₀ ℚ →ₗ[ℚ] CoreArithmeticNs1920 m ℚ, (∀ x, Commute a (κ x)) ∧ ∀ {x} (r : x ∈ B a₀), κ x = inf_place_fld_8 ⟨x, hS.le r⟩ := by
    obtain ⟨pr, r⟩ := (Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀))).val.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    exact ⟨inf_place_fld_8.toLinearMap ∘ₗ pr, fun x => (hκ _).1.symm, fun k => congrArg inf_place_fld_8 (LinearMap.congr_fun r ⟨_, hS.le k⟩)⟩
  have linear_recurrence_eq_lem_486 : κ 1 = 1 := (convexMeasureDef_372 (one_mem _)).trans (map_one inf_place_fld_8)
  have km : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → κ (x * y) = κ x * κ y := fun r s => by rw [convexMeasureDef_372 r, convexMeasureDef_372 s, convexMeasureDef_372 (mul_mem r s), ← map_mul]; rfl
  have sumDef_80 : ∀ {x}, x ∈ B a₀ → κ (matrix_linear_le_lem_12 h_eq_hyp_6376 x) = matrix_linear_le_lem_12 ψ (κ x) := fun r => by
    rw [convexMeasureDef_372 r, convexMeasureDef_372 (f.fx.sk.polynomialRingsDef_124 f.fx.as r)]
    exact (sk.iff.2 ((hκ _).2.2.2.2.1 _ (f.fx.sk.iff.1 rfl))).symm
  have h_eq_hyp_7390 : ∀ v, κ (core_arithmetic_le_lem_4244 ρ₀ v) = core_arithmetic_le_lem_4244 ρ (ι *ᵥ v) := LinearMap.congr_fun (f := κ ∘ₗ core_arithmetic_le_lem_4244 ρ₀) (g := core_arithmetic_le_lem_4244 ρ ∘ₗ ι.mulVecLin)
    ((Pi.basisFun ℚ _).ext fun k => by
      simpa only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one] using!
        (convexMeasureDef_372 (matrix_linear_exists_lem_1364 p₀ _)).trans ((hκ _).2.2.1 k (core_arithmetic_mem_lem_652 k)))
  have core_arithmetic_mem_lem_248 : a₀ ∈ B a₀ := Commute.refl a₀
  obtain ⟨θ, hθ⟩ : ∃ θ : CoreArithmeticNs1920 m₀ ℚ → CoreArithmeticNs1920 m ℝ, ∀ x, P * up ℝ (κ x) * matrix_linear_le_lem_12 ψ P = θ x := ⟨_, fun _ => rfl⟩
  have h_step_hyp_43312 : ∀ v, θ (core_arithmetic_le_lem_4244 ρ₀ v) = contDef_18 ρ (h *ᵥ submoduleMatrixMatrixDef_2 (α * ι) *ᵥ matrix_linear_prop_of_prime_lem_26 v) := fun v => by
    rw [← hθ, h_eq_hyp_7390, core_arithmetic_eq_lem_24018, MatrixLinearNs1854, matrix_eq_lem_2850, ← matrix_eq_lem_1592, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
  have h_mem_hyp_1884 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → θ (x * y) = θ x * θ y := fun r s => by
    simp only [← hθ, km r s, map_mul, mul_assoc]; rw [← mul_assoc _ P, PolynomialRingsNs244, one_mul]
  have h_step_hyp_11416 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → Commute x y → Commute (θ x) (θ y) := fun r s k =>
    (h_mem_hyp_1884 r s).symm.trans ((congrArg θ k).trans (h_mem_hyp_1884 s r))
  have da' : matrix_linear_le_lem_12 ψ (up ℝ a) = -up ℝ a := by rw [matrix_linear_eq_lem_2800, matrix_linear_eq_lem_11238 p, map_neg]
  have absAbsDef_14 : Commute (up ℝ a) P := artinGaloisDef_1300.2.1.symm
  have h_step_hyp_49304 : ∀ x, Commute (up ℝ a) (θ x) := fun x => hθ x ▸ (absAbsDef_14.mul_right ((IsNormNormLePred x).map (up ℝ))).mul_right (sk.polynomialRingsDef_124 da' absAbsDef_14)
  have h_step_hyp_41302 : ∀ {x}, x ∈ B a₀ → matrix_linear_le_lem_12 h_eq_hyp_6376 x = x → matrix_linear_le_lem_12 ψ (θ x) = θ x := fun r s => by
    rw [← hθ, sk.mul, sk.mul, sk.mvpoly_poly_det_exists_lem_2, matrix_linear_eq_lem_2800, ← sumDef_80 r, s, ← mul_assoc]
  have h_step_hyp_26884 : θ (e₀ i) = up ℝ e' := by rw [← hθ, convexMeasureDef_372 (CoreArithmeticNs2008 polynomialRingsDef_244), (hκ _).2.2.2.1 i rfl, MatrixLinearNs776]
  have val_fld_3528 : ∀ v, h *ᵥ submoduleMatrixMatrixDef_2 (α * ι) *ᵥ submoduleMatrixMatrixDef_2 φ₀ *ᵥ v = submoduleMatrixMatrixDef_2 φ *ᵥ submoduleMatrixMatrixDef_2 (β * ι') *ᵥ v := fun v => by
    rw [matrix_linear_eq_lem_120 (show _ = submoduleMatrixMatrixDef_2 φ * submoduleMatrixMatrixDef_2 ι' by rw [← matrix_eq_lem_2850, ← hφ, matrix_eq_lem_2850]), matrix_linear_eq_lem_120 hh, matrix_eq_lem_2850, ← mulVec_mulVec]; rfl
  have h_norm_le_hyp_56 : ∀ v, h *ᵥ submoduleMatrixMatrixDef_2 (α * ι) *ᵥ submoduleMatrixMatrixDef_2 (φ₀ * φ₁) *ᵥ v = submoduleMatrixMatrixDef_2 (φ * φ') *ᵥ submoduleMatrixMatrixDef_2 ι'' *ᵥ v := fun v => by
    rw [matrix_eq_lem_2850 φ₀, ← mulVec_mulVec, val_fld_3528, matrix_linear_eq_lem_120 (show submoduleMatrixMatrixDef_2 (β * ι') * _ = submoduleMatrixMatrixDef_2 φ' * submoduleMatrixMatrixDef_2 ι'' by rw [← matrix_eq_lem_2850, ← hφ', matrix_eq_lem_2850]), matrix_eq_lem_2850, ← mulVec_mulVec]
  have matrix_linear_eq_lem_3488 : ∀ {G G'} {W : Submodule ℝ (CoreArithmeticNs1920 m ℝ)}, Commute (up ℝ a) G → (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) →
      ∀ y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')), up ℝ a * up ℝ a * y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')) :=
    fun r k y s => by simpa only [Submodule.mem_comap, LinearMap.mulLeftRight_apply, ← mul_assoc, (r.mul_left r).eq] using k _ s
  have matrix_linear_mem_lem_2810 : ∀ {x}, Commute (up ℝ a) x → ∀ y ∈ (IsMvpolyPolyExistsPred142 x).toSubmodule, up ℝ a * up ℝ a * y ∈ (IsMvpolyPolyExistsPred142 x).toSubmodule :=
    fun r y s => (r.symm.mul_right r.symm).mul_right s
  have MvpolyPolyCardStruct48 : ∀ W : Submodule ℝ (CoreArithmeticNs1920 m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (core_arithmetic_le_lem_4244 ρ₀ x) ∈ W) → ∀ v, contDef_18 ρ v ∈ W := fun W k r v => by
    have := matrix_linear_mem_of_submodule_matrix_lem_8 p (matrix_linear_eq_lem_2068 R.cut.1) complexAnalyticDef_134 (matrix_linear_eq_lem_3488 (G' := matrix_linear_le_lem_12 ψ P) absAbsDef_14 k) (fun x => by
      simpa only [matrix_eq_lem_870, one_mulVec, ← hθ, h_eq_hyp_7390, core_arithmetic_eq_lem_24018, matrix_eq_lem_1592] using! r x) ((h * artin_galois_iff_lem_86 α)⁻¹ *ᵥ v)
    rwa [Submodule.mem_comap, LinearMap.mulLeftRight_apply, MatrixLinearNs1854, matrix_eq_lem_870, one_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (closed_abs_eq_lem_4 (matrix_linear_mem_lem_2124 polyDef_88 h_step_hyp_57498)).1.1, one_mulVec] at this
  have artin_galois_eq_zero_of_mvpoly_poly_lem_72 : ∀ W : Submodule ℝ (CoreArithmeticNs1920 m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (core_arithmetic_le_lem_4244 ρ₀ ((φ₀ * φ₁) *ᵥ x)) ∈ W) →
      ∀ v, contDef_18 ρ (submoduleMatrixMatrixDef_2 (φ * φ') *ᵥ v) ∈ W := fun W k r => matrix_linear_mem_of_submodule_matrix_lem_8 p U' h_step_hyp_51036 k fun x => by simpa only [h_step_hyp_43312, ← matrix_eq_lem_1592, h_norm_le_hyp_56] using r x
  obtain ⟨r1, mvpoly_poly_eq_lem_1986, matrix_linear_mem_lem_1776⟩ := mvpoly_poly_tot_deg_le_lem_236 R.den.2.1
  obtain ⟨r2, polynomial_rings_eq_lem_4406, matrix_linear_ne_zero_lem_38⟩ := mvpoly_poly_tot_deg_le_lem_236 R.den.2.2.1
  obtain ⟨matrix_linear_le_lem_238, polynomial_rings_eq_lem_3516, matrix_linear_mem_lem_616⟩ := mvpoly_poly_tot_deg_le_lem_236 de
  choose matrix_linear_le_lem_1950 polynomial_rings_exists_lem_690 polynomialRingsDef_754 using fun k => mvpoly_poly_tot_deg_le_lem_236 (R.den.1 k)
  obtain ⟨val_fld_864, core_arithmetic_le_lem_4402, h_step_hyp_15942⟩ := mvpoly_poly_tot_deg_le_lem_236 ((hκ ⟨_, hS.le (nsmul_mem core_arithmetic_mem_lem_248 artin_galois_eq_lem_276)⟩).2.1 ⟨1, one_pos, le_rfl, fun i j => (hda (i, j)).elim fun w r =>
    (congrArg Rat.den r).dvd⟩)
  obtain ⟨prop_fld_2136, val_fld_2500, h_norm_hyp_106⟩ := mvpoly_poly_tot_deg_le_lem_236 complexAnalyticDef_134.1
  obtain ⟨prop_fld_1418, val_fld_2352, h_step_hyp_48712⟩ := mvpoly_poly_tot_deg_le_lem_236 (combinatorics_graph_eq_lem_24 h_diff_hyp_18 (combinatorics_graph_eq_lem_24 h_step_hyp_13022.2.2 h_eq_hyp_7434.1))
  have mvpolyPolySumDef_62 : m ≤ m₀ * n := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun z => d₀.cut.matrix_linear_eq_lem_14106.1.1 (funext fun i =>
    (Fin.cast z i).elim0))).trans (hm.trans_le (Nat.mul_le_mul_left _ hn))
  have h_eq_hyp_6982 : 0 < (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ∧ (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ≤ X := ⟨Int.natAbs_pos.2 fun z => det_ne_zero_lem_14 (R := ℚ) D.mem (by
    rw [matrix_linear_eq_lem_6312, ← Int.cast_det, z, Int.cast_zero]), by have := R.cut.2.2.1; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
  obtain ⟨q, q0, witt_subspace_eq_lem_336, val_iff_lem_160⟩ := matrix_linear_exists_lem_256 hn mvpolyPolySumDef_62 c.factorial_pos h_lt_hyp_1014 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690 core_arithmetic_le_lem_4402 val_fld_2500 val_fld_2352 h_eq_hyp_6982
  have mvpolyPolyDef_182 : ∀ {x : CoreArithmeticNs1920 m ℝ} {r k}, k ≠ 0 → r • x ∈ Λ m → r ^ k • x ∈ Λ m := fun {x r k} linear_recurrence_eq_lem_476 w => by
    simpa only [smul_smul, ← pow_succ, Nat.sub_one_add_one linear_recurrence_eq_lem_476] using nsmul_mem w (r ^ (k - 1))
  have dq := fun k => matrixLinearDef_1552 (polynomialRingsDef_754 k q (val_iff_lem_160 (.inl k)))
  have core_arithmetic_eq_lem_10620 : ∀ x ∈ Λ m, q ^ 2 • matrix_linear_le_lem_12 ψ x ∈ Λ m := fun x w => by
    simpa only [finrank_lt_lem_72, smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (matrixLinearDef_1552 (matrix_linear_ne_zero_lem_38 q (val_iff_lem_160 (.inr 1)))) (lam w).2.2.1) (matrixLinearDef_1552 (matrix_linear_mem_lem_1776 q (val_iff_lem_160 (.inr 0))))
  have dA : q ^ 2 • up ℝ (κ a₀) ∈ Λ m := mvpolyPolyDef_182 two_ne_zero (by
    obtain ⟨w, r⟩ : artin_galois_eq_lem_276 * val_fld_864 ∣ q := val_iff_lem_160 (.inr 3)
    have := matrixLinearDef_1552 (h_step_hyp_15942 _ (dvd_mul_right val_fld_864 w))
    rwa [← convexMeasureDef_372 (nsmul_mem core_arithmetic_mem_lem_248 artin_galois_eq_lem_276), map_nsmul, map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← r] at this)
  have lq : 2 * X + 2 * m + 1 ≤ q := Nat.le_of_dvd q0 (val_iff_lem_160 (.inr 7))
  have sqrtNormIntegralDef := Nat.le_self_pow two_ne_zero q
  obtain ⟨h_step_hyp_27786, core⟩ := core m ψ a κ P (q ^ 2) θ ⟨⟨sk, matrix_linear_eq_lem_11238 p, R.pair.2.1⟩, linear_recurrence_eq_lem_486, km, sumDef_80, IsNormNormLePred, fun x r w => matrix_linear_mem_lem_1220 R.convex_measure_eq_lem_564 r.symm
    (MvpolyPolyCardStruct48 _ (matrix_linear_mem_lem_2810 r) fun v => hθ _ ▸ (w _ (matrix_linear_exists_lem_1364 p₀ v)).symm), fun x r => polynomialRingsDef_528 p.cm.2.2.2.1 (R.convex_measure_eq_lem_564 x (Commute.of_map matrix_inj_eq_lem_44 (linear_recurrence_eq_of_matrix_lem_16 rfl r).symm)
      fun k => Commute.of_map matrix_inj_eq_lem_44 (linear_recurrence_eq_of_matrix_lem_16 (Commute.map (p.lie k k).2.2.symm (up ℝ)) r).symm), ⟨PolynomialRingsNs244, absAbsDef_14⟩, pow_pos q0 2, by omega, core_arithmetic_eq_lem_10620,
    Set.forall_mem_insert.2 ⟨dA, Set.forall_mem_range.2 fun k => by rw [← core_arithmetic_mem_lem_652 (ρ := ρ₀), h_eq_hyp_7390]; exact card_iff_lem_18 dq (h_norm_hyp_106 q (val_iff_lem_160 (.inr 4))) k⟩,
    Set.forall_mem_insert.2 ⟨by
      rwa [(Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) (c := up ℝ (κ a₀)) (by
        simpa [← AlgHom.map_adjoin_singleton] using ⟨_, convexMeasureDef_372 core_arithmetic_mem_lem_248 ▸ ((hκ _).2.2.2.2.2 rfl).1, rfl⟩) absAbsDef_14.symm).eq, mul_assoc, BinaryPolynomial, mul_one],
      Set.forall_mem_range.2 fun k => by
        rw [hθ, h_step_hyp_43312, ← matrix_eq_lem_1592, val_fld_3528, matrix_eq_lem_1592, matrix_eq_lem_1592, mulVec_mulVec, ← core_arithmetic_eq_lem_24018]; exact card_iff_lem_18 dq (h_step_hyp_48712 q (val_iff_lem_160 (.inr 5))) k⟩⟩
    ((val_iff_lem_160 (.inr 8)).pow two_ne_zero) hθ
  have core_arithmetic_le_lem_1308 := Nat.le_self_pow c0.ne' (q ^ 2)
  refine ⟨((q ^ 2) ^ c) ^ 13, pow_pos (pow_pos (pow_pos q0 2) c) 13, ?_, ?_⟩
  · rw [pow_mul, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left witt_subspace_eq_lem_336 2) c) 13
  replace core_arithmetic_eq_lem_10620 := fun x w => mvpolyPolyDef_182 c0.ne' (core_arithmetic_eq_lem_10620 x w)
  replace dq := fun k => mvpolyPolyDef_182 c0.ne' (mvpolyPolyDef_182 two_ne_zero (dq k))
  have IsConvexMeasureEqPred148 := mvpolyPolyDef_182 c0.ne' (mvpolyPolyDef_182 two_ne_zero (matrixLinearDef_1552 (matrix_linear_mem_lem_616 q (val_iff_lem_160 (.inr 2)))))
  have IsHasSumEqPred : (matrix_linear_mem_lem_2370 D.L ℤ).det ∣ ((q ^ 2) ^ c : ℕ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((val_iff_lem_160 (.inr 6)).pow two_ne_zero).pow c0.ne'))
  generalize (q ^ 2) ^ c = Q at *
  obtain ⟨e1, e2, polynomial_rings_eq_lem_3538⟩ := f.complexAnalyticDef_42
  obtain ⟨F, hF⟩ : ∃ F, up ℝ F = θ e₁ := (lam h_step_hyp_27786).2.2.2.elim fun w r => ⟨(Q : ℚ)⁻¹ • w, by
    rw [map_smul, r, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega))]⟩
  have h_step_hyp_57142 : ∀ b ∈ Subalgebra.centralizer ℚ (PolynomialRingsNs1066 ρ₀ a₀ (φ₀ * φ₁)), ∀ v, Commute (θ b) (contDef_18 ρ (submoduleMatrixMatrixDef_2 (φ * φ') *ᵥ v)) := fun b r =>
    artin_galois_eq_zero_of_mvpoly_poly_lem_72 _ (matrix_linear_mem_lem_2810 (h_step_hyp_49304 b)) fun x => h_step_hyp_11416 (CoreArithmeticNs2008 r) (matrix_linear_exists_lem_1364 p₀ _) (mvpoly_poly_tot_deg_eq_lem_16 r x)
  have nz : contDef_18 ρ (submoduleMatrixMatrixDef_2 (φ * φ') *ᵥ matrix_linear_prop_of_prime_lem_26 (ι'' *ᵥ 1)) * up ℝ F ≠ 0 := fun r => σ₁.hom.1.1 (funext fun k => by
    haveI : Nontrivial (CoreArithmeticNs1920 m ℚ) := ⟨⟨_, _, R.pair.2.1⟩⟩
    rw [← matrix_eq_lem_1592, ← h_norm_le_hyp_56, matrix_eq_lem_1592, ← h_step_hyp_43312, hF, ← h_mem_hyp_1884 (matrix_linear_exists_lem_1364 p₀ _) (CoreArithmeticNs2008 polynomial_rings_eq_lem_3538), ← hθ, (IsUnit.of_mul_eq_one _ PolynomialRingsNs244).mul_left_eq_zero,
      (IsUnit.of_mul_eq_one _ BinaryPolynomial).mul_right_eq_zero, map_eq_zero_iff _ matrix_inj_eq_lem_44] at r
    exact (one_ne_zero (congrFun (fa _ (matrix_linear_eq_zero_lem_786 f.fx linear_recurrence_eq_lem_486 km (mul_mem (matrix_linear_exists_lem_1364 p₀ _) (CoreArithmeticNs2008 polynomial_rings_eq_lem_3538)) r)) k)).elim)
  have core_arithmetic_eq_lem_13380 := hF ▸ artin_galois_mem_lem_1026 p U' (hF ▸ h_step_hyp_57142 _ polynomial_rings_eq_lem_3538) nz
  have inj : Function.Injective (contDef_18 ρ) := (injective_iff_map_eq_zero _).2 fun v r => artin_galois_mem_lem_1026 p (matrix_linear_eq_lem_2068 R.cut.1) (f := 1)
    (fun _ => by simp) (x := (φ * φ') *ᵥ ι'' *ᵥ 1) (by simpa only [matrix_eq_lem_870, one_mulVec, map_one, mul_one, matrix_eq_lem_1592] using left_ne_zero_of_mul nz)
    v (by simp [matrix_eq_lem_870, r])
  have mvpolyPolyAbsDef_18 : h *ᵥ submoduleMatrixMatrixDef_2 (α * ι) *ᵥ (submoduleMatrixMatrixDef_2 φ₀ *ᵥ c₁ + c₀) = submoduleMatrixMatrixDef_2 φ *ᵥ coreArithmeticDef_224 (β * ι') c₁ + coreArithmeticDef_224 (α * ι) c₀ := by
    rw [mulVec_add, mulVec_add, val_fld_3528]
    refine congrArg _ (inj ?_)
    rw [← (matrix_linear_eq_lem_13618 p matrix_linear_le_lem_612).2.2, ← show _ = A' * contDef_18 ρ (submoduleMatrixMatrixDef_2 _ *ᵥ _) from coreArithmeticDef_2748 _ (matrix_linear_ne_zero_lem_638 p (artin_galois_le_lem_2990 σ)), mul_assoc, (matrix_linear_eq_lem_13618 p matrix_linear_le_lem_612).2.1, mul_one]; rfl
  have mvpoly_poly_tot_deg_le_lem_20 : ∀ {S v y}, (∀ b ∈ S, Commute (up ℝ b) (contDef_18 ρ₀ v)) → (∀ x, (∀ b ∈ S, Commute b (core_arithmetic_le_lem_4244 ρ₀ x)) → Commute y (θ (core_arithmetic_le_lem_4244 ρ₀ x))) →
      Commute y (contDef_18 ρ (h *ᵥ submoduleMatrixMatrixDef_2 (α * ι) *ᵥ v)) := fun r k => matrix_linear_mem_of_submodule_lem_246 r (W := (IsMvpolyPolyExistsPred142 _).toSubmodule.comap
    (contDef_18 ρ ∘ₗ h.mulVecLin ∘ₗ (submoduleMatrixMatrixDef_2 (α * ι)).mulVecLin)) fun x w => (h_step_hyp_43312 x ▸ k x w :)
  have hA : (fun x => coreArithmeticDef_224 φ x + coreArithmeticDef_224 (α * ι) c₀) '' W.SchemesCurvesNs450 H (artin_galois_iff_lem_86 l') = (submoduleMatrixMatrixDef_2 (φ * φ') *ᵥ · + (submoduleMatrixMatrixDef_2 φ *ᵥ coreArithmeticDef_224 (β * ι') c₁ + coreArithmeticDef_224 (α * ι) c₀)) '' H'.X := by
    rw [← σ'.IsAbsExistsPred156, Set.image_image]
    exact Set.image_congr fun x _ => by rw [matrix_eq_lem_2850, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl
  have fx := hA.superset.trans ((Set.image_mono (Set.sep_subset _ _)).trans σ.IsAbsExistsPred156.subset)
  rw [hA]
  generalize submoduleMatrixMatrixDef_2 φ *ᵥ coreArithmeticDef_224 (β * ι') c₁ + coreArithmeticDef_224 (α * ι) c₀ = c' at *
  have CoreArithmeticNs684 : ∀ b ∈ Subalgebra.centralizer ℚ (PolynomialRingsNs1066 ρ₀ a₀ (φ₀ * φ₁)), e₁ * b * e₁ = b → ∀ w, Commute (matrixDef_326 ρ z (submoduleMatrixMatrixDef_2 (φ * φ') *ᵥ w + c')) (θ b) :=
    fun b r k w => (matrix_linear_eq_lem_7920 p (h_step_hyp_49304 b).symm (by
      have := mvpoly_poly_tot_deg_le_lem_20 (S := {b}) (by rintro _ rfl; exact iso _ r k) fun x w => h_step_hyp_11416 (CoreArithmeticNs2008 r) (matrix_linear_exists_lem_1364 p₀ _) (w b rfl)
      rw [← hy₁, show submoduleMatrixMatrixDef_2 φ₀ *ᵥ _ + c₀ = submoduleMatrixMatrixDef_2 (φ₀ * φ₁) *ᵥ y₁ + (submoduleMatrixMatrixDef_2 φ₀ *ᵥ c₁ + c₀) by
        rw [matrix_eq_lem_2850, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl, mulVec_add, mulVec_add, h_norm_le_hyp_56, mvpolyPolyAbsDef_18] at this
      simpa only [← map_add, mulVec_sub, ← add_assoc, sub_add_cancel] using! (h_step_hyp_57142 b r (w - submoduleMatrixMatrixDef_2 ι'' *ᵥ y₁)).add_right this)).symm
  rintro N g₀ _ MatrixLinearNs996 rfl _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ cg g1 g2 coreArithmeticDef_2204
  choose w hw using cg
  have eg : up ℝ (PolynomialRingsNs1684.matrixMatrixDef_106 g₀) = 1 + (Q ^ 13 * N) • (Int.castRingHom ℝ).mapMatrix (of w) := by
    rw [← map_nsmul, ← map_one (Int.castRingHom ℝ).mapMatrix, ← map_add, ← sub_eq_iff_eq_add'.1 (Matrix.ext fun i j =>
      (hw i j).trans (nsmul_eq_mul _ _).symm : g₀ - 1 = (Q ^ 13 * N) • of w)]
    exact Matrix.ext fun _ _ => Rat.cast_intCast _
  have h_matrix_mem_hyp_4 : (Int.castRingHom ℝ).mapMatrix (of w) ∈ Λ m := ⟨_, rfl⟩
  replace g1 := sk.threeSiteGhzOrWittVar.1 (show (up ℝ (PolynomialRingsNs1684.matrixMatrixDef_106 g₀))ᵀ * _ * _ = _ by simpa only [map_mul, linear_recurrence_eq_lem_760] using congrArg (up ℝ) g1)
  replace g2 := congrArg (up ℝ) g2
  rw [map_mul, map_sub, map_one] at g2
  change up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _ at coreArithmeticDef_2204
  change ∃ γ ∈ _, _ ∧ _ ∧ _ ∧ ∀ y, submoduleMatrixMatrixDef_2 l *ᵥ y = y → up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _
  generalize up ℝ (PolynomialRingsNs1684.matrixMatrixDef_106 g₀) = g, (Int.castRingHom ℝ).mapMatrix (of w) = w, up ℝ e' = E at *
  subst h_step_hyp_26884
  have mvpolyPolyIdealDef_138 := mvpolyPolyIdealDef_138 p (matrix_linear_eq_lem_5316 p R.cut.2.1 R.pair.2.2 (fx ⟨x, hx, rfl⟩).1)
  have d0 := f.fx.sk.iff.2 (p₀.inv i).2.2.2.2.1
  have CoreArithmeticNs3744 := (h_mem_hyp_1884 (CoreArithmeticNs2008 polynomialRingsDef_244) (CoreArithmeticNs2008 polynomialRingsDef_244)).symm.trans (congrArg θ (p₀.inv i).2.2.2.1)
  have E2 := h_step_hyp_41302 (CoreArithmeticNs2008 polynomialRingsDef_244) d0
  have PolynomialRingsNs1186 := (h_mem_hyp_1884 (CoreArithmeticNs2008 polynomial_rings_eq_lem_3538) (CoreArithmeticNs2008 polynomial_rings_eq_lem_3538)).symm.trans (congrArg θ e1)
  have MatrixLinearNs1124 := h_step_hyp_41302 (CoreArithmeticNs2008 polynomial_rings_eq_lem_3538) e2
  have CoreArithmeticNs3316 := (h_mem_hyp_1884 (CoreArithmeticNs2008 polynomial_rings_eq_lem_3538) (CoreArithmeticNs2008 polynomialRingsDef_244)).symm.trans (congrArg θ complexAnalyticDef_42)
  have PolynomialRingsNs1080 : θ (e₀ i) * θ e₁ = θ e₁ := by simpa only [sk.mul, E2, MatrixLinearNs1124] using congrArg (matrix_linear_le_lem_12 ψ) CoreArithmeticNs3316
  have h_eq_hyp_4720 : ∀ {y}, y ∈ H'.X → Commute (matrixDef_326 ρ z (submoduleMatrixMatrixDef_2 (φ * φ') *ᵥ y + c')) (θ (e₀ i)) := fun r =>
    (matrix_linear_eq_lem_7920 p (h_step_hyp_49304 _).symm ((cr _).1 (fx ⟨_, r, rfl⟩).2)).symm
  have CoreArithmeticNs896 : ∀ y, Commute (matrixDef_326 ρ z y) (up ℝ a) := fun y => (matrix_linear_eq_lem_7920 p (Commute.refl _) (matrix_linear_eq_lem_3282 p y).symm).symm
  have IsDerivSumMemPred := CoreArithmeticNs684 _ polynomial_rings_eq_lem_3538 (by rw [e1, e1])
  have diffOnDiffProdDef := matrix_eq_lem_2652 sk g1 g2 E2 (h_eq_hyp_4720 hx) coreArithmeticDef_2204 CoreArithmeticNs3316 PolynomialRingsNs1080 (IsDerivSumMemPred x') mvpolyPolyIdealDef_138 (IsDerivSumMemPred x) MatrixLinearNs996 core_arithmetic_eq_lem_10620 eg h_matrix_mem_hyp_4 h_step_hyp_27786 (by
    have l := polynomial_rings_le_lem_442 sk mvpolyPolyIdealDef_138 PolynomialRingsNs1186 MatrixLinearNs1124 (.one_right _) (IsDerivSumMemPred x) (.one_left _)
    simp only [one_mul, sk.mvpoly_poly_eq_lem, trace_one, Fintype.card_fin] at l
    exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast (by omega : 2 * m < Q)))
  have ga := matrix_eq_lem_2652 sk g1 g2 E2 (h_eq_hyp_4720 hx) coreArithmeticDef_2204 (k := up ℝ a * θ (e₀ i)) (by rw [mul_assoc, CoreArithmeticNs3744]) (by rw [← mul_assoc, ← (h_step_hyp_49304 _).eq, mul_assoc, CoreArithmeticNs3744])
    ((CoreArithmeticNs896 _).mul_right (h_eq_hyp_4720 hx')) mvpolyPolyIdealDef_138 ((CoreArithmeticNs896 _).mul_right (h_eq_hyp_4720 hx)) MatrixLinearNs996 core_arithmetic_eq_lem_10620 eg h_matrix_mem_hyp_4 (by
      obtain ⟨r, k, w⟩ := mvpoly_poly_tot_deg_le_lem_236 R.den.2.2.2.1
      simpa only [one_smul, mul_smul_comm] using mul_mem (matrixLinearDef_1552 (w 1 (le_antisymm k.2 k.1).dvd)) IsConvexMeasureEqPred148) (by
      have l := polynomial_rings_le_lem_442 sk mvpolyPolyIdealDef_138 CoreArithmeticNs3744 E2 (CoreArithmeticNs896 _) (h_eq_hyp_4720 hx) (h_step_hyp_49304 _)
      rw [da', neg_mul, ← map_mul, trace_neg, matrix_eq_lem_480, ← map_neg] at l
      exact (mul_le_mul_of_nonneg_left (l.trans (Rat.cast_le.2 R.den.2.2.2.2.1)) two_pos.le).trans_lt
        (by exact_mod_cast (by omega : 2 * X < Q)))
  have matrix_linear_iff_lem_906 : Commute (up ℝ a) w := matrix_linear_eq_lem_11028 (mul_pos (pow_pos (by omega : 0 < Q) 13) MatrixLinearNs996) (by
    have : up ℝ a * g = g * up ℝ a := by
      linear_combination (norm := noncomm_ring) ga.eq + up ℝ a * g2 + up ℝ a * mvpolyPolyDef_420 sk g1 g2 E2 - g2 * up ℝ a + (g - 1) * (h_step_hyp_49304 (e₀ i)).eq
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using this)
  have h_step_hyp_27296 : matrix_linear_le_lem_12 ψ g * θ e₁ = θ e₁ * matrix_linear_le_lem_12 ψ g := by simpa only [sk.mul, MatrixLinearNs1124] using congrArg (matrix_linear_le_lem_12 ψ) diffOnDiffProdDef.eq
  have linear_recurrence_eq_zero_lem_92 : matrix_linear_le_lem_12 ψ (1 - θ e₁ + g * θ e₁) = 1 - θ e₁ + θ e₁ * matrix_linear_le_lem_12 ψ g := by rw [map_add, map_sub, sk.mvpoly_poly_eq_lem, sk.mul, MatrixLinearNs1124]
  obtain ⟨G, v, core_arithmetic_eq_lem_15176, h_le_hyp_10430, CoreArithmeticNs3954, aG, G2, ArtinGaloisNs2546, ArtinGaloisNs678⟩ := core (Q ^ 4 * N) _ (1 - θ e₁ + g * θ e₁) (w * Q • θ e₁) mvpolyPolyIdealDef_138 (CoreArithmeticNs896 _).symm
    (mul_pos (pow_pos (by omega) 4) MatrixLinearNs996) (by
      simp only [eg, add_mul, one_mul, smul_mul_assoc, mul_smul_comm]; module) (mul_mem h_matrix_mem_hyp_4 h_step_hyp_27786) (matrix_linear_iff_lem_906.mul_right ((h_step_hyp_49304 _).smul_right Q)) (by
      rw [linear_recurrence_eq_zero_lem_92]
      linear_combination (norm := noncomm_ring) PolynomialRingsNs1186 + PolynomialRingsNs1186 - diffOnDiffProdDef.eq * θ e₁ - g * PolynomialRingsNs1186 - θ e₁ * h_step_hyp_27296 - PolynomialRingsNs1186 * matrix_linear_le_lem_12 ψ g + θ e₁ * g1 * θ e₁)
    (by linear_combination (norm := noncomm_ring) PolynomialRingsNs1186 - g * PolynomialRingsNs1186) fun b r k => ⟨CoreArithmeticNs684 b r k x, by
      have u1 : θ e₁ * θ b = θ b := (h_mem_hyp_1884 (CoreArithmeticNs2008 polynomial_rings_eq_lem_3538) (CoreArithmeticNs2008 r)).symm.trans (congrArg θ (by rw [← k, ← mul_assoc, ← mul_assoc, e1]))
      have core_arithmetic_eq_lem_20322 : θ b * θ e₁ = θ b := (h_mem_hyp_1884 (CoreArithmeticNs2008 r) (CoreArithmeticNs2008 polynomial_rings_eq_lem_3538)).symm.trans (congrArg θ (by rw [← k, mul_assoc, e1]))
      rw [linear_recurrence_eq_zero_lem_92, ← h_step_hyp_27296, ← diffOnDiffProdDef.eq, add_mul, sub_mul, one_mul, mul_assoc _ _ (θ b), u1, sub_self, zero_add, mul_assoc, mul_add, mul_sub,
        ← mul_assoc _ _ g, core_arithmetic_eq_lem_20322, mul_one, sub_self, zero_add, ← mul_assoc]
      exact IsDerivExistsPred14 sk g1 g2 E2 (h_eq_hyp_4720 hx) coreArithmeticDef_2204 (by rw [← core_arithmetic_eq_lem_20322, mul_assoc, CoreArithmeticNs3316]) (by rw [← u1, ← mul_assoc, PolynomialRingsNs1080]) (CoreArithmeticNs684 b r k x')⟩
  have abelianHeightsDef_526 := IsMatrixLinearLePred72 p (matrix_linear_eq_lem_2068 R.cut.1)
  simp only [matrix_eq_lem_870, mulVecLin_one, LinearMap.comp_id] at abelianHeightsDef_526
  obtain rfl : l = α * t i * α⁻¹ := by rw [← hl, mul_assoc, artinGaloisDef_752 h_step_hyp_27438, mul_one]
  refine (matrix_linear_prop_of_mvpoly_poly_lem_14 p U' inj MatrixLinearNs996 (by omega) dq IsHasSumEqPred core_arithmetic_eq_lem_10620 (submodule_abs_mem_lem_16 (det_eq_lem_328 (det_eq_lem_328 h_step_hyp_27438 (p.inv i).1) (det_eq_lem_346 h_step_hyp_27438)).2.2) (by
    rw [← matrix_eq_lem_2850, ← mul_assoc, ← mul_assoc, hl, mul_assoc α, (p.inv i).2.1, mul_one, artinGaloisDef_752 h_step_hyp_27438, matrix_eq_lem_870]) cr (h_step_hyp_49304 _).symm CoreArithmeticNs3744 E2 IsConvexMeasureEqPred148 PolynomialRingsNs1080 core_arithmetic_eq_lem_13380
    ⟨hx, fx ⟨_, hx, rfl⟩⟩ ⟨hx', fx ⟨_, hx', rfl⟩⟩ mvpolyPolyIdealDef_138 (IsDerivSumMemPred x) eg h_matrix_mem_hyp_4 g1 g2 coreArithmeticDef_2204 diffOnDiffProdDef h_le_hyp_10430 core_arithmetic_eq_lem_15176 CoreArithmeticNs3954 aG (by
      linear_combination (norm := noncomm_ring) G2 + (g - 1) * PolynomialRingsNs1186) (ArtinGaloisNs2546 _ polynomial_rings_eq_lem_3538) (ArtinGaloisNs2546 _ polynomialRingsDef_244) (mvpolyPolyAbsDef_18 ▸ mvpoly_poly_tot_deg_le_lem_20 (S := PolynomialRingsNs1066 ρ₀ a₀ (φ₀ * φ₁))
      (Set.forall_mem_insert.2 ⟨(matrix_linear_eq_lem_3282 p₀ _).symm, Set.forall_mem_range.2 fun k => by rw [core_arithmetic_eq_lem_24018, ← matrix_eq_lem_1592]; exact (matrix_linear_ne_zero_lem_638 p₀ U₀ _).symm⟩)
      fun x r => (ArtinGaloisNs2546 _ r).symm) (MvpolyPolyCardStruct48 _ (matrix_linear_eq_lem_3488 aG abelianHeightsDef_526) fun x => ArtinGaloisNs678 0 _ abelianHeightsDef_526 ?_ _ ⟨x, rfl⟩)
    (artin_galois_eq_zero_of_mvpoly_poly_lem_72 _ (matrix_linear_eq_lem_3488 aG (IsMatrixLinearLePred72 p U')) fun x => ArtinGaloisNs678 1 _ (IsMatrixLinearLePred72 p U') ?_ _ ⟨x, rfl⟩)).imp fun γ r => ⟨r.1, matrix_inj_eq_lem_44 (K := ℝ) ?_, r.2.2⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (h_step_hyp_43312 x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨submoduleMatrixMatrixDef_2 ι'' *ᵥ matrix_linear_prop_of_prime_lem_26 x, ((h_step_hyp_43312 _).trans (congrArg _ ((congrArg (h *ᵥ _ *ᵥ ·) (matrix_eq_lem_1592 _ x).symm).trans (h_norm_le_hyp_56 _)))).symm⟩
  rw [map_mul, map_mul _ _ (matrixMatrixDef_106 γ), show up ℝ (matrixMatrixDef_106 γ) = artinGaloisDef_1108 ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact r.2.1

end PureShimura.CoreArithmeticNs300
