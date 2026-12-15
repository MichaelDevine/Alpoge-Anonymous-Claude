import Proofs.ArtinGalois.ArtinGaloisNs2846NeZero4
import Proofs.CoreArithmetic.AbelianHeightsNs384ConvexMeasurePerm
import Proofs.MatrixLinear.AbelianHeightsNs384CoreArithmeticNs3798
set_option autoImplicit false

namespace AbelianHeightsNs384
open MatrixLinearNs2160 MvPolynomial IntermediateField Filter ArtinGaloisNs3042 PolynomialRingsNs ENNReal Matrix
noncomputable section
theorem complexAnalyticDef {ι τ : Type} [Fintype ι] [Fintype τ] (a : τ → MvPolynomial ι ArtinGaloisStruct462) {d : ℕ} (h : ∀ j, (a j).IsHomogeneous d) :
    ∃ C : ℝ, ∀ z, affineHeight (fun j => aeval z (a j)) ≤ d * affineHeight z + C := by
  by_contra! q
  have σ : CoreArithmeticNs3364 := ⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩
  choose z hz using fun i : σ.I => q (σ.J i)
  obtain ⟨w, e⟩ := MatrixLinearNs2160.ArtinGaloisNs2846.mvpoly_poly_ideal_iff_lem_34 z
  have e' := eventually_all.2 fun j => MatrixLinearNs2160.ArtinGaloisNs2846.artin_galois_eventually_of_mvpoly_poly_lem_4 (MvPolynomial.map (algebraMap ArtinGaloisStruct462 σ.Q) (a j)) (fun _ => a j) (a j).support
    (fun _ _ => notMem_support_iff.1) (fun α => by rw [coeff_map]; exact σ.artin_galois_eventually_lem_128 _) w
  obtain ⟨C, hC⟩ := σ.artin_galois_eventually_of_val_lem_2 (fun j => aeval w (MvPolynomial.map (algebraMap ArtinGaloisStruct462 σ.Q) (a j))) w (fun c => by
    obtain ⟨i, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := (e.and (e'.and (σ.combinatorics_graph_eventually_lem_28.and (σ.tendsto_eq_lem_376.eventually_ge_atTop 0)))).exists
    have := hz i
    rw [← a1, ← funext a2, funext fun j => (congrArg (σ.rep · i) (congrFun c j)).trans a3, log_height_abs_eq_zero_lem_2] at this
    exact this.not_ge (add_nonneg (mul_nonneg d.cast_nonneg (witt_subspace_le_lem_930 _)) polynomial_rings_le_lem_1128)) 1 d one_ne_zero fun O o => by
      rw [map_one, one_mul, pow_one]
      refine Finset.sup_le fun j _ => ?_
      have := MatrixLinearNs2160.ArtinGaloisNs2846.val_le_lem_2 O ((h j).map (algebraMap ArtinGaloisStruct462 σ.Q)) w 1 (d := 1) fun α _ => by
        rw [mul_one, coeff_map]; exact (O.valuation_le_one_iff _).2 (o _)
      rwa [mul_one, mul_one] at this
  obtain ⟨i, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := (e.and (e'.and (hC.and (σ.tendsto_eq_lem_376.eventually_ge_atTop C)))).exists
  rw [funext a2, a1, Nat.cast_one, one_mul] at a3
  exact (hz i).not_ge (a3.trans (add_le_add le_rfl polynomial_rings_le_lem_1128))
theorem CoreArithmeticNs3798.smul {ι : Type} [Fintype ι] {g : (ι → ArtinGaloisStruct462) → ι → ArtinGaloisStruct462} {δ k : ℕ} (hg : ∀ (c : ArtinGaloisStruct462) y, g (c • y) = c ^ δ • g y) {c : ArtinGaloisStruct462}
    (c0 : c ≠ 0) {z : ι → ArtinGaloisStruct462} : CoreArithmeticNs3798 affineHeight g δ (1 * (k + 1)) z → CoreArithmeticNs3798 affineHeight g δ k (c • z) :=
  CoreArithmeticNs3798.map witt_subspace_le_lem_930 (Z := fun v w => ∃ c : ArtinGaloisStruct462, c ≠ 0 ∧ w = c • v) (C := 0) (fun v _ ⟨c, c0, e⟩ => ⟨_, pow_ne_zero δ c0, e ▸ hg c v⟩)
    (fun v _ ⟨c, c0, e⟩ => by rw [e, witt_subspace_eq_lem_554 v c0, Nat.cast_one, one_mul, add_zero]) ⟨c, c0, rfl⟩
structure CoreArithmeticNs228 (σ : CoreArithmeticNs3364) where
  (M δ : ℕ)
  two : 2 ≤ δ
  f : σ.I → Fin (M + 1) → ArtinGaloisNs1316 M ArtinGaloisStruct462
  prop_fld_1646 : ∀ i j, (f i j).IsHomogeneous δ
  F : Fin (M + 1) → ArtinGaloisNs1316 M σ.Q
  lim : ∀ j α, ∀ᶠ i in σ.U, σ.rep ((F j).coeff α) i = (f i j).coeff α
  I : Ideal (ArtinGaloisNs1316 M σ.Q)
  prime : I.IsPrime
  hom : Hom I
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : Fin (M + 1) → σ.Q, I ≤ polyIdealPrimeDef σ.Q x → matrix_linear_exists_lem_20 F x = 0 → x = 0
variable {σ : CoreArithmeticNs3364}
def CoreArithmeticNs228.P (D : CoreArithmeticNs228 σ) : Set (Fin (D.M + 1) → σ.Q) := {x | x ≠ 0 ∧ D.I ≤ polyIdealPrimeDef σ.Q x ∧ (∀ j, ArtinGaloisNs2632 (x j)) ∧
  ∀ k, ∀ᶠ i in σ.U, CoreArithmeticNs3798 affineHeight (matrix_linear_exists_lem_20 (D.f i)) D.δ k fun j => σ.rep (x j) i}
structure ArtinGaloisNs2300 (σ : CoreArithmeticNs3364) extends CoreArithmeticNs228 σ where
  κ : ℕ
  pos : 0 < κ
  dim : Algebra.trdeg σ.Q (ArtinGaloisNs1316 M σ.Q ⧸ I) = (κ + 1 : ℕ)
  artin_galois_exists_of_submodule_lem : ∀ x ∈ toCoreArithmeticNs228.P, ∃ c : σ.Q, c • matrix_linear_exists_lem_20 F x ∈ toCoreArithmeticNs228.P
  dense : ∀ (G : ArtinGaloisNs1316 M σ.Q) e, G.IsHomogeneous e → G ∉ I → ∃ x ∈ toCoreArithmeticNs228.P, eval x G ≠ 0
def ArtinGaloisNs2300.IsMatrixLinearExistsPred170 (D : ArtinGaloisNs2300 σ) : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra σ.Q L] (x : Fin (D.M + 1) → L),
  polyIdealPrimeDef σ.Q x = D.I → ∀ a ∈ adjoin σ.Q (Set.range x), (∀ O : ValuationSubring L, Over σ.Q O → O.valuation a ≤ valDef_34 O x) →
    a ∈ Submodule.span σ.Q (Set.range x)
structure ArtinGaloisNs636 (σ : CoreArithmeticNs3364) extends ArtinGaloisNs2300 σ where
  tendsto_eq_lem_400 : toArtinGaloisNs2300.IsMatrixLinearExistsPred170
  frame : 1 ∈ toCoreArithmeticNs228.P ∧ ∀ j, Pi.single j 1 ∈ toCoreArithmeticNs228.P
  s : ℕ
  y : Fin s → Fin (M + 1) → σ.Q
  mem : ∀ i, y i ∈ toCoreArithmeticNs228.P ∧ y i 0 = 1
  one : σ.artinGaloisDef_1432 y.uncurry = 1
  polynomial_rings_prop_lem_664 : CoreArithmeticNs2824 (adjoin ℚ (Set.range y.uncurry)) I F
abbrev ArtinGaloisNs636.E (D : ArtinGaloisNs636 σ) : IntermediateField ℚ σ.Q := adjoin ℚ (Set.range D.y.uncurry)
abbrev ArtinGaloisNs636.J (D : ArtinGaloisNs636 σ) : Ideal (ArtinGaloisNs1316 D.M D.E) := D.I.comap (MvPolynomial.map (algebraMap D.E σ.Q))
def IsArtinGaloisExistsPred504 : Prop := ¬ ConvexMeasurePermNs → ∃ σ, Nonempty (ArtinGaloisNs2300 σ)
def MatrixLinearNs2598 : Prop := ∀ σ, ArtinGaloisNs2300 σ → ∃ D : ArtinGaloisNs2300 σ, D.IsMatrixLinearExistsPred170
def MatrixLinearStruct122 : Prop := ∀ σ (D : CoreArithmeticNs228 σ), (∀ x ∈ D.P, ∀ c : σ.Q, c ≠ 0 → ArtinGaloisNs2632 c → c • x ∈ D.P) ∧ (∀ j, (D.F j).IsHomogeneous D.δ) ∧
  ∀ E : IntermediateField ℚ σ.Q, CoreArithmeticNs2824 E D.I D.F → ∃ (t : ℕ) (G : Fin (D.M + 1) → Fin (D.M + 1) → ArtinGaloisNs1316 D.M σ.Q), ∀ i,
    X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t ∧ ∀ α, (G i j).coeff α ∈ E
def MvpolyPolyCoeffStruct60 : Prop := ∀ σ (D : ArtinGaloisNs2300 σ), D.IsMatrixLinearExistsPred170 → ∃ σ', Nonempty (ArtinGaloisNs636 σ')
def MatrixLinearNs796 : Prop := ∀ σ (D : ArtinGaloisNs636 σ), ∃ C ≠ ⊤, ∀ x ∈ D.P, σ.artinGaloisDef_1432 x ≤ C
def MatrixLinearNs1854 : Prop := ∀ σ (D : ArtinGaloisNs636 σ), ∃ (A : MatrixLinearNs42 D.J) (C₀ : ℝ≥0∞), C₀ ≠ ⊤ ∧ ∀ a m, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) σ.Q,
  C.det ≠ 0 ∧ ∀ x : Fin m → Fin (D.M + 1) → σ.Q, (∀ i, x i ∈ D.P) → CoreArithmeticNs146 D.J D.κ x → σ.artinGaloisDef_1432 (C *ᵥ sum_iff_lem_44 (A.P a) x) ≤ C₀
def matrix_linear_le_lem_1954 : Prop := MatrixLinearStruct122 → MatrixLinearNs796 → IsMatrixLinearNeZeroPred50 → IsCompactNormExistsPred → MatrixDetSumStruct18 → MatrixLinearNs1854
def CoreArithmeticNs3844 : Prop := ∀ σ (D : ArtinGaloisNs636 σ), ∃ (A : MatrixLinearNs42 D.J) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) σ.Q) (Y : Set (Fin (D.M + 1) → σ.Q)),
  (∀ a, (B a).det ≠ 0) ∧ (∀ (G : ArtinGaloisNs1316 D.M σ.Q) e, G.IsHomogeneous e → G ∉ D.I → ∃ x ∈ Y, eval x G ≠ 0) ∧ ∀ x ∈ Y, x ∈ D.P ∧
    ∀ a, ∀ z ∈ ({x, matrix_linear_exists_lem_20 D.F x} : Set (Fin (D.M + 1) → σ.Q)), σ.artinGaloisDef_1432 (B a *ᵥ fun j => aeval z (A.P a j)) = 0
def IsArtinGaloisEqPred320 : Prop := MatrixLinearStruct122 → IsMatrixLinearEventuallyPred20 → IsFinrankEqPred8 → MatrixLinearNs1854 → CoreArithmeticNs3844
def IsPolynomialRingsEqPred1350 : Prop := MatrixLinearStruct122 → IsCardExistsPred114 → MatrixLinearNs796 → CoreArithmeticNs3844 → ∀ σ, IsEmpty (ArtinGaloisNs636 σ)

theorem artin_galois_prop_of_matrix_det_lem_2 (red : IsArtinGaloisExistsPred504) (norm_integral_eq_of_measurable_lem : MatrixLinearNs2598) (artin_galois_eq_lem_4852 : MatrixLinearStruct122) (sat : IsMatrixLinearEventuallyPred20) (polynomial_rings_prop_lem_664 : IsCardExistsPred114) (matrixLinearDef_1116 : MvpolyPolyCoeffStruct60) (hb : MatrixLinearNs796) (integralDef_28 : IsMatrixLinearNeZeroPred50) (loc : IsCompactNormExistsPred) (core_arithmetic_eq_lem_8186 : MatrixDetSumStruct18)
    (core_arithmetic_ne_zero_lem_70 : matrix_linear_le_lem_1954) (det : IsFinrankEqPred8) (cr : IsArtinGaloisEqPred320) (en : IsPolynomialRingsEqPred1350) : ConvexMeasurePermNs := by_contra fun h => by
  obtain ⟨σ, ⟨D⟩⟩ := red h
  obtain ⟨D, c⟩ := norm_integral_eq_of_measurable_lem σ D
  obtain ⟨σ, ⟨G⟩⟩ := matrixLinearDef_1116 σ D c
  exact (en artin_galois_eq_lem_4852 polynomial_rings_prop_lem_664 hb (cr artin_galois_eq_lem_4852 sat det (core_arithmetic_ne_zero_lem_70 artin_galois_eq_lem_4852 hb integralDef_28 loc core_arithmetic_eq_lem_8186)) σ).false G

end
end AbelianHeightsNs384
