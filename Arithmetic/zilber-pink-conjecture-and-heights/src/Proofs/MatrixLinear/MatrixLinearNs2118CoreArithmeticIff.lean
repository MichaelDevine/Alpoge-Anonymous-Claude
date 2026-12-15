import Proofs.MatrixLinear.MatrixLinearNs2072MatrixLinearIff
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixIff70
import Proofs.MatrixLinear.MatrixLinearNs2118PolynomialRingsEq
import Proofs.WittSubspace.ArtinGaloisNs3004TensorLiouville6
import Proofs.CoreArithmetic.LArtinGalois720
import Proofs.ArtinGalois.MatrixLinearNs1030ArtinGaloisNs818
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs2118
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 MatrixLinearNs2372.CurveReduction MvPolynomial
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 norm_integral_eq_of_measurable_lem CoreArithmeticNs4008 deriv_eq_zero_lem Int CoreArithmeticNs146 CoreArithmeticNs86 CombinatoricsGraphNs186)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 matrixMatrixDef_4 IsDiffAbsExistsPred)
variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {γ : matrixLinearDef_768 D.n} {l t : CoreArithmeticNs1920 D.n ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {B k Y : ℕ} {f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}

theorem core_arithmetic_iff_lem_556 : CoreArithmeticStepNs2 D Γ 1 k f ↔ f ∈ D.IsNormAbsExistsPred8 ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * f y := by
  simp only [CoreArithmeticStepNs2, CoreArithmeticNs3740.TensorLiouvilleNs16, matrix_linear_iff_lem_488, mul_one, one_mul, forall_const]; rfl
theorem polynomial_rings_eq_lem_90 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : IsMatrixLinearEqPred634 D.L D.y₀ γ := (((card_abs_eq_lem_4 D 3).1 γ).1 h).1
theorem core_arithmetic_eq_of_matrix_lem_184 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : D.MatrixLinearNs62 D (matrixMatrixDef_106 γ) := (card_abs_eq_lem_4 D 3).2 γ (polynomial_rings_eq_lem_90 h)
theorem matrix_eq_lem_1854 (γ : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : coreArithmeticDef_224 (matrixMatrixDef_106 γ) y = arithmeticAction γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem matrix_eq_lem_1324 (γ δ : matrixLinearDef_768 D.n) : matrixMatrixDef_106 (γ * δ) = matrixMatrixDef_106 γ * matrixMatrixDef_106 δ := matrix_eq_lem_940 γ δ
theorem matrix_linear_mem_lem_2120 (γ : matrixLinearDef_768 D.n) : matrixMatrixDef_106 γ * matrixMatrixDef_106 γ⁻¹ = 1 ∧ matrixMatrixDef_106 γ⁻¹ * matrixMatrixDef_106 γ = 1 := matrix_linear_eq_lem_8980 γ
theorem matrix_linear_eq_of_matrix_lem_776 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : IsPolynomialRingsEqPred490 c ℝ) : coreArithmeticDef_224 (α * β) y = coreArithmeticDef_224 α (coreArithmeticDef_224 β y) :=
  (congrArg (· *ᵥ y) (matrix_eq_lem_2850 α β)).trans (mulVec_mulVec y _ _).symm
theorem core_arithmetic_mem_lem_44 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : arithmeticAction γ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹)) := ⟨polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 h) m.1, by
  change coreArithmeticDef_224 _ _ = _
  rw [← matrix_eq_lem_1854, ← matrix_linear_eq_of_matrix_lem_776, mul_assoc, (matrix_linear_mem_lem_2120 γ).2, mul_one, matrix_linear_eq_of_matrix_lem_776, show coreArithmeticDef_224 l y = y from m.2]⟩
theorem matrix_linear_eq_lem_7406 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : IsMultiplicativeSpectrumPoint D B y) : IsMultiplicativeSpectrumPoint D B (arithmeticAction γ y) := by
  simpa only [one_pow, mul_one, matrix_eq_lem_1854] using matrix_linear_prop_lem_1582 (core_arithmetic_eq_of_matrix_lem_184 h) (mvpoly_poly_mem_lem_126 _) ((congrArg (IsMatrixMatrixExistsPred24 1) (inv_eq_right_inv (matrix_linear_mem_lem_2120 γ).1)).mpr (mvpoly_poly_mem_lem_126 γ⁻¹.1)) m
theorem matrix_linear_eq_lem_13144 (gp : IsPolynomialRingsIffPred) (sum_eq_lem_2258 : IsCoprimeMemPred4) (s : IsPolynomialRingsNeZeroPred D) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : SchemesCurvesNs922 D B t l) : SchemesCurvesNs922 D B t (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, a3⟩, e⟩ := m
  choose A hA using (((card_abs_eq_lem_4 D 3).1 γ).1 h).2
  have := sum_eq_lem_2258 D _ 1 s (core_arithmetic_eq_of_matrix_lem_184 h) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [matrixMatrixDef_106, Matrix.one_apply, this])
  exact ⟨matrixMatrixDef_106 γ * α, ⟨det_eq_lem_328 (core_arithmetic_eq_of_matrix_lem_184 h) a1, (congrArg (· ∈ CoreArithmeticNs4008 D) (matrix_eq_lem_2850 (matrixMatrixDef_106 γ) α)).mpr (((gp D).2.2.1 _ this).2.2 _ a2),
     one_mul B ▸ combinatorics_graph_eq_lem_24 (mvpoly_poly_mem_lem_126 _) a3⟩, by
    rw [mul_assoc, ← mul_assoc (matrixMatrixDef_106 γ⁻¹), (matrix_linear_mem_lem_2120 γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
theorem matrix_linear_le_lem_2302 {B' : ℕ} (m : SchemesCurvesNs922 D B t l) (h : B ≤ B') : SchemesCurvesNs922 D B' t l := m.imp fun _ a => ⟨⟨a.1.1, a.1.2.1, matrix_linear_eq_lem_4126 a.1.2.2 h⟩, a.2⟩
def IsAbsExistsPred366 : Prop := IsSubmodulePropPred4 fun c D X _ t => ∀ Γ Y B, ConvexMeasureCellNs8 D Γ Y → ∃ s : Finset (CoreArithmeticNs1920 D.n ℚ), s.card ≤ (X + Y + B + 2) ^ c ∧
  ∀ i l, SchemesCurvesNs922 D B (t i) l → (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)).Nonempty ∧ (∃ γ ∈ Γ, matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹ ∈ s) ∧ ∀ γ ∈ Γ, SchemesCurvesNs922 D B (t i) (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹)
theorem abelian_heights_le_lem_94 (gp : IsPolynomialRingsIffPred) (sum_eq_lem_2258 : IsCoprimeMemPred4) (card_le_of_mvpoly_poly_lem_20 : TensorLiouvilleNs22) (core_arithmetic_eq_lem_10090 : IsMatrixLinearExistsPred208) (matrix_linear_eq_lem_3886 : IsSubmoduleExistsPred8) : IsAbsExistsPred366 := fun D₀ y₀ t₀ C n => by
  classical
  obtain ⟨c₁, _, -, h1⟩ := matrix_linear_eq_lem_3886 D₀ y₀ t₀ C n
  obtain ⟨⟨c₂, h2⟩, c₃, h3⟩ := core_arithmetic_eq_lem_10090 n, card_le_of_mvpoly_poly_lem_20 n
  obtain ⟨c, hc⟩ : PolynomialRingsNs1260 fun W => (W + (W ^ c₁ + (W + W ^ c₁) ^ c₂)) ^ c₃ := by pb
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y B L => ?_⟩
  obtain ⟨S, s1, s2⟩ := h3 D X hn s b.2.2.2.2.1 Γ Y ((X + B + 2) ^ c₁ + (X + (X + B + 2) ^ c₁ + 2) ^ c₂) L
  have p : (X + B + 2) ^ c₁ ≤ (X + Y + B + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) _
  have p' := Nat.pow_le_pow_left (show X + (X + B + 2) ^ c₁ + 2 ≤ X + Y + B + 2 + (X + Y + B + 2) ^ c₁ by omega) c₂
  refine ⟨S.image (·.1), Finset.card_image_le.trans (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))),
    fun i l m => ?_⟩
  obtain ⟨-, mvpolyPolyDef_720, -, k⟩ := h1 D ι X t s hn b E
  obtain ⟨-, -, linear_recurrence_eq_lem_486, -, k⟩ := k i
  obtain ⟨core_arithmetic_le_lem_4728, -, core_arithmetic_le_lem_2850⟩ := k B l m
  have x : ∃ x, x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) := m.elim fun α a => ⟨coreArithmeticDef_224 α (coreArithmeticDef_224 ι y₀), a.1.1.2.2.2 _ mvpolyPolyDef_720.1, by
    change coreArithmeticDef_224 _ _ = _
    rw [← matrix_linear_eq_of_matrix_lem_776 l, a.2, matrix_linear_eq_of_matrix_lem_776, linear_recurrence_eq_lem_486]⟩
  obtain ⟨y₁, core_arithmetic_le_lem_1694, y2, -⟩ := h2 D X hn s b.2.2.2.2.1 _ l _ core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 x.choose_spec
  obtain ⟨γ, g, q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, -⟩ := s2 l y₁ core_arithmetic_le_lem_4728 (matrix_linear_eq_lem_4126 core_arithmetic_le_lem_2850 (by omega)) core_arithmetic_le_lem_1694.2 (matrix_linear_le_lem_1340 y2 (by omega))
  exact ⟨x, ⟨γ, g, Finset.mem_image.2 ⟨q, witt_subspace_eq_lem_336, by rw [← core_arithmetic_exists_lem_182, mul_assoc, (matrix_linear_mem_lem_2120 γ).1, mul_one]⟩⟩,
    fun γ g => matrix_linear_eq_lem_13144 gp sum_eq_lem_2258 s (L.1 g) m⟩
theorem core_arithmetic_eq_lem_5260 (cn : IsDiffAbsExistsPred) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : y ∈ D.X) (e : g (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * f y) :
    norm_integral_eq_of_measurable_lem D k g (arithmeticAction γ y) = norm_integral_eq_of_measurable_lem D k f y := by
  rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, e, ← (schemesCurvesDef_654 cn (polynomial_rings_eq_lem_90 h) m).2.2, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    norm_mul, norm_pow]
  ring
theorem complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (D : PolynomialRingsNs280) : D.IsMvpolyPolyEqZeroPred22 D.X := (Set.sep_eq_self_iff_mem_true.2 fun _ _ => matrix_linear_mem_lem_2534 : D.submoduleAbsDef ⊤ D.y₀ = D.X) ▸
  (core_arithmetic_le_lem_6338 D ⊤ _ ⟨mvpoly_poly_coeff_le_lem_62, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩).2.2.2.2.2.2.2.1
theorem matrix_linear_exists_lem_866 (s : IsPolynomialRingsNeZeroPred D) : ∃ e, deriv_eq_zero_lem D = e + 1 := Nat.exists_eq_succ_of_ne_zero fun z => s.1 (matrix_linear_eq_zero_lem_210 D.mem (by
  have := finrank_eq_lem_152 (D := D) (U := ⊤) ⟨mvpoly_poly_coeff_le_lem_62, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩
  rw [PolynomialRingsNs280.finrankDef_12, (eq_top_iff.2 fun _ _ => matrix_linear_mem_lem_2534 : matrixLinearDef_666 ⊤ = ⊤), top_inf_eq, show Module.finrank ℝ (D.pp D.y₀) / 2 = 0 from z] at this
  exact toLin'.map_eq_zero_iff.1 (LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 this))))
theorem finrank_submodule_le_lem_8 : deriv_eq_zero_lem D ≤ D.n := (Nat.div_le_self _ _).trans (rank_le_width _)
theorem artin_galois_eq_of_mvpoly_poly_lem_376 {κ A : Type} (s : A → κ → ℂ) (P : MvPolynomial κ ℂ) (y : A) : aeval (fun i y => s y i) P y = eval (s y) P :=
  comp_aeval_apply _ (Pi.evalAlgHom ℂ (fun _ => ℂ) y) P
theorem matrix_linear_mem_of_coeff_lem {κ A : Type} (S : Subalgebra ℂ (A → ℂ)) {s : A → κ → ℂ} (h : ∀ i, (s · i) ∈ S) (P : MvPolynomial κ ℂ) :
    (fun y => eval (s y) P) ∈ S := funext (artin_galois_eq_of_mvpoly_poly_lem_376 s P) ▸ eval₂_mem (fun _ _ => S.algebraMap_mem _) h

variable (D Γ)
def tensor_liouville_le_lem_2 : (IsPolynomialRingsEqPred490 D.n ℝ → ℂ) →ₐ[ℂ] (D.X → ℂ) := Pi.algHom ℂ _ fun y => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1
def coreArithmeticDef_1030 : Subalgebra ℂ (D.X → ℂ) := (CoreArithmeticNs3660 D).map (tensor_liouville_le_lem_2 D)
def matrixDef_724 (k : ℕ) : Submodule ℂ (coreArithmeticDef_1030 D) where
  carrier := {g | ∀ γ ∈ Γ, ∀ y y' : D.X, y'.1 = arithmeticAction γ y → g.1 y' = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * g.1 y}
  add_mem' a b γ m y y' e := (congrArg₂ (· + ·) (a γ m y y' e) (b γ m y y' e)).trans (mul_add _ _ _).symm
  zero_mem' _ _ _ _ _ := (mul_zero _).symm
  smul_mem' c _ a γ m y y' e := (congrArg (c * ·) (a γ m y y' e)).trans (mul_left_comm _ _ _)
instance : AddCommGroup (matrixDef_724 D Γ k) := (matrixDef_724 D Γ k).addCommGroup
instance : Module.Free ℂ (matrixDef_724 D Γ k) := Module.Free.of_divisionRing ℂ _
variable {D Γ}
def mk (h : CoreArithmeticStepNs2 D Γ 1 k f) : coreArithmeticDef_1030 D := ⟨tensor_liouville_le_lem_2 D f, f, (core_arithmetic_iff_lem_556.1 h).1, rfl⟩
theorem matrix_linear_mem_lem_710 (h : CoreArithmeticStepNs2 D Γ 1 k f) : mk h ∈ matrixDef_724 D Γ k := fun γ m y y' e => (congrArg f e).trans ((core_arithmetic_iff_lem_556.1 h).2 γ m y y.2)
theorem matrix_linear_exists_lem_40 (L : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) {g : coreArithmeticDef_1030 D} (h : g ∈ matrixDef_724 D Γ k) : ∃ (f : _) (s : CoreArithmeticStepNs2 D Γ 1 k f), g = mk s := by
  obtain ⟨_, f, m, rfl⟩ := g
  exact ⟨f, core_arithmetic_iff_lem_556.2 ⟨m, fun γ a y b => h γ a ⟨y, b⟩ ⟨_, polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 (L a)) b⟩ rfl⟩, rfl⟩
theorem matrix_linear_mem_lem_794 {a b : ℕ} {x z : coreArithmeticDef_1030 D} (p : x ∈ matrixDef_724 D Γ a) (q : z ∈ matrixDef_724 D Γ b) : x * z ∈ matrixDef_724 D Γ (a + b) := fun γ m y y' e =>
  (congrArg₂ (· * ·) (p γ m y y' e) (q γ m y y' e)).trans (by rw [pow_add]; exact mul_mul_mul_comm _ _ _ _)
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 (i : D.IsMvpolyPolyEqZeroPred22 D.X) : IsDomain (coreArithmeticDef_1030 D) := by
  haveI : Nonempty D.X := ⟨⟨_, mvpoly_poly_coeff_le_lem_62⟩⟩
  haveI : NoZeroDivisors (coreArithmeticDef_1030 D) := ⟨by
    rintro ⟨_, f, a, rfl⟩ ⟨_, g, b, rfl⟩ h
    exact (i f g a.1 b.1 fun y m => congrFun (congrArg Subtype.val h) ⟨y, m⟩).imp
      (fun z => Subtype.ext (funext fun y => z y y.2)) fun z => Subtype.ext (funext fun y => z y y.2)⟩
  exact NoZeroDivisors.to_isDomain _
theorem finrank_le_of_lin_indep_lem_2 (L : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) {N : ℕ} (h : ∀ j (f : Fin j → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ i, CoreArithmeticStepNs2 D Γ 1 k (f i)) →
    LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ N) : Module.Finite ℂ (matrixDef_724 D Γ k) ∧ Module.finrank ℂ (matrixDef_724 D Γ k) ≤ N := by
  have : Module.rank ℂ (matrixDef_724 D Γ k) ≤ N := rank_le fun s i => by
    choose f p q using fun j => matrix_linear_exists_lem_40 L (s.equivFin.symm j).1.2
    refine h _ f p ?_
    convert (i.comp _ s.equivFin.symm.injective).map' ((coreArithmeticDef_1030 D).val.toLinearMap ∘ₗ (matrixDef_724 D Γ k).subtype)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)) using 1
    exact funext fun j => (congrArg Subtype.val (q j)).symm
  exact ⟨Module.rank_lt_aleph0_iff.1 (this.trans_lt (Cardinal.natCast_lt_aleph0)), Module.finrank_le_of_rank_le this⟩
theorem lin_indep_eq_lem_52 (L : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) {r : ℕ} (b : Module.Basis (Fin r) ℂ (matrixDef_724 D Γ k)) : ∃ z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ,
    Span D D.X (CoreArithmeticStepNs2 D Γ 1 k) z ∧ LinearIndependent ℂ (fun i (y : D.X) => z y i) ∧ ∀ i (y : D.X), z y i = (b i).1.1 y := by
  choose f p q using fun j => matrix_linear_exists_lem_40 L (b j).2
  have e : ∀ i (y : D.X), f i y = (b i).1.1 y := fun i y => (congrFun (congrArg Subtype.val (q i)) y).symm
  refine ⟨fun y i => f i y, ⟨p, fun g m => ⟨b.repr ⟨_, matrix_linear_mem_lem_710 m⟩, fun y a => ?_⟩⟩, ?_, e⟩
  · have := congrArg (fun x : matrixDef_724 D Γ k => x.1.1 ⟨y, a⟩) (b.sum_repr ⟨_, matrix_linear_mem_lem_710 m⟩)
    simp only [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply, ← e] at this
    exact this.symm
  · convert b.linearIndependent.map' ((coreArithmeticDef_1030 D).val.toLinearMap ∘ₗ (matrixDef_724 D Γ k).subtype)
      (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective)) using 1
    exact funext fun j => funext (e j)
def abs_mem_lem_212 (y : D.X) : coreArithmeticDef_1030 D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (coreArithmeticDef_1030 D).val
theorem matrix_linear_eq_lem_12834 {κ : Type} {s : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (h : ∀ i, CoreArithmeticStepNs2 D Γ 1 k (s · i)) (y : D.X) :
    (abs_mem_lem_212 y).toRingHom.comp (aeval fun i => mk (h i)).toRingHom = eval (s y) :=
  RingHom.ext fun P => comp_aeval_apply _ (abs_mem_lem_212 y) P
theorem tac_step_4 {e w Δ : ℕ} {s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (e + 1) → ℂ} (L : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) (polynomial_rings_lt_lem_158 : 0 < w) (h : ∀ i, CoreArithmeticStepNs2 D Γ 1 w (s · i)) (core_arithmetic_le_lem_4728 : CoreArithmeticNs146 D.X s)
    (core_arithmetic_le_lem_2850 : ∀ k f, CoreArithmeticStepNs2 D Γ 1 (w * k) f → Int D.X Set.univ k f s) (d : ∀ k j (f : Fin j → IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ i, CoreArithmeticStepNs2 D Γ 1 k (f i)) →
      LinearIndependent ℂ (fun i (y : D.X) => f i y) → j ≤ Δ * (k + 1) ^ e) : ArtinGaloisNs636 (matrixDef_724 D Γ) (fun i => mk (h i)) w Δ where
  one _ _ _ _ _ := by simp
  mul := matrix_linear_mem_lem_794
  mem := ⟨polynomial_rings_lt_lem_158, fun i => matrix_linear_mem_lem_710 (h i)⟩
  ind j P p z := core_arithmetic_le_lem_4728 j P p fun y m => (RingHom.congr_fun (matrix_linear_eq_lem_12834 h ⟨y, m⟩) P).symm.trans ((congrArg (abs_mem_lem_212 _) z).trans (map_zero _))
  dim k := finrank_le_of_lin_indep_lem_2 L (d k)
  int k g m := by
    obtain ⟨f, q, rfl⟩ := matrix_linear_exists_lem_40 L m
    obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := core_arithmetic_le_lem_2850 k f q
    exact ⟨P, p1, fun m => (p2 m).1, Subtype.ext (funext fun y => (Polynomial.hom_eval₂ P _ (abs_mem_lem_212 y).toRingHom _).trans
      (by rw [matrix_linear_eq_lem_12834]; exact core_arithmetic_ne_zero_lem_70 y y.2))⟩
end PureShimura.MatrixLinearNs1676.MatrixLinearNs2118
