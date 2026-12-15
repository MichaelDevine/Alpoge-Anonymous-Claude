import Proofs.LinearRecurrence.PolynomialRingsNs1828WittSubspaceNs1172

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1828
open Matrix Filter Topology PureShimura.L PureShimura.E.MatrixLinearNs1720 PureShimura.Z.ConvexMeasureSitesNs
open PureShimura.E (CoreArithmeticNs1252 ArtinGaloisNs2082 core_arithmetic_eq_lem_218)
open PureShimura.PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878)
open PureShimura.H (matrix_linear_eq_lem_120)
open PureShimura.W (IsPolynomialRingsNeZeroPred)
variable {n l M N : ℕ} {D : PolynomialRingsNs280} {α β : CoreArithmeticNs1920 D.n ℚ}

theorem matrix_linear_lt_of_matrix_lem_10 {H H' a : CoreArithmeticNs1920 n ℝ} (p : H.PosDef) (i : H * H' = 1) (e : (a * (H' * aᵀ * H)).trace = 0) : a = 0 := by
  obtain ⟨B, rfl⟩ : ∃ B : CoreArithmeticNs1920 n ℝ, H = Bᵀ * B := by
    open scoped MatrixOrder in exact CStarAlgebra.nonneg_iff_eq_star_mul_self.1 p.posSemidef.nonneg
  have core_arithmetic_le_lem_4728 : B * H' * Bᵀ = 1 := mul_eq_one_comm.1 (by rwa [← mul_assoc])
  have core_arithmetic_le_lem_2850 : H' * Bᵀ * B = 1 := by rw [mul_assoc]; exact mul_eq_one_comm.1 i
  have s : H'ᵀ = H' := left_inv_eq_right_inv (a := Bᵀ * B) (by
    rw [← transpose_one, ← i, transpose_mul, transpose_mul, transpose_transpose]) i
  have : B * a * (H' * Bᵀ) = 0 := trace_mul_conjTranspose_self_eq_zero_iff.1 (by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc,
      ← mul_assoc (H' * Bᵀ), ← mul_assoc (H' * Bᵀ), core_arithmetic_le_lem_2850, one_mul, mul_assoc, trace_mul_comm, ← e]
    simp only [mul_assoc])
  rw [← one_mul a, ← mul_one a, ← core_arithmetic_le_lem_2850, mul_assoc _ B, ← mul_assoc a, ← mul_assoc B, ← mul_assoc B, this, zero_mul, mul_zero]
theorem matrix_linear_eq_zero_of_submodule_lem_34 (S : Submonoid (CoreArithmeticNs1920 D.n ℚ)) (i : ∀ α ∈ S, D.MatrixLinearNs62 D α) (s : ∀ x, ad D.L ℚ x ∈ Submodule.span ℚ (S : Set (CoreArithmeticNs1920 D.n ℚ)))
    (m : α ∈ Submodule.span ℚ (S : Set (CoreArithmeticNs1920 D.n ℚ))) (e : ∀ β ∈ S, (α * β).trace = 0) : α = 0 := by
  obtain ⟨A, hA⟩ : ∃ A : Subalgebra ℚ (CoreArithmeticNs1920 D.n ℚ), ∀ a, a ∈ A ↔ a ∈ Submodule.span ℚ (S : Set (CoreArithmeticNs1920 D.n ℚ)) :=
    ⟨Algebra.adjoin ℚ S, fun a => by rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq]⟩
  have k := nonsing_inv_mul _ (det_ne_zero_lem_14 (R := ℚ) D.mem).isUnit
  have m' : (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ * αᵀ * matrix_linear_mem_lem_2370 D.L ℚ ∈ A := by
    clear e
    induction m using Submodule.span_induction with
    | zero => simpa using zero_mem A
    | add a b _ _ p q => simpa only [transpose_add, mul_add, add_mul] using add_mem p q
    | smul c a _ p => simpa only [transpose_smul, mul_smul_comm, smul_mul_assoc] using A.smul_mem p c
    | mem a p =>
      have u : (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ * aᵀ * matrix_linear_mem_lem_2370 D.L ℚ * a = 1 := by rw [mul_assoc _ aᵀ, mul_assoc, core_arithmetic_exists_lem_1358 (i a p), k]
      obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.1 (show Function.Injective (LinearMap.mulLeft ℚ
        (⟨a, (hA a).2 (Submodule.subset_span p)⟩ : A)) from fun x y z => Subtype.ext
          (((isUnit_iff_isUnit_det a).2 (det_mem_lem_28 (i a p))).mul_left_cancel (congrArg Subtype.val z))) 1
      rw [left_inv_eq_right_inv u (congrArg Subtype.val hb)]
      exact b.2
  obtain ⟨A', a1, a2⟩ : ∃ A' : Subalgebra ℝ (CoreArithmeticNs1920 D.n ℝ), (∀ a ∈ A, coeff_deg_sum_mem_lem ℝ a ∈ A') ∧ ∀ b ∈ A', (coeff_deg_sum_mem_lem ℝ α * b).trace = 0 := by
    refine ⟨Algebra.adjoin ℝ (A.toSubmonoid.map (coeff_deg_sum_mem_lem ℝ)), fun a p => Algebra.subset_adjoin ⟨a, p, rfl⟩, fun b p => ?_⟩
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at p
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ (coeff_deg_sum_mem_lem ℝ α)))).2 ?_ p
    rintro _ ⟨a, q, rfl⟩
    have : (α * a).trace = 0 := (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℚ ℚ ∘ₗ LinearMap.mulLeft ℚ α))).2
      e ((hA a).1 q)
    exact (congrArg Matrix.trace (map_mul (coeff_deg_sum_mem_lem ℝ) α a)).symm.trans ((map_sum (Rat.castHom ℝ) _ _).symm.trans
      ((congrArg _ this).trans (map_zero _)))
  have t : matrixDef_210 D.L D.y₀ ∈ A' := add_mem (one_mem _) (A'.smul_mem (pow_mem (show ad D.L ℝ D.y₀ ∈ A' by
    rw [matrix_linear_eq_lem_13338]
    exact (submodule_iff_lem_198 (U := ⊤) (W := A'.toSubmodule.comap (matrixDef_478 D.L ℝ))).2 (fun x _ => show matrixDef_478 D.L ℝ (matrix_linear_prop_of_prime_lem_26 x) ∈ A' by
      rw [← matrix_linear_eq_lem_13338, matrix_eq_lem_2154]; exact a1 _ ((hA _).2 (s x))) matrix_linear_mem_lem_2534) 2) 2)
  have e1 := a2 _ (mul_mem (mul_mem t (a1 _ m')) t)
  have linear_recurrence_eq_lem_486 := congrArg (coeff_deg_sum_mem_lem ℝ) (mul_eq_one_comm.1 k)
  rw [map_mul, map_mul, ideal_matrix_prime_exists_lem] at e1
  rw [map_mul, map_one, ideal_matrix_prime_exists_lem] at linear_recurrence_eq_lem_486
  refine Matrix.map_injective (f := Rat.castHom ℝ) Rat.cast_injective ((matrix_linear_lt_of_matrix_lem_10 (H := -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L D.y₀))
    (H' := -(matrixDef_210 D.L D.y₀ * coeff_deg_sum_mem_lem ℝ (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹)) (a := coeff_deg_sum_mem_lem ℝ α) D.mem.2 (by
      rw [neg_mul_neg, mul_assoc, ← mul_assoc (matrixDef_210 D.L D.y₀), matrix_linear_eq_lem_4560 D.mem.1, one_mul, linear_recurrence_eq_lem_486]) ?_).trans (map_zero (coeff_deg_sum_mem_lem ℝ)).symm)
  rw [neg_mul, neg_mul_neg, ← e1]
  simp only [mul_assoc]
  rfl

variable [Fact l.Prime]
theorem det_card_eq_lem_14 (h : α ∈ CoreArithmeticNs1252 D l M) : D.MatrixLinearNs62 D α := det_card_eq_lem_12 h.2.1.choose_spec.2.1.isUnit h.1.1 h.1.2
theorem matrix_linear_eq_lem_7206 (h : α ∈ CoreArithmeticNs1252 D l M) (h' : β ∈ CoreArithmeticNs1252 D l M) : α * β ∈ CoreArithmeticNs1252 D l M := by
  obtain ⟨γ, m, e⟩ := (subsetEqualIndicator l D M).mul_mem ⟨α, h, rfl⟩ ⟨β, h', rfl⟩
  rwa [show α * β = γ from Matrix.map_injective (f := Rat.castHom ℚ_[l]) Rat.cast_injective ((map_mul (coeff_deg_sum_mem_lem ℚ_[l]) α β).trans e)]
theorem prime_mem_lem (h : α ∈ CoreArithmeticNs1252 D l M) : ArtinGaloisNs846 (PolynomialRingsNs1146 l) α := let ⟨_, _, _, _, a, _⟩ := (core_arithmetic_iff_lem_988 (Fact.out : l.Prime).pos).1 h; a
theorem core_arithmetic_ne_zero_lem_188 (h : α ∈ CoreArithmeticNs1252 D l M) : α⁻¹ ∈ CoreArithmeticNs1252 D l M := by
  obtain ⟨-, α', B, i, a, a', b, e⟩ := (core_arithmetic_iff_lem_988 (Fact.out : l.Prime).pos).1 h
  obtain rfl := inv_eq_right_inv i
  refine (core_arithmetic_iff_lem_988 (Fact.out : l.Prime).pos).2 ⟨(det_eq_lem_346 (det_card_eq_lem_14 h)).2.2, α, -(B * α⁻¹), mul_eq_one_comm.1 i, a', a,
    fun p q => neg_mem (b.mul a' p q), ?_⟩
  generalize α⁻¹ = α' at i
  rw [e, add_mul, one_mul, smul_mul_assoc] at i
  rw [smul_neg, ← i, add_neg_cancel_right]
theorem matrix_coprime_norm_exists_lem {A : CoreArithmeticNs1920 n ℚ} (h : ArtinGaloisNs846 (PolynomialRingsNs1146 l) A) {c : ℚ} (m : c ∈ PolynomialRingsNs1146 l) (d : ‖(c : ℚ_[l])‖ * ‖coeff_deg_sum_mem_lem ℚ_[l] A‖ ≤ 1) : ∃ B, matrixMatrixDef_106 B = c • A := by
  choose B hB using fun i j => matrix_linear_eq_of_norm_lem_16 (mul_mem m (h i j)) (by
    rw [Rat.cast_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left ((norm_le_lem_1184 (norm_nonneg _)).1 le_rfl i j) (norm_nonneg _)).trans d)
  exact ⟨of B, Matrix.ext fun i j => (hB i j).symm⟩
theorem norm_le_lem_978 (c : M.Coprime l) (h : α ∈ CoreArithmeticNs1252 D l M) {j : ℕ} (d : ‖coeff_deg_sum_mem_lem ℚ_[l] α - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ j) :
    ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ j), submoduleDef_162 γ = α := by
  obtain ⟨-, -, B, -, -, -, b, e⟩ := (core_arithmetic_iff_lem_988 (Fact.out : l.Prime).pos).1 h
  have q0 : (l : ℚ) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  rw [e, map_add, map_one, add_sub_cancel_left, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
    Padic.norm_natCast_eq_one_iff.2 c.symm, one_mul] at d
  obtain ⟨S, hS⟩ := matrix_coprime_norm_exists_lem b (c := ((l : ℚ) ^ j)⁻¹) ⟨j, 1, by rw [mul_inv_cancel₀ q0, Int.cast_one]⟩ (by
    rw [Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, norm_inv, norm_pow]; exact (inv_mul_le_one₀ (pow_pos abelianHeightsDef_526 j)).2 d)
  exact artin_galois_le_lem_2804 (det_card_eq_lem_14 h) ⟨S, hS⟩ (by
    rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_mul, Nat.cast_pow, mul_smul, smul_inv_smul₀ q0]; exact e)
theorem matrix_linear_eq_of_norm_lem_28 {A : Set (CoreArithmeticNs1920 D.n ℚ)} {R : ℝ} (h : ∀ α ∈ A, α ∈ CoreArithmeticNs1252 D l M ∧ ‖coeff_deg_sum_mem_lem ℚ_[l] α‖ ≤ R) : ConvexMeasureCalculusNs (l := l) A := by
  obtain ⟨j, a, b⟩ := ((matrixLinearDef_60 (l := l) R one_pos).and (matrixLinearDef_60 (l := l) (‖coeff_deg_sum_mem_lem ℚ_[l] (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹‖ * R * ‖coeff_deg_sum_mem_lem ℚ_[l] (matrix_linear_mem_lem_2370 D.L ℚ)‖)
    one_pos)).exists
  refine ⟨j, fun α m => ?_⟩
  obtain ⟨u, r⟩ := h α m
  have k : ∀ {A : CoreArithmeticNs1920 D.n ℚ} {R : ℝ}, ArtinGaloisNs846 (PolynomialRingsNs1146 l) A → ‖coeff_deg_sum_mem_lem ℚ_[l] A‖ ≤ R → ‖(l : ℚ_[l])‖ ^ j * R < 1 →
      ∃ B, matrixMatrixDef_106 B = ((l ^ j : ℕ) : ℚ) • A := fun p q s => matrix_coprime_norm_exists_lem p (natCast_mem _ _) (by
    rw [Rat.cast_natCast, Nat.cast_pow, norm_pow]; exact (mul_le_mul_of_nonneg_left q (by positivity)).trans s.le)
  obtain ⟨B, hB⟩ := k (prime_mem_lem u) r a
  obtain ⟨B', hB'⟩ := k (prime_mem_lem (core_arithmetic_ne_zero_lem_188 u)) (by
    rw [inv_eq_left_inv (A := α) (B := (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ * αᵀ * matrix_linear_mem_lem_2370 D.L ℚ) (by
      rw [mul_assoc _ αᵀ, mul_assoc, core_arithmetic_exists_lem_1358 (det_card_eq_lem_14 u), nonsing_inv_mul _ (det_ne_zero_lem_14 D.mem).isUnit]), map_mul, map_mul]
    have MatrixLinearNs1918 := (norm_nonneg _).trans r
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_le_lem_1184 MatrixLinearNs1918).2 fun i j => (norm_le_lem_1184 MatrixLinearNs1918).1 r j i) (norm_nonneg _))) (norm_nonneg _))) b
  exact ⟨pow_pos (Fact.out : l.Prime).pos j, (det_mem_lem_28 (det_card_eq_lem_14 u)).ne_zero, B, B', hB, hB'⟩

theorem matrix_linear_prop_of_coprime_lem_2 (IsMvpolyPolyCardExistsPred10 : MatrixLinearNs826.MatrixLinearNs2868.IsTensorLiouvilleExistsPred64) (ta : IsPrimeCoprimeExistsPred2) (bu : SubmoduleMatrixNormStruct) (id : CardStruct106) (s : IsPolynomialRingsNeZeroPred D) (M0 : 0 < M) (c : M.Coprime l) {j : ℕ}
    (LinearRecurrenceNs110 : 3 ∣ M * l ^ j) {𝒲} (cl : MatrixLinearNs806.ConvexMeasureGenNs D (M * l ^ j) 𝒲) (ne : 𝒲.Nonempty) (prop_fld_2348 : 𝒲 ≠ D.X) :
    ConvexMeasureCalculusNs (l := l) {α ∈ CoreArithmeticNs1252 D l M | matrix_linear_eq_lem_120 D α '' 𝒲 ⊆ 𝒲} := by
  have p0 := (Fact.out : l.Prime).pos
  have MatrixLinearNs996 : 0 < M * l ^ j := by positivity
  have lv : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 (M * l ^ j), submoduleDef_162 γ ∈ CoreArithmeticNs1252 D l M ∧ matrix_linear_eq_lem_120 D (submoduleDef_162 γ) '' 𝒲 ⊆ 𝒲 := fun γ g =>
    ⟨matrix_linear_mem_lem_1630 p0 (MatrixLinearNs806.core_arithmetic_le_lem_6248 (dvd_mul_right _ _) g), Set.image_subset_iff.2 fun y m => cl.2.le ⟨γ, g, y, m, core_arithmetic_mem_lem_614 γ y⟩⟩
  obtain ⟨S, hS⟩ : ∃ S : Submonoid (CoreArithmeticNs1920 D.n ℚ), ∀ α, α ∈ S ↔ α ∈ CoreArithmeticNs1252 D l M ∧ matrix_linear_eq_lem_120 D α '' 𝒲 ⊆ 𝒲 :=
    ⟨⟨⟨{α ∈ CoreArithmeticNs1252 D l M | matrix_linear_eq_lem_120 D α '' 𝒲 ⊆ 𝒲}, fun a b => ⟨matrix_linear_eq_lem_7206 a.1 b.1, Set.image_subset_iff.2 fun y m =>
      a.2 ⟨_, b.2 ⟨y, m, rfl⟩, (submodule_eq_lem_418 _ _ y).symm⟩⟩⟩, Set.mem_of_eq_of_mem matrix_eq_lem_1670.symm (lv 1 (one_mem _))⟩, fun _ => Iff.rfl⟩
  have sp := submodule_abs_exists_lem_76 IsMvpolyPolyCardExistsPred10 (core_arithmetic_le_lem_4224 s) MatrixLinearNs996 LinearRecurrenceNs110
  obtain ⟨R, hR⟩ := bu ℚ_[l] D.n (S.map (coeff_deg_sum_mem_lem ℚ_[l])) (fun a m e => Matrix.ext fun p q =>
      (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun₂ (matrix_linear_eq_zero_of_submodule_lem_34 S (fun α m => det_card_eq_lem_14 ((hS α).1 m).1) (fun x =>
        Submodule.span_le.2 (by
          rintro _ ⟨γ, g, rfl⟩
          exact sub_mem (Submodule.subset_span ((hS _).2 (lv γ g))) (Submodule.subset_span (one_mem S))) (sp x)) (α := a.map φ) (by
        clear e
        induction m using Submodule.span_induction generalizing φ with
        | zero => exact Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => map_zero φ) (zero_mem _)
        | add a b _ _ u v => exact Set.mem_of_eq_of_mem (Matrix.ext fun _ _ => map_add φ _ _) (add_mem (u φ) (v φ))
        | smul c a _ u => exact u (φ ∘ₗ LinearMap.mulLeft ℚ c)
        | mem a u =>
          obtain ⟨α, u, rfl⟩ := u
          exact Set.mem_of_eq_of_mem (Matrix.ext fun p q => (congrArg φ (Rat.smul_one_eq_cast ℚ_[l] _).symm).trans
            ((map_smul φ _ _).trans (mul_comm _ _))) (Submodule.smul_mem _ (φ 1) (Submodule.subset_span u))) fun β m => by
        refine Eq.trans ?_ ((congrArg φ (e _ ⟨β, m, rfl⟩)).trans (map_zero φ))
        simp only [Matrix.trace, diag, mul_apply, map_sum]
        exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => (mul_comm _ _).trans ((map_smul φ _ _).symm.trans
          (congrArg φ ((Rat.smul_def _ _).trans (mul_comm _ _))))) p q) (by
    rintro _ ⟨α, m, rfl⟩
    obtain ⟨C, hC, C0⟩ : ∃ C : Submonoid (CoreArithmeticNs1920 D.n ℚ_[l]), (∀ g, g ∈ C ↔ ∀ ε > 0, ∃ α ∈ S, ‖coeff_deg_sum_mem_lem ℚ_[l] α - g‖ < ε) ∧
        coeff_deg_sum_mem_lem ℚ_[l] α ∈ C := ⟨(S.map (coeff_deg_sum_mem_lem ℚ_[l])).topologicalClosure, fun g => Metric.mem_closure_iff.trans (forall₂_congr fun ε e =>
      ⟨fun ⟨_, ⟨α, m, e1⟩, d⟩ => ⟨α, m, by rwa [dist_comm, dist_eq_norm, ← e1] at d⟩,
        fun ⟨α, m, d⟩ => ⟨_, ⟨α, m, rfl⟩, by rwa [dist_comm, dist_eq_norm]⟩⟩), subset_closure ⟨α, m, rfl⟩⟩
    obtain ⟨ε, e, e1, matrix_linear_lt_lem_188⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, MatrixLinearNs2814 D.L g → ‖g - 1‖ < ε → g ∈ C := by
      obtain ⟨ε, e, H⟩ := E.MatrixLinearNs1604.val_lt_lem_294 D l _ (MatrixLinearNs806.core_arithmetic_le_lem_6248 LinearRecurrenceNs110) sp
      refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 fun ε' e' => ?_⟩
      obtain ⟨g', i, -⟩ := core_arithmetic_prop_lem_1014 (d.trans_le (min_le_right _ _))
      obtain ⟨γ, m, d'⟩ := H g ⟨IsUnit.of_mul_eq_one _ i, a⟩ ((matrix_norm_iff_lem e).1 (d.trans_le (min_le_left _ _))) ε' e'
      exact ⟨_, (hS _).2 (lv γ m), (matrix_norm_iff_lem e').2 d'⟩
    have h_step_hyp_36074 : ∀ g, Lie.MatrixLinearNs34 D.L g → ArtinGaloisNs2082 ε g 1 → g ∈ C ∧ ∃ g' ∈ C, g * g' = 1 ∧ ‖g'‖ ≤ 1 := fun g a d => by
      replace d := (matrix_norm_iff_lem e).2 d
      obtain ⟨g', i, -, n'⟩ := core_arithmetic_prop_lem_1014 (d.trans_le e1)
      refine ⟨matrix_linear_lt_lem_188 g a.2 d, g', matrix_linear_lt_lem_188 g' (MatrixLinearNs2814.core_arithmetic_eq_lem_90 a.2 i) ?_, i, n'⟩
      rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
      exact (norm_sum_eq_lem_28 n' _).trans_lt d
    have h_step_hyp_27438 := det_card_eq_lem_14 ((hS α).1 m).1
    obtain ⟨E, h, σ, k, k', R, PolynomialRingsNs1206, t, h_eq_hyp_8204, fx, abelian_heights_le_lem_112, integrable_deriv_eq_of_cont_lem, cm, eq, hR⟩ := matrix_linear_exists_lem_22 D.mem (g := coeff_deg_sum_mem_lem ℚ_[l] α) (g' := coeff_deg_sum_mem_lem ℚ_[l] α⁻¹)
      (matrix_eq_lem_1494 _ h_step_hyp_27438.2.2.1) (by rw [← map_mul, mul_nonsing_inv _ (det_mem_lem_28 h_step_hyp_27438), map_one])
    obtain ⟨ν, h_lt_hyp_206, h_step_hyp_8370⟩ := ncard_abs_eventually_lem (isCompact_closedBall (0 : CoreArithmeticNs1920 D.n ℚ_[l]) R) integrable_deriv_eq_of_cont_lem fun m =>
      ⟨mem_closedBall_zero_iff.2 (hR m).1, mem_closedBall_zero_iff.2 (hR m).2⟩
    obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.1 h_step_hyp_8370 ε e).exists
    have val_fld_3136 := h_lt_hyp_206 i
    generalize ν i = ν at hi val_fld_3136
    have m1 : σ ^ ν ∈ C := by
      have := C.mul_mem (C.pow_mem (C.pow_mem C0 E) ν) (matrix_linear_lt_lem_188 _ (abs_eq_lem_54 abelian_heights_le_lem_112 ν) (by rwa [dist_eq_norm] at hi))
      rwa [eq, cm.mul_pow, mul_assoc, pow_mul_pow_eq_one ν (mul_eq_one_comm.1 integrable_deriv_eq_of_cont_lem), mul_one] at this
    obtain ⟨a, sq, ha⟩ := matrixDef_8 (K := ℚ_[l]) D.mem h
    obtain ⟨τ, h_mem_hyp_4218, J, v, w, ConvexMeasureNs1902, el, IsIntegralExistsPred, matrix_linear_iff_lem_906, val_iff_lem_160, abs_lt_lem_58, e2, mvpolyPolyDef_574⟩ := ta D l M (σ ^ ν) a M0 c ⟨h_eq_hyp_8204.1.pow ν, abs_eq_lem_54 h_eq_hyp_8204.2 ν⟩ sq
      (fun b hb => ⟨by
        obtain ⟨r, hr⟩ := (ha b hb).1
        clear hi val_fld_3136 m1
        induction ν with
        | zero => rw [pow_zero, one_mulVec]
        | succ ν ih => rw [pow_succ, ← mulVec_mulVec, fx b (matrix_linear_mem_lem_1260 t r hr), ih], (ha b hb).2⟩) ε e
    obtain ⟨matrix_linear_exists_of_finrank_matrix_lem, v', h_step_hyp_63414, core_arithmetic_iff_lem_206, -⟩ := h_step_hyp_36074 v IsIntegralExistsPred val_iff_lem_160
    obtain ⟨submodule_eq_lem_196, w', -, IsSumEqZeroPred24, normSumDef_16⟩ := h_step_hyp_36074 w matrix_linear_iff_lem_906 abs_lt_lem_58
    have matrix_linear_eq_lem_9940 : coeff_deg_sum_mem_lem ℚ_[l] τ = v * ((σ ^ ν) ^ J * w) * v' := by rw [← mul_assoc v, ← e2, mul_assoc, core_arithmetic_iff_lem_206, mul_one]; rfl
    have q0 : 0 < ‖coeff_deg_sum_mem_lem ℚ_[l] τ⁻¹‖ + 1 := by positivity
    obtain ⟨β, coreArithmeticDef_504, d⟩ := (hC _).1 (matrix_linear_eq_lem_9940 ▸ C.mul_mem (C.mul_mem matrix_linear_exists_of_finrank_matrix_lem (C.mul_mem (C.pow_mem m1 J) submodule_eq_lem_196)) h_step_hyp_63414 : coeff_deg_sum_mem_lem ℚ_[l] τ ∈ C) _
      (div_pos (pow_pos (abelianHeightsDef_526 (l := l)) j) q0)
    have core_arithmetic_eq_lem_17470 := det_mem_lem_28 (det_card_eq_lem_14 h_mem_hyp_4218)
    obtain ⟨γ, g, matrix_linear_eq_lem_662⟩ := norm_le_lem_978 c (matrix_linear_eq_lem_7206 ((hS β).1 coreArithmeticDef_504).1 (core_arithmetic_ne_zero_lem_188 h_mem_hyp_4218)) (j := j) (by
      rw [show coeff_deg_sum_mem_lem ℚ_[l] (β * τ⁻¹) - 1 = (coeff_deg_sum_mem_lem ℚ_[l] β - coeff_deg_sum_mem_lem ℚ_[l] τ) * coeff_deg_sum_mem_lem ℚ_[l] τ⁻¹ by
        rw [sub_mul, ← map_mul, ← map_mul, mul_nonsing_inv _ core_arithmetic_eq_lem_17470, map_one]]
      exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans
        ((le_div_iff₀ q0).1 d.le)))
    obtain ⟨r, submodule_mem_lem_106, hr⟩ := isOfFinOrder_iff_pow_eq_one.1 (by_contra fun o => prop_fld_2348 (id D _ 𝒲 τ s MatrixLinearNs996 LinearRecurrenceNs110 cl ne (det_card_eq_lem_14 h_mem_hyp_4218) el o
      (Set.image_subset_iff.2 fun y u => cl.2.le ⟨γ⁻¹, inv_mem g, _, ((hS β).1 coreArithmeticDef_504).2 ⟨y, u, rfl⟩, by
        rw [← nonsing_inv_mul_cancel_right τ β core_arithmetic_eq_lem_17470, ← matrix_linear_eq_lem_662, submodule_eq_lem_418, core_arithmetic_mem_lem_614, MatrixLinearNs806.matrix_linear_eq_lem_4446]; rfl⟩)))
    have matrix_linear_eq_lem_8308 : ((σ ^ ν) ^ J) ^ r = w' ^ r := by
      have := congrArg (fun x => v' * coeff_deg_sum_mem_lem ℚ_[l] x * v) hr
      simp only [map_pow, map_one, matrix_linear_eq_lem_9940, core_arithmetic_eq_lem_21700 core_arithmetic_iff_lem_206 (mul_eq_one_comm.1 core_arithmetic_iff_lem_206), (Commute.pow_left mvpolyPolyDef_574 J).mul_pow] at this
      rw [mul_one, mul_assoc, mul_assoc _ v', mul_eq_one_comm.1 core_arithmetic_iff_lem_206, mul_one, ← mul_assoc, mul_eq_one_comm.1 core_arithmetic_iff_lem_206, one_mul] at this
      exact left_inv_eq_right_inv this (pow_mul_pow_eq_one r IsSumEqZeroPred24)
    refine prod_eq_of_matrix_lem_2 (e := E * (ν * J * r)) (by positivity) (R := R) fun m => ?_
    rw [pow_mul, eq, cm.mul_pow, (cm.pow_pow _ _).mul_pow, pow_mul σ, pow_mul σ, matrix_linear_eq_lem_8308, ← pow_mul, ← pow_mul]
    refine (matrixLinearDef_216 ?_ _).trans (hR _).2
    induction r * m with
    | zero => exact polynomial_rings_le_lem_8
    | succ r ih => rw [pow_succ]; exact (norm_sum_eq_lem_28 normSumDef_16 _).trans ih)
  exact matrix_linear_eq_of_norm_lem_28 (R := max R 0) fun α m => ⟨m.1, (norm_le_lem_1184 (le_max_right _ _)).2 fun p q =>
    (hR _ ⟨α, (hS α).2 m, rfl⟩ p q).trans (le_max_left _ _)⟩
omit [Fact l.Prime] in
theorem matrix_linear_eq_lem_5884 (IsMvpolyPolyCardExistsPred10 : MatrixLinearNs826.MatrixLinearNs2868.IsTensorLiouvilleExistsPred64) (ta : IsPrimeCoprimeExistsPred2) (bu : SubmoduleMatrixNormStruct) (id : CardStruct106) : IsLinearRecurrenceNePred := fun D l _ M ε s LinearRecurrenceNs110 c d _ j 𝒲 cl ne prop_fld_2348 =>
  (matrix_linear_prop_of_coprime_lem_2 IsMvpolyPolyCardExistsPred10 ta bu id s (by omega) c (d.trans (mul_dvd_mul_left M (dvd_pow_self l j.succ_ne_zero))) cl ne prop_fld_2348).imp
    fun _ h α m => h α ⟨m.1.1, m.2⟩

end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1828
