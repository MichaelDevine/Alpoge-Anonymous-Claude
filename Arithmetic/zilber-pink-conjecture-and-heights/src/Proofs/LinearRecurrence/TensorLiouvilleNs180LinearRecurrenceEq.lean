import Mathlib
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82
import Proofs.MatrixLinear.LTMatrixLinear828
import Proofs.MatrixLinear.LTMatrixLinearEq
import Proofs.ArtinGalois.ArtinGaloisNs2414Gen
import Proofs.ArtinGalois.TensorLiouvilleNs180CoeffSumMem
import Proofs.MatrixLinear.TensorLiouvilleNs180SumEq1158

set_option autoImplicit false
noncomputable section
namespace PureShimura.TensorLiouvilleNs180
open Matrix Polynomial

section h_step_hyp_20864
variable {n : ℕ}

theorem linear_recurrence_eq_lem_40 {M : CoreArithmeticNs1920 n ℂ} {w : Fin n → ℂ} {μ : ℂ} (h : M *ᵥ w = μ • w) (P : ℂ[X]) :
    aeval M P *ᵥ w = aeval μ P • w := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Matrix.add_mulVec, hp, hq, add_smul]
  | monomial k c =>
    have hk : M ^ k *ᵥ w = μ ^ k • w := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, pow_succ', mul_smul]
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hk, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_assoc]

theorem linear_recurrence_eq_lem_322 (L : MatrixMatrixSumStruct n) {z u v : Fin n → ℂ} {l m : ℂ} (hu : ad L ℂ z *ᵥ u = l • u)
    (core_arithmetic_eq_lem_15176 : ad L ℂ z *ᵥ v = m • v) : ad L ℂ z *ᵥ (ad L ℂ u *ᵥ v) = (l + m) • (ad L ℂ u *ᵥ v) := by
  rw [PureShimura.L.matrix_linear_eq_lem_128, hu, core_arithmetic_eq_lem_15176, PureShimura.L.matrix_linear_eq_zero_lem_1314, Matrix.smul_mulVec, Matrix.mulVec_smul, add_smul]

theorem linear_recurrence_eq_lem_764 (σ : ℂ ≃+* ℂ) (M : CoreArithmeticNs1920 n ℚ) (z : Fin n → ℂ) :
    σ ∘ (M.map (algebraMap ℚ ℂ) *ᵥ z) = M.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ z) := by
  funext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem linear_recurrence_mem_lem_120 (M : CoreArithmeticNs1920 n ℚ) {μ : ℂ} {z : Fin n → ℂ} (hz : z ≠ 0) (h : M.map (algebraMap ℚ ℂ) *ᵥ z = μ • z) :
    μ ∈ IsMvpolyPolyCoeffNeZeroPred M := by
  have m0 := minpoly.ne_zero (det_separable_ne_zero_lem M)
  have e1 := matrix_linear_eq_lem_1166 h (minpoly ℚ M)
  rw [← matrix_linear_eq_lem_13860, minpoly.aeval, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec] at e1
  exact mem_rootSet.2 ⟨m0, by by_contra coeff_ne_zero_of_val_lem; exact hz ((smul_eq_zero.1 e1.symm).resolve_left coeff_ne_zero_of_val_lem)⟩

theorem linear_recurrence_ne_zero_lem_30 (M : CoreArithmeticNs1920 n ℚ) {μ : ℂ} (hμ : μ ∈ IsMvpolyPolyCoeffNeZeroPred M) : ∃ z : Fin n → ℂ, z ≠ 0 ∧ M.map (algebraMap ℚ ℂ) *ᵥ z = μ • z := by
  have hb' := (mem_rootSet.1 hμ).2
  have hch : eval μ ((M.map (algebraMap ℚ ℂ)).charpoly) = 0 := by
    rw [Matrix.charpoly_map, eval_map_algebraMap]
    obtain ⟨g, hg⟩ := Matrix.minpoly_dvd_charpoly M
    rw [hg, map_mul, hb', zero_mul]
  rw [Matrix.eval_charpoly] at hch
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hch
  refine ⟨v, abs_sum_le_lem_246, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at core_arithmetic_eq_lem_15176
  rw [← core_arithmetic_eq_lem_15176]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem linear_recurrence_ne_zero_lem_8 {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M : CoreArithmeticNs1920 n ℂ} {lam : I → ℂ}
    (hB : ∀ j, M *ᵥ B j = lam j • B j) {μ : ℂ} {z : Fin n → ℂ} (hz : M *ᵥ z = μ • z) :
    ∀ j, B.repr z j ≠ 0 → lam j = μ := by
  have h1 : M *ᵥ z = ∑ k, (B.repr z k * lam k) • B k := by
    conv_lhs => rw [← B.sum_repr z]
    rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hB, smul_smul]
  have h2 : μ • z = ∑ k, (B.repr z k * μ) • B k := by
    conv_lhs => rw [← B.sum_repr z]
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_comm]
  have h3 : ∑ k, (B.repr z k * (lam k - μ)) • B k = 0 := by
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
    rw [← h1, ← h2, hz, sub_self]
  intro j hj
  have := Fintype.linearIndependent_iff.1 B.linearIndependent _ h3 j
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hj)

theorem linear_recurrence_eq_lem_568 {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M : CoreArithmeticNs1920 n ℂ} {lam : I → ℂ}
    (hB : ∀ j, M *ᵥ B j = lam j • B j) {j : I} (hj : ∀ k, lam k = lam j → k = j) {z : Fin n → ℂ}
    (hz : M *ᵥ z = lam j • z) : z = B.repr z j • B j := by
  have hc := linear_recurrence_ne_zero_lem_8 B hB hz
  conv_lhs => rw [← B.sum_repr z]
  rw [Finset.sum_eq_single j]
  · intro k _ hk
    by_cases h : B.repr z k = 0
    · rw [h, zero_smul]
    · exact absurd (hj k (hc k h)) hk
  · simp

theorem linear_recurrence_eq_lem_614 {A : CoreArithmeticNs1920 n ℚ} {P : ℚ[X]} (polynomial_rings_eq_lem_1442 : aeval (0 : ℚ) P = 1) {R : Type} [Field R] [Algebra ℚ R]
    {w : Fin n → R} (hw : A.map (algebraMap ℚ R) *ᵥ w = 0) : (aeval A P).map (algebraMap ℚ R) *ᵥ w = w := by
  rw [matrix_linear_eq_lem_13860, matrix_linear_eq_lem_1166 (μ := (0 : R)) (by rw [hw, zero_smul]) P, ← map_zero (algebraMap ℚ R),
    aeval_algebraMap_apply, polynomial_rings_eq_lem_1442, map_one, one_smul]

theorem linear_recurrence_eq_lem_1016 {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M N : CoreArithmeticNs1920 n ℂ}
    (h : ∀ j, M *ᵥ B j = N *ᵥ B j) : M = N :=
  Matrix.toLin'.injective (B.ext fun j => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

end h_step_hyp_20864

theorem linear_recurrence_eq_lem_346 : IsPolyCoeffNatDegNeZeroPred8 := by
  classical
  intro D 𝔱 x hmax
  obtain ⟨⟨hx, hsub, hxr⟩, prop_fld_860⟩ := hmax
  by_cases hn : D.n = 0
  · haveI : IsEmpty (Fin D.n) := by rw [hn]; exact Fin.isEmpty'
    have schemesCurvesDef_666 : ∀ (R : Type) (u v : Fin D.n → R), u = v := fun _ u v => funext fun i => isEmptyElim i
    have matrix_linear_le_lem_2338 : ∀ (R : Type) (u v : CoreArithmeticNs1920 D.n R), u = v := fun _ u v => Matrix.ext fun i => isEmptyElim i
    refine ⟨1, ⟨⟨⟨fun a => matrix_linear_le_lem_2338 _ _ _, fun y hy => by rwa [schemesCurvesDef_666 ℝ (_ *ᵥ y) y]⟩, by simp, fun a _ => schemesCurvesDef_666 _ _ _⟩,
      fun a _ => by rw [schemesCurvesDef_666 ℚ a 0]; exact 𝔱.zero_mem, ?_, by omega⟩,
      fun δ _ => ⟨0, matrix_linear_le_lem_2338 _ _ _⟩, ⟨0, matrix_linear_le_lem_2338 _ _ _⟩⟩
    exact separable_one.of_dvd (minpoly.dvd ℚ _ (matrix_linear_le_lem_2338 _ _ _))
  have hxp : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hx
  have hab : ∀ t ∈ 𝔱, ∀ u ∈ 𝔱, ad D.L ℚ t *ᵥ u = 0 := fun t ht u hu => (prop_fld_860 u).1 hu t ht
  have ty : ∀ t ∈ 𝔱, ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 t) *ᵥ x = 0 := fun t u => PureShimura.L.matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (fun y v => by
    rw [PureShimura.L.matrix_linear_eq_lem_6016, hab t u y v]; exact funext fun _ => Rat.cast_zero) x hxr
  have sk := fun t u (z : IsPolynomialRingsEqPred490 D.n ℂ) (l : ℂ) =>
    PureShimura.LT.mvpolyPolySumDef_28 (x := z) (l := l) hxp ((PureShimura.L.matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← PureShimura.LT.matrix_linear_eq_lem_13572] at sk
  set H₀ : Submodule ℂ (IsPolynomialRingsEqPred490 D.n ℂ) := Submodule.span ℂ (PureShimura.LT.matrixLinearDef_828 D.n '' (𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℚ))) with h_step_hyp_334
  have hc : ∀ z, z ∈ H₀ ↔ ∀ t ∈ 𝔱, ad D.L ℂ (PureShimura.LT.matrixLinearDef_828 D.n t) *ᵥ z = 0 := fun z =>
    (PureShimura.L.matrix_linear_mem_of_submodule_lem_112 (R := ℂ)).trans ⟨fun k t u => funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1
      fun φ => congrFun ((PureShimura.LT.matrix_linear_eq_lem_13454 (L := D.L) t ▸ PureShimura.L.matrix_linear_eq_lem_12494 φ _ z :).trans ((prop_fld_860 _).1 (k φ) t u)) i,
      fun k φ => (prop_fld_860 _).2 fun t u => by
        rw [← PureShimura.L.matrix_linear_eq_lem_12494, ← PureShimura.LT.matrix_linear_eq_lem_13454, k t u]; exact funext fun _ => φ.map_zero⟩
  have matrixLinearDef_1242 : ∀ z, z ∈ H₀ → ∀ u ∈ H₀, ad D.L ℂ u *ᵥ z = 0 := by
    intro z hz u hu
    have k := (hc z).1 hz
    rw [h_step_hyp_334] at hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨t, ht, rfl⟩ := hu; exact k t ht
    | zero => rw [PureShimura.L.sum_eq_zero_lem_176, Matrix.zero_mulVec]
    | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [PureShimura.L.matrix_linear_eq_lem_7480, Matrix.add_mulVec, hu, core_arithmetic_eq_lem_15176, add_zero]
    | smul c u _ hu => rw [PureShimura.L.matrix_linear_eq_zero_lem_1314, Matrix.smul_mulVec, hu, smul_zero]
  have h_mem_hyp_542 : ∀ u ∈ H₀, ∀ v ∈ H₀, ad D.L ℂ u *ᵥ v = 0 := fun u hu v core_arithmetic_eq_lem_15176 => matrixLinearDef_1242 v core_arithmetic_eq_lem_15176 u hu
  have ha' : ∀ y, (∀ u ∈ H₀, ad D.L ℂ u *ᵥ (ad D.L ℂ u *ᵥ y) = 0) → y ∈ H₀ := fun y k =>
    (hc y).2 fun t u => (sk t u y 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩))
  have hxH : mvpoly_poly_eq_lem_10 x ∈ H₀ := (hc _).2 fun t u => by
    rw [PureShimura.LT.matrix_linear_eq_lem_13572, PureShimura.L.matrix_eq_lem_400, ← PureShimura.L.matrix_linear_eq_of_matrix_lem_1158, ty t u]; exact funext fun _ => Complex.ofReal_zero
  have h_step_hyp_55200 : ∀ v : IsPolynomialRingsEqPred490 D.n ℚ, PureShimura.LT.matrixLinearDef_828 D.n v = 0 → v = 0 := fun v h => funext fun i => by
    have := congrFun h i; simpa [PureShimura.LT.matrixLinearDef_828] using this
  have h_step_hyp_44628 : ∀ δ : CoreArithmeticNs1920 D.n ℚ, (∀ t ∈ 𝔱, δ *ᵥ t = t) → ∀ z ∈ H₀, δ.map (algebraMap ℚ ℂ) *ᵥ z = z := by
    intro δ hδ z hz
    rw [h_step_hyp_334] at hz
    induction hz using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨t, ht, rfl⟩ := hu
      calc _ = PureShimura.LT.matrixLinearDef_828 D.n (δ *ᵥ t) := funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ t i).symm
        _ = _ := by rw [hδ t ht]
    | zero => rw [Matrix.mulVec_zero]
    | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [Matrix.mulVec_add, hu, core_arithmetic_eq_lem_15176]
    | smul c u _ hu => rw [Matrix.mulVec_smul, hu]
  letI := PureShimura.LT.primeDef_224 D.L ℂ
  letI := PureShimura.LT.la D.L ℂ
  haveI : LieAlgebra.IsKilling ℂ (IsPolynomialRingsEqPred490 D.n ℂ) := PureShimura.LT.matrix_linear_eq_lem_12496 D.L ℂ hxp
  let H : LieSubalgebra ℂ (IsPolynomialRingsEqPred490 D.n ℂ) :=
    { toSubmodule := H₀
      lie_mem' := fun {u v} hu core_arithmetic_eq_lem_15176 => by
        show ad D.L ℂ u *ᵥ v ∈ H₀
        rw [h_mem_hyp_542 u hu v core_arithmetic_eq_lem_15176]; exact H₀.zero_mem }
  haveI : IsLieAbelian H := ⟨fun u v => Subtype.ext (h_mem_hyp_542 _ u.2 _ v.2)⟩
  haveI : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => ha' y fun u k =>
    h_mem_hyp_542 u k _ ((LieSubalgebra.mem_normalizer_iff' H y).1 m u k)) H.le_normalizer⟩
  haveI : IsAddTorsionFree (IsPolynomialRingsEqPred490 D.n ℂ) := .of_isTorsionFree ℂ _
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (LieAlgebra.Basis ι H) :=
    ⟨_, inferInstance, (LieAlgebra.exists_basis_of_base (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  obtain ⟨I, _, B, w, W⟩ := PureShimura.LT.MatrixLinearStruct62 b

  choose α hα using fun k => LinearMap.exists_extend (p := H.toSubmodule) (b.baseSupp k)
  replace hα : ∀ k (h : H), b.baseSupp k h = α k h := fun k h => (LinearMap.congr_fun (hα k) h).symm
  set V : Finset (ι → ℤ) := ((Finset.univ ×ˢ Finset.univ).image (fun p : I × I => w p.1 - w p.2) ∪
    Finset.univ.image w).filter (· ≠ 0) with hV
  let f : (ι → ℤ) → (IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] ℂ) := fun v => ∑ k, ((v k : ℤ) : ℂ) • α k
  let g : (ι → ℤ) → (𝔱 →ₗ[ℚ] ℂ) := fun v => ((f v).restrictScalars ℚ) ∘ₗ (PureShimura.LT.matrixLinearDef_828 D.n) ∘ₗ 𝔱.subtype
  have hfv : ∀ v z, f v z = ∑ k, ((v k : ℤ) : ℂ) * α k z := fun v z => by
    simp [f, LinearMap.sum_apply]
  have hg : ∀ v ∈ V, LinearMap.ker (g v) ≠ ⊤ := by
    intro v core_arithmetic_eq_lem_15176 htop
    have abs_sum_le_lem_246 : v ≠ 0 := (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2
    obtain ⟨h, hh⟩ := PureShimura.LT.matrix_linear_eq_lem_384 b (fun k => ((v k : ℤ) : ℂ))
    have h_mem_hyp_1406 : ∀ z ∈ H₀, f v z = 0 := by
      intro z hz
      rw [h_step_hyp_334] at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨t, ht, rfl⟩ := hz
        exact LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top : (⟨t, ht⟩ : 𝔱) ∈ LinearMap.ker (g v))
      | zero => exact map_zero _
      | add u v' _ _ hu hv' => rw [map_add, hu, hv', add_zero]
      | smul c u _ hu => rw [map_smul, hu, smul_zero]
    have e1 := h_mem_hyp_1406 h.1 h.2
    rw [hfv] at e1
    have e2 : ((∑ k, v k * v k : ℤ) : ℂ) = 0 := by
      rw [← e1]; push_cast; refine Finset.sum_congr rfl fun k _ => ?_; rw [← hα, hh]
    have matrix_linear_eq_lem_9940 : ∑ k, v k * v k = 0 := by exact_mod_cast e2
    apply abs_sum_le_lem_246; funext k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (v k))).1 matrix_linear_eq_lem_9940 k (Finset.mem_univ _)
    simpa using this
  obtain ⟨a', -, ha'⟩ := Set.exists_of_ssubset (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt (K := ℚ) (M := 𝔱)
    (Finset.univ : Finset V) (fun v => LinearMap.ker (g v.1)) (fun v => hg v.1 v.2)
    (by rw [ENat.card_eq_top_of_infinite]; exact ENat.coe_lt_top _))
  have h_step_hyp_15664 : ∀ v ∈ V, f v (PureShimura.LT.matrixLinearDef_828 D.n a'.1) ≠ 0 := fun v core_arithmetic_eq_lem_15176 h0 =>
    ha' (Set.mem_iUnion₂.2 ⟨⟨v, core_arithmetic_eq_lem_15176⟩, Finset.mem_univ _, (LinearMap.mem_ker.2 h0 : a' ∈ LinearMap.ker (g v))⟩)
  set a : IsPolynomialRingsEqPred490 D.n ℚ := a'.1 with h_step_hyp_7092
  have ha : a ∈ 𝔱 := a'.2
  set hA : H := ⟨PureShimura.LT.matrixLinearDef_828 D.n a, Submodule.subset_span ⟨a, ha, rfl⟩⟩ with abelianHeightsDef_168
  set lam : I → ℂ := fun j => ∑ k, ((w j k : ℤ) : ℂ) * b.baseSupp k hA with val_fld_4140
  have h_step_hyp_50790 : ∀ j, lam j = f (w j) (PureShimura.LT.matrixLinearDef_828 D.n a) := fun j => by
    rw [hfv]; exact Finset.sum_congr rfl fun k _ => by rw [hα]
  have h_step_hyp_61926 : ∀ j j', w j ≠ w j' → lam j ≠ lam j' := by
    intro j j' coeff_ne_zero_of_val_lem heq
    have core_arithmetic_eq_lem_15176 : w j - w j' ∈ V := Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, j'), by simp, rfl⟩),
      sub_ne_zero.2 coeff_ne_zero_of_val_lem⟩
    apply h_step_hyp_15664 _ core_arithmetic_eq_lem_15176
    have e : f (w j - w j') (PureShimura.LT.matrixLinearDef_828 D.n a) = lam j - lam j' := by
      rw [h_step_hyp_50790, h_step_hyp_50790, hfv, hfv, hfv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub, sub_mul]
    rw [e, heq, sub_self]
  have hnz : ∀ j, w j ≠ 0 → lam j ≠ 0 := by
    intro j coeff_ne_zero_of_val_lem heq
    have core_arithmetic_eq_lem_15176 : w j ∈ V := Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩), coeff_ne_zero_of_val_lem⟩
    exact h_step_hyp_15664 _ core_arithmetic_eq_lem_15176 (by rw [← h_step_hyp_50790]; exact heq)
  have h_eq_hyp_1532 : ∀ j, ad D.L ℂ (PureShimura.LT.matrixLinearDef_828 D.n a) *ᵥ B j = lam j • B j := fun j => W.norm_le_of_matrix_abs_lem_2 hA j
  have h_step_hyp_34548 : (ad D.L ℚ a).map (algebraMap ℚ ℂ) = ad D.L ℂ (PureShimura.LT.matrixLinearDef_828 D.n a) := (PureShimura.LT.matrix_linear_eq_lem_13454 a).symm
  have h_le_hyp_352 : ∀ j, (ad D.L ℚ a).map (algebraMap ℚ ℂ) *ᵥ B j = lam j • B j := fun j => by rw [h_step_hyp_34548]; exact h_eq_hyp_1532 j
  have hr : ∀ j, lam j ∈ IsMvpolyPolyCoeffNeZeroPred (ad D.L ℚ a) := fun j => linear_recurrence_mem_lem_120 _ (B.ne_zero j) (h_le_hyp_352 j)

  set A := ad D.L ℚ a with h_step_hyp_60346
  have mvpoly_poly_iff_lem_64 := minpoly.ne_zero (det_separable_ne_zero_lem A)
  obtain ⟨P, h_inj_hyp_2, hP⟩ := PureShimura.MatrixLinearNs806.ArtinGaloisNs2414.polynomial_rings_prop_of_mvpoly_poly_lem_412 (minpoly ℚ A) mvpoly_poly_iff_lem_64
  set δ₀ := aeval A P with hδ₀
  have h_step_hyp_60002 : δ₀.map (algebraMap ℚ ℂ) = aeval (A.map (algebraMap ℚ ℂ)) P := matrix_linear_eq_lem_13860 A P
  have h_step_hyp_56482 : ∀ j, δ₀.map (algebraMap ℚ ℂ) *ᵥ B j = aeval (lam j) P • B j := fun j => by
    rw [h_step_hyp_60002]; exact matrix_linear_eq_lem_1166 (h_le_hyp_352 j) P
  obtain ⟨t₀, ht₀, h_ne_zero_hyp_750⟩ : ∃ t ∈ 𝔱, t ≠ 0 := by
    by_contra hcon; push_neg at hcon
    have i0 : Fin D.n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hm : (Pi.single i0 (1 : ℚ) : IsPolynomialRingsEqPred490 D.n ℚ) ∈ 𝔱 := (prop_fld_860 _).2 fun t ht => by
      rw [hcon t ht, PureShimura.L.sum_eq_zero_lem_176, Matrix.zero_mulVec]
    have := congrFun (hcon _ hm) i0
    simp at this
  have h_mem_hyp_2588 : (0 : ℂ) ∈ IsMvpolyPolyCoeffNeZeroPred A := by
    refine linear_recurrence_mem_lem_120 A (z := PureShimura.LT.matrixLinearDef_828 D.n t₀) (fun h => h_ne_zero_hyp_750 (h_step_hyp_55200 _ h)) ?_
    rw [h_step_hyp_34548, ← PureShimura.LT.matrix_linear_eq_lem_12662, hab a ha t₀ ht₀, map_zero, zero_smul]
  have hP0 : aeval (0 : ℂ) P = 1 := by
    have := (hP 0 h_mem_hyp_2588).2 0 h_mem_hyp_2588 (by rwa [add_zero])
    rw [add_zero] at this
    exact (mul_eq_left₀ (hP 0 h_mem_hyp_2588).1).1 this.symm
  have polynomial_rings_eq_lem_1442 : aeval (0 : ℚ) P = 1 := by
    apply (algebraMap ℚ ℂ).injective
    rw [← aeval_algebraMap_apply, map_zero, hP0, map_one]
  have h_step_hyp_41000 : ∀ u, δ₀ * ad D.L ℚ u = ad D.L ℚ (δ₀ *ᵥ u) * δ₀ := by
    have hF : matrixMatrixDef_196 D.L (δ₀.map (algebraMap ℚ ℂ)) = 0 := by
      refine B.ext fun j => ?_
      rw [LinearMap.zero_apply]
      refine Matrix.toLin'.injective (B.ext fun j' => ?_)
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, matrix_linear_eq_of_matrix_lem_528, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h_step_hyp_56482, h_step_hyp_56482, PureShimura.L.matrix_linear_eq_zero_lem_1314, Matrix.smul_mulVec, Matrix.mulVec_smul,
        smul_smul, sub_eq_zero]
      by_cases h0 : ad D.L ℂ (B j) *ᵥ B j' = 0
      · rw [h0, Matrix.mulVec_zero, smul_zero]
      have hb := linear_recurrence_eq_lem_322 D.L (h_eq_hyp_1532 j) (h_eq_hyp_1532 j')
      rw [← h_step_hyp_34548] at hb
      rw [h_step_hyp_60002, matrix_linear_eq_lem_1166 hb, (hP _ (hr j)).2 _ (hr j') (linear_recurrence_mem_lem_120 A h0 hb)]
    intro u
    have e := congrArg (fun F => F (fun i => algebraMap ℚ ℂ (u i))) hF
    simp only [matrix_linear_eq_of_matrix_lem_528, LinearMap.zero_apply, sub_eq_zero] at e
    rw [← matrix_linear_eq_lem_2262,
      show (δ₀.map (algebraMap ℚ ℂ)) *ᵥ (fun i => algebraMap ℚ ℂ (u i)) =
        fun i => algebraMap ℚ ℂ ((δ₀ *ᵥ u) i) from
        funext fun k => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ₀ u k).symm,
      ← matrix_linear_eq_lem_2262, ← Matrix.map_mul, ← Matrix.map_mul] at e
    exact Matrix.map_injective (algebraMap ℚ ℂ).injective e
  have diff_det_eq_of_matrix_lem_6 : δ₀.det ≠ 0 := det_ne_zero_lem_170 fun b hb => (hP b hb).1
  have hAx : A.map (algebraMap ℚ ℝ) *ᵥ x = 0 := by
    rw [matrix_linear_eq_lem_2262]
    have : (fun i => algebraMap ℚ ℝ (a i)) = matrix_linear_prop_of_prime_lem_26 a := funext fun i => by simp [matrix_linear_prop_of_prime_lem_26]
    rw [this]; exact ty a ha
  have hfx : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by rw [matrix_linear_eq_lem_8942]; exact linear_recurrence_eq_lem_614 polynomial_rings_eq_lem_1442 hAx
  have h_step_hyp_39854 : ∀ t ∈ 𝔱, δ₀ *ᵥ t = t := fun t ht => by
    have := linear_recurrence_eq_lem_614 (R := ℚ) (w := t) polynomial_rings_eq_lem_1442 (by simpa using hab a ha t ht)
    simpa using this
  have h_step_hyp_50588 : CoreArithmeticNs1734.LinearRecurrenceNs20 D 𝔱 δ₀ := ⟨(matrix_linear_prop_of_det_lem_10 D hx h_step_hyp_41000 diff_det_eq_of_matrix_lem_6 hfx).2.2, diff_det_eq_of_matrix_lem_6, h_step_hyp_39854⟩
  have h_separable_eq_hyp_14 : (minpoly ℚ δ₀).Separable := (matrix_linear_eq_lem_7452 D x hx δ₀ h_step_hyp_41000 diff_det_eq_of_matrix_lem_6 hfx).2.1
  have hwl : ∀ j j', lam j = lam j' → w j = w j' := fun j j' h => by
    by_contra coeff_ne_zero_of_val_lem; exact h_step_hyp_61926 j j' coeff_ne_zero_of_val_lem h
  have hPl : ∀ j j', aeval (lam j) P = aeval (lam j') P → w j = w j' := fun j j' h => hwl j j' (h_inj_hyp_2 (hr j) (hr j') h)
  have h_eq_hyp_1956 : ∀ j, aeval (lam j) P ∈ IsMvpolyPolyCoeffNeZeroPred δ₀ := fun j => linear_recurrence_mem_lem_120 δ₀ (B.ne_zero j) (h_step_hyp_56482 j)
  have h_step_hyp_38480 : ∀ v, δ₀ *ᵥ v = v → v ∈ 𝔱 := by
    intro v core_arithmetic_eq_lem_15176
    have hvc : δ₀.map (algebraMap ℚ ℂ) *ᵥ PureShimura.LT.matrixLinearDef_828 D.n v = (1 : ℂ) • PureShimura.LT.matrixLinearDef_828 D.n v := by
      rw [one_smul]
      calc _ = PureShimura.LT.matrixLinearDef_828 D.n (δ₀ *ᵥ v) := funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ₀ v i).symm
        _ = _ := by rw [core_arithmetic_eq_lem_15176]
    have matrix_linear_eq_lem_10524 := linear_recurrence_ne_zero_lem_8 B h_step_hyp_56482 hvc
    have hmem : PureShimura.LT.matrixLinearDef_828 D.n v ∈ H₀ := by
      rw [← B.sum_repr (PureShimura.LT.matrixLinearDef_828 D.n v)]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases h : B.repr (PureShimura.LT.matrixLinearDef_828 D.n v) j = 0
      · rw [h, zero_smul]; exact H₀.zero_mem
      · have e1 : aeval (lam j) P = aeval (0 : ℂ) P := by rw [matrix_linear_eq_lem_10524 j h, hP0]
        have e2 : lam j = 0 := h_inj_hyp_2 (hr j) h_mem_hyp_2588 e1
        have matrix_linear_eq_lem_9940 : w j = 0 := by by_contra hw; exact hnz j hw e2
        exact H₀.smul_mem _ (W.tor j matrix_linear_eq_lem_9940)
    refine (prop_fld_860 v).2 fun t ht => h_step_hyp_55200 _ ?_
    rw [PureShimura.LT.matrix_linear_eq_lem_12662]; exact (hc _).1 hmem t ht
  have h_card_hyp_132 : D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 := by
    have hI : Fintype.card I = D.n := by rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
    have hz := W.card
    have hrk := PureShimura.LT.finrank_submodule_card_eq_lem_4 b
    have hle : Module.finrank ℂ H₀ ≤ Module.finrank ℚ 𝔱 := by
      set e := Module.finBasis ℚ 𝔱
      have mvpoly_poly_submodule_exists_lem_6 : H₀ ≤ Submodule.span ℂ (Set.range fun i => PureShimura.LT.matrixLinearDef_828 D.n (e i : IsPolynomialRingsEqPred490 D.n ℚ)) := by
        rw [h_step_hyp_334, Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        have ht' : t = ∑ i, e.repr ⟨t, ht⟩ i • (e i : IsPolynomialRingsEqPred490 D.n ℚ) := by
          have := congrArg Subtype.val (e.sum_repr ⟨t, ht⟩)
          simp only [Submodule.coe_sum, Submodule.coe_smul] at this
          exact this.symm
        rw [ht', map_sum]
        exact Submodule.sum_mem _ fun i _ => by
          rw [map_smul]; exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      calc Module.finrank ℂ H₀ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => PureShimura.LT.matrixLinearDef_828 D.n (e i : IsPolynomialRingsEqPred490 D.n ℚ))) :=
            Submodule.finrank_mono mvpoly_poly_submodule_exists_lem_6
        _ ≤ Fintype.card (Fin (Module.finrank ℚ 𝔱)) := finrank_range_le_card _
        _ = _ := Fintype.card_fin _
    have hH : Module.finrank ℂ H.toSubmodule = Module.finrank ℂ H₀ := rfl
    have h_card_lt_hyp_32 : 0 < Fintype.card ι := by
      rw [← hrk, hH]
      exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, Submodule.subset_span ⟨t₀, ht₀, rfl⟩⟩,
        fun h => h_ne_zero_hyp_750 (h_step_hyp_55200 _ (congrArg Subtype.val h))⟩
    obtain ⟨j₀, prop_fld_236⟩ : ∃ j, w j = 0 := by
      by_contra hcon; push_neg at hcon
      have : (Finset.univ.filter fun j => w j = 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun j _ => hcon j
      omega
    set T := Finset.univ.filter fun j => w j ≠ 0 with hT
    have h_mem_hyp_1064 : T.card + Fintype.card ι = D.n := by
      rw [← hz, ← hI, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hinj : Set.InjOn (fun j => aeval (lam j) P) (insert j₀ T : Finset I) := by
      intro j hj j' hj' h
      have e := hPl j j' h
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, hT, Finset.mem_filter] at hj hj'
      by_cases hw : w j = 0
      · rcases hj with rfl | hj; rcases hj' with rfl | hj'
        · rfl
        · exact absurd (e.symm.trans hw) hj'.2
        · exact absurd hw hj.2
      · exact W.inj j j' e hw
    have hsub : (insert j₀ T).image (fun j => aeval (lam j) P) ⊆ ((minpoly ℚ δ₀).aroots ℂ).toFinset := by
      intro μ hμ
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hμ
      rw [Multiset.mem_toFinset, mem_aroots]
      exact ⟨minpoly.ne_zero (det_separable_ne_zero_lem δ₀), (mem_rootSet.1 (h_eq_hyp_1956 j)).2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem (by simp [hT, prop_fld_236])] at h1
    have h2 : ((minpoly ℚ δ₀).aroots ℂ).toFinset.card ≤ (minpoly ℚ δ₀).natDegree :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le))
    omega

  have h_exists_hyp_384 : ∀ δ, CoreArithmeticNs1734.LinearRecurrenceNs20 D 𝔱 δ → ∃ Q : ℚ[X], δ = aeval δ₀ Q := by
    intro δ hδ
    obtain ⟨⟨h_ne_zero_hyp_1834, -⟩, -, h_le_hyp_8222⟩ := hδ
    have abs_eq_lem_1044 : δ * A = A * δ := by rw [h_step_hyp_60346, h_ne_zero_hyp_1834 a, h_le_hyp_8222 a ha]
    have h_step_hyp_23404 : ∀ z, ad D.L ℂ (PureShimura.LT.matrixLinearDef_828 D.n a) *ᵥ (δ.map (algebraMap ℚ ℂ) *ᵥ z) =
        δ.map (algebraMap ℚ ℂ) *ᵥ (ad D.L ℂ (PureShimura.LT.matrixLinearDef_828 D.n a) *ᵥ z) := fun z => by
      rw [← h_step_hyp_34548, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, abs_eq_lem_1044]
    have hact : ∀ j, ∃ c : ℂ, δ.map (algebraMap ℚ ℂ) *ᵥ B j = c • B j ∧ (w j = 0 → c = 1) := by
      intro j
      by_cases hw : w j = 0
      · exact ⟨1, by rw [one_smul]; exact h_step_hyp_44628 δ h_le_hyp_8222 (B j) (W.tor j hw), fun _ => rfl⟩
      · refine ⟨_, linear_recurrence_eq_lem_568 B h_eq_hyp_1532 (fun k hk => W.inj k j (hwl k j hk) (by rw [hwl k j hk]; exact hw)) ?_,
          fun h => absurd h hw⟩
        rw [h_step_hyp_23404, h_eq_hyp_1532, Matrix.mulVec_smul]
    choose c h_eq_hyp_5226 hc1 using hact
    let F : ℂ → ℂ := fun μ => if h : ∃ j, aeval (lam j) P = μ then c h.choose else 0
    have hFc : ∀ j, F (aeval (lam j) P) = c j := by
      intro j
      have h : ∃ j', aeval (lam j') P = aeval (lam j) P := ⟨j, rfl⟩
      simp only [F, dif_pos h]
      have hw := hPl _ _ h.choose_spec
      by_cases h0 : w j = 0
      · rw [hc1 _ (hw.trans h0), hc1 _ h0]
      · rw [W.inj _ _ hw (by rwa [hw])]
    have hroots : ∀ μ ∈ IsMvpolyPolyCoeffNeZeroPred δ₀, ∃ j, aeval (lam j) P = μ := by
      intro μ hμ
      obtain ⟨z, h_step_hyp_21172, hz⟩ := linear_recurrence_ne_zero_lem_30 δ₀ hμ
      obtain ⟨j, hj⟩ : ∃ j, B.repr z j ≠ 0 := by
        by_contra hcon; push_neg at hcon; apply h_step_hyp_21172
        rw [← B.sum_repr z]; simp [hcon]
      exact ⟨j, linear_recurrence_ne_zero_lem_8 B h_step_hyp_56482 hz j hj⟩
    have hequiv : ∀ σ : LinearRecurrenceNs94, ∀ μ ∈ (minpoly ℚ δ₀).rootSet ℂ, σ (F μ) = F (σ μ) := by
      intro σ μ hμ
      obtain ⟨j, rfl⟩ := hroots μ hμ
      have h_ne_zero_hyp_1136 : A.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = σ (lam j) • (σ ∘ B j) := by
        rw [← linear_recurrence_eq_lem_764, h_le_hyp_352 j, PureShimura.LT.matrix_linear_eq_lem_13994]
      have h_le_hyp_11494 : σ ∘ B j ≠ 0 := PureShimura.LT.combinatorics_graph_ne_lem_46 σ (B.ne_zero j)
      obtain ⟨k, hk⟩ : ∃ k, B.repr (σ ∘ B j) k ≠ 0 := by
        by_contra hcon; push_neg at hcon; apply h_le_hyp_11494
        rw [← B.sum_repr (σ ∘ B j)]; simp [hcon]
      have hlk : lam k = σ (lam j) := linear_recurrence_ne_zero_lem_8 B h_le_hyp_352 h_ne_zero_hyp_1136 k hk
      rw [mvpoly_poly_supp_le_lem_98, ← hlk, hFc, hFc]
      by_cases hwk : w k = 0
      · have h_le_hyp_3506 : lam k = 0 := by simp [val_fld_4140, hwk]
        have hlj : lam j = 0 := by rw   [h_le_hyp_3506] at hlk; exact (map_eq_zero σ).1 hlk.symm
        have h_eq_hyp_1886 : w j = 0 := by by_contra hw; exact hnz j hw hlj
        rw [hc1 j h_eq_hyp_1886, hc1 k hwk, map_one]
      · have h_step_hyp_45128 := linear_recurrence_eq_lem_568 B h_le_hyp_352 (j := k)
          (fun k' hk' => W.inj k' k (hwl k' k hk') (by rw [hwl k' k hk']; exact hwk)) (z := σ ∘ B j) (by rw [hlk]; exact h_ne_zero_hyp_1136)
        have e1 : δ.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = σ (c j) • (σ ∘ B j) := by
          rw [← linear_recurrence_eq_lem_764, h_eq_hyp_5226, PureShimura.LT.matrix_linear_eq_lem_13994]
        have e2 : δ.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = c k • (σ ∘ B j) := by
          conv_lhs => rw [h_step_hyp_45128]
          rw [Matrix.mulVec_smul, h_eq_hyp_5226, smul_smul, mul_comm, ← smul_smul, ← h_step_hyp_45128]
        exact smul_left_injective ℂ h_le_hyp_11494 (e1.symm.trans e2)
    obtain ⟨Q, hQ⟩ := artin_galois_eq_lem_492 (minpoly ℚ δ₀) F hequiv
    refine ⟨Q, Matrix.map_injective (algebraMap ℚ ℂ).injective (linear_recurrence_eq_lem_1016 B fun j => ?_)⟩
    show δ.map (algebraMap ℚ ℂ) *ᵥ B j = (aeval δ₀ Q).map (algebraMap ℚ ℂ) *ᵥ B j
    rw [h_eq_hyp_5226, matrix_linear_eq_lem_13860, matrix_linear_eq_lem_1166 (h_step_hyp_56482 j) Q, hQ _ (h_eq_hyp_1956 j), hFc]
  have h_step_hyp_56568 : ∀ z, ad D.L ℂ (PureShimura.LT.matrixLinearDef_828 D.n a) *ᵥ (ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ z) =
      ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ (ad D.L ℂ (PureShimura.LT.matrixLinearDef_828 D.n a) *ᵥ z) := fun z => by
    rw [PureShimura.L.matrix_linear_eq_lem_128, (hc _).1 hxH a ha, PureShimura.L.sum_eq_zero_lem_176, Matrix.zero_mulVec, zero_add]
  have h_exists_hyp_46 : ∀ j, ∃ d : ℂ, ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ B j = d • B j ∧ (w j = 0 → d = 0) := by
    intro j
    by_cases hw : w j = 0
    · exact ⟨0, by rw [zero_smul]; exact h_mem_hyp_542 _ hxH _ (W.tor j hw), fun _ => rfl⟩
    · exact ⟨_, linear_recurrence_eq_lem_568 B h_eq_hyp_1532 (fun k hk => W.inj k j (hwl k j hk) (by rw [hwl k j hk]; exact hw))
        (by rw [h_step_hyp_56568, h_eq_hyp_1532, Matrix.mulVec_smul]), fun h => absurd h hw⟩
  choose d h_step_hyp_38314 core_arithmetic_exists_lem_828 using h_exists_hyp_46
  let G : ℂ → ℂ := fun μ => if h : ∃ j, aeval (lam j) P = μ then d h.choose else 0
  have h_eq_hyp_7670 : ∀ j, G (aeval (lam j) P) = d j := by
    intro j
    have h : ∃ j', aeval (lam j') P = aeval (lam j) P := ⟨j, rfl⟩
    simp only [G, dif_pos h]
    have hw := hPl _ _ h.choose_spec
    by_cases h0 : w j = 0
    · rw [core_arithmetic_exists_lem_828 _ (hw.trans h0), core_arithmetic_exists_lem_828 _ h0]
    · rw [W.inj _ _ hw (by rwa [hw])]
  set S : Finset ℂ := Finset.univ.image fun j => aeval (lam j) P
  refine ⟨δ₀, ⟨h_step_hyp_50588, h_step_hyp_38480, h_separable_eq_hyp_14, h_card_hyp_132⟩, h_exists_hyp_384, Lagrange.interpolate S id G, ?_⟩
  have hqc : CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀ = δ₀.map (algebraMap ℚ ℂ) := by
    ext i j; show (((δ₀ i j : ℚ) : ℝ) : ℂ) = algebraMap ℚ ℂ (δ₀ i j); simp
  rw [hqc]
  refine linear_recurrence_eq_lem_1016 B fun j => ?_
  show ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ B j = _
  have coreArithmeticDef_2740 := Lagrange.eval_interpolate_at_node (s := S) (v := id) G (Set.injOn_id _)
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  simp only [id] at coreArithmeticDef_2740
  rw [h_step_hyp_38314, linear_recurrence_eq_lem_40 (h_step_hyp_56482 j), Polynomial.coe_aeval_eq_eval, coreArithmeticDef_2740, h_eq_hyp_7670]

end PureShimura.TensorLiouvilleNs180
