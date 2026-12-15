import Proofs.MatrixLinear.USubmoduleEqZero
import Proofs.MatrixLinear.TopSubmoduleMatrixAbs
import Proofs.PolynomialRings.PolynomialRingsEqPart7

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Top.U
open Matrix Module Complex PureShimura.L PureShimura.Lie

theorem galois_mem_lem_4 (H : ∀ L : Subfield ℂ, Countable L → ∀ ι : L →+* ℂ, ∃ σ : ℂ ≃+* ℂ, ∀ y : L, σ y = ι y)
    {E' E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] (le : E' ≤ E) {n : ℕ} (hn : n * finrank ℚ E' ≤ finrank ℚ E)
    {T : Type} [Zero T] (f : Fin n → T) : ∃ t : (ℂ ≃+* ℂ) → T, (∀ σ σ', (∀ a ∈ E, σ a = σ' a) → t σ = t σ') ∧
      ∀ (σ : ℂ ≃+* ℂ) k, ∃ σ' : ℂ ≃+* ℂ, (∀ a ∈ E', σ' a = σ a) ∧ t σ' = f k := by
  classical
  have : FiniteDimensional ℚ E' := .of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have : NumberField E := ⟨⟩
  have : NumberField E' := ⟨⟩
  have : Nonempty (E' →+* ℂ) := ⟨E'.val.toRingHom⟩
  obtain ⟨y, hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (n := n)
    (fun x : E →+* ℂ => x.comp (IntermediateField.inclusion le).toRingHom)
    (by rwa [NumberField.Embeddings.card, NumberField.Embeddings.card, mul_comm])
  obtain ⟨x⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin n).trans_le (hy.trans_eq (Fintype.card_coe _).symm))
  choose τ hτ using fun k => H E.toSubfield (finBasis ℚ E).equivFun.injective.countable (x k).1
  obtain ⟨τ₀, h₀⟩ := H E'.toSubfield (finBasis ℚ E').equivFun.injective.countable y
  let R' : (ℂ ≃+* ℂ) → E' → ℂ := fun σ a => σ a
  let s : (E' → ℂ) → Fin n → ℂ ≃+* ℂ := fun u k => ((τ k).trans τ₀.symm).trans (Function.invFun R' u)
  refine ⟨fun σ => Function.extend (fun k (a : E) => s (R' σ) k a) f 0 fun a : E => σ a, fun σ σ' h => ?_, fun σ k => ?_⟩
  · simp only [show R' σ = R' σ' from funext fun a => h a (le a.2), show (fun a : E => σ a) = _ from funext fun a => h a a.2]
  · have e : R' (s (R' σ) k) = R' σ := funext fun a => by
      have : τ k a = τ₀ a := (hτ k ⟨a, le a.2⟩).trans ((RingHom.congr_fun (Finset.mem_filter.1 (x k).2).2 a).trans (h₀ a).symm)
      simp only [R', s, RingEquiv.trans_apply, this, RingEquiv.symm_apply_apply]
      exact congrFun (Function.invFun_eq (f := R') ⟨σ, rfl⟩) a
    refine ⟨s (R' σ) k, fun a h => congrFun e ⟨a, h⟩, ?_⟩
    simp only [e]
    refine Function.Injective.extend_apply (fun k k' h => x.injective (Subtype.ext (RingHom.ext fun a => ?_))) _ _ k
    exact (hτ k a).symm.trans ((τ₀.symm.injective (RingEquiv.injective _ (congrFun h a))).trans (hτ k' a))
theorem inj_prop_of_matrix_lem_2 {n m : ℕ} {φ : Matrix (Fin n) (Fin m) ℤ} (h : φ.rank = m) :
    Function.Injective (φ.map (Int.cast : ℤ → ℚ)).mulVec := by
  have a := (LinearMap.ker φ.mulVecLin).finrank_quotient_add_finrank
  rw [φ.mulVecLin.quotKerEquivRange.finrank_eq, ← Matrix.rank, h, finrank_fin_fun, add_eq_left, Submodule.finrank_eq_zero] at a
  have b : LinearIndependent ℤ φ.col := mulVec_injective_iff.1 (LinearMap.ker_eq_bot.1 a)
  have c := (linearIndependent_algebraMap_comp_iff (S := ℚ)).2 b
  rw [mulVec_injective_iff]
  exact c

variable {n m r : ℕ} {L : MatrixMatrixSumStruct n} {L' : MatrixMatrixSumStruct m} {J : IsPolynomialRingsEqPred490 n ℝ} {E E' : CoreArithmeticNs2402} {A : Matrix (Fin r) (Fin r) ℤ} {μ ν ξ : Fin r → ℤ}
theorem matrix_linear_eq_of_matrix_lem_318 {φ : Matrix (Fin n) (Fin m) ℤ} (h : CoreArithmeticNs40 L L' φ) : MatrixLinearNs2806 L' L (φ.map (Int.cast : ℤ → ℚ)) := fun x => by
  have a : ∀ {k : ℕ} (M : MatrixMatrixSumStruct k) (v : IsPolynomialRingsEqPred490 k ℤ), (ad M ℤ v).map (Int.castRingHom ℚ) = ad M ℚ (submoduleDef_248 v) := fun M v =>
    Matrix.ext fun i j => by
      simp only [ad, submoduleDef_248, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_id, eq_intCast, Int.cast_sum,
        Int.cast_mul]
  have t : ∀ i, φ.map (Int.cast : ℤ → ℚ) * ad L' ℚ (Pi.single i 1) =
      ad L ℚ (φ.map (Int.cast : ℤ → ℚ) *ᵥ Pi.single i 1) * φ.map (Int.cast : ℤ → ℚ) := fun i => by
    have := congrArg (fun M => M.map (Int.castRingHom ℚ)) (h.2 (Pi.single i 1))
    simp only [Matrix.map_mul, a] at this
    rwa [show submoduleDef_248 (Pi.single i 1) = Pi.single i 1 from funext fun j => by simp [submoduleDef_248, Pi.single_apply],
      show submoduleDef_248 (φ *ᵥ Pi.single i 1) = φ.map (Int.cast : ℤ → ℚ) *ᵥ Pi.single i 1 from funext fun j => by simp [submoduleDef_248]] at this
  rw [pi_eq_sum_univ' x]
  simp only [sum_mem_lem_2116, matrix_linear_eq_zero_lem_1314, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, t]
theorem core_arithmetic_eq_lem_3774 (φ : Matrix (Fin n) (Fin m) ℤ) : matrixMatrixDef_34 φ = submoduleMatrixMatrixDef_2 (φ.map (Int.cast : ℤ → ℚ)) := Matrix.ext fun _ _ => by simp [matrixMatrixDef_34, submoduleMatrixMatrixDef_2]

theorem matrix_linear_eq_lem_718 : IsMatrixLinearExistsPred280 A μ μ := ⟨0, .z, by simp⟩
theorem core_arithmetic_eq_lem_12706 (h : IsMatrixLinearExistsPred280 A μ ν) : IsMatrixLinearExistsPred280 A (-μ) (-ν) := by
  obtain ⟨v, h, rfl⟩ := h
  refine ⟨-v, ?_, by rw [mulVec_neg]; abel⟩
  induction h with
  | z => exact neg_zero (G := Fin r → ℤ).symm ▸ .z
  | s v i _ a =>
    convert AbsVariant.s _ i a using 1
    rw [neg_add, ← Pi.single_neg, neg_vecMul]
    congr 2
    simp only [Pi.sub_apply, Pi.neg_apply]; ring
theorem matrix_linear_eq_lem_6266 (h : IsMatrixLinearExistsPred280 A μ ν) (h' : IsMatrixLinearExistsPred280 A ν ξ) : IsMatrixLinearExistsPred280 A μ ξ := by
  obtain ⟨v, h, rfl⟩ := h
  obtain ⟨w, h', rfl⟩ := h'
  refine ⟨v + w, ?_, by rw [mulVec_add]; abel⟩
  induction h' with
  | z => rwa [add_zero]
  | s w i _ a =>
    convert AbsVariant.s _ i a using 1
    rw [add_assoc, add_vecMul, vecMul_transpose A v, sub_sub]
theorem box {U} (P : MatrixLinearNs946 L J E A U) (a : J ∈ matrix_linear_nonempty_lem_12 L) (σ) : P.μ σ ∈ Set.Icc (-1 : Fin r → ℤ) 1 := by
  have : ∀ i, -1 ≤ P.μ σ i ∧ P.μ σ i ≤ 1 := fun i => by
    have e : ad L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ _ = _ := P.matrix_linear_eq_lem_5466 σ i
    have c := congrArg (· *ᵥ (σ ∘ P.e i)) (matrix_linear_eq_lem_2648 a)
    simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, neg_mulVec, e, mulVec_smul, smul_smul, ← neg_smul] at c
    have h := smul_left_injective ℂ (MatrixLinearNs1132.matrix_linear_ne_zero_of_matrix_lem_2 P σ i) c
    generalize P.μ σ i = a at h
    have : ((a * (a - 1) * (a + 1) : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination I * h - (a : ℂ) ^ 3 * (I ^ 2 - 1) * I_sq - a * I_sq
    have := Int.cast_eq_zero.1 this
    simp only [mul_eq_zero] at this
    omega
  exact ⟨fun i => (this i).1, fun i => (this i).2⟩
theorem matrix_linear_lt_lem_128 (mv : PolynomialRingsStruct36) (P : MatrixLinearNs946 L J E A ⊤) (j : J ∈ matrix_linear_nonempty_lem_12 L) (cm : CombinatoricsGraphNs366 E) (F : P.Full) {a : ℂ} (ha : a ∈ E)
    (a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0) (t : (ℂ ≃+* ℂ) → Fin r → ℤ) (ht : ∀ σ σ', (∀ a ∈ E, σ a = σ' a) → t σ = t σ') :
    ∃ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∃ P' : MatrixLinearNs946 L J' E A ⊤, P'.Full ∧ ∀ σ, IsMatrixLinearExistsPred280 A (P.μ σ) (P'.μ σ) ∧
      (0 < (σ a).im → IsMatrixLinearExistsPred280 A (P.μ σ) (t σ) → P'.μ σ = t σ) := by
  classical
  let w := fun σ => if IsMatrixLinearExistsPred280 A (P.μ σ) (t σ) then t σ else P.μ σ
  have abelianHeightsDef_260 : ∀ σ, IsMatrixLinearExistsPred280 A (P.μ σ) (w σ) := fun σ => by
    simp only [w]; split_ifs with h
    exacts [h, matrix_linear_eq_lem_718]
  have c := fun σ => MatrixLinearNs1132.conj P σ (σ.trans starRingAut) fun _ _ => rfl
  have complexAnalyticDef_38 : ∀ σ σ' : ℂ ≃+* ℂ, (∀ a ∈ E, σ a = σ' a) → w σ = w σ' := fun σ σ' h => by
    simp only [w, ht σ σ' h, neg_inj.1 ((c σ).symm.trans (MatrixLinearNs1132.conj P σ' _ fun a b => congrArg star (h a b)))]
  have q : ∀ σ, IsMatrixLinearExistsPred280 A (P.μ σ) (if 0 < (σ a).im then w σ else -w (σ.trans starRingAut)) := fun σ => by
    split_ifs
    · exact abelianHeightsDef_260 σ
    · have := core_arithmetic_eq_lem_12706 (abelianHeightsDef_260 (σ.trans starRingAut))
      rwa [c, neg_neg] at this
  obtain ⟨J', b, P', f, e⟩ := mv _ L J j E r A P cm F _ q fun σ σ' h => by
    have i : (σ' a).im = -(σ a).im := by rw [h a ha]; rfl
    by_cases s : 0 < (σ a).im
    · rw [if_pos s, if_neg (by linarith), complexAnalyticDef_38 _ σ fun x y => (congrArg star (h x y)).trans (star_star _)]
    · rw [if_neg s, if_pos (by have := lt_of_le_of_ne (not_lt.1 s) (a0 σ); linarith), neg_neg]
      exact complexAnalyticDef_38 _ _ h
  exact ⟨J', b, P', f, fun σ => e ▸ ⟨q σ, fun x y => by simp only [w, if_pos x, if_pos y]⟩⟩
theorem matrix_linear_exists_of_finrank_matrix_lem (mv : PolynomialRingsStruct36) (r : ℕ) : ∃ k : ℕ, ∀ {n} {L : MatrixMatrixSumStruct n} {J E E'} {A : Matrix (Fin r) (Fin r) ℤ} (P : MatrixLinearNs946 L J E A ⊤),
    J ∈ matrix_linear_nonempty_lem_12 L → CombinatoricsGraphNs366 E' → CombinatoricsGraphNs366 E → E' ≤ E → k * finrank ℚ E' ≤ finrank ℚ E → P.Full →
    (∀ σ σ' : ℂ ≃+* ℂ, (∀ a ∈ E', σ a = σ' a) → P.μ σ = P.μ σ') → ∃ J' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∃ P' : MatrixLinearNs946 L J' E A ⊤, P'.Full ∧
      ∀ σ, IsMatrixLinearExistsPred280 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, IsMatrixLinearExistsPred280 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨k, f, -, hf⟩ := (Set.finite_Icc (-1 : Fin r → ℤ) 1).fin_param
  refine ⟨k, fun {n L J E E' A} P j val_le_lem_230 cm le hk F h => ?_⟩
  have := cm.1
  obtain ⟨t, t1, t2⟩ := galois_mem_lem_4 (fun L c => (MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 L c).1) le hk f
  obtain ⟨a, ha, a1⟩ := val_le_lem_230.2.1
  have a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0 := fun σ e => a1 (conj_eq_iff_im.1
    (σ.injective ((val_le_lem_230.2.2 σ a ha).2.trans (conj_eq_iff_im.2 e))))
  obtain ⟨J', b, P', F', e⟩ := matrix_linear_lt_lem_128 mv P j cm F (le ha) a0 t t1
  have p : ∀ (σ : ℂ ≃+* ℂ) ν, 0 < (σ a).im → IsMatrixLinearExistsPred280 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := fun σ ν s w => by
    obtain ⟨J₁, b₁, P₁, -, e₁⟩ := matrix_linear_lt_lem_128 mv P j cm F (le ha) a0 (fun _ => ν) fun _ _ _ => rfl
    obtain ⟨i, rfl⟩ := hf.ge ((e₁ σ).2 s w ▸ box P₁ (connectedComponentIn_subset _ _ b₁) σ)
    obtain ⟨σ', x, y⟩ := t2 σ i
    exact ⟨σ', ((e σ').2 (by rwa [x a ha]) (by rwa [h σ' σ x, y])).trans y⟩
  refine ⟨J', b, P', F', fun σ => ⟨(e σ).1, fun ν w => ?_⟩⟩
  rcases lt_or_gt_of_ne (a0 σ) with s | s
  · obtain ⟨σ', x⟩ := p (σ.trans starRingAut) (-ν) (neg_pos.2 s) (by
      rw [MatrixLinearNs1132.conj P σ _ fun _ _ => rfl]; exact core_arithmetic_eq_lem_12706 w)
    exact ⟨σ'.trans starRingAut, by rw [MatrixLinearNs1132.conj P' σ' _ fun _ _ => rfl, x, neg_neg]⟩
  · exact p σ ν s w
def IsFinrankMatrixExistsPred6 {D : PolynomialRingsNs280} (P : MatrixLinearNs946 D.L D.y₀ E A ⊤) (cm : CombinatoricsGraphNs366 E) (t : P.Full ∧ Aᵀ = A ∧ 2 ≤ r ∧ ∃ σ, P.μ σ ≠ 0) : CoreArithmeticNs228 D E :=
  ⟨1, fun _ => r, fun _ => A, fun _ => ⊤, fun _ => P, cm, ⟨iSup_const, fun _ _ h => absurd (Subsingleton.elim _ _) h⟩, fun _ => t⟩
theorem exp_norm_le_lem_88 (hc : IsFinrankClosedConvexExistsPred) (ext : IsSubmoduleMatrixAbsExistsPred10) (mv : PolynomialRingsStruct36) (r : ℕ) : ∃ k : ℕ, ∀ {D : PolynomialRingsNs280} {E E'} {A : Matrix (Fin r) (Fin r) ℤ}
    (P : MatrixLinearNs946 D.L D.y₀ E' A ⊤), CombinatoricsGraphNs366 E' → CombinatoricsGraphNs366 E → E' ≤ E → k * finrank ℚ E' ≤ finrank ℚ E →
    ∃ (D' : PolynomialRingsNs280) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), CoreArithmeticNs40 D'.L D.L φ ∧ SchemesCurvesNs922 D D' (φ.map (Int.cast : ℤ → ℚ)) 0 ∧
      PolynomialRingsNs232 D' (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧ ∃ P' : MatrixLinearNs946 D'.L D'.y₀ E A ⊤, P'.Full ∧
        ∀ σ, IsMatrixLinearExistsPred280 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, IsMatrixLinearExistsPred280 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨k, hk⟩ := matrix_linear_exists_of_finrank_matrix_lem mv r
  refine ⟨k, fun {D E E' A} P val_le_lem_230 cm le h => ?_⟩
  obtain ⟨n, L, φ, a, b, c, Q, F, e⟩ := ext _ _ _ D.mem _ _ _ P E val_le_lem_230 cm le
  obtain ⟨J', x, P', y⟩ := hk Q b val_le_lem_230 cm le h F fun σ σ' h => e ▸ neg_inj.1
    ((MatrixLinearNs1132.conj P σ (σ.trans starRingAut) fun _ _ => rfl).symm.trans (MatrixLinearNs1132.conj P σ' _ fun a b => congrArg star (h a b)))
  rw [e] at y
  refine ⟨⟨n, L, J', connectedComponentIn_subset _ _ x⟩, φ, a, matrix_linear_prop_of_inj_lem_40 hc (matrix_linear_eq_of_matrix_lem_318 a) (inj_prop_of_matrix_lem_2 a.1)
    (mem_connectedComponentIn D.mem) (core_arithmetic_eq_lem_3774 φ ▸ b) (core_arithmetic_eq_lem_3774 φ ▸ x), ⟨matrix_sum_eq_lem_46 (matrix_linear_eq_of_matrix_lem_318 a), c.trans (Submodule.span_mono ?_)⟩, P', y⟩
  rintro _ ⟨ω, v, s, rfl⟩
  exact ⟨ω, s, _, ⟨v, rfl⟩, rfl⟩
theorem up (hc : IsFinrankClosedConvexExistsPred) (ext : IsSubmoduleMatrixAbsExistsPred10) (mv : PolynomialRingsStruct36) : TensorLiouvilleNs96 := by
  rintro D E' ⟨p⟩
  have i : ∀ j, PolynomialRingsNs1070 D (p.U j) := fun j x y b => by
    refine Submodule.iSup_induction p.U (motive := fun x => ad D.L ℚ x *ᵥ y ∈ p.U j) (p.sum.1.ge trivial) (fun l x a => ?_)
      (by simp [sum_eq_zero_lem_176]) fun x x' a a' => by simpa only [matrix_linear_eq_lem_7480, add_mulVec] using add_mem a a'
    by_cases e : j = l
    · subst e; exact MatrixLinearNs1132.core_arithmetic_prop_lem_12 (p.P j) x a y b
    · exact (matrix_linear_iff_lem_1120.1 (p.sum.2 j l e b) x a).symm ▸ zero_mem _
  choose W i' c using fun j => (i j).tendsto_eq_lem_400
  choose F ι π s e _ f _ g using fun j => (i j).matrix_linear_eq_lem_14106 (i' j) (c j)
  choose Q q _ using fun j => ideal_prime_surj_exists_lem (J' := (F j).y₀) (U' := ⊤) (p.P j) (s j).matrix_linear_iff_of_submodule_lem_24 (by rw [← e]; exact matrix_linear_eq_lem_9448 (s j).matrix_linear_iff_of_submodule_lem_24 _)
    (fun l z => ((p.P j).mem l).1 (by
      rw [← MatrixLinearNs1132.polynomial_rings_exists_lem (p.P j) (β := ι j * π j) (fun x a => by rw [← mulVec_mulVec, f j x a]) l, matrix_eq_lem_2100, ← mulVec_mulVec, z,
        mulVec_zero])) (eq_top_iff.2 fun x _ => ⟨_, g j x, (s j).coreArithmeticDef_34 x⟩)
  choose k hk using exp_norm_le_lem_88 hc ext mv
  refine ⟨∑ j, k (p.r j), fun E cm le h => core_arithmetic_le_lem_5026 cm (fun j => (s j).hom (e j)) (fun j x => ⟨_, (s j).coreArithmeticDef_34 x⟩) (fun x a y _ => ?_)
    fun j => ?_⟩
  · have : ⨆ j, p.U j ≤ LinearMap.ker (ad D.L ℚ x).mulVecLin := iSup_le fun j u b => by
      rw [LinearMap.mem_ker, mulVecLin_apply, ← f j u b, mulVec_mulVec, (s j).polynomial_rings_eq_lem_3548, a, sum_eq_zero_lem_176, Matrix.mul_zero, zero_mulVec]
    rw [matrix_eq_lem_1910, matrix_eq_lem_2154, show ad D.L ℚ x = 0 from ext_of_mulVec_single fun l =>
      (LinearMap.mem_ker.1 (this (p.sum.1.ge trivial))).trans (zero_mulVec _).symm, show submoduleMatrixMatrixDef_2 0 = 0 from matrix_sum_eq_zero_lem_10, zero_mulVec, neg_zero]
  · obtain ⟨D', φ, -, a, b, P', x, y⟩ := hk _ (Q j) p.cm cm le (le_trans (Nat.mul_le_mul_right _
      (Finset.single_le_sum (f := fun j => k (p.r j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))) h)
    obtain ⟨-, t1, t2, σ, matrix_linear_le_lem_2088⟩ := p.core_arithmetic_eq_lem_18274 j
    obtain ⟨σ', matrix_linear_lt_lem_352⟩ := (y σ).2 _ matrix_linear_eq_lem_718
    exact ⟨D', _, a, b, IsFinrankMatrixExistsPred6 P' cm ⟨x, t1, t2, σ', by rwa [matrix_linear_lt_lem_352, q]⟩, fun _ σ ν w => (y σ).2 ν (matrix_linear_eq_lem_6266 (y σ).1 w)⟩

theorem matrix_linear_eq_of_matrix_lem_116 {s : ℕ} {B : Matrix (Fin s) (Fin s) ℤ} (h : Is A B) (b : B.IsSymm) : Aᵀ = A ∧ r = s := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨by simpa [IsSymm] using b.submatrix e, Fin.equiv_iff_eq.1 ⟨e⟩⟩
theorem matrix_linear_eq_lem_9412 : IsArtinGaloisEqPred978 := fun hc _ core_arithmetic_eq_lem_13896 ext tensor_liouville_eq_lem_910 dec mvpoly_poly_ideal_mem_lem_34 matrix_linear_mem_of_mvpoly_poly_lem_134 _ up D => by
  obtain ⟨m, F, π, a, b⟩ := dec D
  have one : ∀ j, ∃ G α z E, SchemesCurvesNs922 (F j) G α z ∧ Nonempty (CoreArithmeticNs228 G E) := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y⟩ := core_arithmetic_eq_lem_13896 _ _ _ (F j).mem (a j).1
    have x' := connectedComponentIn_subset _ _ x
    obtain ⟨n, L, φ, e1, e2, Q, f, e⟩ := ext _ _ _ x' _ _ _ P E cm cm le_rfl
    have ConvexMeasureNs1902 : J ≠ 0 := fun z => (a j).2.1 (matrix_linear_eq_zero_lem_128 (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (F j).mem)))
    obtain ⟨σ, s⟩ := matrix_linear_exists_lem_1004 P x' ConvexMeasureNs1902
    let G : PolynomialRingsNs280 := ⟨n, L, _, e2⟩
    have l : SchemesCurvesNs922 (F j) G _ 0 := matrix_linear_prop_of_inj_lem_40 hc (matrix_linear_eq_of_matrix_lem_318 e1) (inj_prop_of_matrix_lem_2 e1.1) x (core_arithmetic_eq_lem_3774 φ ▸ e2) (core_arithmetic_eq_lem_3774 φ ▸ mem_connectedComponentIn e2)
    have t : Aᵀ = A ∧ 2 ≤ r → ∃ G α z E, SchemesCurvesNs922 (F j) G α z ∧ Nonempty (CoreArithmeticNs228 G E) := fun t =>
      ⟨G, _, _, E, l, ⟨IsFinrankMatrixExistsPred6 (D := G) Q cm ⟨f, t.1, t.2, σ, e ▸ s⟩⟩⟩
    rcases tensor_liouville_eq_lem_910 r A (Set.range P.μ) P.matrix_linear_le_lem_378.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, s⟩ with h | h | h | h
    · obtain ⟨G', α, z, u, v⟩ := mvpoly_poly_ideal_mem_lem_34 G E r A Q cm f (fun z => s (funext fun i => by
        have := Q.matrix_linear_eq_lem_5466 σ i
        rw [show mvpoly_poly_eq_lem_10 (matrixMatrixDef_34 φ *ᵥ J) = 0 from funext fun k => ofReal_eq_zero.2 (congrFun z k), matrix_linear_le_of_matrix_lem_2, sum_eq_zero_lem_176, zero_mulVec, e] at this
        simpa using (smul_eq_zero.1 this.symm).resolve_right (MatrixLinearNs1132.matrix_linear_ne_zero_of_matrix_lem_2 Q σ i))) (e ▸ h)
      exact ⟨G', _, _, E, matrix_linear_eq_lem_12502 l u, v⟩
    · exact t ((matrix_linear_eq_of_matrix_lem_116 h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega)
    · exact t ((matrix_linear_eq_of_matrix_lem_116 h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega)
    · exact t ⟨(matrix_linear_eq_of_matrix_lem_116 h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
  choose G α z E' l p using one
  choose k hk using fun j => up _ _ (p j)
  obtain ⟨G₀, ι, ρ, d⟩ := matrix_linear_exists_lem_946 G
  obtain ⟨γ, -, g⟩ := d.core_arithmetic_exists_of_log_surj_lem (fun j => (a j).2.2.1) b l
  classical
  obtain ⟨r, E, r1, r2, cm, sp, e⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 (Finset.univ.image E') (G₀.n + ∑ j, k j) fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact (p j).some.cm
  obtain ⟨D', β, x, y, q, w⟩ := core_arithmetic_le_lem_5026 cm (fun j => (d.matrix_linear_le_lem_2338 j).hom (d.sumDef_200 j)) (fun j x => ⟨_, (d.matrix_linear_le_lem_2338 j).coreArithmeticDef_34 x⟩) (fun x h y _ => by
    rw [matrix_sum_eq_lem_142 d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    hk j E cm t.1 (le_trans (Nat.mul_le_mul_right _ (le_add_left
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) t.2)
  refine ⟨D', _, _, _, matrix_linear_eq_lem_12502 g x, ⟨y, E, q, w, r, r1, r2, fun ν n1 polynomial_rings_not_lem_24 f f1 f2 => sp ν n1 polynomial_rings_not_lem_24 f f1 (f2.trans
    (le_add_right (β.mulVecLin.finrank_range_le.trans_eq (finrank_fin_fun ℚ))))⟩, fun u _ => ?_⟩
  rw [add_zero, matrix_eq_lem_2850, ← mulVec_mulVec, ← mulVec_add, LinearMap.range_eq_map, submodule_mem_lem_98]
  exact ⟨_, matrix_linear_mem_lem_2534, rfl⟩
end PureShimura.Top.U
