import Proofs.CombinatoricsGraph.CoreArithmeticNs2522ExpLe200
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticLt

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex Arithmetic2.AbelianHeights CombinatoricsGraphNs334

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem card_le_lem_518 (hM : M ≠ 0) (p : CoreArithmeticNs160 g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → MatrixLinearNs1568 (Fin g) M → MatrixLinearNs1568 (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.combinatorics_graph_eq_lem_258 b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| CoreArithmeticNs160.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (MatrixLinearNs1568 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem norm_eq_lem_56 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (b c : MatrixLinearNs1568 (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖coreArithmeticDef_2526 c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.combinatorics_graph_eq_lem_258 b) (by positivity), norm_eq_one_of_pow_eq_one (abs_ne_zero_lem_282 c) (by positivity)⟩

private theorem norm_eq_of_matrix_lem_30 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (h : MatrixLinearNs1282 Ω) (b : MatrixLinearNs1568 (Fin g) M) :
    ‖s.null Ω b‖ = ‖CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 (s.map b))‖ := by
  rw [CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 h.1, norm_mul, norm_mul, (norm_eq_lem_56 hM s b b).1,
    (norm_eq_lem_56 hM s b _).2, one_mul, one_mul]

private theorem norm_eq_lem_128 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (h : MatrixLinearNs1282 Ω) (f : Frame g M) :
    ‖s.sum_eq_lem_32 Ω f‖ = ‖detMatrixDef_2 Ω fun i => IsConvexMeasureExistsPred2 (s.map (f i))‖ ^ 4 := by
  rw [CoreArithmeticNs160.sum_eq_lem_32, prod_eq_lem_154 h, norm_pow, norm_mul, norm_mul, norm_prod, norm_prod,
    Finset.prod_eq_one fun i _ => (norm_eq_lem_56 hM s (f i) (f i)).1,
    Finset.prod_eq_one fun i _ => (norm_eq_lem_56 hM s (f i) _).2, one_mul, one_mul]
  rfl

private theorem matrix_linear_ne_zero_of_matrix_lem {s t : CoreArithmeticNs160 g M} {W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.CoreArithmeticNs3616 Ω W)
    (ht : t.CoreArithmeticNs3616 Ω Z) (n : ℂ) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z ∧
      n • s.sum_eq_lem_32 W = c ^ (4 * abelianHeightsDef_282 g) • n • t.sum_eq_lem_32 Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := hs
  obtain ⟨d, hd, k₁, k₂⟩ := ht
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · rw [smul_comm, mul_pow, mul_smul, ← k₂, h₂, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hc)]

private theorem abs_eq_lem_400 (b : MatrixLinearNs1568 (Fin g) M) (t : Option (matrixDef_580 g)) :
    CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} (M ^ 2 + 2 + 2 * g) fun ξ =>
      M ^ 2 * matrixMatrixDef_232 (matrixSumDef M ξ) (IsConvexMeasureExistsPred2 b) t := by
  have key := abs_sum_eq_lem_8 (A := M ^ 2 + 2) b (p := fun v => t.elim (M ^ 2) fun q => v q.1.1 * v q.1.2)
    (w := fun l => M ^ 2 * t.elim 1 fun q => IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l q.1.1 * IsIdealCardAbsExistsPred (IsConvexMeasureExistsPred2 b) l q.1.2) (fun v n h => ?_)
    (fun v l h => ?_) fun Ω h => ?_
  · exact key.congr fun ξ _ => by simp only [sum_eq_lem_1056, mul_assoc, tsum_mul_left]
  · cases t with
    | none =>
      rw [Option.elim_none, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    | some q =>
      rw [Option.elim_some, Int.natAbs_mul]
      refine (Nat.mul_le_mul (h _) (h _)).trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)))
      nlinarith
  · cases t with
    | none => simp
    | some q =>
      simp only [Option.elim_some, Int.cast_mul, ← h]
      ring
  · simp only [mul_assoc]
    refine Summable.mul_left _ ?_
    cases t with
    | none => simpa using (norm_eq_lem_406 h.2 (IsConvexMeasureExistsPred2 b) []).of_norm
    | some q => simpa using (norm_eq_lem_406 h.2 (IsConvexMeasureExistsPred2 b) [q.1.1, q.1.2]).of_norm

private theorem core_arithmetic_ne_zero_lem_370 (hM : M ≠ 0) (b : MatrixLinearNs1568 (Fin g) M) : IsOfFinOrder (coreArithmeticDef_2526 b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, abs_ne_zero_lem_282 b⟩

private theorem combinatorics_graph_prop_lem_1488 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (b : MatrixLinearNs1568 (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.combinatorics_graph_eq_lem_258 b⟩

private theorem card_le_lem_990 (g : ℕ) : Fintype.card (Option (matrixDef_580 g)) = witt_subspace_eq_lem_694 g := by
  rw [Fintype.card_option, card_eq_lem_556, witt_subspace_eq_lem_694]

private theorem card_abs_ne_zero_lem_2 (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
  rw [Sym2.card, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

private theorem abs_exists_lem_484 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (b : MatrixLinearNs1568 (Fin g) M) :
    CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} (infPlaceAbsInfPlaceDef g M) fun ξ => s.null (matrixSumDef M ξ) b := by
  refine ((((combinatorics_graph_eq_lem_328 g M (s.map b) none).combinatorics_graph_eq_lem_8 (core_arithmetic_ne_zero_lem_370 hM (s.map b))).combinatorics_graph_eq_lem_8
    (combinatorics_graph_prop_lem_1488 hM s b)).congr fun ξ hξ => ?_).mono (le_trans ?_
      (show (witt_subspace_eq_lem_694 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) ≤ _ by unfold infPlaceAbsInfPlaceDef; omega))
  · rw [CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 hξ.1, matrix_linear_eq_lem_10374 hξ.1, Option.elim_none, one_mul]
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem card_abs_exists_lem_10 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) (f : Frame g M) :
    CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} (infPlaceAbsInfPlaceDef g M) fun ξ =>
      (M ^ (8 * witt_subspace_eq_lem_694 g) : ℕ) * s.sum_eq_lem_32 (matrixSumDef M ξ) f := by
  have diff_det_eq_of_matrix_lem_6 := CombinatoricsGraphNs868.det (F := fun ξ => of fun i j => M ^ 2 * matrixMatrixDef_232 (matrixSumDef M ξ) (IsConvexMeasureExistsPred2 (s.map (f i))) j)
    fun i j => abs_eq_lem_400 (s.map (f i)) j
  have h1 : IsOfFinOrder (∏ i, s.phase (f i)) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => combinatorics_graph_prop_lem_1488 hM s _
  have h2 : IsOfFinOrder (∏ i, coreArithmeticDef_2526 (s.map (f i))) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => core_arithmetic_ne_zero_lem_370 hM _
  refine ((((diff_det_eq_of_matrix_lem_6.combinatorics_graph_eq_lem_8 h2).combinatorics_graph_eq_lem_8 h1).pow 4).congr fun ξ hξ => ?_).mono (le_trans ?_
    (show 4 * ((witt_subspace_eq_lem_694 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) + (witt_subspace_eq_lem_694 g).factorial) ≤ _ by
      unfold infPlaceAbsInfPlaceDef; omega))
  · have e : (of fun i j => (M : ℂ) ^ 2 * matrixMatrixDef_232 (matrixSumDef M ξ) (IsConvexMeasureExistsPred2 (s.map (f i))) j) =
        (M : ℂ) ^ 2 • of fun i j => matrixMatrixDef_232 (matrixSumDef M ξ) (IsConvexMeasureExistsPred2 (s.map (f i))) j := rfl
    rw [e, det_smul, CoreArithmeticNs160.sum_eq_lem_32, prod_eq_lem_154 hξ, detMatrixDef_2, card_le_lem_990]
    simp only [Function.comp]
    push_cast
    ring
  · rw [card_le_lem_990]
    nlinarith [card_abs_ne_zero_lem_2 g, Nat.mul_le_mul_left (witt_subspace_eq_lem_694 g) (card_abs_ne_zero_lem_2 g), Nat.zero_le (M ^ 2)]

private theorem norm_le_lem_1144 (hM : M ≠ 0) (s : CoreArithmeticNs160 g M) {ξ : Sym2 (Fin g) → ℂ}
    (h : MatrixLinearNs242 (1 / (4 * (g + 1).factorial : ℕ)) (matrixSumDef M ξ)) :
    (∀ b, ‖s.null (matrixSumDef M ξ) b‖ ≤ infPlaceAbsInfPlaceDef g M) ∧
      ∀ f, ‖(((M ^ (8 * witt_subspace_eq_lem_694 g) : ℕ) : ℂ) • s.sum_eq_lem_32 (matrixSumDef M ξ)) f‖ ≤ infPlaceAbsInfPlaceDef g M := by
  have MatrixLinearNs1918 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have k := h.sumDef_8 (by positivity)
  generalize matrixSumDef M ξ = Ω at h k ⊢
  have IsMvpolyPolyCardExistsPred10 : ∀ a t, ‖matrixMatrixDef_232 Ω a t‖ ≤ (12 ^ (4 * (g + 1).factorial * g) : ℕ) := fun a t =>
    (norm_le_lem_460 MatrixLinearNs1918 h a t).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])
  have le : M ^ (8 * witt_subspace_eq_lem_694 g) * ((witt_subspace_eq_lem_694 g).factorial *
      (12 ^ (4 * (g + 1).factorial * g)) ^ witt_subspace_eq_lem_694 g) ^ 4 ≤ infPlaceAbsInfPlaceDef g M := by
    unfold infPlaceAbsInfPlaceDef
    omega
  have abelianHeightsDef_526 : witt_subspace_eq_lem_694 g ≠ 0 := Nat.succ_ne_zero _
  generalize 12 ^ (4 * (g + 1).factorial * g) = C at IsMvpolyPolyCardExistsPred10 le
  generalize infPlaceAbsInfPlaceDef g M = A at le ⊢
  refine ⟨fun b => ?_, fun f => le_trans ?_ (Nat.cast_le.2 le)⟩
  · rw [norm_eq_of_matrix_lem_30 hM _ k, ← core_arithmetic_eq_lem_7624 k.1]
    exact (IsMvpolyPolyCardExistsPred10 _ _).trans (Nat.cast_le.2 (le_trans ((((Nat.le_self_pow abelianHeightsDef_526 C).trans
      (Nat.le_mul_of_pos_left _ (witt_subspace_eq_lem_694 g).factorial_pos)).trans (Nat.le_self_pow four_ne_zero _)).trans
        (Nat.le_mul_of_pos_left _ (pow_pos hM.bot_lt _))) le))
  · rw [Pi.smul_apply, norm_smul, norm_eq_lem_128 hM _ k, Complex.norm_natCast]
    have d : ‖detMatrixDef_2 Ω fun i => IsConvexMeasureExistsPred2 (s.map (f i))‖ ≤ ((witt_subspace_eq_lem_694 g).factorial * C ^ witt_subspace_eq_lem_694 g : ℕ) :=
      (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => IsMvpolyPolyCardExistsPred10 _ _).trans_eq (by
        rw [card_le_lem_990, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow])
    rw [Nat.cast_mul, Nat.cast_pow _ 4]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d 4) (Nat.cast_nonneg _)

theorem CombinatoricsGraphStruct22 (hL : coreArithmeticDef_2564 g ≤ M) (h₂ : Even M) : ∃ (S : Type) (_ : Fintype S)
    (X : CombinatoricsGraphNs98 (Sym2 (Fin g)) (MatrixLinearNs1568 (Fin g) M) Unit (Frame g M) S (4 * abelianHeightsDef_282 g) 0),
      X.Sized2 (infPlaceAbsInfPlaceDef g M) ∧ (∀ χ, PolynomialRingsNs452 χ → X.IsExpNormExistsPred4 χ (Real.pi / (32 * (g + 1).factorial))) ∧
      X.ConvexMeasureConeNs24 (16 * Real.pi * witt_subspace_eq_lem_694 g * g ^ 2 / M ^ 2) ∧ ∃ (s : S) (n : ℂ), ∀ Ω, MatrixLinearNs1282 Ω → ∃ ξ ∈ X.domain,
        X.base s ξ = matrixDef_668 M Ω ∧ X.fibre s ξ = 1 ∧ X.form s ξ = fun f => n * matrixDetMatrixDef_8 M Ω f ^ 4 := by
  have low := fun Ω => exp_norm_le_of_matrix_lem_36 hL (Ω := Ω)
  replace hL : coreArithmeticDef_1530 g ≤ M := le_trans (Nat.le_add_right _ _) hL
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold coreArithmeticDef_1530; positivity) hL).ne'
  obtain ⟨fin, card⟩ := card_le_lem_518 (g := g) hM CoreArithmeticNs160.CoreArithmeticNs44
  let := Fintype.ofFinite {s : CoreArithmeticNs160 g M // s.CoreArithmeticNs44}
  have MatrixLinearNs1918 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, CombinatoricsGraphNs10 Ω → MatrixLinearNs242 (2 / (4 * (g + 1).factorial : ℕ)) Ω :=
    (matrix_abs_prop_lem g).val_fld_1818
  have two : (g + 1) ^ 2 ≤ infPlaceAbsInfPlaceDef g M :=
    le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      (show (witt_subspace_eq_lem_694 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) ≤ _ by unfold infPlaceAbsInfPlaceDef; omega)
  have one : (1 : ℝ) ≤ infPlaceAbsInfPlaceDef g M := Nat.one_le_cast.2 (le_trans (Nat.one_le_pow _ _ g.succ_pos) two)
  have unit : ∀ B, CombinatoricsGraphNs868 {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)} B fun ξ => sumDef_510 (0 : Sym2 (Fin g) →₀ ℕ) ξ * 1 := fun B =>
    ((CombinatoricsGraphNs868.const IsOfFinOrder.one).congr fun ξ _ => by simp [sumDef_510]).mono B.zero_le
  let X : CombinatoricsGraphNs98 (Sym2 (Fin g)) (MatrixLinearNs1568 (Fin g) M) Unit (Frame g M) {s : CoreArithmeticNs160 g M // s.CoreArithmeticNs44}
      (4 * abelianHeightsDef_282 g) 0 :=
    { domain := {ξ | MatrixLinearNs1282 (matrixSumDef M ξ)}
      reduced := {ξ | CombinatoricsGraphNs10 (matrixSumDef M ξ)}
      base := fun s ξ => s.1.null (matrixSumDef M ξ)
      fibre := fun _ _ => 1
      form := fun s ξ => ((M ^ (8 * witt_subspace_eq_lem_694 g) : ℕ) : ℂ) • s.1.sum_eq_lem_32 (matrixSumDef M ξ)
      denominator := 0
      size := fun ξ => matrixSumMatrixDef_2 (matrixSumDef M ξ)
      isOpen := cont_abs_eq_lem_4
      isPreconnected := convex_abs_eq_lem_2
      val_fld_4358 := fun ξ hξ => CombinatoricsGraphNs10.absDef_314 hξ
      abelian_heights_mem_lem_42 := fun ξ hξ t ht => matrix_linear_le_lem_154 hξ ht
      prop_fld_250 := fun s b => ⟨_, abs_exists_lem_484 hM s.1 b⟩
      prop_fld_386 := fun _ _ => ⟨0, unit 0⟩
      card_abs_exists_lem_10 := fun s f => ⟨_, (card_abs_exists_lem_10 hM s.1 f).congr fun _ _ => (one_mul _).symm⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM k₁.1
        obtain ⟨c, hc, e₁, e₂⟩ := matrix_linear_ne_zero_of_matrix_lem h₃ k₃ (M ^ (8 * witt_subspace_eq_lem_694 g) : ℕ)
        exact ⟨val_fld_48, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := witt_subspace_prop_of_prime_spectrum_ideal_lem h₁
        obtain ⟨t, k₃, k₄⟩ := combinatorics_graph_prop_lem_666 hM h₂ h₁ k₂
        obtain ⟨val_fld_48, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM k₁.symm
        obtain ⟨c, hc, e₁, e₂⟩ := matrix_linear_ne_zero_of_matrix_lem h₃ k₄ (M ^ (8 * witt_subspace_eq_lem_694 g) : ℕ)
        exact ⟨⟨t, k₃⟩, val_fld_48, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      upper := ⟨M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial), infPlaceAbsInfPlaceDef g M,
        {ξ | MatrixLinearNs242 (1 / (4 * (g + 1).factorial : ℕ)) (matrixSumDef M ξ)},
        fun ξ hξ x => le_trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) (im _ hξ x),
        fun ξ hξ => MatrixLinearNs242.sumDef_8 (by positivity) hξ, fun ξ hξ B hB t ht => (im _ hξ).shift MatrixLinearNs1918 hB ht,
        fun s ξ hξ => ⟨(norm_le_lem_1144 hM s.1 hξ).1, fun _ => norm_one.trans_le one,
          (norm_le_lem_1144 hM s.1 hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := CombinatoricsGraphNs10.norm_exists_lem_194 hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjective b
        exact ⟨⟨a, hb.trans_eq (norm_eq_of_matrix_lem_30 hM _ (CombinatoricsGraphNs10.absDef_314 hξ) a).symm⟩, (), by norm_num⟩
      compact := fun t => ⟨_, compact_abs_mem_of_matrix_lem hM (compact_abs_le_lem_2 g t), fun ξ hξ => hξ.1.absDef_314,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      prop_fld_526 := fun s ξ hξ u _ v hd _ => by
        refine matrix_linear_ne_zero_lem_468 hM (CombinatoricsGraphNs10.combinatorics_graph_eq_zero_of_has_deriv_lem_2 hξ hL (matrix_linear_eq_lem_8514 v) (c := u) fun b => ?_)
        obtain ⟨a, rfl⟩ := s.1.surjective b
        have p := norm_eq_lem_56 hM s.1 a (s.1.map a)
        have p0 : s.1.phase a * coreArithmeticDef_2526 (s.1.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (s.1.phase a * coreArithmeticDef_2526 (s.1.map a))⁻¹
        simp only [CoreArithmeticNs160.null, core_arithmetic_eq_lem_9660 (matrix_linear_eq_lem_8514 _), ← mul_assoc (s.1.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [matrix_lt_lem_158] using k }
  have c₂ : Fintype.card (MatrixLinearNs1568 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : M ^ (2 * g) ≤ M ^ (2 * g * witt_subspace_eq_lem_694 g) :=
    Nat.pow_le_pow_right hM.bot_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have sized : X.Sized2 (infPlaceAbsInfPlaceDef g M) :=
    { card := ⟨(card_abs_ne_zero_lem_2 g).trans two, by unfold infPlaceAbsInfPlaceDef; omega, Nat.one_le_cast.1 one, by
        rw [Fintype.card_fun, card_le_lem_990, show Fintype.card (CoreArithmeticNs3768 g M) = _ from c₂, ← pow_mul, infPlaceAbsInfPlaceDef]
        omega, by rw [← Nat.card_eq_fintype_card, infPlaceAbsInfPlaceDef]; omega⟩
      degree := by simp [X]
      base := fun s a => abs_exists_lem_484 hM s.1 a
      fibre := fun _ _ => unit _
      form := fun s f => (card_abs_exists_lem_10 hM s.1 f).congr fun _ _ => (one_mul _).symm
      upper := fun ξ hξ B hB t ht => by
        have k := (im _ hξ).shift MatrixLinearNs1918 (le_trans (by unfold infPlaceAbsInfPlaceDef; omega) hB) ht
        exact ⟨MatrixLinearNs242.sumDef_8 (by positivity) k, fun s => ⟨(norm_le_lem_1144 hM s.1 k).1,
          fun _ => norm_one.trans_le one, (norm_le_lem_1144 hM s.1 k).2⟩⟩ }
  obtain ⟨s, s₁, s₂⟩ := CoreArithmeticNs160.core_arithmetic_eq_lem_7642 (g := g) (M := M)
  refine ⟨_, _, X, sized, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    ⟨(1 / 2 * (1 / M ^ 2) ^ witt_subspace_eq_lem_694 g) ^ 4, by positivity, fun t ξ hξ => ?_⟩,
    ⟨s, s₁⟩, (M ^ (8 * witt_subspace_eq_lem_694 g) : ℕ), fun Ω h_step_hyp_61992 => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.IsAbsExistsPred210 χ hχ (core_arithmetic_eq_lem_118 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (norm_eq_of_matrix_lem_30 hM _ (CombinatoricsGraphNs10.absDef_314 hξ) _).trans_le (CombinatoricsGraphNs10.exp_norm_le_lem_34 hξ ha)⟩
  · obtain ⟨f, hf⟩ := low _ hξ
    obtain ⟨f, rfl⟩ := t.1.surjective.comp_left f
    refine ⟨f, ?_⟩
    change _ * Real.exp (-(_ * matrixSumMatrixDef_2 (matrixSumDef M ξ))) ≤ ‖((M ^ (8 * witt_subspace_eq_lem_694 g) : ℕ) : ℂ) • t.1.sum_eq_lem_32 (matrixSumDef M ξ) f‖
    rw [norm_smul, norm_eq_lem_128 hM _ (CombinatoricsGraphNs10.absDef_314 hξ), Complex.norm_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (pow_pos hM.bot_lt _)))
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hf 4)
    rw [mul_pow _ (Real.exp _), ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  · obtain ⟨ξ, rfl⟩ := matrix_linear_exists_of_matrix_lem_44 hM h_step_hyp_61992.1
    exact ⟨ξ, h_step_hyp_61992, (s₂ _).1, rfl, congrArg (((M ^ (8 * witt_subspace_eq_lem_694 g) : ℕ) : ℂ) • ·) (s₂ _).2⟩

end CoreArithmeticNs2522
