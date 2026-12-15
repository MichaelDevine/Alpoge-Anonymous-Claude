import Proofs.MatrixLinear.VariantsMatrixLinearNs2040
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticStruct224
import Proofs.CoreArithmetic.MatrixLinearNs86SumMem1014
import Proofs.CoreArithmetic.MatrixLinearNs86CoreArithmeticEqPart5
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

namespace Arithmetic2.CoreArithmeticNs3662.Variants

open Module MatrixLinearNs86
open scoped Classical NNReal

set_option linter.unusedVariables false

theorem matrix_linear_eq_lem_6224 (cl : LinearRecurrenceNs64) (co : IsMatrixLinearIffPred34) {L : Type} [Field L] {S : MatrixLinearNs2202 L} {z : ∀ β : S.CoreArithmeticNs3758, S.K β.1}
    (hz : ∀ β : S.CoreArithmeticNs3758, β.2.nat_deg_exists_lem (z β) = 1) {β : S.CoreArithmeticNs3758} {e : ℕ → S.K β.1} (he : MatrixLinearNs2040 (S.X β.1) 1 β.2 (z β) e) (j : ℕ)
    (γ : S.CoreArithmeticNs3758) (i : ℕ) : IsCoreArithmeticEqPred1172 S 1 z γ (matrix_linear_eq_lem_8260 i) (Pi.single β.1 (e (j + 1))) = if β = γ ∧ j + 1 = i then 1 else 0 := by
  obtain ⟨a, P⟩ := β
  obtain ⟨a', Q⟩ := γ
  by_cases h : a = a'
  · subst h
    simpa [IsCoreArithmeticEqPred1172] using matrix_linear_eq_lem_2870 (S.X a) cl co (z := fun P => z ⟨a, P⟩) (fun P => hz ⟨a, P⟩) he j Q i
  · rw [IsCoreArithmeticEqPred1172, Pi.single_eq_of_ne (Ne.symm h), if_neg fun c => h (congrArg Sigma.fst c.1), ← core_arithmetic_iff_lem_474 _ co (hz _),
      map_zero]

theorem matrix_linear_mem_lem_1452 (cl : LinearRecurrenceNs64) (artin_galois_le_lem_818 : CoreArithmeticNs3288) {L : Type} [Field L] {S : MatrixLinearNs2202 L} {E : ∀ i, SchemesCurvesNs8 L (S.K i)}
    (hE : ∀ β ∈ S.convexMeasureDef_14, E β.1 β.2 = 0) {f : ∀ i, S.K i} (hf : ∀ i, f i ∈ (S.X i).R 1 (E i)) : f ∈ S.CoreArithmeticStepNs2 1 E := by
  obtain ⟨-, matrix_linear_eq_lem_2250, ge, -⟩ := artin_galois_le_lem_818.skel L S
  refine Submodule.subset_span ⟨fun i => core_arithmetic_le_lem_4722 _ cl 1 (fun P => ?_) (hf i), fun β hβ => ?_⟩
  · rw [Finsupp.add_apply, one_smul, matrix_linear_eq_lem_2250]
    split_ifs <;> omega
  · have a : ∀ γ ∈ S.convexMeasureDef_14, γ.2.val (f γ.1 * S.gen γ ^ (1 : ℤ)) = 0 := fun γ hγ => by
      have : γ.2.suppSumProdDef 1 (f γ.1 * S.gen γ) := γ.2.sum_mem_lem_1812 (by rw [matrix_linear_eq_lem_2250, if_pos hγ, hE γ hγ]; omega)
        (γ.2.matrix_linear_le_lem_176 cl.val_eq_lem_308 ((artin_galois_iff_lem_136 cl).1 (hf _) γ.2) (Or.inr (ge γ).2.ge))
      rw [zpow_one, (γ.2.matrix_linear_iff_lem_4 cl (γ.2.sum_mem_lem_1812 zero_le_one this)).2 this]
    rw [a β hβ, a _ (S.artin_galois_ne_zero_lem_92.2 hβ), mul_zero]

theorem matrix_linear_mem_lem_252 (fl : MatrixLinearStruct368) (matrixLinearDef_486 : SumStruct26) (cc : IsTensorLiouvilleEventuallyPred) (wi : WittSubspaceNs46) (cl : LinearRecurrenceNs64) (artin_galois_le_lem_818 : CoreArithmeticNs3288)
    (co : IsMatrixLinearIffPred34) (la : IsMatrixLinearExistsPred214) (abs_ne_zero_lem_124 : IsMatrixLinearEqZeroPred40) (matrixLinearDef_1370 : MatrixLinearStruct56) (sg : MatrixLinearStruct52) {L ι : Type} [Field L] (S : MatrixLinearNs2202 L)
    {f : ∀ i, S.K i} {π : ι → S.CoreArithmeticNs3758} {D : Finset ι} {z : ∀ β : S.CoreArithmeticNs3758, S.K β.1} {N : ℕ} (hD : IsCoreArithmeticExistsPred298 S π D)
    (hp : IsCoreArithmeticMemPred6 S f π D z N) : ∃ σ : L, ∀ n ≥ (1 : ℤ), ∀ (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i) τ,
      IsSubmodulePropPred L q (S.CoreArithmeticStepNs2 n 0) → ((∀ x ∈ D, IsCoreArithmeticMemPred38 S n (π x) z (e x)) ∨ n = 1 ∧ ∀ x ∈ D, ∀ j β i,
        IsCoreArithmeticEqPred1172 S 1 z β (matrix_linear_eq_lem_8260 i) (e x (j + 1)) = if π x = β ∧ j + 1 = i then 1 else 0) → IsCoreArithmeticPropPred50 S n f π D z N e q τ →
      2 * τ = (matrixLinearDef_210 n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.convexMeasureDef_14, IsCoreArithmeticLePred472 S f z β := by
  have := (S.polynomial_rings_mem_of_has_deriv_deriv_lem S.pos.some).val_fld_5046
  let α : (∀ i, S.K i) → S.CoreArithmeticNs3758 → ℤ → L := fun g β i => β.2.mvpoly_poly_tot_deg_exists_lem (z β) i (g β.1 * (S.X β.1).D (z β))
  let x : ∀ i, S.K i := fun i => (S.X i).x
  refine ⟨(IsAbsPropPred42 (α 1) (α (x * f)) + IsAbsPropPred42 (α f) (α x)) / 6, fun n hn e r q τ hq he hτ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := matrixLinearDef_1370 L S n z fun β => (hp β).1
  choose T hT IsMatrixSumEqPred2 using hT
  have sp : T f + T f = T 1 * T (x * f) - T (x * f) * T 1 + (T f * T x - T x * T f) :=
    LinearMap.ext fun g => funext fun i => by simpa [hT, IsCoreArithmeticEqPred2178] using CoreArithmeticNs1078.split la (S.X i) n (f i) (g i)
  have mvpolyPolyDef_720 := fun β => ((co L _ (S.X _) β.2 _ (hp β).1).2.2.2.2.1 _ _).1 (hp β).2
  have ta : IsMatrixLinearPropPred88 (fun x i => Y.c (π x) i) (T f) n (fun x => α f (π x) 1) D N e q τ := by
    convert hτ using 1
    simp only [IsCoreArithmeticPropPred50, IsMatrixLinearPropPred88, hY, hT, IsCoreArithmeticLePred472, α]
  rcases he with he | ⟨rfl, he⟩
  · obtain ⟨Γ, convexMeasureDef_662⟩ := sg L ι S n z Y π D e r q hn hY hG ap hD he hq
    have := abs_ne_zero_lem_124 L _ _ _ Y n _ Γ π D e r q _ _ _ _ _ _ _ _ N τ convexMeasureDef_662 (IsMatrixSumEqPred2 f) (IsMatrixSumEqPred2 1) (IsMatrixSumEqPred2 x) (IsMatrixSumEqPred2 (x * f)) sp
      (fun β i hi => mvpolyPolyDef_720 β i (by convert hi)) ta
    simp only [IsCoreArithmeticLePred472]
    push_cast at this ⊢
    linear_combination this / 6
  have combinatorics_graph_eq_lem_5482 : ∀ β g (j : ℕ), (∀ γ i, IsCoreArithmeticEqPred1172 S 1 z γ (matrix_linear_eq_lem_8260 i) g = if β = γ ∧ j + 1 = i then 1 else 0) →
      Y.matrix_linear_eq_of_mvpoly_poly_lem_274 g = Finsupp.single (β, j + 1) 1 := fun β g j h =>
    Finsupp.ext fun y => by simp [WittSubspaceNs1120.matrix_linear_eq_lem_8884, hY, h, Finsupp.single_apply, Prod.ext_iff]
  have := matrix_linear_prop_lem_298 fl matrixLinearDef_486 cc wi ⟨hD.1, hq.1, fun g hg => hq.2.ge (matrix_linear_mem_lem_1452 cl artin_galois_le_lem_818 (by simp) fun i =>
      (artin_galois_iff_lem_136 cl).2 fun P => (hG ⟨i, P⟩ 0 g).1 fun l hl => by
        rw [← show matrix_linear_eq_lem_8260 (-l - 1).toNat = l by rw [matrix_linear_eq_lem_8260]; omega]
        exact DFunLike.congr_fun hg (_, _)), fun i β j => ?_,
    fun β j => (matrix_linear_exists_lem_1126 _ cl co (hp β).1).elim fun e he => ⟨_, combinatorics_graph_eq_lem_5482 β _ j (matrix_linear_eq_lem_6224 cl co (fun β => (hp β).1) he j)⟩,
    fun x hx j => combinatorics_graph_eq_lem_5482 _ _ j (he x hx j), fun v => ?_⟩ (IsMatrixSumEqPred2 f) (IsMatrixSumEqPred2 1) (IsMatrixSumEqPred2 x) (IsMatrixSumEqPred2 (x * f)) sp
    (fun β i hi => mvpolyPolyDef_720 β i (by
      by_cases c : β ∈ D.image π
      · simpa [c] using (by convert hi : i < if β ∈ D.image π then 1 - (N : ℤ) else 0)
      · have : i < 0 := by simpa [c] using (by convert hi : i < if β ∈ D.image π then 1 - (N : ℤ) else 0)
        rw [if_neg c]
        split_ifs <;> omega)) ta
  · rw [show matrixLinearDef_210 1 = 1 from rfl]
    push_cast
    linear_combination this / 6
  · refine (hG β _ _).2 ((artin_galois_iff_lem_136 cl).1 ((((artin_galois_le_lem_818.skel L S).2.2.2.2.2.1 1 0 _ (by simp)).1
      (hq.2.le (Submodule.subset_span ⟨i, rfl⟩))).1 β.1) β.2) _ ?_
    simp only [Pi.zero_apply, add_zero, one_smul, (artin_galois_le_lem_818.skel L S).2.1, matrix_linear_eq_lem_8260]
    split_ifs <;> omega
  · have : ∀ i, ∃ P, (⟨i, P⟩ : S.CoreArithmeticNs3758) ∈ D.image π := fun i => by
      obtain ⟨x, hx, rfl⟩ := hD.2.2 i
      exact ⟨(π x).2, Finset.mem_image_of_mem _ hx⟩
    choose Q hQ using this
    exact (ap Q v).imp fun g hg y hy => hg y fun h => hy (by convert hQ y.1.1)

theorem core_arithmetic_eventually_lem_10 (cl : LinearRecurrenceNs64) (co : IsMatrixLinearIffPred34) {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    {X : Frame k F} {x : Place k F} {z q : F} {m : ℤ} (hz : x.nat_deg_exists_lem z = 1) (hq : q ∈ X.R 1 (Finsupp.single x m)) :
    coeff_eq_lem_6 X 1 z x (matrix_linear_eq_lem_8260 0) q = 0 := by
  obtain ⟨T, h1, h2⟩ := cl.val_fld_2920 k F X q
  rw [Finset.sum_eq_single x (fun P _ h => cl.val_fld_6264 k F X P q (by
    simpa [Finsupp.single_eq_of_ne h] using (artin_galois_iff_lem_136 cl).1 hq P)) (h1 x), (co k F X x z hz).2.2.2.2.2.2.2.2.2] at h2
  rwa [coeff_eq_lem_6, zpow_one]

theorem matrix_linear_exists_lem_1090 (cl : LinearRecurrenceNs64) (artin_galois_le_lem_818 : CoreArithmeticNs3288) (polynomial_rings_eq_lem_4466 : WittSubspaceWeightsNs4) (co : IsMatrixLinearIffPred34) (rc : IsMatrixLinearNePred) (mvpoly_poly_le_of_submodule_lem : IsCoreArithmeticExistsPred176) :
    IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∀ x, M.sp x ∉ S.convexMeasureDef_14 →
      (∀ y ∈ S.CoreArithmeticStepNs2 1 0, ∃ q ∈ X.R 1 0, IsAbsExistsPred188 X 1 b q ≤ 1 ∧ M.norm_le_lem_972 X 1 q = y) ∧
      ∃ e, MatrixLinearNs2040 X 1 x (cen M x) e ∧ (∀ j i, M.val_le_lem_110 X 1 i (e j) ≤ 1) ∧ ∀ j β i,
        IsCoreArithmeticEqPred1172 S 1 (coreArithmeticDef_2488 M) β (matrix_linear_eq_lem_8260 i) (M.norm_le_lem_972 X 1 (e (j + 1))) = if M.sp x = β ∧ j + 1 = i then 1 else 0 := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM x hx
  obtain ⟨matrix_linear_mem_lem_1776, -, -, -, -, sum_ne_zero_of_abs_lem⟩ := rc L Ω F t ht hg X b S M hM x hx
  have on := mvpoly_poly_le_of_submodule_lem L Ω F t ht hg X b S M hM x hx
  refine ⟨fun y hy => ?_, ?_⟩
  · have le : S.CoreArithmeticStepNs2 1 0 ≤ S.CoreArithmeticStepNs2 1 (M.push (Finsupp.single x 1)) := Submodule.span_mono fun f hf =>
      ⟨fun i => core_arithmetic_le_lem_4722 _ cl 1 (fun P => by
        rw [Finsupp.add_apply, Finsupp.add_apply, core_arithmetic_eq_lem_24638, core_arithmetic_eq_lem_2342 _ ⟨i, P⟩]
        split_ifs <;> simp) (hf.1 i), hf.2⟩
    obtain ⟨q, hq, core_arithmetic_eq_lem_15176, rfl⟩ := on 1 le_rfl y (le hy)
    have hq' : q ∈ X.R 1 0 := (artin_galois_iff_lem_136 cl).2 fun P => by
      by_cases c : P = x
      · subst c
        refine (core_arithmetic_iff_lem_658 X co matrix_linear_mem_lem_1776 1 0 q).2 fun l hl => (lt_or_eq_of_le (show l ≤ matrix_linear_eq_lem_8260 0 by rw [matrix_linear_eq_lem_8260]; omega)).elim
          (fun h => (core_arithmetic_iff_lem_658 X co matrix_linear_mem_lem_1776 1 _ q).1 ((artin_galois_iff_lem_136 cl).1 hq P) l (by simpa [matrix_linear_eq_lem_8260] using h))
          fun h => h ▸ core_arithmetic_eventually_lem_10 cl co matrix_linear_mem_lem_1776 hq
      · simpa [Finsupp.single_eq_of_ne c] using (artin_galois_iff_lem_136 cl).1 hq P
    exact ⟨q, hq', (matrix_linear_le_of_card_lem_8 hM polynomial_rings_eq_lem_4466 ht hg le_rfl hq' 1).2 core_arithmetic_eq_lem_15176, rfl⟩
  obtain ⟨y, hy⟩ := matrix_linear_exists_lem_1126 (S.X _) cl co (hM.par (M.sp x)).2.1
  have sp := matrix_linear_eq_lem_6224 cl co (z := coreArithmeticDef_2488 M) (fun β => (hM.par β).2.1) hy
  have ex : ∀ j : ℕ, ∃ q, q ∈ X.R 1 (Finsupp.single x (((j + 1 : ℕ) : ℤ) + 1)) ∧
      (∀ i, M.val_le_lem_110 X 1 i q ≤ 1 ∧ M.norm_le_lem_972 X 1 q i = (Pi.single (M.sp x).1 (y (j + 1)) : ∀ i, S.K i) i) ∧
      ∀ i, coeff_eq_lem_6 X 1 (cen M x) x (matrix_linear_eq_lem_8260 i) q = if i = j + 1 then 1 else 0 := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    choose! e e1 e2 matrix_linear_eq_lem_9940 using ih
    obtain ⟨q, hq, core_arithmetic_eq_lem_15176, hr⟩ := on (((j + 1 : ℕ) : ℤ) + 1) (by omega) (Pi.single (M.sp x).1 (y (j + 1))) (by
      rw [core_arithmetic_eq_lem_24638]
      refine matrix_linear_mem_lem_1452 cl artin_galois_le_lem_818 (fun β hβ => by rw [core_arithmetic_eq_lem_2342, if_neg fun c : M.sp x = β => hx (c ▸ hβ)]) fun i => ?_
      by_cases c : i = (M.sp x).1
      · subst c
        simpa using (hy (j + 1)).1
      · simp [Pi.single_eq_of_ne c])
    have norm_sum_eq_lem_28 := fun i => sum_ne_zero_of_abs_lem 1 q (core_arithmetic_eq_lem_15176 _) (fun y hy _ => by
      simpa [Finsupp.single_eq_of_ne hy] using (artin_galois_iff_lem_136 cl).1 hq y) (matrix_linear_eq_lem_8260 i)
    simp only [hr, sp, true_and] at norm_sum_eq_lem_28
    have n1 : MatrixLinearExpansionNs b.1 (coeff_eq_lem_6 X 1 (cen M x) x (matrix_linear_eq_lem_8260 (j + 1)) q)⁻¹ (1 : L) := by
      simpa [MatrixLinearExpansionNs] using CombinatoricsGraphDenseNs.combinatorics_graph_lt_lem_552 b.1 (by simpa [MatrixLinearExpansionNs] using norm_sum_eq_lem_28 (j + 1))
    have c0 : coeff_eq_lem_6 X 1 (cen M x) x (matrix_linear_eq_lem_8260 (j + 1)) q ≠ 0 := fun h => by simp [MatrixLinearExpansionNs, h] at n1
    refine ⟨(coeff_eq_lem_6 X 1 (cen M x) x (matrix_linear_eq_lem_8260 (j + 1)) q)⁻¹ • (q - ∑ l ∈ Finset.range j, coeff_eq_lem_6 X 1 (cen M x) x (matrix_linear_eq_lem_8260 (l + 1)) q • e l),
      Submodule.smul_mem _ _ (sub_mem hq (Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _
        (core_arithmetic_le_lem_4722 X cl 1 (Finsupp.single_le_single.2 ?_) (e1 l (by simpa using hl))))), fun i => ?_, fun i => ?_⟩
    · have := Finset.mem_range.1 hl
      omega
    · have a1 := sum_le_lem_716 hM (Finset.range j) (g := fun _ => 0) fun l hl => by
        simpa [(Finset.mem_range.1 hl).ne'] using core_arithmetic_le_lem_5266 hM (norm_sum_eq_lem_28 (l + 1)) (e2 l (by simpa using hl) i).1
      have a2 := core_arithmetic_le_lem_6352 hM (core_arithmetic_eq_lem_15176 i) a1.1
      simpa [a2.2, a1.2, hr] using core_arithmetic_le_lem_5266 hM n1 a2.1
    · rw [← core_arithmetic_iff_lem_474 X co matrix_linear_mem_lem_1776 1 (matrix_linear_eq_lem_8260 i), map_smul, map_sub, map_sum, Finset.sum_congr rfl fun l hl => by
        rw [map_smul, core_arithmetic_iff_lem_474, matrix_linear_eq_lem_9940 l (by simpa using hl)], core_arithmetic_iff_lem_474]
      rcases i with _ | i
      · simp [core_arithmetic_eventually_lem_10 cl co matrix_linear_mem_lem_1776 hq]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, add_left_inj, Finset.sum_ite_eq, Finset.mem_range]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne]
      · simp [c0]
      · rw [if_neg h.not_gt, if_neg h.ne', sub_zero,
          (core_arithmetic_iff_lem_658 X co matrix_linear_mem_lem_1776 1 _ q).1 ((artin_galois_iff_lem_136 cl).1 hq x) (matrix_linear_eq_lem_8260 (i + 1)) (by rw [Finsupp.single_eq_same, matrix_linear_eq_lem_8260]; omega),
          mul_zero]
  choose e e1 e2 matrix_linear_eq_lem_9940 using ex
  refine ⟨fun j => j.casesOn 0 e, ?_, ?_, fun j β i => ?_⟩
  · rintro (_ | j)
    exacts [⟨zero_mem _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ⟨e1 j, Or.inr (matrix_linear_eq_lem_9940 j)⟩]
  · rintro (_ | j) i
    exacts [by simp [ComplexAnalyticNs64.val_le_lem_110], (e2 j i).1]
  · rw [← sp, ← show M.norm_le_lem_972 X 1 (e j) = _ from funext fun i => (e2 j i).2]

def IsMatrixLinearExistsPred174 : Prop := IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ∀ n ≥ (1 : ℤ), ∀ (e : Place Ω F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ j, q j ∈ X.R n 0) →
    MatrixLinearNs1310 b (IsAbsExistsPred188 X n b) q → (∀ x ∈ D, MatrixLinearNs2040 X n x (cen M x) (e x) ∧ ∀ j i, M.val_le_lem_110 X n i (e x j) ≤ 1) →
    IsCoreArithmeticPropPred56 X n a D (cen M) N e q τ → ∃ l, MatrixLinearExpansionNs b τ l ∧
      IsCoreArithmeticPropPred50 S n (coreArithmeticDef_2802 M a) M.sp D (coreArithmeticDef_2488 M) N (fun x j => M.norm_le_lem_972 X n (e x j)) (fun j => M.norm_le_lem_972 X n (q j)) l

theorem matrix_linear_eq_lem_7796 : LinearRecurrenceNs64 → WittSubspaceWeightsNs4 → IsMatrixLinearIffPred34 → IsMatrixLinearExistsPred52 → IsMatrixLePred12 → IsMatrixLinearNePred → IsMatrixLinearLePred144 → IsMatrixLinearMemPred90 → IsMatrixLinearExistsPred174 := by
  intro cl polynomial_rings_eq_lem_4466 co lo matrix_linear_iff_lem_120 rc matrix_linear_exists_lem_470 norm_le_lem_972 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf n hn e r q τ hq hon he ⟨m, hm, hτ⟩
  have deriv_sum_eq_of_coeff_lem := fun i => (matrix_linear_exists_lem_470 L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).2 n
  have sumDef_142 : ∀ j i, M.val_le_lem_110 X n i (q j) ≤ 1 := fun j => (matrix_linear_le_of_card_lem_8 hM polynomial_rings_eq_lem_4466 ht hg hn (hq j) 1).1 ((sum_le_lem_1456 hon).1 j).le
  have sum_ne_zero_of_abs_lem : ∀ x ∈ D, ∀ h, (∀ i, M.val_le_lem_110 X n i h ≤ 1) → (∀ y ∉ D, y.suppSumProdDef (-(n * X.K y)) h) → ∀ j,
      MatrixLinearExpansionNs b.1 (coeff_eq_lem_6 X n (cen M x) x j (sum_eq_lem_6 X n a h))
        (IsCoreArithmeticEqPred1172 S n (coreArithmeticDef_2488 M) (M.sp x) j (IsCoreArithmeticEqPred2178 S n (coreArithmeticDef_2802 M a) (M.norm_le_lem_972 X n h))) := fun x hx h core_arithmetic_eq_lem_15176 hr j => by
    rw [← show M.norm_le_lem_972 X n (sum_eq_lem_6 X n a h) = _ from funext fun i => (deriv_sum_eq_of_coeff_lem i h (core_arithmetic_eq_lem_15176 i)).2]
    refine (rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)).2.2.2.2.2 n _ (deriv_sum_eq_of_coeff_lem _ h (core_arithmetic_eq_lem_15176 _)).1 (fun y hy e => ?_) j
    have h_mem_hyp_2138 : y ∉ D := fun h_mem_hyp_2138 => hy (hI.marks.1 h_mem_hyp_2138 hx e)
    exact (((lo Ω F X d a hI.lift).2 y _ (y.matrix_linear_exists_lem_1188 cl.val_fld_3306)).2.1 (hI.combinatoricsGraphDef_72.2 y h_mem_hyp_2138) h).2 n (hr y h_mem_hyp_2138)
  have euclid_norm_eq_lem_8 := fun x hx j => sum_ne_zero_of_abs_lem x hx (q j) (sumDef_142 j) fun y _ => by simpa using (artin_galois_iff_lem_136 cl).1 (hq j) y
  have tail := fun j i => sum_le_lem_716 hM (n := n) (i := i) D fun x hx => sum_le_lem_716 hM (Finset.range N) fun l _ =>
    core_arithmetic_le_lem_5266 hM (euclid_norm_eq_lem_8 x hx j (matrix_linear_eq_lem_8260 l)) ((he x hx).2 l i)
  have polynomial_rings_eq_lem : ∀ j j', ∃ l : L, MatrixLinearExpansionNs b.1 (m j j') l := fun j j' => by
    refine ((matrix_linear_iff_lem_120 L Ω F t ht hg X b S M hM).1 _).1 (((sum_le_lem_1456 hon).2 (m j) j').trans ?_)
    rw [matrix_linear_le_of_card_lem_8 hM polynomial_rings_eq_lem_4466 ht hg hn (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hq l)),
      ← sub_eq_iff_eq_add.2 (hm j)]
    exact fun i => (core_arithmetic_le_lem_6352 hM (deriv_sum_eq_of_coeff_lem i _ (sumDef_142 j i)).1 (tail j i).1).1
  choose m' hm' using polynomial_rings_eq_lem
  refine ⟨_, ?_, Matrix.of m', fun j => funext fun i => ?_, rfl⟩
  · rw [hτ]
    refine (sum_mem_lem_1656 _ fun j _ => hm' j j).add (sum_mem_lem_1656 _ fun x hx => sum_mem_lem_1656 _ fun j _ =>
      (sum_ne_zero_of_abs_lem x hx _ ((he x hx).2 j) (fun y hy => ?_) _).core_arithmetic_prop_lem_12
        (((norm_le_lem_972 L Ω F t ht hg X b S M hM d a D N hI hf).2.1 x hx).mul (core_arithmetic_le_lem_5498 _)))
    have coeff_ne_zero_of_val_lem : y ≠ x := fun h => hy (h ▸ hx)
    simpa [Finsupp.single_eq_of_ne coeff_ne_zero_of_val_lem] using (artin_galois_iff_lem_136 cl).1 ((he x hx).1 j).1 y
  · have hd := sum_le_lem_716 hM (n := n) (i := i) Finset.univ fun l _ => core_arithmetic_le_lem_5266 hM (hm' j l) (sumDef_142 l i)
    have := (core_arithmetic_le_lem_5116 hM hd.1 (tail j i).1).2
    rw [hd.2, (tail j i).2, ← hm j, (deriv_sum_eq_of_coeff_lem i _ (sumDef_142 j i)).2] at this
    simpa [Finset.sum_apply] using this

theorem submodule_exists_lem_26 (polynomial_rings_eq_lem_4466 : WittSubspaceWeightsNs4) (matrix_linear_iff_lem_120 : IsMatrixLePred12) : IsMatrixLinearPropPred62 fun L Ω F _ _ _ _ _ _ X b S M => ∀ n ≥ (1 : ℤ),
    (∀ y ∈ S.CoreArithmeticStepNs2 n 0, ∃ q ∈ X.R n 0, IsAbsExistsPred188 X n b q ≤ 1 ∧ M.norm_le_lem_972 X n q = y) → ∀ (r : ℕ) (q : Fin r → F),
    Submodule.span Ω (Set.range q) = X.R n 0 → MatrixLinearNs1310 b (IsAbsExistsPred188 X n b) q →
      IsSubmodulePropPred L (fun j => M.norm_le_lem_972 X n (q j)) (S.CoreArithmeticStepNs2 n 0) := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM n hn on r q hq hon
  have injDef_100 : ∀ j, q j ∈ X.R n 0 := fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩
  have sumDef_142 : ∀ j i, M.val_le_lem_110 X n i (q j) ≤ 1 := fun j =>
    (matrix_linear_le_of_card_lem_8 hM polynomial_rings_eq_lem_4466 ht hg (by omega) (injDef_100 j) 1).1 ((sum_le_lem_1456 hon).1 j).le
  have comb : ∀ (c : Fin r → Ω) (l : Fin r → L), (∀ j, MatrixLinearExpansionNs b.1 (c j) (l j)) → ∀ i, _ := fun c l h i =>
    sum_le_lem_716 hM (n := n) (i := i) Finset.univ fun j _ => core_arithmetic_le_lem_5266 hM (h j) (sumDef_142 j i)
  refine ⟨Fintype.linearIndependent_iff.2 fun l hl j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · refine (core_arithmetic_eq_lem_21184 (b := b) (l j)).convex_measure_mem_lem_14 ?_
    rw [MatrixLinearExpansionNs, map_zero, sub_zero]
    refine ((sum_le_lem_1456 hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ?_
    rw [(polynomial_rings_eq_lem_4466 L Ω F t ht hg X b S M hM).2.2.2.1 n (by omega) _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (injDef_100 l)), Finset.sup_lt_iff (by simp)]
    intro i _
    obtain ⟨h1, h2⟩ := comb _ l (fun j => core_arithmetic_eq_lem_21184 _) i
    exact (hM.core_arithmetic_eq_zero_lem_196 i _ h1).1 (h2.trans (by simpa [Finset.sum_apply] using congrFun hl i))
  · rintro _ ⟨j, rfl⟩
    simpa [core_arithmetic_eq_zero_lem_270] using ((polynomial_rings_eq_lem_4466 L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).1 _ (injDef_100 j) (sumDef_142 j)
  · obtain ⟨s, hs, h1, rfl⟩ := on y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq.ge hs)
    choose l hl using fun j => ((matrix_linear_iff_lem_120 L Ω F t ht hg X b S M hM).1 _).1 (((sum_le_lem_1456 hon).2 c j).trans h1)
    exact (Submodule.mem_span_range_iff_exists_fun L).2 ⟨l, funext fun i => by
      simpa [Finset.sum_apply] using (comb c l hl i).2.symm⟩

end Arithmetic2.CoreArithmeticNs3662.Variants
