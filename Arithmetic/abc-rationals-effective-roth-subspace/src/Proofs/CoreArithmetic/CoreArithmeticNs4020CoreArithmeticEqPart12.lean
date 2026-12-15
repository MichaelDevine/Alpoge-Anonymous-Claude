import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLe
import Proofs.CoreArithmetic.CoreArithmeticConeNsConeCoreArithmeticEq
import Proofs.CombinatoricsGraph.ConvexMeasureNs182CombinatoricsGraphIff
import Proofs.CombinatoricsGraph.ConvexMeasureNs72ShiftZmodLe72
import Proofs.ConvexMeasure.ConvexMeasureNs344ConeConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

namespace CoreArithmeticNs2702

theorem core_arithmetic_eq_lem_21628 {q l : ℕ} {J : Finset CombinatoricsGraphNs16} (h : val_iff_lem_8 q l ∈ J) : IsConvexMeasureEqPred184 (artinGaloisDef_50 q l) (IsPrimeLePred116 J) :=
  ConvexMeasureNs182.combinatorics_graph_eq_lem_6060 ((zmod_le_lem_72 q l).mono (by simpa using h))

theorem core_arithmetic_eq_lem_3920 {g : convexMeasureDef_312} {J : Finset CombinatoricsGraphNs16} (h : Renaming g.1 J) : IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 g (IsPrimeLePred116 J)) (IsPrimeLePred116 J) :=
  fun ω ω' e => by
    have key := (ConvexMeasureNs182.combinatorics_graph_iff_lem_340.1 h.core_arithmetic_eq_lem_90).2 ω ω' fun n hn => congrFun e ⟨n, hn⟩
    exact funext fun n => key n.1 n.2

theorem core_arithmetic_lt_lem_906 {n : ℕ} {q : ℕ → ℕ} {J : ℝ} (matrix_eq_zero_lem_168 : 1 < J) (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i)
    (norm_le_lem_540 : ∀ i, 2 ≤ q i) {a b : ℕ} (hab : a < b) (hb : b ≤ n) : q b < q a := by
  induction b with
  | zero => omega
  | succ b ih =>
    have step : q (b + 1) < q b := by
      have h1 := hq b (by omega)
      have pos : (0 : ℝ) < q (b + 1) := by exact_mod_cast (by linarith [norm_le_lem_540 (b + 1)] : 0 < q (b + 1))
      have matrix_linear_mem_of_mvpoly_poly_lem_134 : (1 : ℝ) < J ^ 45 := one_lt_pow₀ matrix_eq_zero_lem_168 (by norm_num)
      exact_mod_cast (show (q (b + 1) : ℝ) < q b by nlinarith)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hab with h | h
    · exact step.trans (ih h (by omega))
    · exact h ▸ step


theorem core_arithmetic_le_of_prime_lem_10 {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : Chain2 n q) {I : Finset CombinatoricsGraphNs16} {u : W.M.F} {e m J : ℝ} (matrix_eq_zero_lem_168 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (norm_le_lem_540 : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e) (hm : m * J ^ 5 ≤ q n) :
    ∀ r ≤ n, ∃ γ : convexMeasureDef_312, Renaming γ.1 (insert (c.name n) I) ∧ dist (γ • u) u ≤ r * e ∧
      (∀ k < n - r, convex_measure_eq_lem_1760 γ (c.X k) = c.X k) ∧
      ∀ {Γ : Type} (T : towerBound → Γ) (S : Γ → ℤ) (τ : convexMeasureDef_312), Indep T (IsPrimeLePred116 (insert (c.name n) I)) →
        (∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m) → convex_measure_eq_lem_1760 τ (IsPrimeLePred116 I) = IsPrimeLePred116 I →
        convex_measure_eq_lem_1760 τ (c.X n) = mvpolyPolyDef_12 (c.X n) (S ∘ T) →
        card_abs_prod_le_lem (fun ω => convex_measure_eq_lem_1760 τ (convex_measure_eq_lem_1760 γ (c.X (n - r))) ω ≠ mvpolyPolyDef_12 (convex_measure_eq_lem_1760 γ (c.X (n - r))) (fun ω => (p : ℤ) ^ r * S (T ω)) ω)
          ≤ r * J⁻¹ ^ 5 := by
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨1, Renaming.mvpoly_poly_eq_lem _, by simp, fun k _ => rfl, fun T S τ _ _ _ h_ne_zero_hyp_266 => ?_⟩
    refine (ConvexMeasureNs506.convex_measure_iff_lem_124 fun ω h => ?_).trans (le_of_eq (by simp [card_abs_prod_le_lem]) : card_abs_prod_le_lem (fun _ => False) ≤ _)
    apply h
    rw [Nat.sub_zero, ConvexMeasureNs182.combinatorics_graph_eq_lem_4530, h_ne_zero_hyp_266]
    simp [mvpolyPolyDef_12]
  | succ r ih =>
    intro hr
    obtain ⟨γ, h_le_hyp_12310, h_step_hyp_43054, h_step_hyp_55442, h_step_hyp_15318⟩ := ih (by omega)
    set k := n - (r + 1) with hk
    have matrix_linear_eq_lem_14132 : k < n := by omega
    have schemes_curves_mem_lem_272 : n - r = k + 1 := by omega
    let i : Fin n := ⟨k, matrix_linear_eq_lem_14132⟩
    let B := c.box i
    have val_fld_4726 : B.val_fld_4726 = c.idx k := (c.coreArithmeticDef_324 i).1
    have val_fld_2586 : B.val_fld_2586 = c.idx (k + 1) := (c.coreArithmeticDef_324 i).2
    have mvpolyPolyDef_502 : convex_measure_eq_lem_1760 (B.g p) (c.X k) = mvpolyPolyDef_12 (c.X k) fun ω => (p : ℤ) * core_arithmetic_iff_lem_206 (c.X (k + 1)) ω := by
      have := B.mvpolyPolyDef_502 p
      rw [val_fld_4726, val_fld_2586] at this
      simpa using this
    have sub : ({val_iff_lem_8 (q k) B.val_fld_4726, val_iff_lem_8 (q (k + 1)) B.val_fld_2586} : Finset CombinatoricsGraphNs16) ⊆ insert (c.name n) I := by
      rw [val_fld_4726, val_fld_2586]
      intro a ha
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact Finset.mem_insert_of_mem (hI k matrix_linear_eq_lem_14132)
      · rw [Finset.mem_singleton.1 ha]
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact Finset.mem_insert_of_mem (hI (k + 1) h)
        · have : k + 1 = n := by omega
          rw [this]
          exact Finset.mem_insert_self _ _
    refine ⟨γ * B.g p, h_le_hyp_12310.mul ((B.core_arithmetic_eq_lem_22754 p).mono sub), ?_, fun k' hk' => ?_, ?_⟩
    · rw [mul_smul]
      have h1 : dist (γ • B.g p • u) (γ • u) = dist (B.g p • u) u := _root_.dist_smul γ _ _
      have h2 := he i
      calc dist (γ • B.g p • u) u ≤ dist (γ • B.g p • u) (γ • u) + dist (γ • u) u := dist_triangle _ _ _
        _ ≤ e + r * e := by linarith
        _ = ((r + 1 : ℕ) : ℝ) * e := by push_cast; ring
    · rw [ConvexMeasureNs182.witt_subspace_eq_lem_1874]
      have coeff_ne_zero_of_val_lem : c.name k' ∉ ({val_iff_lem_8 (q k) B.val_fld_4726, val_iff_lem_8 (q (k + 1)) B.val_fld_2586} : Finset CombinatoricsGraphNs16) := by
        rw [val_fld_4726, val_fld_2586]
        have a1 := CoreArithmeticNs2702.core_arithmetic_lt_lem_906 matrix_eq_zero_lem_168 hq norm_le_lem_540 (show k' < k by omega) (by omega)
        have a2 := CoreArithmeticNs2702.core_arithmetic_lt_lem_906 matrix_eq_zero_lem_168 hq norm_le_lem_540 (show k' < k + 1 by omega) (by omega)
        have mvpoly_poly_eq_lem_1986 := norm_le_lem_540 k
        have polynomial_rings_eq_lem_4406 := norm_le_lem_540 (k + 1)
        intro hmem
        rcases Finset.mem_insert.1 hmem with h | h
        · have := congrArg Prod.fst h
          simp only [Chain2.name, val_iff_lem_8] at this
          omega
        · have := congrArg Prod.fst (Finset.mem_singleton.1 h)
          simp only [Chain2.name, val_iff_lem_8] at this
          omega
      rw [Renaming.combinatorics_graph_eq_of_disjoint_lem_20 (B.core_arithmetic_eq_lem_22754 p) (Finset.disjoint_singleton_right.2 coeff_ne_zero_of_val_lem) (zmod_le_lem_72 _ _)]
      exact h_step_hyp_55442 k' (by omega)
    · intro Γ T S τ hT hS h_step_hyp_33114 h_ne_zero_hyp_266
      set Y := convex_measure_eq_lem_1760 γ (c.X (k + 1)) with hY
      have h_step_hyp_15586 : convex_measure_eq_lem_1760 γ (c.X k) = c.X k := h_step_hyp_55442 k (by omega)
      have h_step_hyp_30222 : convex_measure_eq_lem_1760 τ (c.X k) = c.X k := convex_measure_eq_lem_7710 h_step_hyp_33114 (CoreArithmeticNs2702.core_arithmetic_eq_lem_21628 (hI k matrix_linear_eq_lem_14132))
      have form : convex_measure_eq_lem_1760 (γ * B.g p) (c.X k) = fun ω => c.X k ω + (((p : ℤ) * core_arithmetic_iff_lem_206 Y ω : ℤ) : ZMod (q k)) := by
        rw [ConvexMeasureNs182.witt_subspace_eq_lem_1874, mvpolyPolyDef_502]
        funext ω
        have := congrFun h_step_hyp_15586 ω
        simp only [convex_measure_eq_lem_1760, Function.comp_apply, mvpolyPolyDef_12] at this ⊢
        rw [this]
        rfl
      have hS' : ∀ ω, |(((p : ℤ) ^ r * S (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
        refine le_trans ?_ (hS ω)
        have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
        push_cast
        rw [pow_succ, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ))]
        have := mul_le_mul_of_nonneg_left p1
          (mul_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ r) (abs_nonneg ((S (T ω) : ℝ))))
        linarith
      have h_eq_hyp_4062 := h_step_hyp_15318 T S τ hT hS' h_step_hyp_33114 h_ne_zero_hyp_266
      rw [schemes_curves_mem_lem_272] at h_eq_hyp_4062
      have h_step_hyp_8404 : MatrixLinearNs1134 Y := (ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (norm_le_lem_540 (k + 1)) _).convex_measure_eq_lem_1760 γ
      have h_step_hyp_55572 : IsConvexMeasureEqPred184 Y (IsPrimeLePred116 (insert (c.name n) I)) := by
        have core_arithmetic_prop_lem_2620 : c.name (k + 1) ∈ insert (c.name n) I := by
          rcases Nat.lt_or_ge (k + 1) n with h | h
          · exact Finset.mem_insert_of_mem (hI (k + 1) h)
          · have : k + 1 = n := by omega
            rw [this]
            exact Finset.mem_insert_self _ _
        exact ConvexMeasureNs506.convex_measure_eq_lem_1398 (CoreArithmeticNs3634.core_arithmetic_exists_lem_398 (CoreArithmeticNs2702.core_arithmetic_eq_lem_21628 core_arithmetic_prop_lem_2620) γ)
          (CoreArithmeticNs2702.core_arithmetic_eq_lem_3920 h_le_hyp_12310)
      have h_step_hyp_10640 : Indep Y fun ω => (p : ℤ) ^ r * S (T ω) :=
        Indep.mono hT.symm h_step_hyp_55572 (CombinatoricsGraphNs104.convex_measure_exists_lem_434 T fun g => (p : ℤ) ^ r * S g)
      have h_eq_hyp_7652 := convex_measure_ne_lem_50 h_step_hyp_8404 h_step_hyp_10640 hS'
      have h_le_hyp_4192 : (q n : ℝ) ≤ q (k + 1) := by
        rcases Nat.lt_or_ge (k + 1) n with h | h
        · exact_mod_cast (CoreArithmeticNs2702.core_arithmetic_lt_lem_906 matrix_eq_zero_lem_168 hq norm_le_lem_540 h le_rfl).le
        · have : k + 1 = n := by omega
          rw [this]
      have linear_recurrence_lt_lem_2 : (0 : ℝ) < q (k + 1) := by exact_mod_cast (by linarith [norm_le_lem_540 (k + 1)] : 0 < q (k + 1))
      have h_lt_hyp_1306 : (0 : ℝ) < J := by linarith
      have wrap : m / q (k + 1) ≤ J⁻¹ ^ 5 := by
        rw [div_le_iff₀ linear_recurrence_lt_lem_2, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
        linarith
      refine (ConvexMeasureNs506.convex_measure_iff_lem_124 fun ω h => ?_).trans ((ConvexMeasureNs506.convex_measure_ne_lem_36 h_eq_hyp_4062 (h_eq_hyp_7652.trans wrap)).trans
        (le_of_eq (by push_cast; ring)))
      by_contra hc
      simp only [not_or, ne_eq, not_not] at hc
      apply h
      rw [form]
      have e1 := hc.1
      have e2 := hc.2
      have lhs : convex_measure_eq_lem_1760 τ (fun ω => c.X k ω + (((p : ℤ) * core_arithmetic_iff_lem_206 Y ω : ℤ) : ZMod (q k))) ω =
          c.X k ω + (((p : ℤ) * core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 τ Y) ω : ℤ) : ZMod (q k)) := by
        have := congrFun h_step_hyp_30222 ω
        simp only [convex_measure_eq_lem_1760, Function.comp_apply] at this ⊢
        rw [this]
        rfl
      rw [lhs]
      have matrix_linear_eq_lem_9940 : core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 τ Y) ω = core_arithmetic_iff_lem_206 Y ω + (p : ℤ) ^ r * S (T ω) := by
        rw [← e2]
        simp only [core_arithmetic_iff_lem_206]
        rw [show convex_measure_eq_lem_1760 τ Y ω = mvpolyPolyDef_12 Y (fun ω => (p : ℤ) ^ r * S (T ω)) ω from e1]
      simp only [mvpolyPolyDef_12, matrix_linear_eq_lem_9940]
      push_cast
      ring

theorem core_arithmetic_prop_of_prime_zmod_lem_18 {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ} {q : ℕ → ℕ}
    [∀ i, NeZero (q i)] (c : Chain2 n q) {I : Finset CombinatoricsGraphNs16} {u : W.M.F} {e m J : ℝ} (matrix_eq_zero_lem_168 : 1 < J)
    (hq : ∀ i < n, (q (i + 1) : ℝ) * J ^ 45 ≤ q i) (norm_le_lem_540 : ∀ i, 2 ≤ q i) (hI : ∀ i < n, c.name i ∈ I)
    (hnI : c.name n ∉ I) (hu : ConvexMeasureConeNs2 (IsPrimeLePred116 I) u) (he : ∀ k : Fin n, dist ((c.box k).g p • u) u ≤ e)
    (hm : m * J ^ 5 ≤ q n) (h_mem_hyp_1250 : (n : ℝ) ≤ J) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ IsPrimeLePred116 (insert (c.name n) I) = c.X i) {a : ℝ≥0} (ha : (a : ℝ) ≤ 2) :
    ConvexMeasureNs2114 (IsPrimeLePred116 (insert (c.name n) I)) x (a • u) (n - i) m J (4 * n * e) := by
  intro Γ T S hT hS
  set Z := IsPrimeLePred116 (insert (c.name n) I) with IsConvexMeasureExistsPred82
  have core_arithmetic_prop_lem_2620 : n - (n - (i : ℕ)) = (i : ℕ) := by omega
  obtain ⟨γ, h_le_hyp_12310, h_step_hyp_43054, -, h_step_hyp_15318⟩ := core_arithmetic_le_of_prime_lem_10 c matrix_eq_zero_lem_168 hq norm_le_lem_540 hI he hm (n - i) (by omega)
  rw [core_arithmetic_prop_lem_2620] at h_step_hyp_15318
  set S' : Γ → ℤ := fun g => S g / (p : ℤ) ^ (n - (i : ℕ))
  have log_height_le_lem_26 : ∀ ω, (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) = S (T ω) := fun ω => Int.mul_ediv_cancel' (hS ω).2
  have h_step_hyp_18058 : MatrixLinearNs1134 Z := discr_measurable_eq_lem _
  have h_step_hyp_31406 : Indep (convex_measure_eq_lem_1760 γ Z) T := Indep.mono hT.symm (core_arithmetic_eq_lem_3920 h_le_hyp_12310) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 T)
  obtain ⟨γ₁, h_step_hyp_32522, h_step_hyp_12202⟩ := CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 (h_step_hyp_18058.1.mvpoly_poly_eq_lem_28 hT.1) ((h_step_hyp_18058.convex_measure_eq_lem_1760 γ).1.mvpoly_poly_eq_lem_28 hT.1)
    (CombinatoricsGraphNs104.convex_measure_prop_lem_172 hT.symm h_step_hyp_31406 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 h_step_hyp_18058 (h_step_hyp_18058.convex_measure_eq_lem_1760 γ)) fun _ => rfl)
  have h_step_hyp_37708 : Indep (c.X n) (IsPrimeLePred116 I) :=
    convex_measure_prop_of_disjoint_lem_2 (zmod_le_lem_72 _ _) (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I) (Finset.disjoint_singleton_left.2 hnI)
  have h_step_hyp_27000 : Indep (mvpoly_poly_eq_lem_28 (c.X n) (IsPrimeLePred116 I)) T :=
    Indep.mono hT.symm (ConvexMeasureNs506.core_arithmetic_eq_lem_21136 (core_arithmetic_eq_lem_21628 (Finset.mem_insert_self _ _))
      (CoreArithmeticConeNs.combinatorics_graph_eq_lem_6060 (Finset.subset_insert _ _))) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 T)
  have h_step_hyp_46030 : Indep (c.X n) (mvpoly_poly_eq_lem_28 T (IsPrimeLePred116 I)) :=
    Indep.mono (convex_measure_ne_lem_56 h_step_hyp_37708 h_step_hyp_27000) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _)
      fun ω ω' e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  obtain ⟨τ, h_ne_zero_hyp_266, h_step_hyp_34902⟩ := convex_measure_eq_lem_5758 (f := fun ω => ((S' (T ω) : ℤ) : ZMod (q n)))
    (ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (norm_le_lem_540 n) _) h_step_hyp_46030
    (ConvexMeasureNs506.convex_measure_eq_lem_1398 (CombinatoricsGraphNs104.convex_measure_exists_lem_434 T fun g => ((S' g : ℤ) : ZMod (q n)))
      (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 T (IsPrimeLePred116 I)))
  have h_step_hyp_60502 : convex_measure_eq_lem_1760 τ T = T := funext fun ω => congrArg Prod.fst (congrFun h_step_hyp_34902 ω)
  have h_step_hyp_33114 : convex_measure_eq_lem_1760 τ (IsPrimeLePred116 I) = IsPrimeLePred116 I := funext fun ω => congrArg Prod.snd (congrFun h_step_hyp_34902 ω)
  have h_step_hyp_8504 : convex_measure_eq_lem_1760 γ₁⁻¹ T = T := by
    calc convex_measure_eq_lem_1760 γ₁⁻¹ T = convex_measure_eq_lem_1760 γ₁⁻¹ (convex_measure_eq_lem_1760 γ₁ T) := by rw [h_step_hyp_12202]
      _ = T := convex_measure_exists_lem_26 γ₁ T
  have h1 : convex_measure_eq_lem_1760 γ₁ (c.X i) = convex_measure_eq_lem_1760 γ (c.X i) := by
    rw [← hx]
    show x ∘ convex_measure_eq_lem_1760 γ₁ Z = x ∘ convex_measure_eq_lem_1760 γ Z
    rw [h_step_hyp_32522]
  have val_fld_2108 : MatrixLinearNs1134 (c.X i) := ConvexMeasureNs72.combinatorics_graph_eq_lem_2120 (norm_le_lem_540 i) _
  have h_lt_hyp_1466 : (0 : ℝ) < J := by linarith
  refine ⟨γ₁⁻¹ * τ * γ₁, ⟨?_, ?_⟩, ?_⟩
  · rw [ConvexMeasureNs182.witt_subspace_eq_lem_1874, ConvexMeasureNs182.witt_subspace_eq_lem_1874, h_step_hyp_12202, h_step_hyp_60502, h_step_hyp_8504]
  · have h_le_hyp_10430 : mvpolyPolyDef_12 (c.X i) (S ∘ T) = convex_measure_eq_lem_1760 γ₁⁻¹ (mvpolyPolyDef_12 (convex_measure_eq_lem_1760 γ₁ (c.X i)) (S ∘ T)) := by
      calc mvpolyPolyDef_12 (c.X i) (S ∘ T) = mvpolyPolyDef_12 (convex_measure_eq_lem_1760 γ₁⁻¹ (convex_measure_eq_lem_1760 γ₁ (c.X i))) (S ∘ convex_measure_eq_lem_1760 γ₁⁻¹ T) := by rw [convex_measure_exists_lem_26, h_step_hyp_8504]
        _ = convex_measure_eq_lem_1760 γ₁⁻¹ (mvpolyPolyDef_12 (convex_measure_eq_lem_1760 γ₁ (c.X i)) (S ∘ T)) := rfl
    have matrix_linear_eq_lem_2364 : Loc fun ω => convex_measure_eq_lem_1760 τ (convex_measure_eq_lem_1760 γ₁ (c.X i)) ω ≠ mvpolyPolyDef_12 (convex_measure_eq_lem_1760 γ₁ (c.X i)) (S ∘ T) ω :=
      ConvexMeasureNs72.convex_measure_eq_lem_6678 ((val_fld_2108.convex_measure_eq_lem_1760 γ₁).convex_measure_eq_lem_1760 τ).1 ((val_fld_2108.convex_measure_eq_lem_1760 γ₁).1.mvpoly_poly_eq_lem_28 hT.1)
        fun a b => a ≠ b.1 + ((S b.2 : ℤ) : ZMod (q i))
    rw [hx, ConvexMeasureNs182.witt_subspace_eq_lem_1874, ConvexMeasureNs182.witt_subspace_eq_lem_1874, h_le_hyp_10430]
    rw [show (fun ω => convex_measure_eq_lem_1760 γ₁⁻¹ (convex_measure_eq_lem_1760 τ (convex_measure_eq_lem_1760 γ₁ (c.X i))) ω ≠ convex_measure_eq_lem_1760 γ₁⁻¹ (mvpolyPolyDef_12 (convex_measure_eq_lem_1760 γ₁ (c.X i)) (S ∘ T)) ω) =
      convex_measure_eq_lem_1760 γ₁⁻¹ (fun ω => convex_measure_eq_lem_1760 τ (convex_measure_eq_lem_1760 γ₁ (c.X i)) ω ≠ mvpolyPolyDef_12 (convex_measure_eq_lem_1760 γ₁ (c.X i)) (S ∘ T) ω) from rfl,
      convex_measure_eq_lem_3330 γ₁⁻¹ matrix_linear_eq_lem_2364, h1]
    have hS' : ∀ ω, |(((p : ℤ) ^ (n - (i : ℕ)) * S' (T ω) : ℤ) : ℝ)| ≤ m := fun ω => by
      rw [log_height_le_lem_26]; exact (hS ω).1
    have key := h_step_hyp_15318 T S' τ hT hS' h_step_hyp_33114 h_ne_zero_hyp_266
    rw [show (fun ω => (p : ℤ) ^ (n - (i : ℕ)) * S' (T ω)) = S ∘ T from funext log_height_le_lem_26] at key
    refine key.trans ?_
    have hc : ((n - (i : ℕ) : ℕ) : ℝ) ≤ J := (Nat.cast_le.2 (Nat.sub_le _ _)).trans h_mem_hyp_1250
    calc ((n - (i : ℕ) : ℕ) : ℝ) * J⁻¹ ^ 5 ≤ J * J⁻¹ ^ 5 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = J⁻¹ ^ 4 := by field_simp
      _ ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ matrix_eq_zero_lem_168.le) (by norm_num)
  · have h_step_hyp_58300 : ConvexMeasureConeNs2 Z u := hu.mono (CoreArithmeticConeNs.combinatorics_graph_eq_lem_6060 (Finset.subset_insert _ _))
    have h_step_hyp_47156 : γ₁ • u = γ • u := by
      have := h_step_hyp_58300 (γ⁻¹ * γ₁) (by rw [ConvexMeasureNs182.witt_subspace_eq_lem_1874, h_step_hyp_32522, convex_measure_exists_lem_26])
      rwa [mul_smul, inv_smul_eq_iff] at this
    have h_step_hyp_13324 : τ • u = u := hu τ h_step_hyp_33114
    have e0 : 0 ≤ e := dist_nonneg.trans (he ⟨0, by omega⟩)
    have hd : dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ 2 * (n * e) := by
      have conj : dist ((γ₁⁻¹ * τ * γ₁) • u) u = dist (τ • γ₁ • u) (γ₁ • u) := by
        rw [mul_smul, mul_smul, ← _root_.dist_smul γ₁, smul_inv_smul]
      rw [conj, h_step_hyp_47156]
      have t1 : dist (τ • γ • u) (τ • u) = dist (γ • u) u := _root_.dist_smul τ _ _
      have t2 := dist_triangle (τ • γ • u) (τ • u) (γ • u)
      rw [t1, h_step_hyp_13324, dist_comm u] at t2
      have hr : ((n - (i : ℕ) : ℕ) : ℝ) * e ≤ n * e :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _)) e0
      linarith
    rw [smul_comm _ a u, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
    have a0 : (0 : ℝ) ≤ a := a.2
    have artin_galois_exists_lem_382 : 0 ≤ (n : ℝ) * e := by positivity
    calc (a : ℝ) * dist ((γ₁⁻¹ * τ * γ₁) • u) u ≤ a * (2 * (n * e)) := mul_le_mul_of_nonneg_left hd a0
      _ ≤ 2 * (2 * (n * e)) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = 4 * n * e := by ring

theorem core_arithmetic_le_lem_2018 {p : ℕ} {η : ℝ} {l : ℝ≥0} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) :
    0 < zmodDef_76 η l ∧ ((l / zmodDef_76 η l : ℝ≥0) : ℝ) ≤ 2 := by
  have sqrtNormIntegralDef : (2 : ℝ) ≤ l := h.sqrtNormIntegralDef
  have convex_measure_le_lem_1784 : (l : ℝ) / 2 ≤ lo η l := by
    rw [lo]
    nlinarith [h.val_fld_1200, h.val_fld_3528]
  have convex_measure_le_lem_4258 : 0 < lo η l := by linarith
  have coe : ((zmodDef_76 η l : ℝ≥0) : ℝ) = lo η l := Real.coe_toNNReal _ convex_measure_le_lem_4258.le
  refine ⟨by rw [← NNReal.coe_pos, coe]; exact convex_measure_le_lem_4258, ?_⟩
  rw [NNReal.coe_div, coe, div_le_iff₀ convex_measure_le_lem_4258]
  linarith

theorem core_arithmetic_prop_of_prime_zmod_lem_10 {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {n : ℕ} {l : ℝ≥0} {η δ : ℝ}
    {D : ConvexMeasureNs90 W} (L : WittSubspaceNs138 D η l) {q : ℕ → ℕ} [∀ i, NeZero (q i)] (c : Chain2 n q) {I : Finset CombinatoricsGraphNs16}
    {u : W.M.F} (coreArithmeticDef_1500 : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hI : ∀ i < n, c.name i ∈ I) (hu : ConvexMeasureConeNs2 (IsPrimeLePred116 I) u)
    (hA : WittSubspaceWeightNs2 L c I δ u) (h_step_hyp_45632 : IsPrimeMemPred20) (i : Fin n) (x : _ → ZMod (q i))
    (hx : x ∘ IsPrimeLePred116 (insert (c.name n) I) = c.X i) :
    CoreArithmeticNs3500 (IsPrimeLePred116 (insert (c.name n) I)) x ((l / zmodDef_76 η l) • u) (fun E => l • L.G (n - i) E) (2 * δ) := by
  set Z := IsPrimeLePred116 (insert (c.name n) I) with IsConvexMeasureExistsPred82
  have h_step_hyp_58300 : ConvexMeasureConeNs2 Z u := hu.mono (CoreArithmeticConeNs.combinatorics_graph_eq_lem_6060 (Finset.subset_insert _ _))
  obtain ⟨E', h_exp_le_hyp_114, h_step_hyp_49296⟩ := sum_eq_zero_of_submodule_card_lem (Fin n → ZMod (p ^ n)) (discr_measurable_eq_lem (insert (c.name n) I)).1
  let xs : (towerBound → Fin n → ZMod (p ^ n)) → Fin n → W.M.F :=
    fun E k => zmodDef_76 η l • (L.G (n - k)).up n fun ω => E ω k
  have comp : ∀ {E : towerBound → Fin n → ZMod (p ^ n)}, MatrixLinearNs1134 E → ∀ k, MatrixLinearNs1134 fun ω => E ω k :=
    fun {E} hE k => ((convex_measure_iff_lem_316 (E := fun k ω => E ω k)).1 hE).1 k
  have hxs : ∀ {E : towerBound → Fin n → ZMod (p ^ n)}, MatrixLinearNs1134 E → ∀ k, ConvexMeasureConeNs14 (xs E k) ∧ ConvexMeasureConeNs2 (fun ω => E ω k) (xs E k) :=
    fun {E} hE k => ⟨((L.good _).convex_measure_eq_lem_1910.coreArithmeticDef_824 _ (ConvexMeasureNs1282.convex_measure_le_lem_882 (Nat.sub_le _ _) (comp hE k))).smul _,
      convex_measure_eq_lem_7566 (((L.good (n - k)).convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (ConvexMeasureNs1282.convex_measure_le_lem_882 (Nat.sub_le _ _) (comp hE k))).mono
        (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (fun ω => E ω k) (zmodZmodDef p (n - k)))) _⟩
  have h_step_hyp_34584 : absDef_484 Z u = u := CoreArithmeticNs176.convex_measure_mem_lem_500 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2) h_step_hyp_58300
  have proj : ∀ {E : towerBound → Fin n → ZMod (p ^ n)}, MatrixLinearNs1134 E → Indep E Z →
      absDef_484 (mvpoly_poly_eq_lem_28 (fun ω => E ω i) Z) (IsConvexMeasureLePred18 L n E ⊞₂ u) = xs E i ⊞₂ u := by
    intro E hE h_step_hyp_30520
    have convexMeasureDef_852 := ((convex_measure_iff_lem_316 (E := fun k ω => E ω k)).1 hE).2
    have peel : IsConvexMeasureLePred18 L n E = xs E i ⊞₂ core_arithmetic_prop_lem_1546 (Finset.univ.erase i) (xs E) :=
      h_step_hyp_45632 convexMeasureDef_852 (hxs hE) (Finset.mem_univ i)
    obtain ⟨𝒦, h_step_hyp_13302, hmem, hN⟩ := convex_measure_mem_lem_294 convexMeasureDef_852 (hxs hE)
    have coreArithmeticDef_824 : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 (Finset.univ.erase i) (xs E)) :=
      hN _ (ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 ⟨h_step_hyp_13302.zero, h_step_hyp_13302.smul, h_step_hyp_13302.box⟩ fun k _ => hmem k)
    have matrix_linear_mem_lem_822 : ConvexMeasureConeNs2 (fun ω (β : {β // β ≠ i}) => E ω β) (core_arithmetic_prop_lem_1546 (Finset.univ.erase i) (xs E)) :=
      ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 (closed_abs_eq_lem_2 _).1 fun k hk =>
        (hxs hE k).2.mono fun ω ω' e => congrFun e ⟨k, (Finset.mem_erase.1 hk).1⟩
    have h_eq_hyp_7350 := ConvexMeasureNs344.convex_measure_ne_lem_56 (E := fun k ω => E ω k) hE i
    have h_step_hyp_8902 : Indep (mvpoly_poly_eq_lem_28 (fun ω => E ω i) fun ω (β : {β // β ≠ i}) => E ω β) Z :=
      Indep.mono h_step_hyp_30520 (fun ω ω' e => by
        show (E ω i, fun β : {β // β ≠ i} => E ω β) = (E ω' i, fun β : {β // β ≠ i} => E ω' β)
        rw [e]) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
    rw [peel, convex_measure_eq_lem_4904 h_eq_hyp_7350 h_step_hyp_8902 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z) (hxs hE i).1 (hxs hE i).2 coreArithmeticDef_824 matrix_linear_mem_lem_822 h_step_hyp_58300,
      h_step_hyp_34584]
  have h_step_hyp_55538 : IsConvexMeasureEqPred184 (fun ω (k : Fin n) => matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X k)) ω) Z := fun ω ω' e => funext fun k => by
    have hk : c.X k ω = c.X k ω' := core_arithmetic_eq_lem_21628 (Finset.mem_insert_of_mem (hI k k.2)) ω ω' e
    simp only [matrixLinearDef_666, core_arithmetic_iff_lem_206]
    rw [hk]
  obtain ⟨hF₀, h_step_hyp_23396⟩ := ConvexMeasureNs506.shift h_exp_le_hyp_114 h_step_hyp_49296 h_step_hyp_55538
  have hF : MatrixLinearNs1134 fun ω (k : Fin n) => E' ω k + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X k)) ω := hF₀
  have h_step_hyp_45158 : Indep (fun ω (k : Fin n) => E' ω k + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X k)) ω) Z := h_step_hyp_23396
  have h_step_hyp_38152 : IsConvexMeasureEqPred184 (fun ω => matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X i)) ω) Z := fun ω ω' e => congrFun (h_step_hyp_55538 ω ω' e) i
  have congr : ∀ w : W.M.F, absDef_484 (mvpoly_poly_eq_lem_28 (fun ω => E' ω i + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X i)) ω) Z) w =
      absDef_484 (mvpoly_poly_eq_lem_28 (fun ω => E' ω i) Z) w := fun w => convex_measure_eq_lem_4194
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have matrix_linear_eq_lem_9940 := h_step_hyp_38152 ω ω' e2
      simp only at matrix_linear_eq_lem_9940
      exact Prod.ext (show E' ω i + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X i)) ω = E' ω' i + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X i)) ω' by
        rw [e1, matrix_linear_eq_lem_9940]) e2)
    (fun ω ω' e => by
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      have matrix_linear_eq_lem_9940 := h_step_hyp_38152 ω ω' e2
      simp only at matrix_linear_eq_lem_9940
      rw [matrix_linear_eq_lem_9940] at e1
      exact Prod.ext (add_right_cancel e1) e2) w
  have above := hA E' h_exp_le_hyp_114 (Indep.mono h_step_hyp_49296 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CoreArithmeticConeNs.combinatorics_graph_eq_lem_6060 (Finset.subset_insert _ _)))
  have key : dist (xs (fun ω k => E' ω k + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X k)) ω) i ⊞₂ u) (xs E' i ⊞₂ u) ≤ δ := by
    rw [← proj hF h_step_hyp_45158, ← proj h_exp_le_hyp_114 h_step_hyp_49296, congr]
    exact (convex_measure_le_lem_992 _ _ _).trans above
  set E₀ : towerBound → ZMod (p ^ (n - i)) := zmodZmodDef p (n - i) ∘ fun ω => E' ω i with h_step_hyp_40588
  have h_eq_hyp_2278 : (zmodZmodDef p (n - i) ∘ fun ω => E' ω i + matrixLinearDef_666 (p ^ n) (core_arithmetic_iff_lem_206 (c.X i)) ω) =
      fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i))) := by
    funext ω
    have h_step_hyp_18596 : x (Z ω) = c.X i ω := congrFun hx ω
    simp only [Function.comp_apply, h_step_hyp_40588, h_step_hyp_18596, matrixLinearDef_666, core_arithmetic_iff_lem_206, Int.cast_natCast]
    rw [zmod_le_lem_42 (Nat.sub_le _ _), ConvexMeasureNs1282.zmod_eq_lem_114 (Nat.sub_le _ _)]
  obtain ⟨h_step_hyp_66, polynomial_rings_mem_of_val_lem_4⟩ := core_arithmetic_le_lem_2018 coreArithmeticDef_1500
  have h_step_hyp_8030 : MatrixLinearNs1134 E₀ := ConvexMeasureNs1282.convex_measure_le_lem_882 (Nat.sub_le _ _) (comp h_exp_le_hyp_114 i)
  have h_step_hyp_22402 : Indep E₀ Z :=
    Indep.mono h_step_hyp_49296 (fun ω ω' e => by simp only [h_step_hyp_40588, Function.comp_apply, e]) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
  refine convex_measure_prop_lem_796 (convex_measure_eq_lem_2526 (L.good _).convex_measure_eq_lem_1910.eqv l) (convex_measure_eq_lem_7566 h_step_hyp_58300 _) h_step_hyp_8030 h_step_hyp_22402 ?_
  have scale : ∀ y : W.M.F, l • y ⊞₂ (l / zmodDef_76 η l) • u = (l / zmodDef_76 η l) • (zmodDef_76 η l • y ⊞₂ u) := fun y => by
    rw [convex_measure_eq_lem_5054, smul_smul, div_mul_cancel₀ _ h_step_hyp_66.ne']
  have d0 : 0 ≤ δ := dist_nonneg.trans key
  rw [scale, scale, CoreArithmeticNs3666.convex_measure_eq_zero_lem]
  have artin_galois_eq_lem_4406 : dist (zmodDef_76 η l • L.G (n - i) (fun ω => E₀ ω + (((x (Z ω)).val : ℕ) : ZMod (p ^ (n - i)))) ⊞₂ u)
      (zmodDef_76 η l • L.G (n - i) E₀ ⊞₂ u) ≤ δ := by
    rw [← h_eq_hyp_2278]
    exact key
  calc ((l / zmodDef_76 η l : ℝ≥0) : ℝ) * _ ≤ ((l / zmodDef_76 η l : ℝ≥0) : ℝ) * δ := mul_le_mul_of_nonneg_left artin_galois_eq_lem_4406 (by positivity)
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_right polynomial_rings_mem_of_val_lem_4 d0

end CoreArithmeticNs2702

theorem core_arithmetic_lt_lem_414 (h_step_hyp_45632 : IsPrimeMemPred20) : CoreArithmeticNs2702 := by
  intro p _ _ W _ n l θ R t J m η δ e D L q _ c I u hnum coreArithmeticDef_1500 hq norm_le_lem_540 hI hnI hu hA he hm h_mem_hyp_1250 i x hx
  have matrix_eq_zero_lem_168 : 1 < J := by nlinarith [hnum.artinGaloisDef_934.2.1, hnum.artinGaloisDef_934.2.2]
  exact ⟨CoreArithmeticNs2702.core_arithmetic_prop_of_prime_zmod_lem_18 c matrix_eq_zero_lem_168 hq norm_le_lem_540 hI hnI hu he hm h_mem_hyp_1250 i x hx (CoreArithmeticNs2702.core_arithmetic_le_lem_2018 coreArithmeticDef_1500).2,
    CoreArithmeticNs2702.core_arithmetic_prop_of_prime_zmod_lem_10 L c coreArithmeticDef_1500 hI hu hA h_step_hyp_45632 i x hx⟩

end Arithmetic2.E.CoreArithmeticNs4020
