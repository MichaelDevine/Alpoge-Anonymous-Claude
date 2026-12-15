module
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticNs884

@[expose] public section

open scoped BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

namespace CoreArithmeticNs884
variable (L : CoreArithmeticNs884)

private def absZmodDef_32 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.CoreArithmeticNs3984 k)) : ℕ → ℤ
  | 0 => t
  | j + 1 => (((((y (L.n - (j + 1))).val : ℕ) : ℤ) + (L.q₀ : ℤ) * absZmodDef_32 t y j : ℤ) :
      ZMod (L.CoreArithmeticNs3984 (L.n - (j + 1)))).val

private theorem convex_measure_eq_lem_1710 (top : towerBound → ℤ) (ω : towerBound) (j : ℕ) :
    L.absDef_412 top j ω = L.absZmodDef_32 (top ω) (fun k => L.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [absDef_412, absZmodDef_32, ih, core_arithmetic_iff_lem_206]

private theorem convex_measure_eq_of_zmod_lem_120 (t : ℤ) {y y' : ∀ k : ℕ, ZMod (L.CoreArithmeticNs3984 k)} {j : ℕ} (hj : j ≤ L.n)
    (h : ∀ m, L.n - j ≤ m → m < L.n → y m = y' m) : L.absZmodDef_32 t y j = L.absZmodDef_32 t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, L.n - j ≤ m → m < L.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [absZmodDef_32, ih (by omega) h', h (L.n - (j + 1)) le_rfl (by omega)]

private theorem zmod_eq_lem_888 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.CoreArithmeticNs3984 k)) {k : ℕ} (hk : k < L.n) :
    L.absZmodDef_32 t y (L.n - k) =
      (((((y k).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.absZmodDef_32 t y (L.n - (k + 1)) : ℤ) : ZMod (L.CoreArithmeticNs3984 k)).val := by
  obtain ⟨j, hj⟩ : ∃ j, L.n - k = j + 1 := ⟨L.n - k - 1, by omega⟩
  have hk' : k = L.n - (j + 1) := by omega
  have hj' : L.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

private theorem convex_measure_le_of_zmod_lem_114 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.CoreArithmeticNs3984 k)) {k : ℕ} (hk : k < L.n) :
    0 ≤ L.absZmodDef_32 t y (L.n - k) ∧ L.absZmodDef_32 t y (L.n - k) < L.CoreArithmeticNs3984 k := by
  rw [L.zmod_eq_lem_888 t y hk]
  exact ⟨by positivity, by exact_mod_cast ZMod.val_lt _⟩

private theorem zmod_eq_lem_672 (t : ℤ) (y : ∀ k : ℕ, ZMod (L.CoreArithmeticNs3984 k)) {k : ℕ} (hk : k < L.n) :
    ((L.absZmodDef_32 t y (L.n - k) : ℤ) : ZMod (L.CoreArithmeticNs3984 k)) =
      y k + (L.q₀ : ZMod (L.CoreArithmeticNs3984 k)) * ((L.absZmodDef_32 t y (L.n - (k + 1)) : ℤ) : ZMod (L.CoreArithmeticNs3984 k)) := by
  rw [L.zmod_eq_lem_888 t y hk]
  push_cast
  simp [ZMod.natCast_zmod_val]

private abbrev MatrixLinearNs384 : Type :=
  ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) × ZMod ((L.q₀ : ℕ) ^ L.b₀) ×
    ZMod ((L.q₀ : ℕ) ^ L.b₁) × (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))

private def mvpoly_poly_log_height_le_lem_8 (ω : towerBound) : L.MatrixLinearNs384 := ((fun k : Fin L.n => L.X k ω), L.Z ω, L.R ω, fun j : Fin L.N => (L.CoreArithmeticNs286 j ω, L.MatrixLinearNs332 j ω))

private def IsZmodZmodLtPred14 (x : (k : Fin L.n) → ZMod (L.CoreArithmeticNs3984 k)) : ∀ k : ℕ, ZMod (L.CoreArithmeticNs3984 k) :=
  fun k => if h : k < L.n then x ⟨k, h⟩ else 0

private def val_exists_lem (t : L.MatrixLinearNs384) : L.MatrixLinearNs384 :=
  ((fun k : Fin L.n => ((L.absZmodDef_32 0 (L.IsZmodZmodLtPred14 t.1) (L.n - k) : ℤ) : ZMod (L.CoreArithmeticNs3984 k))), t.2.1, t.2.2.1, t.2.2.2)

private theorem inj_eq_lem_242 : Function.Injective L.val_exists_lem := by
  rintro ⟨x, z, r, c⟩ ⟨x', z', r', c'⟩ h
  simp only [val_exists_lem, Prod.mk.injEq] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin L.n, L.absZmodDef_32 0 (L.IsZmodZmodLtPred14 x) (L.n - k) = L.absZmodDef_32 0 (L.IsZmodZmodLtPred14 x') (L.n - k) := by
    intro k
    have e := congrFun hx k
    obtain ⟨h0, h1⟩ := L.convex_measure_le_of_zmod_lem_114 0 (L.IsZmodZmodLtPred14 x) k.2
    obtain ⟨h_deriv_hyp_28, h_eq_hyp_8490⟩ := L.convex_measure_le_of_zmod_lem_114 0 (L.IsZmodZmodLtPred14 x') k.2
    rw [ZMod.intCast_eq_intCast_iff'] at e
    rwa [Int.emod_eq_of_lt h0 h1, Int.emod_eq_of_lt h_deriv_hyp_28 h_eq_hyp_8490] at e
  have artin_galois_eq_lem_4406 : ∀ k : Fin L.n,
      L.absZmodDef_32 0 (L.IsZmodZmodLtPred14 x) (L.n - (k + 1)) = L.absZmodDef_32 0 (L.IsZmodZmodLtPred14 x') (L.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < L.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : L.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  refine Prod.ext ?_ rfl
  funext k
  have e := congrFun hx k
  rw [L.zmod_eq_lem_672 0 (L.IsZmodZmodLtPred14 x) k.2, L.zmod_eq_lem_672 0 (L.IsZmodZmodLtPred14 x') k.2, artin_galois_eq_lem_4406 k] at e
  have e' := add_right_cancel e
  simpa [IsZmodZmodLtPred14, k.2] using e'

private theorem core_arithmetic_eq_lem_214 (top : towerBound → ℤ) {i : ℕ} (hi : i < L.n) (ω : towerBound) :
    L.small top i ω =
      (((((L.X i ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small top (i + 1) ω : ℤ) : ZMod (L.CoreArithmeticNs3984 i)).val := by
  simp only [small, L.convex_measure_eq_lem_1710]
  exact L.zmod_eq_lem_888 (top ω) (fun k => L.X k ω) hi

private theorem convex_measure_le_lem_192 (top : towerBound → ℤ) {i : ℕ} (hi : i < L.n) (ω : towerBound) :
    0 ≤ L.small top i ω ∧ L.small top i ω < L.CoreArithmeticNs3984 i := by
  simp only [small, L.convex_measure_eq_lem_1710]
  exact L.convex_measure_le_of_zmod_lem_114 _ _ hi

private theorem core_arithmetic_lt_lem_198 (top : towerBound → ℤ) (ω : towerBound) : L.small top L.n ω = top ω := by
  simp [small, absDef_412]

private theorem convex_measure_le_lem_2298 (ω : towerBound) : ∀ d k, L.n - k = d → k ≤ L.n →
    (∀ i, k ≤ i → i < L.n →
      L.small (core_arithmetic_iff_lem_206 L.R) i ω = core_arithmetic_iff_lem_206 (L.X i) ω + (L.q₀ : ℤ) * L.small (core_arithmetic_iff_lem_206 L.R) (i + 1) ω) →
    L.small (fun _ => 0) k ω + (L.q₀ : ℤ) ^ (L.n - k) * core_arithmetic_iff_lem_206 L.R ω = L.small (core_arithmetic_iff_lem_206 L.R) k ω ∧
      0 ≤ L.small (fun _ => 0) k ω := by
  intro d
  induction d with
  | zero =>
    intro k hd hk _
    have matrix_linear_eq_lem_14132 : k = L.n := by omega
    subst matrix_linear_eq_lem_14132
    simp [core_arithmetic_lt_lem_198]
  | succ d ih =>
    intro k hd hk hno
    have matrix_linear_eq_lem_14132 : k < L.n := by omega
    obtain ⟨h1, h2⟩ := ih (k + 1) (by omega) (by omega) (fun i hi1 norm_le_lem_352 => hno i (by omega) norm_le_lem_352)
    have hw := hno k le_rfl matrix_linear_eq_lem_14132
    obtain ⟨-, h_step_hyp_48664⟩ := L.convex_measure_le_lem_192 (core_arithmetic_iff_lem_206 L.R) matrix_linear_eq_lem_14132 ω
    have hR : 0 ≤ core_arithmetic_iff_lem_206 L.R ω := by unfold core_arithmetic_iff_lem_206; positivity
    have deriv_coeff_nat_deg_le_lem_6 : (L.q₀ : ℤ) ^ (L.n - k) = (L.q₀ : ℤ) * (L.q₀ : ℤ) ^ (L.n - (k + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have ha0 : 0 ≤ (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω :=
      add_nonneg (by positivity) (mul_nonneg (by positivity) h2)
    have h_mem_hyp_1580 : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω +
        (L.q₀ : ℤ) ^ (L.n - k) * core_arithmetic_iff_lem_206 L.R ω = L.small (core_arithmetic_iff_lem_206 L.R) k ω := by
      rw [hw, deriv_coeff_nat_deg_le_lem_6, ← h1]
      simp only [core_arithmetic_iff_lem_206]
      ring
    have hq : 0 ≤ (L.q₀ : ℤ) ^ (L.n - k) * core_arithmetic_iff_lem_206 L.R ω := mul_nonneg (by positivity) hR
    have halt : (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω < L.CoreArithmeticNs3984 k := by
      linarith
    have hs0 : L.small (fun _ => 0) k ω =
        (((L.X k ω).val : ℕ) : ℤ) + (L.q₀ : ℤ) * L.small (fun _ => 0) (k + 1) ω := by
      rw [L.core_arithmetic_eq_lem_214 _ matrix_linear_eq_lem_14132, ZMod.val_intCast, Int.emod_eq_of_lt ha0 halt]
    rw [hs0]
    exact ⟨h_mem_hyp_1580, ha0⟩

private theorem artin_galois_le_lem_270 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

private theorem sum_exists_lem_126 (s : Finset ℕ) (A : ℕ → towerBound → Prop) :
    card_abs_prod_le_lem (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, card_abs_prod_le_lem (A i) := by
  unfold card_abs_prod_le_lem
  have e : {ω | ∃ i ∈ s, A i ω} = ⋃ i ∈ s, {ω | A i ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

private theorem convex_measure_le_lem_2802 {i : ℕ} (hi : i + 1 < L.n) :
    ((L.q₀ : ℕ) : ℝ) * ((L.CoreArithmeticNs3984 (i + 1) : ℕ) : ℝ) * ((L.u : ℕ) : ℝ) ≤ ((L.CoreArithmeticNs3984 i : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  simp only [CoreArithmeticNs3984, u, Nat.cast_pow]
  rw [← pow_succ', ← pow_add]
  apply pow_le_pow_right₀ hq
  obtain ⟨t, ht⟩ : ∃ t, L.n - i - 1 = t + 1 := ⟨L.n - i - 2, by omega⟩
  have ht' : L.n - (i + 1) - 1 = t := by omega
  rw [ht, ht']
  nlinarith [L.artin_galois_le_lem_2964]

private theorem abelian_heights_prop_lem_2 {i : ℕ} (hi : i + 1 = L.n) :
    ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ * ((L.u : ℕ) : ℝ) ≤ ((L.CoreArithmeticNs3984 i : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) := by exact_mod_cast L.q₀.2.one_lt.le
  simp only [CoreArithmeticNs3984, u, Nat.cast_pow]
  rw [← pow_succ', ← pow_add]
  apply pow_le_pow_right₀ hq
  have h0 : L.n - i - 1 = 0 := by omega
  rw [h0]
  nlinarith [L.prop_fld_2184, L.artin_galois_le_lem_2964]

private theorem convex_measure_eq_lem_1584 {i : ℕ} (hi : i < L.n) (ω : towerBound) :
    L.small (core_arithmetic_iff_lem_206 L.R) i ω = core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (L.X i) (fun ω => (L.q₀ : ℤ) * L.small (core_arithmetic_iff_lem_206 L.R) (i + 1) ω)) ω := by
  rw [L.core_arithmetic_eq_lem_214 _ hi]
  simp only [core_arithmetic_iff_lem_206, mvpolyPolyDef_12]
  congr 2
  push_cast
  simp [ZMod.natCast_zmod_val]

private theorem convex_measure_ne_lem_8 {i : ℕ} (hi : i < L.n) :
    card_abs_prod_le_lem (fun ω => L.small (core_arithmetic_iff_lem_206 L.R) i ω ≠ core_arithmetic_iff_lem_206 (L.X i) ω + (L.q₀ : ℤ) * L.small (core_arithmetic_iff_lem_206 L.R) (i + 1) ω) ≤
      1 / ((L.u : ℕ) : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨i, hi⟩ : Fin L.n)
      (fun k : Fin L.n => ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))).prodCongr
      (Equiv.refl (ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
        (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))).trans (Equiv.prodAssoc _ _ _)
  have h_mem_hyp_2146 : MatrixLinearNs1134 fun ω => e (L.mvpoly_poly_log_height_le_lem_8 ω) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 L.deriv_norm_eventually_lem e
  obtain ⟨h_step_hyp_38152, -, hind⟩ :=
    (convex_measure_iff_lem_102 (E := fun ω => (e (L.mvpoly_poly_log_height_le_lem_8 ω)).1) (E' := fun ω => (e (L.mvpoly_poly_log_height_le_lem_8 ω)).2)).mp h_mem_hyp_2146
  set V : towerBound → ℤ := fun ω => (L.q₀ : ℤ) * L.small (core_arithmetic_iff_lem_206 L.R) (i + 1) ω with hV
  have hF : IsConvexMeasureEqPred184 V (fun ω => (e (L.mvpoly_poly_log_height_le_lem_8 ω)).2) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.1) h
    have hR : L.R ω = L.R ω' := h2
    simp only [hV]
    congr 1
    simp only [small, L.convex_measure_eq_lem_1710]
    rw [show core_arithmetic_iff_lem_206 L.R ω = core_arithmetic_iff_lem_206 L.R ω' by simp only [core_arithmetic_iff_lem_206, hR]]
    apply L.convex_measure_eq_of_zmod_lem_120 _ (by omega)
    intro m hm1 matrix_linear_eq_zero_lem_508
    exact congrFun h1 ⟨⟨m, matrix_linear_eq_zero_lem_508⟩, by
      intro hc
      have := congrArg Fin.val hc
      simp at this
      omega⟩
  have h_step_hyp_51984 : MatrixLinearNs1134 (L.X i) := h_step_hyp_38152
  have h_step_hyp_26658 : Indep (L.X i) V := hind.mono (fun _ _ h => h) hF
  have hpos : (0 : ℝ) < ((L.CoreArithmeticNs3984 i : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have hu : (0 : ℝ) < ((L.u : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos L.q₀.2.pos _)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun ω => L.small (core_arithmetic_iff_lem_206 L.R) i ω ≠ core_arithmetic_iff_lem_206 (L.X i) ω + (L.q₀ : ℤ) * L.small (core_arithmetic_iff_lem_206 L.R) (i + 1) ω) =
      fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 (L.X i) V) ω ≠ core_arithmetic_iff_lem_206 (L.X i) ω + V ω := by
    funext ω
    rw [L.convex_measure_eq_lem_1584 hi ω]
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
  rcases Nat.lt_or_ge (i + 1) L.n with hlt | IsSumExistsPred28
  · have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.CoreArithmeticNs3984 (i + 1) : ℕ) : ℝ) := by
      intro ω
      obtain ⟨h0, h1⟩ := L.convex_measure_le_lem_192 (core_arithmetic_iff_lem_206 L.R) hlt ω
      have h_deriv_hyp_28 : (0 : ℝ) ≤ (L.small (core_arithmetic_iff_lem_206 L.R) (i + 1) ω : ℝ) := by exact_mod_cast h0
      have h_eq_hyp_8490 : (L.small (core_arithmetic_iff_lem_206 L.R) (i + 1) ω : ℝ) ≤ ((L.CoreArithmeticNs3984 (i + 1) : ℕ) : ℝ) := by exact_mod_cast h1.le
      simp only [hV]
      push_cast at h_eq_hyp_8490 ⊢
      rw [abs_of_nonneg (mul_nonneg (by positivity) h_deriv_hyp_28)]
      exact mul_le_mul_of_nonneg_left h_eq_hyp_8490 (by positivity)
    refine (convex_measure_ne_lem_50 h_step_hyp_51984 h_step_hyp_26658 hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.convex_measure_le_lem_2802 hlt
  · have core_arithmetic_prop_lem_2620 : i + 1 = L.n := by omega
    have hm : ∀ ω, |(V ω : ℝ)| ≤ ((L.q₀ : ℕ) : ℝ) * ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
      intro ω
      simp only [hV]
      rw [core_arithmetic_prop_lem_2620, L.core_arithmetic_lt_lem_198]
      have h0 : (0 : ℝ) ≤ (core_arithmetic_iff_lem_206 L.R ω : ℝ) := by unfold core_arithmetic_iff_lem_206; positivity
      have h1 : (core_arithmetic_iff_lem_206 L.R ω : ℝ) ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁ := by
        unfold core_arithmetic_iff_lem_206
        have := ZMod.val_lt (L.R ω)
        exact_mod_cast this.le
      push_cast
      rw [abs_of_nonneg (mul_nonneg (by positivity) h0)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    refine (convex_measure_ne_lem_50 h_step_hyp_51984 h_step_hyp_26658 hm).trans ?_
    rw [div_le_iff₀ hpos, one_div, inv_mul_eq_div, le_div_iff₀ hu]
    exact L.abelian_heights_prop_lem_2 core_arithmetic_prop_lem_2620

theorem convex_measure_ne_lem_28 : ∃ γ : convexMeasureDef_312,
    (∀ k < L.n, convex_measure_eq_lem_1760 γ (L.X k) = matrixLinearDef_666 (L.CoreArithmeticNs3984 k) (L.small (fun _ => 0) k)) ∧ convex_measure_eq_lem_1760 γ L.R = L.R ∧
      convex_measure_eq_lem_1760 γ L.Z = L.Z ∧ (∀ j < L.N, convex_measure_eq_lem_1760 γ (L.CoreArithmeticNs286 j) = L.CoreArithmeticNs286 j ∧ convex_measure_eq_lem_1760 γ (L.MatrixLinearNs332 j) = L.MatrixLinearNs332 j) ∧
      ∀ k < L.n, card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 γ (mvpolyPolyDef_12 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * core_arithmetic_iff_lem_206 L.R ω)) ω ≠
        L.small (core_arithmetic_iff_lem_206 L.R) k ω) ≤ L.n / (L.u : ℝ) := by
  classical
  let e : L.MatrixLinearNs384 ≃ L.MatrixLinearNs384 := Equiv.ofBijective L.val_exists_lem L.inj_eq_lem_242.bijective_of_finite
  have hU : MatrixLinearNs1134 fun ω => e (L.mvpoly_poly_log_height_le_lem_8 ω) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 L.deriv_norm_eventually_lem e
  obtain ⟨γ, hγ⟩ := conj' L.deriv_norm_eventually_lem.1 hU.1 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 L.deriv_norm_eventually_lem hU)
  have hc : ∀ ω, L.mvpoly_poly_log_height_le_lem_8 (γ.1.symm ω) = L.val_exists_lem (L.mvpoly_poly_log_height_le_lem_8 ω) := fun ω => congrFun hγ ω
  have hX : ∀ k < L.n, convex_measure_eq_lem_1760 γ (L.X k) = matrixLinearDef_666 (L.CoreArithmeticNs3984 k) (L.small (fun _ => 0) k) := by
    intro k hk
    funext ω
    have h1 := congrArg (fun t : L.MatrixLinearNs384 => t.1 ⟨k, hk⟩) (hc ω)
    change L.X k (γ.1.symm ω) = ((L.small (fun _ => 0) k ω : ℤ) : ZMod (L.CoreArithmeticNs3984 k))
    refine h1.trans ?_
    change ((L.absZmodDef_32 0 (L.IsZmodZmodLtPred14 (fun k : Fin L.n => L.X k ω)) (L.n - k) : ℤ) : ZMod (L.CoreArithmeticNs3984 k)) = _
    congr 1
    simp only [small, L.convex_measure_eq_lem_1710]
    exact L.convex_measure_eq_of_zmod_lem_120 0 (by omega) (fun m _ matrix_linear_eq_zero_lem_508 => by simp [IsZmodZmodLtPred14, matrix_linear_eq_zero_lem_508])
  have hR : convex_measure_eq_lem_1760 γ L.R = L.R := funext fun ω => congrArg (fun t : L.MatrixLinearNs384 => t.2.2.1) (hc ω)
  have IsConvexMeasureExistsPred82 : convex_measure_eq_lem_1760 γ L.Z = L.Z := funext fun ω => congrArg (fun t : L.MatrixLinearNs384 => t.2.1) (hc ω)
  have hcop : ∀ j < L.N, convex_measure_eq_lem_1760 γ (L.CoreArithmeticNs286 j) = L.CoreArithmeticNs286 j ∧ convex_measure_eq_lem_1760 γ (L.MatrixLinearNs332 j) = L.MatrixLinearNs332 j := fun j hj =>
    ⟨funext fun ω => congrArg (fun t : L.MatrixLinearNs384 => (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω => congrArg (fun t : L.MatrixLinearNs384 => (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  refine ⟨γ, hX, hR, IsConvexMeasureExistsPred82, hcop, ?_⟩
  intro k hk
  have h_step_hyp_58940 : ∀ ω, (∀ i, k ≤ i → i < L.n →
      L.small (core_arithmetic_iff_lem_206 L.R) i ω = core_arithmetic_iff_lem_206 (L.X i) ω + (L.q₀ : ℤ) * L.small (core_arithmetic_iff_lem_206 L.R) (i + 1) ω) →
      core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 γ (mvpolyPolyDef_12 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * core_arithmetic_iff_lem_206 L.R ω)) ω = L.small (core_arithmetic_iff_lem_206 L.R) k ω := by
    intro ω hno
    obtain ⟨h1, -⟩ := L.convex_measure_le_lem_2298 ω (L.n - k) k rfl hk.le hno
    have h_step_hyp_7792 : L.X k (γ.1.symm ω) = ((L.small (fun _ => 0) k ω : ℤ) : ZMod (L.CoreArithmeticNs3984 k)) :=
      congrFun (hX k hk) ω
    have h_mem_hyp_4262 : L.R (γ.1.symm ω) = L.R ω := congrFun hR ω
    obtain ⟨h_lt_hyp_748, h_le_hyp_13800⟩ := L.convex_measure_le_lem_192 (core_arithmetic_iff_lem_206 L.R) hk ω
    change ((((L.X k (γ.1.symm ω) +
      (((L.q₀ : ℤ) ^ (L.n - k) * core_arithmetic_iff_lem_206 L.R (γ.1.symm ω) : ℤ) : ZMod (L.CoreArithmeticNs3984 k))).val : ℕ) : ℤ)) = _
    rw [h_step_hyp_7792, show core_arithmetic_iff_lem_206 L.R (γ.1.symm ω) = core_arithmetic_iff_lem_206 L.R ω by simp only [core_arithmetic_iff_lem_206, h_mem_hyp_4262], ← Int.cast_add, h1,
      ZMod.val_intCast, Int.emod_eq_of_lt h_lt_hyp_748 h_le_hyp_13800]
  calc card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 γ (mvpolyPolyDef_12 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * core_arithmetic_iff_lem_206 L.R ω)) ω ≠
        L.small (core_arithmetic_iff_lem_206 L.R) k ω)
      ≤ card_abs_prod_le_lem (fun ω => ∃ i ∈ Finset.Ico k L.n,
          L.small (core_arithmetic_iff_lem_206 L.R) i ω ≠ core_arithmetic_iff_lem_206 (L.X i) ω + (L.q₀ : ℤ) * L.small (core_arithmetic_iff_lem_206 L.R) (i + 1) ω) := by
        apply artin_galois_le_lem_270
        intro ω hω
        by_contra hno
        push_neg at hno
        exact hω (h_step_hyp_58940 ω fun i h1 h2 => hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    _ ≤ ∑ i ∈ Finset.Ico k L.n, card_abs_prod_le_lem (fun ω =>
          L.small (core_arithmetic_iff_lem_206 L.R) i ω ≠ core_arithmetic_iff_lem_206 (L.X i) ω + (L.q₀ : ℤ) * L.small (core_arithmetic_iff_lem_206 L.R) (i + 1) ω) :=
        sum_exists_lem_126 _ _
    _ ≤ ∑ i ∈ Finset.Ico k L.n, 1 / ((L.u : ℕ) : ℝ) :=
        Finset.sum_le_sum fun i hi => L.convex_measure_ne_lem_8 (Finset.mem_Ico.mp hi).2
    _ ≤ L.n / (L.u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.sub_le _ _

end CoreArithmeticNs884
end AnalyticZeroFree
