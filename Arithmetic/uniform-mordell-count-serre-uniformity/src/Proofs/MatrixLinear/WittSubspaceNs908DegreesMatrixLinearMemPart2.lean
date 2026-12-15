import Proofs.WittSubspace.WittSubspaceNs908SubmoduleAbsLe
import Proofs.MatrixLinear.WittSubspaceNs908MatrixLinearLe
import Proofs.MatrixLinear.ConstantTupleMatrixLinearLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.WittSubspaceNs908
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial ConstantTuple ConstantTuple.MatrixLinearNs1690

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem matrix_linear_mem_lem_1106 {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : CoreArithmeticNs16 K dep} (h₁ : P ∈ IsSubmoduleAbsLePred p dep K ω₁ a) (h₂ : P ∈ IsSubmoduleAbsLePred p dep K ω₂ b) :
    P ∈ IsSubmoduleAbsLePred p dep K ω (x * a + y * b) := supp_iff_lem_50.2 fun m hm => by
  have e : ∀ m : CombinatoricsGraphNs4 dep, deg_ne_lem p (fun l => x * ω₁ l + y * ω₂ l) m = x * deg_ne_lem p ω₁ m + y * deg_ne_lem p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [deg_ne_lem]
    | add a b ha hb => rw [witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, ha, hb]; ring
    | single v c => simp only [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (sum_le_lem_1482 h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h₂ m hm) hy

private theorem mvpoly_poly_supp_eq_zero_lem_32 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) : (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω x := by
  refine matrix_linear_le_lem_748 hx ?_
  simpa using abs_mem_lem_232 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
end Degrees

private theorem matrix_linear_le_lem_504 {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ} (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    MatrixLinearNs1910 n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ wittSubspaceDef_510 n k := by
  have h1 : ⌈(polynomialRingsDef_772 n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 (by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [polynomialRingsDef_772]
    push_cast
    ring)
  have tensorPower : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := tensorPower 4 (by norm_num)
  have h3 := tensorPower 3 (by norm_num)
  have h4 := tensorPower 1 (by norm_num)
  have e : wittSubspaceDef_510 n k = 12 * ((n + 1) * k ^ 5) := by rw [wittSubspaceDef_510, polynomialRingsDef_772]; ring
  have matrix_linear_eq_lem_9940 : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [MatrixLinearNs1910, e, matrix_linear_eq_lem_9940]
  omega

theorem matrix_linear_le_lem_1684 : IsWittSubspaceEqPred1552 := by
  intro hH hΦ hR hP h1 hB hN ι κ φ _ _ _ n s k hn _ _ matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 _ IsAbsExistsPred382 J z ρ u g τ γ matrix_eq_zero_lem_168 hyp p _
  have hk : 1 ≤ k := by omega
  have hp : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨h_step_hyp_37134, h_step_hyp_27466, coreArithmeticDef_1968⟩ := hN ι κ φ n s k matrix_linear_eq_lem_12938 hn combinatoricsGraphDef_634 IsAbsExistsPred382 J z ρ u g τ γ matrix_eq_zero_lem_168 hyp
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨(h_step_hyp_37134 l).1, (hyp.1 l).2⟩
  have law := hH ι φ n s k hn τ p (MatrixLinearNs370.AlgClosureLoc6 p)
  have phi := hΦ ι φ n s k hn τ p (MatrixLinearNs370.AlgClosureLoc6 p)
  have rel := hR ι κ φ n s k hn combinatoricsGraphDef_634 τ ρ u p hτ fun i => (hyp.2.1 i).1.1
  have norm_lt_of_prime_lem := hP ι κ φ n s k hn combinatoricsGraphDef_634 τ ρ u g p hτ
  have one := h1 ι κ φ n s k hn τ ρ u p
  have sumDef_346 := fun i => (hB ι κ φ n s k hn hk τ ρ u p i).2
  have h_step_hyp_42814 : 4 * (wittSubspaceDef_510 n k : ℝ) + 2 * k ≤ polynomialRingsDef_150 k := by exact_mod_cast coreArithmeticDef_1968
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have PolynomialRingsNs1206 : (0 : ℝ) ≤ wittSubspaceDef_510 n k := Nat.cast_nonneg _
  generalize wittSubspaceDef_96 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ = Φ at phi rel norm_lt_of_prime_lem ⊢
  have mul : ∀ {a b : ℕ} {F G : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct44 ι φ s => n}, F ∈ IsSubmoduleAbsLePred p _ _ (absDef_130 n k τ) a →
      G ∈ IsSubmoduleAbsLePred p _ _ (absDef_130 n k τ) b → wittDef p _ n k hn τ (a + b) (F * G) = wittDef p _ n k hn τ a F * wittDef p _ n k hn τ b G := by
    intro a b F G hF hG
    rw [wittDef, mul_add]
    exact (law _ _ F G).1 (((law 0 0 F F).2.2.2.2.2.2.2.1 a).1 hF) (((law 0 0 G G).2.2.2.2.2.2.2.1 b).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct44 ι φ s => n}, F ∈ IsSubmoduleAbsLePred p _ _ 1 d →
      wittDef p _ n k hn τ a F ∈ IsSubmoduleAbsLePred p _ _ 1 (d + a) := by
    intro a d F hF
    have := (law (p ^ (n - 1) * a) 0 F F).2.2.2.2.2.1 d hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  have cof : ∀ A ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k,
      Φ A ∈ IsSubmoduleAbsLePred p _ _ (absDef_130 n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧ Φ A ∈ IsSubmoduleAbsLePred p _ _ 1 (n * k) := fun A hA => by
    have h2 := (phi A).2.2.1 _ _ hA (matrix_linear_mem_lem_1106 (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (h_step_hyp_37134 l).2.2) hA hA)
    refine ⟨matrix_linear_le_lem_748 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi P h_mem_hyp_3346
  obtain ⟨-, -, d1, d2, d3⟩ := h_step_hyp_27466 i hi
  have h_le_hyp_5908 : (n : ℝ) * k + MatrixLinearNs1910 n k γ i ≤ wittSubspaceDef_510 n k := by exact_mod_cast d2
  have wt : Φ P ∈ IsSubmoduleAbsLePred p _ _ (absDef_130 n k τ) (MatrixLinearNs1910 n k γ i) := by
    refine matrix_linear_le_lem_748 ?_ ((phi P).2.2.1 _ _ h_mem_hyp_3346.1.1 (matrix_linear_mem_lem_1106 (Nat.cast_nonneg (polynomialRingsDef_772 n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (h_step_hyp_37134 l).2.1) h_mem_hyp_3346.1.2 h_mem_hyp_3346.1.1)).1
    linarith
  have coeffDef_30 := matrix_linear_le_lem_748 h_le_hyp_5908 (dg (MatrixLinearNs1910 n k γ i) (cof P h_mem_hyp_3346.1.1).2)
  refine ⟨wt, ?_⟩
  rw [matrix_linear_le_lem_488]
  refine Submodule.mem_sup_right ⟨⟨matrix_linear_le_lem_748 (by linarith) coeffDef_30, ?_⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : wittDef p _ n k hn τ (MatrixLinearNs1910 n k γ i) (Φ P) ∈ IsSubmoduleAbsLePred p _ _ (absDef_130 n k τ) (MatrixLinearNs1910 n k γ i) :=
      ((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).2 fun a ha => le_of_eq
        ((law _ 0 (Φ P) 0).2.2.2.2.1 (((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).1 wt) ha)
    have h3 := (law (p ^ (n - 1) * MatrixLinearNs1910 n k γ i) 0 (Φ P) 0).2.2.2.2.2.2.1 0 (phi P).2.1
    have t0 : 0 ≤ absDef_50 n k := by unfold absDef_50 polynomialRingsDef_600; positivity
    refine matrix_linear_le_lem_748 (by linarith) (matrix_linear_mem_lem_1106 (y := ∑ l, |mvpolyPolyDef_390 (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |mvpolyPolyDef_390 (s := s) n k τ u l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [mvpolyPolyDef_390, absDef_130, absDef_76]; ring)
    · exact le_of_eq (by simp only [mvpolyPolyDef_390, absDef_130, absDef_76]; ring)
    · simpa only [absDef_130, absDef_76, mul_zero, mul_one, zero_add] using h4
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span _ {mvpolyPolyDef_304 (s := s) p n g i f} ⊔
    submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k) (mvpolyPolyDef_494 (s := s) p n k τ ρ u) ⊔ null p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k)
      (mvpolyPolyDef_494 (s := s) p n k τ ρ u) (mvpolyPolyDef_390 (s := s) n k τ u) (polynomialRingsDef_592 k γ) (mvpolyPolyDef_304 (s := s) p n g) i := ⟨_, rfl⟩
  have s1 : Submodule.span _ {mvpolyPolyDef_304 (s := s) p n g i f} ⊔
    submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k) (mvpolyPolyDef_494 (s := s) p n k τ ρ u) ≤ S := hS ▸ le_sup_left
  have s2 : null p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_150 k) (mvpolyPolyDef_494 (s := s) p n k τ ρ u) (mvpolyPolyDef_390 (s := s) n k τ u) (polynomialRingsDef_592 k γ)
    (mvpolyPolyDef_304 (s := s) p n g) i ≤ S := hS ▸ le_sup_right
  rw [← hS]
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ wittDef p _ n k hn τ (wittSubspaceDef_510 n k) (Φ X) ∈ S * IsSubmoduleAbsLePred p _ _ 1 (2 * (wittSubspaceDef_510 n k : ℝ)) :=
    ⟨(S * IsSubmoduleAbsLePred p _ _ 1 (2 * (wittSubspaceDef_510 n k : ℝ))).comap (({
      toFun := wittDef p _ n k hn τ (wittSubspaceDef_510 n k)
      map_add' := fun F G => (law _ 0 F G).2.2.1
      map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[MatrixLinearNs370.AlgClosureLoc6 p] _) ∘ₗ Φ.toLinearMap), fun _ => Iff.rfl⟩
  obtain ⟨⟨du, -⟩, mvpoly_poly_eq_zero_of_prime_val_lem, -⟩ := (hyp.2.2 i hi).1 f
  have core_arithmetic_eq_lem_15082 : ∀ j ≤ i, null p _ n k (mvpolyPolyMvpolyDef_216 p n ρ) τ γ (mvpolyPolyMvpolyDef_430 p n u g) j * IsSubmoduleAbsLePred p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j h_eq_hyp_6438 =>
      rw [matrix_linear_le_lem_488, Submodule.sup_mul]
      refine sup_le (h_eq_hyp_6438 (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => (IsConvexMeasureExistsPred82 _).2 ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) Q hQ
      have exp_eventually_lem_18 := matrix_linear_le_lem_504 (n := n) hk (h_step_hyp_27466 j (by omega)).2.1
      obtain ⟨b, hb⟩ : ∃ b, wittSubspaceDef_510 n k = MatrixLinearNs1910 n k γ j + b := Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * wittSubspaceDef_510 n k := by exact_mod_cast (show n * k + b ≤ 2 * wittSubspaceDef_510 n k by omega)
      have e := mul w (matrix_linear_le_lem_748 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [map_mul, e]
      exact Submodule.mul_mem_mul (s2 (matrix_linear_le_of_prime_lem_36 p _ n _ _ _ _ _ hj hw)) (matrix_linear_le_lem_748 hb' (dg b (cof A hA).2))
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 h_mem_hyp_3346.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (core_arithmetic_eq_lem_15082 i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((IsConvexMeasureExistsPred82 _).2 (mul_le_mul' s1 le_rfl (norm_lt_of_prime_lem i hi f du mvpoly_poly_eq_zero_of_prime_val_lem A hA).2))
    · exact (IsConvexMeasureExistsPred82 _).2 (mul_le_mul' (le_sup_right.trans s1) le_rfl (rel c hc A hA).2)
  obtain ⟨a, ha⟩ : ∃ a, wittSubspaceDef_510 n k = MatrixLinearNs1910 n k γ i + a := Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ wittSubspaceDef_510 n k := Nat.cast_le.2 (by omega)
  have h_le_hyp_3210 : (g i f : ℝ) ≤ k := Nat.cast_le.2 mvpoly_poly_eq_zero_of_prime_val_lem
  have e := mul wt (mvpoly_poly_supp_eq_zero_lem_32 (Nat.cast_nonneg a))
  have e1 : wittDef (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ a 1 = absDef_500 p _ n hn ^ a := by
    rw [absDef_500, ← pow_mul]
    exact (law 0 _ 0 0).2.1
  rw [← ha, mul_one, e1] at e
  rw [IsConvexMeasureExistsPred82, e] at matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨α, β, γ', hα, hβ, hγ, matrix_linear_le_lem_796⟩ := one ⟨i, hi⟩ f a (g i f)
  have combinatoricsGraphDef_120 : mvpolyPolyDef_304 (ι := ι) (s := s) p n g i f = IsPolynomialRingsExistsPred102 p _ _ (X (polynomialRingsDef_220 ⟨i, hi⟩ f 0)) ^ g i f := by
    simp only [mvpolyPolyDef_304, IsMvpolyPolyLtPred4, dif_pos hi, map_X]
  rw [← combinatoricsGraphDef_120] at matrix_linear_le_lem_796
  have hb := sumDef_346 (Sum.inr ((⟨i, hi⟩, f), 1))
  generalize wittDef p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (MatrixLinearNs1910 n k γ i) (Φ P) = T at matrix_linear_mem_of_mvpoly_poly_lem_134 coeffDef_30 ⊢
  rw [← mul_one T, matrix_linear_le_lem_796, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul matrix_linear_mem_of_mvpoly_poly_lem_134 hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (submodule_le_lem_44.trans (matrix_linear_le_lem_748 (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (matrix_linear_le_lem_748 (by linarith) (witt_subspace_mem_lem_190 coeffDef_30 hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb)) (matrix_linear_le_lem_748 (by linarith) (witt_subspace_mem_lem_190 coeffDef_30 hγ))

end Arithmetic2.E.WittSubspaceNs908
