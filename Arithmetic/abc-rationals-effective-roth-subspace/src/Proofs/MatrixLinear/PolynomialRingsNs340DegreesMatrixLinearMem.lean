import Proofs.WittSubspace.PolynomialRingsNs340WittSubspaceMem
import Proofs.WittSubspace.PolynomialRingsNs340HomogenizeMatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs340PolynomialRingsLe
import Proofs.MatrixLinear.CoreArithmeticNs200DegreeWittSubspaceMem

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem matrix_linear_mem_lem_1106 {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : CoreArithmeticNs16 K dep} (h₁ : P ∈ IsSubmoduleAbsLePred p dep K ω₁ a)
    (h₂ : P ∈ IsSubmoduleAbsLePred p dep K ω₂ b) : P ∈ IsSubmoduleAbsLePred p dep K ω (x * a + y * b) := supp_iff_lem_50.2 fun m hm => by
  have e : ∀ m : CombinatoricsGraphNs4 dep,
      deg_ne_lem p (fun l => x * ω₁ l + y * ω₂ l) m = x * deg_ne_lem p ω₁ m + y * deg_ne_lem p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [deg_ne_lem]
    | add a b ha hb => rw [witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, witt_subspace_le_lem_1044, ha, hb]; ring
    | single v c => simp only [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (sum_le_lem_1482 h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (supp_iff_lem_50.1 h₂ m hm) hy

private theorem mvpoly_poly_supp_eq_zero_lem_32 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    (1 : CoreArithmeticNs16 K dep) ∈ IsSubmoduleAbsLePred p dep K ω x := by
  refine CoreArithmeticNs200.witt_subspace_mem_lem_538 hx ?_
  simpa using abs_mem_lem_232 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0

end Degrees

private theorem mono_prop_lem_8 {ι κ φ : Type} {p : ℕ} {K : Type} [Field K] {n k : ℕ}
    {r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoreArithmeticNs16 K fun _ : ι => n} :
    Monotone (Arithmetic2.null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem matrix_linear_le_lem_1650 {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ}
    (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    mvpolyPolyDef_168 n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ wittSubspaceDef_180 n k := by
  have h1 : ⌈(polynomialRingsDef_386 n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 <| by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [polynomialRingsDef_386]
    push_cast
    ring
  have tensorPower : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := tensorPower 4 (by norm_num)
  have h3 := tensorPower 3 (by norm_num)
  have h4 := tensorPower 1 (by norm_num)
  have e : wittSubspaceDef_180 n k = 12 * ((n + 1) * k ^ 5) := by rw [wittSubspaceDef_180, polynomialRingsDef_386]; ring
  have matrix_linear_eq_lem_9940 : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [mvpolyPolyDef_168, e, matrix_linear_eq_lem_9940]
  omega

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem matrix_linear_prop_of_mvpoly_poly_lem_186 (hn : 0 < n) (hι : Fintype.card ι ≤ k)
    (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hnk : n ≤ k) (hs : s ≤ k)
    {IsAbsExistsPred382 : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (matrix_eq_zero_lem_168 : 0 < J)
    (hC : Arithmetic2.ConstantTuple.IsMvpolyPolyPropPred182 s k IsAbsExistsPred382 J z ρ u g τ γ) (p : ℕ) [Fact p.Prime] {i : ℕ} (hi : i <
        s)
    {P : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n}
    (hP : P ∈ CoreArithmeticNs200.submodulePrimeDef_2 p n k (mvpolyPolyDef_948 p n ρ) τ γ (mvpolyPolyDef_1252 p n u g) i) :
    mvpolyPolyDef_1212 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P ∈
        IsSubmoduleAbsLePred p _ (MatrixLinearNs370.AlgClosureLoc6 p) (IsSuppLePred2 (s := s) n k τ) (mvpolyPolyDef_168 n k γ i) ∧
      wittSubspaceDef_532 (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (mvpolyPolyDef_168 n k γ i)
          (mvpolyPolyDef_1212 (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ P) ∈
        Arithmetic2.null p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_1110 k) (mvpolyPolyDef_568 (s := s) p n k τ ρ u)
          (mvpolyPolyDef_734 (s := s) n k τ u) (polynomialRingsDef_254 k γ) (wittSubspaceDef_396 (s := s) p n g) (i + 1) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨h_step_hyp_37134, h_step_hyp_27466, coreArithmeticDef_1968⟩ := polynomial_rings_le_of_mvpoly_poly_lem_156 hφ hn hnk matrix_eq_zero_lem_168 hC
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨(h_step_hyp_37134 l).1, (hC.1 l).2⟩
  have hρ : ∀ i, (ρ i).totalDegree ≤ k := fun i => (hC.2.1 i).1.1
  have h_step_hyp_42814 : 4 * (wittSubspaceDef_180 n k : ℝ) + 2 * k ≤ polynomialRingsDef_1110 k := by exact_mod_cast coreArithmeticDef_1968
  have linear_recurrence_eq_lem_476 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have PolynomialRingsNs1206 : (0 : ℝ) ≤ wittSubspaceDef_180 n k := Nat.cast_nonneg _
  have mul : ∀ {a b : ℕ} {F G : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct210 ι φ s => n},
      F ∈ IsSubmoduleAbsLePred p _ _ (IsSuppLePred2 n k τ) a → G ∈ IsSubmoduleAbsLePred p _ _ (IsSuppLePred2 n k τ) b →
      wittSubspaceDef_532 p _ n k hn τ (a + b) (F * G) =
        wittSubspaceDef_532 p _ n k hn τ a F * wittSubspaceDef_532 p _ n k hn τ b G := fun hF hG => by
    rw [wittSubspaceDef_532, mul_add]
    exact matrix_linear_eq_lem_378 ((matrix_linear_iff_lem_870 _ _).1 hF) ((matrix_linear_iff_lem_870 _ _).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : PolynomialRingsStruct210 ι φ s => n},
      F ∈ IsSubmoduleAbsLePred p _ _ 1 d → wittSubspaceDef_532 p _ n k hn τ a F ∈ IsSubmoduleAbsLePred p _ _ 1 (d + a) :=
    fun a d F hF => by
    have := matrix_linear_mem_lem_1896 (hn := hn) (k := k) (τ := τ) (N := p ^ (n - 1) * a) hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  set Φ := mvpolyPolyDef_1212 (s := s) (φ := φ) p (MatrixLinearNs370.AlgClosureLoc6 p) n k τ
  have cof : ∀ A ∈ IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k,
      Φ A ∈ IsSubmoduleAbsLePred p _ _ (IsSuppLePred2 n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧
        Φ A ∈ IsSubmoduleAbsLePred p _ _ 1 (n * k) := fun A hA => by
    have h2 := witt_subspace_prop_lem_418 (s := s) (φ := φ) k τ hn hA (matrix_linear_mem_lem_1106
      (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (h_step_hyp_37134 l).2.2)
      hA hA)
    refine ⟨CoreArithmeticNs200.witt_subspace_mem_lem_538 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  induction i using Nat.strong_induction_on generalizing P with
  | _ i ih =>
  obtain ⟨-, -, d1, d2, d3⟩ := h_step_hyp_27466 i hi
  have h_le_hyp_5908 : (n : ℝ) * k + mvpolyPolyDef_168 n k γ i ≤ wittSubspaceDef_180 n k := by exact_mod_cast d2
  have wt : Φ P ∈ IsSubmoduleAbsLePred p _ _ (IsSuppLePred2 n k τ) (mvpolyPolyDef_168 n k γ i) := by
    refine CoreArithmeticNs200.witt_subspace_mem_lem_538 ?_ (witt_subspace_prop_lem_418 k τ hn hP.1.1 (matrix_linear_mem_lem_1106
      (Nat.cast_nonneg (polynomialRingsDef_386 n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (h_step_hyp_37134 l).2.1) hP.1.2 hP.1.1)).1
    linarith
  have coeffDef_30 := CoreArithmeticNs200.witt_subspace_mem_lem_538 h_le_hyp_5908 (dg (mvpolyPolyDef_168 n k γ i) (cof P hP.1.1).2)
  refine ⟨wt, ?_⟩
  rw [CoreArithmeticNs200.matrix_linear_le_lem_488]
  refine Submodule.mem_sup_right ⟨⟨CoreArithmeticNs200.witt_subspace_mem_lem_538 (by linarith) coeffDef_30, ?_⟩,
    (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : wittSubspaceDef_532 p _ n k hn τ (mvpolyPolyDef_168 n k γ i) (Φ P) ∈
        IsSubmoduleAbsLePred p _ _ (IsSuppLePred2 n k τ) (mvpolyPolyDef_168 n k γ i) :=
      (matrix_linear_iff_lem_870 _ _).2 fun a ha =>
        le_of_eq (matrix_linear_mem_lem_2744 ((matrix_linear_iff_lem_870 _ _).1 wt) ha)
    have h3 := matrix_linear_prop_lem_996 (hn := hn) (k := k) (τ := τ)
      (N := p ^ (n - 1) * mvpolyPolyDef_168 n k γ i)
      (witt_subspace_prop_lem_214 (p := p) (s := s) (φ := φ) k τ P)
    have t0 : 0 ≤ mvpolyPolyAbsDef_38 n k := by
      unfold mvpolyPolyAbsDef_38 polynomialRingsDef_998 polynomialRingsDef_464; positivity
    refine CoreArithmeticNs200.witt_subspace_mem_lem_538 (by linarith) (matrix_linear_mem_lem_1106
      (y := ∑ l, |mvpolyPolyDef_734 (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum
      (f := fun l => |mvpolyPolyDef_734 (s := s) n k τ u l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [mvpolyPolyDef_734, IsSuppLePred2, absDef_254]; ring)
    · exact le_of_eq (by simp only [mvpolyPolyDef_734, IsSuppLePred2, absDef_254]; ring)
    · simpa only [IsSuppLePred2, absDef_254, mul_zero, mul_one, zero_add] using h4
  set S := Submodule.span _ {wittSubspaceDef_396 (s := s) p n g i f} ⊔
    Arithmetic2.submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_1110 k) (mvpolyPolyDef_568 (s := s) p n k τ ρ u) ⊔
    Arithmetic2.null p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_1110 k) (mvpolyPolyDef_568 (s := s) p n k τ ρ u)
      (mvpolyPolyDef_734 (s := s) n k τ u) (polynomialRingsDef_254 k γ) (wittSubspaceDef_396 (s := s) p n g) i
  have s1 : Submodule.span _ {wittSubspaceDef_396 (s := s) p n g i f} ⊔
      Arithmetic2.submoduleAbsDef_20 p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_1110 k) (mvpolyPolyDef_568 (s := s) p n k τ ρ u) ≤
          S :=
    le_sup_left
  have s2 : Arithmetic2.null p (MatrixLinearNs370.AlgClosureLoc6 p) n (polynomialRingsDef_1110 k) (mvpolyPolyDef_568 (s := s) p n k τ ρ u)
      (mvpolyPolyDef_734 (s := s) n k τ u) (polynomialRingsDef_254 k γ) (wittSubspaceDef_396 (s := s) p n g) i ≤ S :=
    le_sup_right
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n), ∀ X,
      X ∈ Z ↔ wittSubspaceDef_532 p _ n k hn τ (wittSubspaceDef_180 n k) (Φ X) ∈
        S * IsSubmoduleAbsLePred p _ _ 1 (2 * (wittSubspaceDef_180 n k : ℝ)) :=
    ⟨(S * IsSubmoduleAbsLePred p _ _ 1 (2 * (wittSubspaceDef_180 n k : ℝ))).comap
      (({ toFun := wittSubspaceDef_532 p _ n k hn τ (wittSubspaceDef_180 n k)
          map_add' := matrix_linear_eq_lem_7372 _
          map_smul' := matrix_linear_eq_lem_12180 _ } : _ →ₗ[MatrixLinearNs370.AlgClosureLoc6 p] _) ∘ₗ Φ.toLinearMap),
      fun _ => Iff.rfl⟩
  obtain ⟨⟨du, -⟩, mvpoly_poly_eq_zero_of_prime_val_lem, -⟩ := (hC.2.2 i hi).1 f
  have core_arithmetic_eq_lem_15082 : ∀ j ≤ i, Arithmetic2.null p _ n k (mvpolyPolyDef_948 p n ρ) τ γ (mvpolyPolyDef_1252 p n u g) j *
      IsSubmoduleAbsLePred p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j h_eq_hyp_6438 =>
      rw [CoreArithmeticNs200.matrix_linear_le_lem_488, Submodule.sup_mul]
      refine sup_le (h_eq_hyp_6438 (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) hQ
      have exp_eventually_lem_18 := matrix_linear_le_lem_1650 (n := n) hk (h_step_hyp_27466 j (by omega)).2.1
      obtain ⟨b, hb⟩ : ∃ b, wittSubspaceDef_180 n k = mvpolyPolyDef_168 n k γ j + b :=
        Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * wittSubspaceDef_180 n k := by
        exact_mod_cast (show n * k + b ≤ 2 * wittSubspaceDef_180 n k by omega)
      have e := mul w (CoreArithmeticNs200.witt_subspace_mem_lem_538 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [IsConvexMeasureExistsPred82, map_mul, e]
      exact Submodule.mul_mem_mul (s2 (mono_prop_lem_8 hj hw))
        (CoreArithmeticNs200.witt_subspace_mem_lem_538 hb' (dg b (cof A hA).2))
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 hP.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (core_arithmetic_eq_lem_15082 i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((IsConvexMeasureExistsPred82 _).2
        (mul_le_mul' s1 le_rfl (witt_subspace_prop_of_mvpoly_poly_lem_164 hn hnk ρ p hτ hi f du mvpoly_poly_eq_zero_of_prime_val_lem hA).2))
    · exact (IsConvexMeasureExistsPred82 _).2
        (mul_le_mul' (le_sup_right.trans s1) le_rfl (witt_subspace_prop_of_mvpoly_poly_lem_172 hn hnk ρ u p hτ hρ hc hA).2)
  obtain ⟨a, ha⟩ : ∃ a, wittSubspaceDef_180 n k = mvpolyPolyDef_168 n k γ i + a :=
    Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ wittSubspaceDef_180 n k := Nat.cast_le.2 (by omega)
  have h_le_hyp_3210 : (g i f : ℝ) ≤ k := Nat.cast_le.2 mvpoly_poly_eq_zero_of_prime_val_lem
  have e := mul wt (mvpoly_poly_supp_eq_zero_lem_32 (Nat.cast_nonneg a))
  have e1 : wittSubspaceDef_532 (ι := ι) (φ := φ) (s := s) p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ a 1 =
      absDef_502 p _ n hn ^ a := by
    rw [absDef_502, ← pow_mul]
    exact matrix_linear_prop_lem_2012 _
  rw [← ha, mul_one, e1] at e
  rw [IsConvexMeasureExistsPred82, e] at matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨α, β, γ', hα, hβ, hγ, matrix_linear_le_lem_796⟩ := witt_subspace_mem_lem_314 (k := k) hn τ ρ u p ⟨i, hi⟩ f a (g i f)
  have combinatoricsGraphDef_120 : wittSubspaceDef_396 (ι := ι) (s := s) p n g i f =
      IsPolynomialRingsExistsPred102 p _ _ (X (mvpolyPolyDef_1218 ⟨i, hi⟩ f 0)) ^ g i f := by
    simp only [wittSubspaceDef_396, IsMvpolyPolyLtPred26, hi, ↓reduceDIte, map_X]
  rw [← combinatoricsGraphDef_120] at matrix_linear_le_lem_796
  have hb := artin_galois_prop_of_mvpoly_poly_lem_430 hn hk τ ρ u p (Sum.inr ((⟨i, hi⟩, f), 1))
  generalize wittSubspaceDef_532 p (MatrixLinearNs370.AlgClosureLoc6 p) n k hn τ (mvpolyPolyDef_168 n k γ i) (Φ P) = T at matrix_linear_mem_of_mvpoly_poly_lem_134 coeffDef_30 ⊢
  rw [← mul_one T, matrix_linear_le_lem_796, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul matrix_linear_mem_of_mvpoly_poly_lem_134 hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (CoreArithmeticNs200.submodule_le_lem_204.trans (CoreArithmeticNs200.witt_subspace_mem_lem_538
        (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (CoreArithmeticNs200.witt_subspace_mem_lem_538 (by linarith) (witt_subspace_mem_lem_190 coeffDef_30 hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb))
      (CoreArithmeticNs200.witt_subspace_mem_lem_538 (by linarith) (witt_subspace_mem_lem_190 coeffDef_30 hγ))

end ExplicitBounds.PolynomialRingsNs340
