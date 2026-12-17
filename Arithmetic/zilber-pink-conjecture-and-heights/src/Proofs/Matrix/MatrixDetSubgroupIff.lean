import Proofs.Matrix.MatrixDetSubmoduleIff7
import Proofs.Matrix.MatrixDetSubgroupEq5
import Proofs.Measure.MeasureMatrixDetMem
import Proofs.Matrix.MatrixSubgroupFinset
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly14
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.V
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_6529.aux_sym_7990 aux_sym_9078.aux_sym_3096
open W (aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 AuxNs5263 aux_sym_5458 aux_sym_4831 aux_sym_2804 aux_sym_11009 aux_sym_995 auxDef_11092)
open aux_sym_10665 (aux_sym_364 aux_decl_156 auxDef_10560 aux_sym_4497)
variable {D : AuxStruct54} {Γ : Subgroup (aux_sym_5527 D.n)} {γ : aux_sym_5527 D.n} {l : aux_sym_5046 D.n ℚ} {x y z : aux_sym_3583 D.n ℝ} {B T k k₀ Y : ℕ} {f g u : aux_sym_3583 D.n ℝ → ℂ}

theorem aux_iff_lem_1079 : aux_sym_4509 D Γ 1 k f ↔ f ∈ D.aux_sym_4913 ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * f y := by
  simp only [aux_sym_4509, aux_sym_10278.AuxNs462, aux_iff_lem_845, mul_one, one_mul, forall_const]; rfl
theorem aux_decl_416 (h : γ ∈ D.aux_sym_5807 3) : auxDef_4889 D.L D.y₀ γ := (((aux_lem_8125 D 3).1 γ).1 h).1
theorem aux_sym_2279 (h : γ ∈ D.aux_sym_5807 3) : D.AuxNs199 D (aux_sym_3395 γ) := (aux_lem_8125 D 3).2 γ (aux_decl_416 h)
theorem aux_sym_6759 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_816 (aux_sym_3395 γ) y = aux_sym_47 γ y := congrArg (· *ᵥ y) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem aux_eq_lem_7136 (γ δ : aux_sym_5527 D.n) : aux_sym_3395 (γ * δ) = aux_sym_3395 γ * aux_sym_3395 δ := aux_eq_lem_4990 γ δ
theorem aux_eq_lem_12538 (γ : aux_sym_5527 D.n) : aux_sym_3395 γ * aux_sym_3395 γ⁻¹ = 1 ∧ aux_sym_3395 γ⁻¹ * aux_sym_3395 γ = 1 := aux_eq_lem_10532 γ
theorem aux_eq_lem_8987 {a b c : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) (β : Matrix (Fin b) (Fin c) ℚ) (y : aux_sym_3583 c ℝ) : aux_sym_816 (α * β) y = aux_sym_816 α (aux_sym_816 β y) :=
  (congrArg (· *ᵥ y) (aux_eq_lem_15563 α β)).trans (mulVec_mulVec y _ _).symm
theorem aux_eq_lem_3502 (cn : auxDef_10560) (h : γ ∈ D.aux_sym_5807 3) (m : y ∈ D.X) (e : g (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * f y) :
    aux_sym_2804 D k g (aux_sym_47 γ y) = aux_sym_2804 D k f y := by
  rw [aux_sym_2804, aux_sym_2804, e, ← (aux_sym_8275 cn (aux_decl_416 h) m).2.2, mul_pow, pow_right_comm, Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity),
    norm_mul, norm_pow]
  ring
theorem aux_sym_4779 (aux_sym_10256 : F.aux_sym_3740) (D : AuxStruct54) : D.auxDef_5201 D.X := (Set.sep_eq_self_iff_mem_true.2 fun _ _ => aux_lem_29828 : D.aux_sym_179 ⊤ D.y₀ = D.X) ▸
  (aux_sym_10256 D ⊤ _ ⟨aux_sym_4150, fun _ _ _ _ => trivial, fun _ _ => aux_lem_29828⟩).2.2.2.2.2.2.2.1
theorem aux_sym_5026 (a : D.AuxNs199 D l) : aux_sym_4497 D (aux_sym_1372 l) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (aux_lem_153 a).e), (aux_lem_153 a).h⟩, a.2.2.2⟩
theorem aux_eq_lem_11270 (e : l * l = 1) : aux_sym_1372 l * aux_sym_1372 l = 1 := (aux_eq_lem_15563 l l).symm.trans ((congrArg aux_sym_1372 e).trans aux_eq_lem_7238)
theorem aux_eq_lem_10397 (h : γ ∈ D.aux_sym_5807 3) (y v : aux_sym_3583 D.n ℝ) : aux_sym_8639 D (aux_sym_47 γ y) (aux_sym_47 γ v) = aux_sym_8639 D y v := by
  rw [← aux_sym_6759, ← aux_sym_6759]; exact (aux_lem_153 (aux_sym_2279 h)).aux_sym_8639 (m := D.mem) (m' := D.mem) y v
theorem aux_eq_lem_4767 (h : γ ∈ D.aux_sym_5807 3) (y x : aux_sym_3583 D.n ℝ) : aux_decl_452 D (aux_sym_47 γ y) (aux_sym_47 γ x) = aux_decl_452 D y x := by
  rw [aux_decl_452, aux_decl_452, ← aux_eq_lem_10397 h y]; exact congrArg _ (mulVec_sub _ _ _).symm
theorem aux_lem_12720 (h : γ ∈ D.aux_sym_5807 3) (m : AuxNs5263 D B y) : AuxNs5263 D B (aux_sym_47 γ y) := by
  simpa only [one_pow, mul_one, aux_sym_6759] using
    aux_lem_19203 (aux_sym_2279 h) ((congrArg (matrixDef_334 1) (inv_eq_right_inv (aux_eq_lem_12538 γ).1)).mpr (aux_lem_11501 γ⁻¹.1)) m
theorem aux_lem_23017 {l' : aux_sym_5046 D.n ℚ} (h : γ ∈ D.aux_sym_5807 3) (e : aux_sym_3395 γ * l = l' * aux_sym_3395 γ) (m : y ∈ aux_sym_4831 D (aux_sym_1372 l)) : aux_sym_47 γ y ∈ aux_sym_4831 D (aux_sym_1372 l') :=
  ⟨aux_sym_9938 (aux_decl_416 h) m.1, by
    change aux_sym_816 _ _ = _
    rw [← aux_sym_6759, ← aux_eq_lem_8987, ← e, aux_eq_lem_8987, show aux_sym_816 l y = y from m.2]⟩
theorem aux_eq_lem_16500 {l' : aux_sym_5046 D.n ℚ} (e : l' * aux_sym_3395 γ = aux_sym_3395 γ * l) : aux_sym_3395 γ⁻¹ * l' = l * aux_sym_3395 γ⁻¹ := by
  rw [← mul_one l', ← (aux_eq_lem_12538 γ).1, ← mul_assoc l', e, ← mul_assoc, ← mul_assoc, (aux_eq_lem_12538 γ).2, one_mul]
theorem aux_sym_5190 (D : AuxStruct54) : AuxNs5727 D (D.aux_sym_5807 3) 1 := ⟨le_rfl, by simp, by simp⟩
theorem aux_lem_22194 {r : ℝ} (m : y ∈ D.X) : aux_sym_995 D r y y := ⟨m, by simpa using sq_nonneg r⟩
theorem aux_lem_29683 (h : aux_sym_995 D (1 / B) x y) (aux_sym_8380 : 0 < T) (le : T ≤ B) : aux_sym_995 D (1 / T) x y := ⟨h.1, h.2.trans (by gcongr)⟩
theorem aux_lem_10156 (h : aux_sym_995 D (1 / B) x y) : 1 + √(aux_decl_452 D y x) ≤ 2 := by
  have : √(aux_decl_452 D y x) ≤ 1 := Real.sqrt_le_one.2 (h.2.trans (pow_le_one₀ (by positivity) (by simpa using Nat.cast_inv_le_one B)))
  linarith
theorem of_complex_lem_169 (h : aux_sym_4509 D Γ l k f) (c : ℂ) : aux_sym_4509 D Γ l k (c • f) := ⟨of_complex_lem_653 h.1 c, fun γ m e y p => by
  rw [Pi.smul_apply, Pi.smul_apply, h.2 γ m e y p, smul_eq_mul, smul_eq_mul, mul_left_comm]⟩
theorem aux_lem_12812 (L : Γ ≤ D.aux_sym_5807 3) (hu : aux_sym_4509 D (D.aux_sym_5807 3) 1 k₀ u) (h : aux_sym_4509 D Γ l k f) : aux_sym_4509 D Γ l (k₀ + k) (u * f) :=
  ⟨of_complex_lem_638 (of_complex_lem_660 hu.1 l) h.1, fun γ m e y p => by
    rw [Pi.mul_apply, Pi.mul_apply, h.2 γ m e y p, eq_of_subgroup_complex_lem_7 hu (L m) p.1]; ring⟩
theorem complex_eq_lem_448 {C : ℝ} (C0 : 0 < C) (y : aux_sym_3583 D.n ℝ) : aux_sym_2804 D k (((C⁻¹ : ℝ) : ℂ) • f) y = aux_sym_2804 D k f y / C := by
  rw [norm_eq_of_complex_lem_25, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
theorem aux_sym_8482 : Real.exp (-((1 : ℕ) : ℝ)) ≤ 1 / 2 := (exp_le_lem_133 1).trans (by norm_num)
theorem complex_le_lem {C : ℝ} {S : Set (aux_sym_3583 D.n ℝ)} (h : IsLUB (aux_sym_2804 D k f '' S) C) (C0 : 0 < C) :
    (∀ y ∈ S, aux_sym_2804 D k (((C⁻¹ : ℝ) : ℂ) • f) y ≤ 1) ∧ ∃ y ∈ S, 1 / 2 < aux_sym_2804 D k (((C⁻¹ : ℝ) : ℂ) • f) y := by
  obtain ⟨_, ⟨y, m, rfl⟩, p⟩ := (lt_isLUB_iff h).1 (half_lt_self C0)
  simp only [complex_eq_lem_448 C0]
  exact ⟨fun y m => (div_le_one C0).2 (h.1 ⟨y, m, rfl⟩), y, m, (lt_div_iff₀ C0).2 (by linarith)⟩

theorem coe (nm : AuxNs1720) (m : z ∈ D.X) (M : aux_sym_5046 D.n ℝ) : ∃ A : ℕ, ∀ w, ‖M *ᵥ w‖ ≤ A + aux_sym_8639 D z w := by
  obtain ⟨c, -, h⟩ := nm D.n
  obtain ⟨A, hA⟩ := exists_nat_ge (∑ i, aux_sym_8639 D z ((M * (aux_sym_9261 D.L ℝ)⁻¹) i))
  refine ⟨A, fun w => (pi_norm_le_iff_of_nonneg (add_nonneg A.cast_nonneg (aux_le_lem_9115 m w))).2 fun i => ?_⟩
  have p := ((h D le_rfl z m z m).2.2.2.2.2.2.2 ((M * (aux_sym_9261 D.L ℝ)⁻¹) i) w).2
  have e : (M * (aux_sym_9261 D.L ℝ)⁻¹) i ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ w = (M *ᵥ w) i := by
    change ((M * (aux_sym_9261 D.L ℝ)⁻¹) *ᵥ aux_sym_9261 D.L ℝ *ᵥ w) i = _
    rw [mulVec_mulVec, mul_assoc, nonsing_inv_mul _ (det_ne_zero_lem_7 (R := ℝ) D.mem).isUnit, mul_one]
  have q := (Finset.single_le_sum (f := fun i => aux_sym_8639 D z ((M * (aux_sym_9261 D.L ℝ)⁻¹) i)) (fun i _ => aux_le_lem_9115 m _) (Finset.mem_univ i)).trans hA
  have a := aux_le_lem_9115 m ((M * (aux_sym_9261 D.L ℝ)⁻¹) i)
  have b := aux_le_lem_9115 m w
  rw [e] at p
  refine abs_le_of_sq_le_sq (p.trans ?_) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right q b, sq_nonneg (A : ℝ), sq_nonneg (aux_sym_8639 D z w), mul_nonneg (a.trans q) b]
theorem aux_sym_10741 (cn : auxDef_10560) (aux_sym_6806 : aux_sym_8323) (nm : AuxNs1720) (aux_sym_4473 : auxDef_5048) (aux_sym_4293 : AuxNs539) (s : auxDef_194 D) (L : AuxNs5727 D Γ Y) (i : D.AuxNs199 D l) (d : matrixDef_334 B l)
    (h : aux_sym_4509 D Γ l k f) : ∃ j : ℕ, ∀ Z : ℕ, ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), AuxNs5263 D Z y → aux_sym_2804 D k f y ≤ ((Z + 2) ^ j : ℕ) := by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, c, -, h3⟩ := aux_sym_4473 D.n, aux_sym_4293 D.n, nm D.n
  obtain ⟨X, hX⟩ : ∃ X : ℕ, |(aux_sym_9261 D.L ℤ).det| ≤ X := ⟨_, (Int.natCast_natAbs _).ge⟩
  obtain ⟨S, -, hS⟩ := h2 D X le_rfl s hX Γ Y (B + (X + B + 2) ^ c₁) L
  have : ∀ p : aux_sym_5046 D.n ℚ × aux_sym_3583 D.n ℝ, ∃ A : ℕ, p.2 ∈ D.X → ∀ γ ∈ Γ, p.1 * aux_sym_3395 γ = aux_sym_3395 γ * l → ∃ δ ∈ Γ, aux_sym_3395 δ * l = l * aux_sym_3395 δ ∧
      ∀ y, ‖aux_sym_47 δ y‖ ≤ A + aux_sym_8639 D p.2 (aux_sym_47 γ y) := fun p => by
    by_cases e : p.2 ∈ D.X ∧ ∃ γ ∈ Γ, p.1 * aux_sym_3395 γ = aux_sym_3395 γ * l
    · obtain ⟨m, γ₀, aux_sym_6713, e0⟩ := e
      obtain ⟨A, hA⟩ := coe nm m (γ₀⁻¹.1.map (Int.cast : ℤ → ℝ))
      exact ⟨A, fun _ γ g e => ⟨γ₀⁻¹ * γ, Γ.mul_mem (Γ.inv_mem aux_sym_6713) g, by
        rw [aux_eq_lem_7136, mul_assoc, ← e, ← mul_assoc, aux_eq_lem_16500 e0, mul_assoc], fun y => by rw [aux_sym_10665.P.aux_sym_10662]; exact hA _⟩⟩
    · exact ⟨0, fun m γ g e' => (e ⟨m, γ, g, e'⟩).elim⟩
  choose A hA using this
  obtain ⟨-, C, j, hC⟩ := h.1
  obtain ⟨C', hC'⟩ := exists_nat_ge C
  obtain ⟨a, ha⟩ : aux_sym_5800 fun W => C' * (1 + (S.sum A + 2 ^ c * ((1 + (X + B + W) ^ c₁) ^ c * c))) ^ j := by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  refine ⟨a, fun Z y m t => le_trans ?_ (Nat.cast_le.2 (ha (Z + 2) (by omega)))⟩
  obtain ⟨y₁, aux_sym_2778, y2, h_step_28263⟩ := h1 D X le_rfl s hX B l y i d m
  obtain ⟨γ, g, p, p1, p2, -, aux_sym_838⟩ := hS l y₁ i (aux_lem_9774 d (by omega)) aux_sym_2778.2 (aux_lem_18024 y2 (by omega))
  obtain ⟨δ, g', e, b⟩ := hA p aux_sym_838.1 γ g p2
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have m' := aux_lem_23017 (L.1 g') e m
  have n1 := (h3 D le_rfl _ aux_sym_838.1 _ (aux_sym_9938 (aux_decl_416 (L.1 g)) aux_sym_2778.1)).2.2.2.1 (aux_sym_47 γ y)
  obtain ⟨-, -, -, aux_sym_6544, -, -, aux_sym_1186, -⟩ := h3 D le_rfl _ aux_sym_2778.1 _ m.1
  have aux_sym_9071 : √(aux_decl_452 D y y₁) ≤ (X + B + (Z + 2) : ℝ) ^ c₁ := by
    rw [((aux_sym_6806 D y m.1).2.2.1 y₁ aux_sym_2778.1).2.2.1, ← add_assoc]
    have : (1 : ℝ) ≤ (X + B + Z + 2) ^ c₁ := one_le_pow₀ (by norm_cast; omega)
    exact Real.sqrt_le_iff.2 ⟨by positivity, (h_step_28263 Z t).trans (by nlinarith)⟩
  have aux_sym_9878 : (A p : ℝ) ≤ ∑ q ∈ S, (A q : ℝ) := Finset.single_le_sum (f := fun q => (A q : ℝ)) (fun _ _ => Nat.cast_nonneg _) p1
  rw [aux_eq_lem_10397 (L.1 g)] at n1
  rw [← aux_eq_lem_3502 cn (L.1 g') m.1 (h.2 δ g' e y m)]
  refine (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 (pow_le_one₀ (G _ m'.1).1.le (G _ m'.1).2.1))).trans
    ((hC _ m').trans ?_)
  push_cast
  exact mul_le_mul hC' (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl ((b y).trans (add_le_add aux_sym_9878 (n1.trans (mul_le_mul
    (pow_le_pow_left₀ (by positivity) (aux_lem_10156 aux_sym_838) _) ((aux_sym_6544 y).trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl aux_sym_9071) _)
      aux_sym_1186 (aux_le_lem_9115 m.1 y) (by positivity))) (aux_le_lem_9115 aux_sym_2778.1 y) (by positivity)))))) _) (by positivity) C'.cast_nonneg
theorem aux_sym_2926 (cn : auxDef_10560) (aux_sym_6806 : aux_sym_8323) (nm : AuxNs1720) (aux_sym_4473 : auxDef_5048) (aux_sym_4293 : AuxNs539) (dec : auxDef_650) (s : auxDef_194 D) (L : AuxNs5727 D Γ Y) (i : D.AuxNs199 D l)
    (d : matrixDef_334 B l) (h : aux_sym_4509 D Γ l k f) (aux_sym_5270 : 0 < k₀) (hu : aux_sym_4509 D (D.aux_sym_5807 3) 1 k₀ u) (b : ∀ y ∈ D.X, aux_sym_2804 D k₀ u y ≤ 1) :
    ∃ C, ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D (k₀ + k) (u * f) y ≤ C := by
  obtain ⟨⟨j, hj⟩, c, hc⟩ := aux_sym_10741 cn aux_sym_6806 nm aux_sym_4473 aux_sym_4293 s L i d h, dec D.n
  obtain ⟨X, hX⟩ : ∃ X : ℕ, |(aux_sym_9261 D.L ℤ).det| ≤ X := ⟨_, (Int.natCast_natAbs _).ge⟩
  obtain ⟨a, ha⟩ : aux_sym_5800 fun W => ((X + 1 + 1 + k₀ + W) ^ c + 2) ^ j := by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  refine ⟨a.factorial * Real.exp 3, fun y m => ?_⟩
  have p := fun κ => hc D X le_rfl s hX _ 1 1 1 k₀ κ u (aux_sym_5190 D) (aux_lem_16406 D) (mul_one 1) aux_lem_7788 aux_sym_5270 hu (fun y m => b y m.1) y
    (aux_iff_lem_845.2 m.1)
  have q : ∀ κ : ℕ, AuxNs5263 D ((X + 1 + 1 + k₀ + κ + 2) ^ c) y → aux_sym_2804 D k₀ u y ≤ Real.exp (1 - κ) →
      aux_sym_2804 D k₀ u y * aux_sym_2804 D k f y ≤ a.factorial * Real.exp 3 := fun κ t e => by
    have r := (hj _ y m t).trans (Nat.cast_le.2 (ha (κ + 2) (by omega)))
    have r' := (div_le_iff₀' (by positivity)).1 (Real.pow_div_factorial_le_exp (κ + 2 : ℝ) (by positivity) a)
    push_cast at r
    refine (mul_le_mul e (r.trans r') (le_of_complex_lem_89 _ _ _ _) (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  rw [eq_of_complex_lem_434]
  by_cases e : ∃ κ : ℕ, AuxNs5263 D ((X + 1 + 1 + k₀ + κ + 2) ^ c) y
  · obtain ⟨κ, t⟩ := e
    induction κ with
    | zero => exact q 0 t ((b y m.1).trans (Real.one_le_exp (by simp)))
    | succ κ ih => exact (em _).elim ih fun n => q _ t ((p κ n).trans_eq (by congr 1; push_cast; ring))
  · have : aux_sym_2804 D k₀ u y ≤ 0 := ge_of_tendsto' (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
      fun κ => p κ fun t => e ⟨κ, t⟩
    exact (mul_nonpos_of_nonpos_of_nonneg this (le_of_complex_lem_89 _ _ _ _)).trans (by positivity)

theorem aux_sym_357 {ι : Type} [Fintype ι] (A : ι → ι → ℂ) {δ : ℝ} (h : ∀ p, 2 * δ ≤ ‖A p p‖) :
    ∃ a : ι → Fin (Fintype.card ι + 1), ∀ p, δ ≤ ‖∑ q, ((a q : ℕ) : ℂ) * A q p‖ := by
  classical
  by_contra! H
  choose p hp using H
  have := Fintype.card_le_of_injective (fun x : (ι → Fin (Fintype.card ι + 1)) × Fin (Fintype.card ι + 1) =>
      (Function.update x.1 (p x.1) x.2, p x.1)) (by
    rintro ⟨a, m⟩ ⟨a', m'⟩ e
    obtain ⟨e2, e1⟩ := Prod.ext_iff.1 e
    dsimp only at e1 e2
    have h1 := hp a
    have h2 := hp a'
    rw [e1] at e2 h1
    generalize p a' = q at *
    have o : ∀ r, r ≠ q → a r = a' r := fun r n => by simpa [Function.update_of_ne n] using congrFun e2 r
    refine Prod.ext (funext fun r => (em (r = q)).elim (fun e => e ▸ ?_) (o r)) (by simpa using congrFun e2 q)
    by_contra n
    have d : ∑ r, ((a r : ℕ) : ℂ) * A r q - ∑ r, ((a' r : ℕ) : ℂ) * A r q = (((a q : ℕ) - (a' q : ℕ) : ℤ) : ℂ) * A q q := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single q (fun r _ n => by rw [o r n, sub_self]) (by simp)]
      push_cast; ring
    have g := norm_sub_le (∑ r, ((a r : ℕ) : ℂ) * A r q) (∑ r, ((a' r : ℕ) : ℂ) * A r q)
    have w : (1 : ℝ) ≤ |(((a q : ℕ) - (a' q : ℕ) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs (show ((a q : ℕ) - (a' q : ℕ) : ℤ) ≠ 0 from fun z => n (Fin.ext (by dsimp only; omega)))
    rw [d, norm_mul, Complex.norm_intCast] at g
    nlinarith [h q, norm_nonneg (A q q)])
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at this
  have := Nat.le_of_mul_le_mul_left this Fintype.card_pos
  omega
theorem aux_sym_4301 (y : aux_sym_3583 D.n ℝ) : ‖f y * (√(aux_decl_156 D y ^ k) : ℝ)‖ = aux_sym_2804 D k f y := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), aux_sym_2804]
def auxDef_927 : Prop := AuxNs1431 fun c D X => ∀ (Z k : ℕ) (s : Finset (aux_sym_3583 D.n ℝ)), (∀ y ∈ s, AuxNs5263 D Z y) → (X + Z + 2) ^ c ≤ k → ∃ u,
  aux_sym_4509 D (D.aux_sym_5807 3) 1 k u ∧ (∀ x ∈ D.X, aux_sym_2804 D k u x ≤ 1) ∧ ∀ y ∈ s, 1 ≤ ((s.card + 2) ^ c : ℕ) * aux_sym_2804 D k u y
theorem aux_sym_10171 (aux_sym_8905 : aux_sym_7290) : auxDef_927 := fun n => by
  obtain ⟨c, hc⟩ := aux_sym_8905 n
  obtain ⟨a, ha⟩ : aux_sym_5800 fun W => 4 * (W * (W * c) + 1) := by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  refine ⟨c + a + 1, fun D X hn s hX Z k S hS hk => ?_⟩
  have aux_sym_5555 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ X + Z + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans hk)
  have : ∀ y : S, ∃ u, aux_sym_4509 D (D.aux_sym_5807 3) 1 k u ∧ (∀ x ∈ D.X, aux_sym_2804 D k u x ≤ c) ∧ 2 * (1 / 4) ≤ aux_sym_2804 D k u y := fun y => by
    obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := hc D X hn s hX Z k y 1 0 (hS _ y.2) ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk)
      norm_one.le fun v => by simp
    refine ⟨u, aux_iff_lem_1079.2 u1, aux_sym_8753, ?_⟩
    have p := aux_sym_10939 y (aux_lem_22194 (hS _ y.2).1)
    have q := norm_sub_norm_le 1 (u y * D.aux_sym_9256 (aux_sym_10665.aux_sym_6806 D y) y ^ k / (√(aux_decl_156 D y ^ k) : ℝ))
    have r : (1 : ℝ) / k ^ 3 ≤ 1 / 2 ^ 3 := by gcongr
    rw [_root_.zero_apply, sub_zero, norm_sub_rev] at p
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_div_assoc, norm_one,
      show ‖D.aux_sym_9256 (aux_sym_10665.aux_sym_6806 D y) y‖ = aux_decl_156 D y from rfl, Real.div_sqrt] at q
    unfold aux_sym_2804
    linarith
  choose u u1 aux_sym_8753 aux_sym_10939 using this
  obtain ⟨b, hb⟩ := aux_sym_357 (fun q p : S => u q p * (√(aux_decl_156 D p ^ k) : ℝ)) fun p => (aux_sym_10939 p).trans_eq (aux_sym_4301 _).symm
  have e : ∀ x, aux_sym_2804 D k (∑ q, ((b q : ℕ) : ℂ) • u q) x = ‖∑ q, ((b q : ℕ) : ℂ) * (u q x * (√(aux_decl_156 D x ^ k) : ℝ))‖ := fun x => by
    rw [← aux_sym_4301, Finset.sum_apply, Finset.sum_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have C0 : (0 : ℝ) < S.card * (S.card * c) + 1 := by positivity
  refine ⟨_, of_complex_lem_169 (Finset.sum_induction (fun q => ((b q : ℕ) : ℂ) • u q) (aux_sym_4509 D (D.aux_sym_5807 3) 1 k) (fun _ _ => of_subgroup_complex_lem_10)
    complex_of_subgroup_lem (s := Finset.univ) fun q _ => of_complex_lem_169 (u1 q) _) (((S.card * (S.card * c) + 1 : ℝ)⁻¹ : ℝ) : ℂ),
    fun x m => ?_, fun y m => ?_⟩
  · rw [complex_eq_lem_448 C0, div_le_one C0, e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (S.card * c : ℝ) fun q _ => ?_).trans (by simp))
    rw [norm_mul, aux_sym_4301, Complex.norm_natCast]
    exact mul_le_mul (Nat.cast_le.2 (by simpa using (b q).is_le)) (aux_sym_8753 q x m) (le_of_complex_lem_89 _ _ _ _) (Nat.cast_nonneg _)
  · rw [complex_eq_lem_448 C0, ← mul_div_assoc, one_le_div C0, e]
    have p : 4 * (S.card * (S.card * c) + 1) ≤ (S.card + 2) ^ (c + a + 1) :=
      le_trans (by dsimp only; gcongr <;> omega) ((ha (S.card + 2) (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega)))
    refine le_trans ?_ (mul_le_mul (Nat.cast_le.2 p) (hb ⟨y, m⟩) (by norm_num) (Nat.cast_nonneg _))
    push_cast
    linarith
theorem aux_sym_4572 {c : ℝ} (h : 1 ≤ c * aux_sym_2804 D k f y) : f y ≠ 0 := fun e => by
  rw [aux_sym_2804, e, norm_zero, zero_mul, mul_zero] at h; linarith
def auxDef_13481 : Prop := AuxNs1431 fun c D X => ∀ Γ Y k v, AuxNs5727 D Γ Y → aux_sym_6166 D Γ k v → ∃ y, AuxNs5263 D ((X + Y + k + 2) ^ c) y ∧ ∀ x x',
  aux_sym_995 D (1 / ((X + Y + k + 2) ^ c : ℕ)) x y → aux_sym_995 D (1 / ((X + Y + k + 2) ^ c : ℕ)) x' x → v x' ≠ 0
theorem aux_lem_32718 (cn : auxDef_10560) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6806 : aux_sym_8323) (nm : AuxNs1720) (aux_sym_4473 : auxDef_5048) (aux_sym_4293 : AuxNs539) (dec : auxDef_650) (aux_sym_10973 : auxDef_11092) (aux_sym_8905 : aux_sym_7290) : auxDef_13481 := fun n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, h2⟩, ⟨c₃, h3⟩, c₄, h4⟩ := aux_sym_4473 n, aux_sym_10171 aux_sym_8905 n, dec n, aux_sym_10973 n
  obtain ⟨c, hc⟩ : aux_sym_5800 fun W => (W + 2 + (W + (W + 1) ^ c₁) ^ c₂) ^ c₃ + 4 * (c₄ * ((W + (W + 1) ^ c₁) ^ c₂ + W)) := by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  refine ⟨c, fun D X hn s hX Γ Y k v L ⟨v1, y, m, v2⟩ => ?_⟩
  obtain ⟨y₁, -, t, -⟩ := h1 D X hn s hX 1 1 _ (aux_lem_16406 D) aux_lem_7788 (aux_iff_lem_845.2 aux_sym_4150)
  have hT := hc (X + Y + k + 2) (by omega)
  obtain ⟨k₀, e⟩ : ∃ k₀, k₀ = (X + Y + k + 2 + (X + Y + k + 2 + 1) ^ c₁) ^ c₂ := ⟨_, rfl⟩
  have p := Nat.pow_le_pow_left (show X + 1 + 2 ≤ X + Y + k + 2 + 1 by omega) c₁
  obtain ⟨u, u1, aux_sym_8753, aux_sym_10939⟩ := h2 D X hn s hX _ k₀ {y₁} (by simpa using t) ((Nat.pow_le_pow_left (by omega) _).trans e.ge)
  have aux_sym_5270 : 0 < k₀ := by rw [e]; positivity
  have aux_sym_8380 : 0 < (X + Y + k + 2) ^ c := by positivity
  simp only [← e] at hT
  generalize (X + Y + k + 2) ^ c = T at *
  obtain ⟨C, hC⟩ := aux_sym_2926 cn aux_sym_6806 nm aux_sym_4473 aux_sym_4293 dec s L (aux_lem_16406 D) aux_lem_7788 v1 aux_sym_5270 u1 aux_sym_8753
  obtain ⟨C, hC⟩ := Real.exists_isLUB ((Set.nonempty_of_mem (aux_iff_lem_845.2 m)).image (aux_sym_2804 D (k₀ + k) (u * v)))
    ⟨C, Set.forall_mem_image.2 hC⟩
  obtain ⟨-, -, -, -, _, _, G, -⟩ := cn D
  have C0 : 0 < C := lt_of_not_ge fun n => (aux_sym_4779 aux_sym_10256 D u v u1.1.1 v1.1.1 fun x q => norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left
    ((hC.1 ⟨x, aux_iff_lem_845.2 q, rfl⟩).trans n) (Real.sqrt_pos.2 (pow_pos (G x q).1 _)))).elim
      (fun z => aux_sym_4572 (aux_sym_10939 _ (Finset.mem_singleton_self _)) (z _ t.1)) fun z => v2 (z y m)
  obtain ⟨g1, z, aux_sym_7014, aux_sym_619⟩ := complex_le_lem hC C0
  have g := of_complex_lem_169 (aux_lem_12812 L.1 u1 v1) ((C⁻¹ : ℝ) : ℂ)
  have aux_sym_5344 := of_not_not fun n => ((h3 D X hn s hX Γ Y 1 1 _ 1 _ L (aux_lem_16406 D) (mul_one 1) aux_lem_7788 (by omega) g g1 z aux_sym_7014
    n).trans aux_sym_8482).not_gt aux_sym_619
  refine ⟨z, aux_lem_18024 aux_sym_5344 ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hT)), fun x x' a b o => ?_⟩
  have w := fun x y a (b : y ∈ D.X) => abs_le.1 (h4 D hn _ _ _ (1 / T) (aux_sym_5026 (aux_lem_16406 D)) (aux_eq_lem_11270 (mul_one 1)) g.1.1 (by omega)
    (by positivity) g1 x (aux_iff_lem_845.2 (And.left a)) y (aux_iff_lem_845.2 b) a)
  have r : (c₄ : ℝ) * (k₀ + k : ℕ) * (1 / T) ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
    exact_mod_cast le_trans (by gcongr; omega) ((Nat.le_add_left _ _).trans hT)
  have o' : aux_sym_2804 D (k₀ + k) (((C⁻¹ : ℝ) : ℂ) • (u * v)) x' = 0 := by simp [aux_sym_2804, o]
  linarith [(w x z a aux_sym_7014.1).1, (w x' x b a.1).1]
theorem aux_lem_32326 (aux_sym_5862 : auxDef_13481) (aux_sym_3546 : auxDef_11465) : auxDef_1968 := fun n => by
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := aux_sym_5862 n, aux_sym_3546 n
  obtain ⟨c, hc⟩ : aux_sym_5800 fun W => (W + W ^ c₁) ^ c₂ := by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  refine ⟨c, fun D X hn s hX Γ Y k f L h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, t, p⟩ := h1 D X hn s hX Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨x', aux_sym_1323, aux_sym_1492, -⟩ := h2 D X hn s hX _ (fun _ => 1) x (by positivity) (fun _ => ⟨aux_lem_16406 D,
    aux_lem_9774 aux_lem_7788 (Nat.one_le_pow _ _ (by omega)), (aux_iff_lem_845.2 t.1).2⟩) t
  exact p x x' (aux_lem_22194 t.1) aux_sym_1492 (z _ (aux_lem_29261 aux_sym_1323 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))))
def auxDef_6945 : Prop := auxDef_3007 fun c D X y₀ _ => ∀ (T : ℕ) y, 0 < T → AuxNs5263 D T y → ∃ α, AuxNs2478 D ((X + T + 2) ^ c) α ∧ aux_sym_995 D (1 / T) (aux_sym_816 α y₀) y
theorem aux_sym_3679 (gp : auxDef_144) (nm : AuxNs1720) (aux_sym_6342 : auxDef_2554) : auxDef_6945 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, _, -, h1⟩, c₂, c0, h2⟩ := aux_sym_6342 D₀ y₀ t₀ C n, nm n
  obtain ⟨c, hc⟩ : aux_sym_5800 fun W => (W + c₂ * W ^ 2) ^ c₁ := by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E T y aux_sym_8380 aux_sym_5344 => ?_⟩
  have m := b.2.2.2.1 _ C.aux_sym_10990.2.2.2
  obtain ⟨v, -, e, -⟩ := ((gp D).2.2.2.2 _ m).2.2.1 y aux_sym_5344.1
  obtain ⟨α, a, p⟩ := h1 D ι X t s hn b E (c₂ * T ^ 2) _ ((gp D).2.1 v) (e ▸ aux_lem_18024 aux_sym_5344 (by nlinarith))
  have q := (p _).trans (h2 D hn _ m _ m).2.2.2.2.2.2.1
  have r := Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (show T ≤ X + T + 2 by omega) 2)
  rw [sub_mulVec, ← e] at q
  refine ⟨α, ⟨a.1, a.2.1, aux_lem_9774 a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, a.1.2.2.2 _ m, ?_⟩
  rw [_root_.one_div_pow, le_div_iff₀' (by positivity)]
  push_cast at q
  exact le_of_mul_le_mul_left (((mul_assoc _ _ _).symm.trans_le q).trans_eq (mul_one _).symm) (Nat.cast_pos.2 c0)
theorem aux_sym_3997 (aux_sym_5862 : auxDef_13481) (aux_sym_10648 : auxDef_6945) : auxDef_11504 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, c₂, _, -, h2⟩ := aux_sym_5862 n, aux_sym_10648 D₀ y₀ t₀ C n
  obtain ⟨c, hc⟩ : aux_sym_5800 fun W => (W + W ^ c₁) ^ c₂ := by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k v L h => ?_⟩
  obtain ⟨x, aux_sym_5344, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k v L h
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) aux_sym_5344
  exact ⟨α, ⟨a.1, a.2.1, aux_lem_9774 a.2.2 ((Nat.pow_le_pow_left (by omega) _).trans (hc _ (by omega)))⟩, p x _ (aux_lem_22194 aux_sym_5344.1) q⟩
theorem aux_sym_4091 (aux_sym_5862 : auxDef_13481) (aux_sym_10648 : auxDef_6945) (aux_sym_3546 : auxDef_11465) (aux_sym_3217 : submoduleDef_12) : auxDef_2806 := fun D₀ y₀ t₀ C n => by
  obtain ⟨⟨c₁, h1⟩, ⟨c₂, _, -, h2⟩, ⟨c₃, h3⟩, ⟨c₄, _, -, h4⟩, h_step_17870, h5⟩ := aux_sym_5862 n, aux_sym_10648 D₀ y₀ t₀ C n, aux_sym_3546 n, aux_sym_3217 D₀ y₀ t₀ C n, aux_sym_1427 n
  obtain ⟨c, hc⟩ : aux_sym_5800 fun W => (W + W ^ c₁) ^ c₂ +
    (W + (W ^ c₁ + (W + (W + W ^ c₁) ^ c₂) ^ c₄ + (W + (W + W ^ c₁) ^ c₂ + W ^ c₄) ^ h_step_17870)) ^ c₃ := by
    repeat first | exact aux_sym_5800.const _ | exact aux_sym_5800.aux_decl_6 | apply aux_sym_5800.add | apply aux_sym_5800.mul | apply aux_sym_5800.pow
  refine ⟨c, (), trivial, fun D ι X t s hn b E Γ Y k B f L hB h z y m => of_not_not fun o => ?_⟩
  obtain ⟨x, aux_sym_5344, p⟩ := h1 D X hn s b.2.2.2.2.1 Γ Y k f L ⟨h, y, m, o⟩
  obtain ⟨α, a, q⟩ := h2 D ι X t s hn b E _ x (by positivity) aux_sym_5344
  obtain ⟨-, aux_sym_5270, -, aux_sym_5336⟩ := h4 D ι X t s hn b E
  obtain ⟨-, -, aux_sym_5336, -, aux_sym_5555⟩ := aux_sym_5336 0
  replace hB := (hc _ (by omega)).trans hB
  dsimp only at hB
  have aux_sym_5471 : X + 2 ≤ X + Y + k + 2 := by omega
  have aux_sym_8380 : 0 < (X + Y + k + 2) ^ c₁ := by positivity
  generalize X + Y + k + 2 = W at *
  generalize W ^ c₁ = T at *
  have a' := aux_lem_9774 a.2.2 (Nat.pow_le_pow_left (show X + T + 2 ≤ W + T by omega) c₂)
  generalize (W + T) ^ c₂ = B₁ at *
  have e : α * t 0 * α⁻¹ * α = α * t 0 := by rw [mul_assoc, mul_eq_one_comm.1 (aux_decl_695 a.1), mul_one]
  obtain ⟨aux_sym_7635, -, aux_sym_4725⟩ := aux_sym_5555 B₁ _ ⟨α, ⟨a.1, a.2.1, a'⟩, e⟩
  have r1 := Nat.pow_le_pow_left (show X + B₁ + 2 ≤ W + B₁ by omega) c₄
  have r2 := Nat.pow_le_pow_left (show X + B₁ + W ^ c₄ + 2 ≤ W + B₁ + W ^ c₄ by omega) h_step_17870
  obtain ⟨x', aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := h3 D X hn s b.2.2.2.2.1 (T + (W + B₁) ^ c₄ + (W + B₁ + W ^ c₄) ^ h_step_17870) (fun _ => α * t 0 * α⁻¹)
    (aux_sym_816 α (aux_sym_816 ι y₀)) (by omega) (fun _ => ⟨aux_sym_7635, aux_lem_9774 aux_sym_4725 (by omega), by rw [← aux_eq_lem_8987 _ α, e, aux_eq_lem_8987, aux_sym_5336]⟩)
    (aux_lem_18024 ((h5 D X hn s b.2.2.2.2.1 B₁ α _ (W ^ c₄) a.1 a').2.2.2.1 (aux_lem_18024 aux_sym_5270 (Nat.pow_le_pow_left aux_sym_5471 _))) (by omega))
  exact p _ x' q (aux_lem_29683 aux_sym_1492 aux_sym_8380 (by omega)) (z _ _ ⟨α, ⟨a.1, a.2.1, aux_lem_9774 a' (by omega)⟩, e⟩ (aux_sym_4257 0)
    (aux_lem_29261 aux_sym_1323 ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_left _ _).trans hB))))

section
variable (cn : auxDef_10560) (aux_sym_10256 : F.aux_sym_3740) (aux_sym_6806 : aux_sym_8323) (nm : AuxNs1720) (aux_sym_4473 : auxDef_5048) (aux_sym_4293 : AuxNs539) (dec : auxDef_650) (aux_sym_10973 : auxDef_11092) (aux_sym_8905 : aux_sym_7290)
include cn aux_sym_10256 aux_sym_6806 nm aux_sym_4473 aux_sym_4293 dec aux_sym_10973 aux_sym_8905
theorem aux_lem_1083 (aux_sym_3546 : auxDef_11465) : auxDef_1968 := aux_lem_32326 (aux_lem_32718 cn aux_sym_10256 aux_sym_6806 nm aux_sym_4473 aux_sym_4293 dec aux_sym_10973 aux_sym_8905) aux_sym_3546
theorem aux_lem_29559 (gp : auxDef_144) (aux_sym_6342 : auxDef_2554) : auxDef_11504 := aux_sym_3997 (aux_lem_32718 cn aux_sym_10256 aux_sym_6806 nm aux_sym_4473 aux_sym_4293 dec aux_sym_10973 aux_sym_8905) (aux_sym_3679 gp nm aux_sym_6342)
theorem aux_lem_13527 (gp : auxDef_144) (aux_sym_6342 : auxDef_2554) (aux_sym_3546 : auxDef_11465) (aux_sym_3217 : submoduleDef_12) : auxDef_2806 := aux_sym_4091 (aux_lem_32718 cn aux_sym_10256 aux_sym_6806 nm aux_sym_4473 aux_sym_4293 dec aux_sym_10973 aux_sym_8905) (aux_sym_3679 gp nm aux_sym_6342) aux_sym_3546 aux_sym_3217
end
end aux_sym_6671.aux_sym_6529.V
