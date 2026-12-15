import Proofs.CoreArithmetic.CoreArithmeticNs200CoreArithmeticNe
import Proofs.MatrixLinear.ExplicitBoundsPowMatrixLinearLe
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54

section

noncomputable section
namespace ExplicitBounds.CoreArithmeticNs200
open scoped NNReal BigOperators
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

section Degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (CoreArithmeticNs16 K dep)}
theorem witt_subspace_mem_lem_538 (h : x ≤ y) : IsSubmoduleAbsLePred p dep K ω x ≤ IsSubmoduleAbsLePred p dep K ω y :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h

theorem submodule_le_lem_204 : IsSubmoduleAbsLePred p dep K ω x * IsSubmoduleAbsLePred p dep K ω y ≤ IsSubmoduleAbsLePred p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => witt_subspace_mem_lem_190 h h'

theorem submodule_abs_le_lem_38 (h : S ≤ IsSubmoduleAbsLePred p dep K ω x) (b : ℕ) : S ^ b ≤ IsSubmoduleAbsLePred p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using abs_mem_lem_232 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans submodule_le_lem_204

theorem submodule_abs_le_lem_24 (h : S ≤ IsSubmoduleAbsLePred4 p dep K ω x) (b : ℕ) : S ^ b ≤ IsSubmoduleAbsLePred4 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using abs_mem_lem_22 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => witt_subspace_mem_lem_158 h h')

theorem matrix_linear_le_lem_426 (e f : ℕ) : (S * IsSubmoduleAbsLePred p dep K ω x) ^ e * IsSubmoduleAbsLePred p dep K ω y ^ f ≤
    S ^ e * IsSubmoduleAbsLePred p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl
    ((mul_le_mul' (submodule_abs_le_lem_38 le_rfl e) (submodule_abs_le_lem_38 le_rfl f)).trans submodule_le_lem_204)

theorem matrix_linear_le_lem_1460 {E b c : ℕ} (h : S ≤ IsSubmoduleAbsLePred p dep K ω y) (h' : S' ≤ IsSubmoduleAbsLePred p dep K ω y)
    (h'' : S'' ≤ IsSubmoduleAbsLePred p dep K ω y)
    (z₁ : S ^ E * IsSubmoduleAbsLePred p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * IsSubmoduleAbsLePred p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * IsSubmoduleAbsLePred p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * IsSubmoduleAbsLePred p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (CoreArithmeticNs16 K dep)}, T ≤ IsSubmoduleAbsLePred p dep K ω y →
      T * IsSubmoduleAbsLePred p dep K ω x ≤ IsSubmoduleAbsLePred p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans submodule_le_lem_204
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (matrix_linear_le_lem_1474 (sup_le (w h) (w h')) (w h'') _ _).trans
    (sup_le ?_ ((matrix_linear_le_lem_426 _ _).trans z₃))
  refine (mul_le_mul' (matrix_linear_le_lem_1474 (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((matrix_linear_le_lem_426 _ _).trans z₁) ((matrix_linear_le_lem_426 _ _).trans z₂)

end Degree
section h_step_hyp_6136
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n}
theorem matrix_linear_le_lem_488 (j : ℕ) :
    Arithmetic2.null p _ n k r τ γ U (j + 1) = Arithmetic2.null p _ n k r τ γ U j ⊔
    submodulePrimeDef_2 p n k r τ γ U j :=
  rfl

theorem matrix_linear_le_lem_436 (j : ℕ) : submodulePrimeDef_2 p n k r τ γ U j ≤ IsSubmoduleAbsLePred p _ _ 1 k :=
  inf_le_left.trans inf_le_left

theorem submodule_abs_sum_le_lem_2 (j : ℕ) : Arithmetic2.null p _ n k r τ γ U j ≤ IsSubmoduleAbsLePred p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => exact (matrix_linear_le_lem_488 j).le.trans (sup_le ih (matrix_linear_le_lem_436 j))

theorem sum_le_of_submodule_lem_2 (m : ℕ → ℕ)
    {Z : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, submodulePrimeDef_2 p n k r τ γ U j ^ m j *
      IsSubmoduleAbsLePred p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    Arithmetic2.null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * IsSubmoduleAbsLePred p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [matrix_linear_le_lem_488]
    refine (mul_le_mul' (matrix_linear_le_lem_1474 (submodule_abs_sum_le_lem_2 i) (matrix_linear_le_lem_436 i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    have hk : ∀ (e : ℕ) (z : ℝ), IsSubmoduleAbsLePred p (fun _ : ι => n) (MatrixLinearNs370.AlgClosureLoc6 p) 1 k ^ e *
        IsSubmoduleAbsLePred p _ _ 1 z ≤ IsSubmoduleAbsLePred p _ _ 1 (e * k + z) :=
      fun e z => (mul_le_mul' (submodule_abs_le_lem_38 le_rfl e) le_rfl).trans submodule_le_lem_204
    refine sup_le ((mul_le_mul' le_rfl (hk _ _)).trans (ih _ fun j hj => ?_)) ?_
    · refine (mul_le_mul' le_rfl (witt_subspace_mem_lem_538 (le_of_eq ?_))).trans (h j (by omega))
      push_cast
      ring
    · refine (mul_le_mul' le_rfl ((hk _ _).trans (witt_subspace_mem_lem_538 ?_))).trans (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith

end h_step_hyp_6136
section CMFieldProperties
variable {L V : Type} [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ)
    (y : V → L → ℤ)
def IsSubmoduleIffPred10 (w : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 L V)) : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) :=
  (Arithmetic2.ConstantTuple.submoduleAbsDef_12 p dep N y w).map (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype

variable {p dep N y}
theorem matrix_linear_mem_lem_2436 {w : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 L V)} {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep} : Q ∈
    IsSubmoduleIffPred10 p dep N y w ↔
    ∃ h : Q ∈ submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N, (⟨Q, h⟩ : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) ∈
        Arithmetic2.ConstantTuple.submoduleAbsDef_12 p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

theorem matrix_linear_eq_lem_2986 (w w' : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 L V)) : IsSubmoduleIffPred10 p dep N y (w ⊓ w') =
    IsSubmoduleIffPred10 p dep N y w ⊔ IsSubmoduleIffPred10 p dep N y w' :=
  Submodule.map_sup _ _ _

theorem matrix_linear_mem_lem_1856 {w : ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 L V)} {l : List (ArtinGaloisJoinNs (Arithmetic2.CoreArithmeticNs2806 L V))}
    {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep}
    (h : Q ∈ IsSubmoduleIffPred10 p dep N y w) (hl : ∀ x ∈ l, Q ∈ IsSubmoduleIffPred10 p dep N y x) : Q ∈
        IsSubmoduleIffPred10 p dep N y (.coreArithmeticDef_30 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h₁, h₂⟩ := matrix_linear_mem_lem_2436.1 (hl x List.mem_cons_self)
    obtain ⟨_, h₃⟩ := matrix_linear_mem_lem_2436.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact matrix_linear_mem_lem_2436.2 ⟨h₁, h₂, h₃⟩

end CMFieldProperties
end ExplicitBounds.CoreArithmeticNs200
