import Proofs.PolynomialRings.ConstantTupleSuppSubsetPred2
import Proofs.MatrixLinear.MatrixLinearNs1690PowMatrixLinearLe
import Proofs.WittSubspace.WittSubspaceNs372PrimeEqPred54Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.ConstantTuple
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial
open PlacedTensorLiouville.MatrixLinearNs1650 (ArtinGaloisJoinNs finrankSubmoduleDef_6)

namespace MatrixLinearNs1690

section PolynomialRingsLemmasNs
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (CoreArithmeticNs16 K dep)}

theorem matrix_linear_le_lem_748 (h : x ≤ y) : IsSubmoduleAbsLePred p dep K ω x ≤ IsSubmoduleAbsLePred p dep K ω y :=
  fun _ hQ => supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hQ a ha).trans h
theorem submodule_le_lem_44 : IsSubmoduleAbsLePred p dep K ω x * IsSubmoduleAbsLePred p dep K ω y ≤ IsSubmoduleAbsLePred p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => witt_subspace_mem_lem_190 h h'
theorem submodule_abs_le_lem_14 (h : S ≤ IsSubmoduleAbsLePred p dep K ω x) (b : ℕ) : S ^ b ≤ IsSubmoduleAbsLePred p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using abs_mem_lem_232 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans submodule_le_lem_44
theorem submodule_abs_le_lem_48 (h : S ≤ IsSubmoduleAbsLePred4 p dep K ω x) (b : ℕ) : S ^ b ≤ IsSubmoduleAbsLePred4 p dep K ω (b * x) := by
  induction b with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using abs_mem_lem_22 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
  | succ b ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h).trans (Submodule.mul_le.2 fun _ h _ h' => witt_subspace_mem_lem_158 h h')

theorem abs_exists_lem_108 (e f : ℕ) : (S * IsSubmoduleAbsLePred p dep K ω x) ^ e * IsSubmoduleAbsLePred p dep K ω y ^ f ≤ S ^ e * IsSubmoduleAbsLePred p dep K ω (e * x + f * y) := by
  rw [mul_pow, mul_assoc]
  exact mul_le_mul' le_rfl ((mul_le_mul' (submodule_abs_le_lem_14 le_rfl e) (submodule_abs_le_lem_14 le_rfl f)).trans submodule_le_lem_44)

theorem sum_exists_lem_8 {E b c : ℕ} (h : S ≤ IsSubmoduleAbsLePred p dep K ω y) (h' : S' ≤ IsSubmoduleAbsLePred p dep K ω y) (h'' : S'' ≤ IsSubmoduleAbsLePred p dep K ω y)
    (z₁ : S ^ E * IsSubmoduleAbsLePred p dep K ω (E * x + (b + c : ℕ) * (y + x)) ≤ Z)
    (z₂ : S' ^ b * IsSubmoduleAbsLePred p dep K ω (b * x + (E + c : ℕ) * (y + x)) ≤ Z)
    (z₃ : S'' ^ c * IsSubmoduleAbsLePred p dep K ω (c * x + (E + b : ℕ) * (y + x)) ≤ Z) :
    ((S ⊔ S' ⊔ S'') * IsSubmoduleAbsLePred p dep K ω x) ^ (E + b + c) ≤ Z := by
  have w : ∀ {T : Submodule K (CoreArithmeticNs16 K dep)}, T ≤ IsSubmoduleAbsLePred p dep K ω y → T * IsSubmoduleAbsLePred p dep K ω x ≤ IsSubmoduleAbsLePred p dep K ω (y + x) :=
    fun hT => (mul_le_mul' hT le_rfl).trans submodule_le_lem_44
  rw [Submodule.sup_mul, Submodule.sup_mul]
  refine (matrix_linear_le_lem_2394 (sup_le (w h) (w h')) (w h'') _ _).trans (sup_le ?_ ((abs_exists_lem_108 _ _).trans z₃))
  refine (mul_le_mul' (matrix_linear_le_lem_2394 (w h) (w h') _ _) le_rfl).trans ?_
  rw [Submodule.sup_mul, mul_assoc, mul_assoc, ← pow_add, ← pow_add]
  exact sup_le ((abs_exists_lem_108 _ _).trans z₁) ((abs_exists_lem_108 _ _).trans z₂)
end PolynomialRingsLemmasNs

section ArtinGaloisNs1422
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n}

theorem matrix_linear_le_lem_488 (j : ℕ) : null p _ n k r τ γ U (j + 1) = null p _ n k r τ γ U j ⊔ submodulePrimeDef_4 p n k r τ γ U j := rfl
theorem matrix_linear_le_lem_872 (j : ℕ) : submodulePrimeDef_4 p n k r τ γ U j ≤ IsSubmoduleAbsLePred p _ _ 1 k := inf_le_left.trans inf_le_left
theorem submodule_abs_sum_le_lem (j : ℕ) : null p _ n k r τ γ U j ≤ IsSubmoduleAbsLePred p _ _ 1 k := by
  induction j with
  | zero => exact bot_le
  | succ j ih => rw [matrix_linear_le_lem_488]; exact sup_le ih (matrix_linear_le_lem_872 j)

theorem sum_le_of_submodule_lem_4 (m : ℕ → ℕ) {Z : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n)} (i : ℕ) (y : ℝ)
    (h : ∀ j < i, submodulePrimeDef_4 p n k r τ γ U j ^ m j *
      IsSubmoduleAbsLePred p _ _ 1 ((1 + ∑ a ∈ Finset.range i, m a : ℕ) * (k : ℝ) + y) ≤ Z) :
    null p _ n k r τ γ U i ^ (1 + ∑ a ∈ Finset.range i, m a) * IsSubmoduleAbsLePred p _ _ 1 y ≤ Z := by
  induction i generalizing y with
  | zero =>
    rw [Finset.sum_range_zero, add_zero, pow_one]
    exact (Submodule.bot_mul _).le.trans bot_le
  | succ i ih =>
    rw [Finset.sum_range_succ, ← add_assoc] at h ⊢
    rw [matrix_linear_le_lem_488]
    refine (mul_le_mul' (matrix_linear_le_lem_2394 (submodule_abs_sum_le_lem i) (matrix_linear_le_lem_872 i) _ _) le_rfl).trans ?_
    rw [Submodule.sup_mul, mul_assoc, mul_assoc]
    refine sup_le ?_ ?_
    · refine (mul_le_mul' le_rfl ((mul_le_mul' (submodule_abs_le_lem_14 le_rfl _) le_rfl).trans submodule_le_lem_44)).trans (ih _ fun j hj => ?_)
      refine le_trans (mul_le_mul' le_rfl (matrix_linear_le_lem_748 (le_of_eq ?_))) (h j (by omega))
      push_cast
      ring
    · refine le_trans (mul_le_mul' le_rfl (((mul_le_mul' (submodule_abs_le_lem_14 le_rfl _) le_rfl).trans submodule_le_lem_44).trans
        (matrix_linear_le_lem_748 ?_))) (h i (by omega))
      have : (0 : ℝ) ≤ m i * k := by positivity
      push_cast
      linarith
end ArtinGaloisNs1422

section CMFieldProperties
variable {L V : Type} [Fintype L] [DecidableEq L] (p : ℕ) [Fact p.Prime] (dep : L → ℕ) (N : ℝ) (y : V → L → ℤ)

def IsSubmoduleIffPred42 (w : ArtinGaloisJoinNs (CoreArithmeticNs2806 L V)) : Submodule (MatrixLinearNs370.AlgClosureLoc6 p) (CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep) :=
  (submoduleAbsDef_12 p dep N y w).map (submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N).subtype
variable {p dep N y}
theorem matrix_linear_mem_lem_1196 {w : ArtinGaloisJoinNs (CoreArithmeticNs2806 L V)} {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep} : Q ∈ IsSubmoduleIffPred42 p dep N y w ↔
    ∃ h : Q ∈ submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N, (⟨Q, h⟩ : submoduleDef_258 p dep (MatrixLinearNs370.AlgClosureLoc6 p) N) ∈ submoduleAbsDef_12 p dep N y w :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩
theorem submodule_mem_lem_220 (w w' : ArtinGaloisJoinNs (CoreArithmeticNs2806 L V)) : IsSubmoduleIffPred42 p dep N y (w ⊓ w') = IsSubmoduleIffPred42 p dep N y w ⊔ IsSubmoduleIffPred42 p dep N y w' :=
  Submodule.map_sup _ _ _
theorem matrix_linear_mem_lem_602 {w : ArtinGaloisJoinNs (CoreArithmeticNs2806 L V)} {l : List (ArtinGaloisJoinNs (CoreArithmeticNs2806 L V))} {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) dep}
    (h : Q ∈ IsSubmoduleIffPred42 p dep N y w) (hl : ∀ x ∈ l, Q ∈ IsSubmoduleIffPred42 p dep N y x) : Q ∈ IsSubmoduleIffPred42 p dep N y (.coreArithmeticDef_30 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := matrix_linear_mem_lem_1196.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := matrix_linear_mem_lem_1196.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact matrix_linear_mem_lem_1196.2 ⟨h1, h2, h3⟩
end CMFieldProperties

section h_step_hyp_50568
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem matrix_linear_prop_lem_98 {Q : CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) fun _ : ι => n} {x : ℝ} :
    IsCoreArithmeticEqPred10 (κ := κ) (φ := φ) (s := s) p n Q ∈ IsSubmoduleAbsLePred p (absDef_140 ι κ φ n s) _ 1 x ↔ Q ∈ IsSubmoduleAbsLePred p _ _ 1 x := by
  classical
  have h : ∀ l : ι, (fun _ : ι => n) l = absDef_140 ι κ φ n s (Sum.inl l) := fun _ => rfl
  refine ⟨fun hQ => supp_iff_lem_50.2 fun a ha => ?_, fun hQ => WittSubspaceNs372.witt_subspace_mem_lem_462 h (ω := 1) hQ⟩
  have inj : Function.Injective (primeDef_138 (ι := ι) (κ := κ) (φ := φ) (s := s) n) := fun v w e => by
    have e' := congrArg Subtype.val e
    have e1 : (Sum.inl v.1.1 : CombinatoricsGraphNs618 ι κ φ s) = Sum.inl w.1.1 := congrArg Prod.fst e'
    have e2 : (primeDef_138 (κ := κ) (φ := φ) (s := s) n v).1.2 = (primeDef_138 (κ := κ) (φ := φ) (s := s) n w).1.2 :=
      congrArg Prod.snd e'
    exact Subtype.ext (Prod.ext (Sum.inl.inj e1) e2)
  have := supp_iff_lem_50.1 hQ (Finsupp.mapDomain (primeDef_138 n) a) (by
    rw [IsCoreArithmeticEqPred10, support_rename_of_injective inj]
    exact Finset.mem_image_of_mem _ ha)
  exact (WittSubspaceNs372.matrix_linear_eq_lem_11036 h 1 a).symm.trans_le this

theorem matrix_linear_le_lem_2116 {i j : Fin s} (h : j ≤ i) (l : CombinatoricsGraphNs618 ι κ φ s) : wittSubspaceDef_564 (IsAbsLePred118 κ j) l ≤ wittSubspaceDef_564 (IsAbsLePred118 κ i) l := by
  have sub : l ∈ IsAbsLePred118 (ι := ι) (φ := φ) κ j → l ∈ IsAbsLePred118 (ι := ι) (φ := φ) κ i := by
    simp only [IsAbsLePred118, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold wittSubspaceDef_564
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

theorem matrix_linear_le_lem_1458 {N : ℝ} {y : CoreArithmeticNs4006 ι s (matrixLinearDef_164 ι n s k) → CombinatoricsGraphNs618 ι κ φ s → ℤ} (x : CoreArithmeticNs30 ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : IsSubmoduleIffPred42 p (absDef_140 ι κ φ n s) N y (polynomialRingsDef_194 κ n x j) ≤ IsSubmoduleIffPred42 p (absDef_140 ι κ φ n s) N y (absDef_298 κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [absDef_298, dif_pos j.2, submodule_mem_lem_220]
    exact le_sup_right
  | succ i _ ih =>
    rw [absDef_298]
    split_ifs
    · rw [submodule_mem_lem_220]
      exact le_sup_of_le_left ih
    · exact ih
end h_step_hyp_50568

end MatrixLinearNs1690
end Arithmetic2.ConstantTuple
