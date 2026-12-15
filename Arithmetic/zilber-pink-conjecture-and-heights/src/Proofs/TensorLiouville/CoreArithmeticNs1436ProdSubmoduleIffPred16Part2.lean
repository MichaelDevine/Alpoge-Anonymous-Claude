module

public import Proofs.CoreArithmetic.CoreArithmeticNs1436MatrixEq430Part2

@[expose] public section

open Matrix Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1436
open CoreArithmeticNs170 CoreArithmeticNs170.Sub

section prod
variable {I : Type} {M : I → CoreArithmeticNs170.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def IsSubmoduleIffPred16 (S : ∀ i, (M i).Sub ι) : (CoreArithmeticNs170.coreArithmeticDef_34 M).Sub ι :=
  ⟨Submodule.comap (LinearMap.pi fun i => LinearMap.pi fun k =>
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k)
      (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem tensor_liouville_iff_lem_38 (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (IsSubmoduleIffPred16 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem tensor_liouville_eq_of_matrix_lem_22 (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => arithmeticAction (∀ i, (M i).W) t x k i) = arithmeticAction (M i).W t fun k => x k i := by
  funext k; simp [arithmeticAction, Finset.sum_apply]

theorem tensor_liouville_eq_lem_236 : IsSubmoduleIffPred16 (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  submodule_iff_lem_212 fun x => (tensor_liouville_iff_lem_38 _ x).trans <| by
    simp [funext_iff, forall_comm (α := I)]
    exact ⟨fun h k => funext (h k), fun h k i => congrFun (h k) i⟩

theorem tensor_liouville_eq_lem_24 : IsSubmoduleIffPred16 (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  submodule_iff_lem_212 fun x => (tensor_liouville_iff_lem_38 _ x).trans (by simp)

theorem abs_lt_lem_282 (S T : ∀ i, (M i).Sub ι) :
    IsSubmoduleIffPred16 (fun i => S i ⊓ T i) = IsSubmoduleIffPred16 S ⊓ IsSubmoduleIffPred16 T :=
  submodule_iff_lem_212 fun x => (tensor_liouville_iff_lem_38 _ x).trans <| by
    simp [forall_and]; exact (and_congr (tensor_liouville_iff_lem_38 S x) (tensor_liouville_iff_lem_38 T x)).symm

theorem matrix_eq_lem_2488 (S T : ∀ i, (M i).Sub ι) :
    IsSubmoduleIffPred16 (fun i => S i ⊔ T i) = IsSubmoduleIffPred16 S ⊔ IsSubmoduleIffPred16 T := by
  refine submodule_iff_lem_212 fun x => (tensor_liouville_iff_lem_38 _ x).trans ?_
  simp only [matrix_linear_eq_lem_200, Submodule.mem_sup]
  constructor
  · intro h; choose y hy z hz e using h
    exact ⟨fun k i => y i k, (tensor_liouville_iff_lem_38 S _).2 hy, fun k i => z i k, (tensor_liouville_iff_lem_38 T _).2 hz,
      funext fun k => funext fun i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact ⟨_, (tensor_liouville_iff_lem_38 S y).1 hy i, _, (tensor_liouville_iff_lem_38 T z).1 hz i, rfl⟩

theorem tensor_liouville_eq_of_matrix_lem_42 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    IsSubmoduleIffPred16 (fun i => (S i).map t) = (IsSubmoduleIffPred16 S).map t := by
  refine submodule_iff_lem_212 fun x => (tensor_liouville_iff_lem_38 _ x).trans ?_
  simp only [matrix_eq_lem_12, Submodule.mem_map]
  constructor
  · intro h; choose y hy e using h
    refine ⟨fun k i => y i k, (tensor_liouville_iff_lem_38 S _).2 hy, funext fun k => funext fun i => ?_⟩
    exact (congrFun (tensor_liouville_eq_of_matrix_lem_22 t (fun k i => y i k) i) k).trans (congrFun (e i) k)
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (tensor_liouville_iff_lem_38 S y).1 hy i, (tensor_liouville_eq_of_matrix_lem_22 t y i).symm⟩

theorem tensor_liouville_eq_of_matrix_lem_50 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    IsSubmoduleIffPred16 (fun i => (S i).tensorLiouvilleDef_10 t) = (IsSubmoduleIffPred16 S).tensorLiouvilleDef_10 t :=
  submodule_iff_lem_212 fun x => (tensor_liouville_iff_lem_38 _ x).trans <| Iff.symm <| (tensor_liouville_iff_lem_38 S _).trans <|
    forall_congr' fun i => by
      rw [show (fun k => arithmeticAction (CoreArithmeticNs170.coreArithmeticDef_34 M).W t x k i) = _ from tensor_liouville_eq_of_matrix_lem_22 t x i]; rfl

private theorem tensor_liouville_eq_lem_740 {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    IsSubmoduleIffPred16 (fun i => s.sup fun j => F j i) = s.sup fun j => IsSubmoduleIffPred16 (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact tensor_liouville_eq_lem_236
  | cons a s _ ih => simp only [Finset.sup_cons]; rw [matrix_eq_lem_2488, ih]

private theorem tensor_liouville_eq_lem_532 {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    IsSubmoduleIffPred16 (fun i => s.inf fun j => F j i) = s.inf fun j => IsSubmoduleIffPred16 (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact tensor_liouville_eq_lem_24
  | cons a s _ ih => simp only [Finset.inf_cons]; rw [abs_lt_lem_282, ih]

theorem tensor_liouville_eq_of_matrix_lem_48 (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    IsSubmoduleIffPred16 (fun i => det_ne_zero_of_lin_indep_lem q fun j => U j i) = det_ne_zero_of_lin_indep_lem q fun j => IsSubmoduleIffPred16 (U j) :=
  (tensor_liouville_eq_lem_740 _ _).trans (congrArg _ (funext fun _ => tensor_liouville_eq_of_matrix_lem_42 _ _))

theorem tensor_liouville_eq_of_matrix_lem_30 (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    IsSubmoduleIffPred16 (fun i => polynomial_rings_eq_lem_4394 p fun j => K j i) = polynomial_rings_eq_lem_4394 p fun j => IsSubmoduleIffPred16 (K j) :=
  (tensor_liouville_eq_lem_532 _ _).trans (congrArg _ (funext fun _ => tensor_liouville_eq_of_matrix_lem_50 _ _))
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : CoreArithmeticNs760 C R)

theorem tensor_liouville_prop_of_matrix_lem_10 {I : Type} (𝒰 : Ultrafilter I)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → CoreArithmeticNs3730.{0} ℚ) (U : C → ∀ i, (M i).toCoreArithmeticNs170.Sub Unit) (K : R → ∀ i, (M i).toCoreArithmeticNs170.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (det_ne_zero_of_lin_indep_lem q fun j => U (a j) i) (polynomial_rings_eq_lem_4394 p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (CoreArithmeticNs1212 r) := by
  obtain ⟨N, φ, -, hφ⟩ := ConvexMeasureNs826.surj_iff_lem_18 𝒰 M hc
  have lim {ι : Type} [Fintype ι] (S T : ∀ i, (M i).toCoreArithmeticNs170.Sub ι) (v : ℝ≥0∞)
      (h : ∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = v) :
      N.rel (φ.app ι (IsSubmoduleIffPred16 S)) (φ.app ι (IsSubmoduleIffPred16 T)) = v :=
    tendsto_nhds_unique (hφ ι S T _ _ (tensor_liouville_iff_lem_38 S) (tensor_liouville_iff_lem_38 T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (IsSubmoduleIffPred16 (U a)), fun b => φ.app Unit (IsSubmoduleIffPred16 (K b)),
    fun a a' e => N.strict (lim _ _ 0 ((hU a a' e).mono fun _ => (M _).convex_measure_eq_zero_lem_766)),
    fun b b' e => N.strict (lim _ _ 0 ((hK b b' e).mono fun _ => (M _).convex_measure_eq_zero_lem_766)),
    fun a b p q => ?_⟩⟩
  exact (congrArg₂ N.rel (by rw [tensor_liouville_eq_of_matrix_lem_48, core_arithmetic_eq_of_matrix_lem_492]; rfl)
    (by rw [tensor_liouville_eq_of_matrix_lem_30, matrix_linear_eq_lem_11956]; rfl)).trans (lim _ _ _ (hN a b p q))

def IsTensorLiouvilleEqPred10 (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem tensor_liouville_nonempty_lem_2
    (h : ∀ (s : Finset C) (t : Finset R), Nonempty (CoreArithmeticNs1212 (r.pull (IsTensorLiouvilleEqPred10 s) (IsTensorLiouvilleEqPred10 t)))) :
    Nonempty (CoreArithmeticNs1212 r) := by
  classical
  let ρ := fun i : Finset C × Finset R × ℕ => (h i.1 i.2.1).some
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset C × Finset R × ℕ))
  have ev (x : Finset C × Finset R × ℕ) : ∀ᶠ i in (𝒰 : Filter _), x ≤ i :=
    Ultrafilter.of_le _ (eventually_ge_atTop x)
  refine tensor_liouville_prop_of_matrix_lem_10 r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => (ev (∅, ∅, n)).mono
      fun _ e => e.2.2, Set.eq_empty_of_forall_notMem fun i hi => by
        simpa using Set.mem_iInter.1 hi (i.2.2 + 1)⟩ (fun i => (ρ i).M.toCoreArithmeticNs3730)
    (fun a i => if ha : a ∈ i.1 then (ρ i).U ⟨a, ha⟩ else ⊥)
    (fun b i => if hb : b ∈ i.2.1 then (ρ i).K ⟨b, hb⟩ else ⊤) (fun a a' e => ?_) (fun b b' e => ?_)
    fun a b p q => ?_
  · filter_upwards [ev ({a, a'}, ∅, 0)] with i hi
    simp only [hi.1 (by simp : a ∈ _), hi.1 (by simp : a' ∈ _), ↓reduceDIte]
    exact (ρ i).mono_fld_14 e
  · filter_upwards [ev (∅, {b, b'}, 0)] with i hi
    simp only [hi.2.1 (by simp : b ∈ _), hi.2.1 (by simp : b' ∈ _), ↓reduceDIte]
    exact (ρ i).mono_fld_2 e
  · filter_upwards [ev (Finset.univ.image a, Finset.univ.image b, 0)] with i hi
    have ha j : a j ∈ i.1 := hi.1 (by simp)
    have hb k : b k ∈ i.2.1 := hi.2.1 (by simp)
    simp only [ha, hb, ↓reduceDIte]
    exact (ρ i).rel_eq (fun j => ⟨a j, ha j⟩) (fun k => ⟨b k, hb k⟩) p q

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1436
