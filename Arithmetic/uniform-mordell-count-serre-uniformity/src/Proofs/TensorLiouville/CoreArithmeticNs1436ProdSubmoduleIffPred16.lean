module

public import Proofs.CoreArithmetic.CoreArithmeticNs1436MatrixEq430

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
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k) (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem tensor_liouville_iff_lem_38 (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (IsSubmoduleIffPred16 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem tensor_liouville_eq_of_matrix_lem_22 (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => arithmeticAction (∀ i, (M i).W) t x k i) = arithmeticAction (M i).W t fun k => x k i := by
  funext k
  simp [matrix_sum_iff_lem_12]

theorem tensor_liouville_eq_lem_236 : IsSubmoduleIffPred16 (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  le_bot_iff.1 fun x hx => submodule_iff_lem_2.2 (funext₂ fun k i => congrFun (submodule_iff_lem_2.1 ((tensor_liouville_iff_lem_38 _ x).1 hx i)) k)

theorem tensor_liouville_eq_lem_24 : IsSubmoduleIffPred16 (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  top_le_iff.1 fun x _ => (tensor_liouville_iff_lem_38 _ x).2 fun _ => submodule_iff_lem_4 _

theorem abs_lt_lem_282 (S T : ∀ i, (M i).Sub ι) : IsSubmoduleIffPred16 (fun i => S i ⊓ T i) = IsSubmoduleIffPred16 S ⊓ IsSubmoduleIffPred16 T :=
  submodule_iff_lem_212 fun x => (tensor_liouville_iff_lem_38 _ x).trans <|
    forall_and.trans (and_congr (tensor_liouville_iff_lem_38 S x).symm (tensor_liouville_iff_lem_38 T x).symm)

theorem matrix_eq_lem_2488 (S T : ∀ i, (M i).Sub ι) : IsSubmoduleIffPred16 (fun i => S i ⊔ T i) = IsSubmoduleIffPred16 S ⊔ IsSubmoduleIffPred16 T := by
  refine submodule_iff_lem_212 fun x => (tensor_liouville_iff_lem_38 _ x).trans (Iff.trans ⟨fun h => ?_, ?_⟩ submodule_matrix_iff_lem.symm)
  · choose y hy z hz e using fun i => submodule_matrix_iff_lem.1 (h i)
    exact ⟨fun k i => y i k, (tensor_liouville_iff_lem_38 _ _).2 hy, fun k i => z i k, (tensor_liouville_iff_lem_38 _ _).2 hz,
      funext₂ fun k i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact submodule_matrix_iff_lem.2 ⟨_, (tensor_liouville_iff_lem_38 _ _).1 hy i, _, (tensor_liouville_iff_lem_38 _ _).1 hz i, rfl⟩

theorem tensor_liouville_eq_of_matrix_lem_42 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    IsSubmoduleIffPred16 (fun i => (S i).map t) = (IsSubmoduleIffPred16 S).map t := by
  refine submodule_iff_lem_212 fun x => (tensor_liouville_iff_lem_38 _ x).trans ⟨fun h => ?_, ?_⟩
  · choose y hy e using fun i => polynomial_rings_iff_lem_6.1 (h i)
    exact ⟨fun k i => y i k, (tensor_liouville_iff_lem_38 _ _).2 hy,
      funext₂ fun k i => congrFun ((tensor_liouville_eq_of_matrix_lem_22 t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (tensor_liouville_iff_lem_38 _ _).1 hy i, (tensor_liouville_eq_of_matrix_lem_22 t y i).symm⟩

theorem tensor_liouville_eq_of_matrix_lem_50 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    IsSubmoduleIffPred16 (fun i => (S i).tensorLiouvilleDef_10 t) = (IsSubmoduleIffPred16 S).tensorLiouvilleDef_10 t :=
  submodule_iff_lem_212 fun x => (tensor_liouville_iff_lem_38 _ x).trans <| Iff.trans
    (forall_congr' fun i => by rw [tensor_liouville_eq_of_matrix_lem_22 t x i]; exact matrix_linear_iff_of_matrix_lem) (tensor_liouville_iff_lem_38 S (arithmeticAction _ t x)).symm

theorem tensor_liouville_eq_of_matrix_lem_48 (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    IsSubmoduleIffPred16 (fun i => det_ne_zero_of_lin_indep_lem q fun j => U j i) = det_ne_zero_of_lin_indep_lem q fun j => IsSubmoduleIffPred16 (U j) := by
  classical
  unfold det_ne_zero_of_lin_indep_lem
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact tensor_liouville_eq_lem_236
  | insert j s _ ih =>
    simp only [Finset.sup_insert]
    rw [matrix_eq_lem_2488, ih]
    exact congrArg (· ⊔ _) (tensor_liouville_eq_of_matrix_lem_42 _ _)

theorem tensor_liouville_eq_of_matrix_lem_30 (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    IsSubmoduleIffPred16 (fun i => polynomial_rings_eq_lem_4394 p fun j => K j i) = polynomial_rings_eq_lem_4394 p fun j => IsSubmoduleIffPred16 (K j) := by
  classical
  unfold polynomial_rings_eq_lem_4394
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact tensor_liouville_eq_lem_24
  | insert j s _ ih =>
    simp only [Finset.inf_insert]
    rw [abs_lt_lem_282, ih]
    exact congrArg (· ⊓ _) (tensor_liouville_eq_of_matrix_lem_50 _ _)
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : CoreArithmeticNs760 C R)

theorem tensor_liouville_prop_of_matrix_lem_10 {I : Type} (𝒰 : Ultrafilter I) (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → CoreArithmeticNs3730.{0} ℚ) (U : C → ∀ i, (M i).toCoreArithmeticNs170.Sub Unit) (K : R → ∀ i, (M i).toCoreArithmeticNs170.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (det_ne_zero_of_lin_indep_lem q fun j => U (a j) i) (polynomial_rings_eq_lem_4394 p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (CoreArithmeticNs1212 r) := by
  obtain ⟨N, φ, -, hφ⟩ := ConvexMeasureNs826.surj_iff_lem_18 𝒰 M hc
  have key : ∀ (ι : Type) [Fintype ι] (S T : ∀ i, (M i).toCoreArithmeticNs170.Sub ι) (c : ℝ≥0∞),
      (∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = c) →
        N.rel (φ.app ι (IsSubmoduleIffPred16 S)) (φ.app ι (IsSubmoduleIffPred16 T)) = c := fun ι _ S T c h =>
    tendsto_nhds_unique (hφ ι S T _ _ (tensor_liouville_iff_lem_38 S) (tensor_liouville_iff_lem_38 T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (IsSubmoduleIffPred16 (U a)), fun b => φ.app Unit (IsSubmoduleIffPred16 (K b)),
    fun a a' h => N.strict (key _ _ _ _ ((hU a a' h).mono fun i => (M i).convex_measure_eq_zero_lem_766)),
    fun b b' h => N.strict (key _ _ _ _ ((hK b b' h).mono fun i => (M i).convex_measure_eq_zero_lem_766)), fun a b p q => ?_⟩⟩
  have := key _ _ _ _ (hN a b p q)
  rwa [tensor_liouville_eq_of_matrix_lem_48, tensor_liouville_eq_of_matrix_lem_30, core_arithmetic_eq_of_matrix_lem_492, matrix_linear_eq_lem_11956] at this

def IsTensorLiouvilleEqPred10 (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem tensor_liouville_nonempty_lem_2 (h : ∀ (s : Finset C) (t : Finset R), Nonempty (CoreArithmeticNs1212 (r.pull (IsTensorLiouvilleEqPred10 s) (IsTensorLiouvilleEqPred10 t)))) :
    Nonempty (CoreArithmeticNs1212 r) := by
  classical
  let I := Finset C × Finset R × ℕ
  let 𝒰 : Ultrafilter I := Ultrafilter.of atTop
  have h𝒰 : ∀ i₀ : I, ∀ᶠ i in (𝒰 : Filter I), i₀ ≤ i := fun i₀ => Ultrafilter.of_le atTop (eventually_ge_atTop i₀)
  have hC : ∀ a : C, ∀ᶠ i in (𝒰 : Filter I), a ∈ i.1 := fun a =>
    (h𝒰 ({a}, ∅, 0)).mono fun i hi => hi.1 (Finset.mem_singleton_self a)
  have hR : ∀ b : R, ∀ᶠ i in (𝒰 : Filter I), b ∈ i.2.1 := fun b =>
    (h𝒰 (∅, {b}, 0)).mono fun i hi => hi.2.1 (Finset.mem_singleton_self b)
  let ρ : ∀ i : I, CoreArithmeticNs1212 (r.pull (IsTensorLiouvilleEqPred10 i.1) (IsTensorLiouvilleEqPred10 i.2.1)) := fun i => (h i.1 i.2.1).some
  refine tensor_liouville_prop_of_matrix_lem_10 r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => ?_, ?_⟩ (fun i => (ρ i).M.toCoreArithmeticNs3730)
    (fun a i => if h : a ∈ i.1 then (ρ i).U ⟨a, h⟩ else ⊥) (fun b i => if h : b ∈ i.2.1 then (ρ i).K ⟨b, h⟩ else ⊤)
    (fun a a' e => ?_) (fun b b' e => ?_) fun a b p q => ?_
  · exact (h𝒰 (∅, ∅, n)).mono fun i hi => hi.2.2
  · exact Set.eq_empty_of_forall_notMem fun i hi => Nat.not_succ_le_self _ (Set.mem_iInter.1 hi (i.2.2 + 1))
  · filter_upwards [hC a, hC a'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).mono_fld_14 e
  · filter_upwards [hR b, hR b'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).mono_fld_2 e
  · filter_upwards [eventually_all.2 fun j => hC (a j), eventually_all.2 fun k => hR (b k)] with i h h'
    simp only [h, h', dite_eq_left]
    exact (ρ i).rel_eq (fun j => ⟨a j, h j⟩) (fun k => ⟨b k, h' k⟩) p q

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs1436
