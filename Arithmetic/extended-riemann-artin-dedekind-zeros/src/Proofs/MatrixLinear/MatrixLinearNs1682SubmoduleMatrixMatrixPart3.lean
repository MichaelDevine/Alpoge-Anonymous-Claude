module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2
public import Proofs.MatrixLinear.MatrixLinearNs1682SubmoduleMatrixMatrixPart4

@[expose] public section

open Matrix
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1682

variable {R T W : Type} [CommRing R] [AddCommGroup W] [Module R W] (U : T → Submodule R W)
  {ι κ ν ν' μ μ' : Type} [Fintype ν] [Fintype ν']

def IsSubmoduleMatrixMatrixIffPred (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) : Submodule R (ι → W) :=
  (Submodule.pi Set.univ (fun j => U (a j)) ⊓ LinearMap.ker (arithmeticAction W k)).map (arithmeticAction W p)

variable {U}

theorem matrix_linear_iff_of_matrix_lem_32 {a : ν → T} {k : Matrix μ ν R} {p : Matrix ι ν R} {x : ι → W} :
    x ∈ IsSubmoduleMatrixMatrixIffPred U a k p ↔ ∃ y, (∀ j, y j ∈ U (a j)) ∧ arithmeticAction W k y = 0 ∧ arithmeticAction W p y = x := by
  simp only [IsSubmoduleMatrixMatrixIffPred, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ,
    true_implies, LinearMap.mem_ker, and_assoc]

private theorem core_arithmetic_iff_lem_94 {α β M : Type*} [Zero M] {f : α → M} {g : β → M} :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun ⟨hf, hg⟩ => hf ▸ hg ▸ Sum.elim_zero_zero⟩

theorem matrix_linear_iff_of_matrix_lem_48 {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    arithmeticAction W (fromRows k k') y = 0 ↔ arithmeticAction W k y = 0 ∧ arithmeticAction W k' y = 0 := by
  rw [matrix_eq_lem_2080]
  exact core_arithmetic_iff_lem_94

theorem matrix_linear_iff_of_matrix_lem_24 {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    arithmeticAction W (fromBlocks k 0 0 k') y = 0 ↔
      arithmeticAction W k (fun j => y (.inl j)) = 0 ∧ arithmeticAction W k' (fun j => y (.inr j)) = 0 := by
  rw [matrix_eq_lem_1444]
  simp only [matrix_eq_zero_lem_84, add_zero, zero_add]
  exact core_arithmetic_iff_lem_94

theorem matrix_linear_iff_of_matrix_lem_4 {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R}
    {x : ι → W} :
    x ∈ IsSubmoduleMatrixMatrixIffPred U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      arithmeticAction W k (Sum.elim y z) = 0 ∧ arithmeticAction W p (Sum.elim y z) = x := by
  rw [matrix_linear_iff_of_matrix_lem_32]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    have e : Sum.elim (fun j => y (.inl j)) (fun j => y (.inr j)) = y := Sum.elim_comp_inl_inr y
    exact ⟨_, _, fun j => hy (.inl j), fun j => hy (.inr j), e ▸ hk, e ▸ hp⟩
  · rintro ⟨y, z, hy, hz, hk, hp⟩
    exact ⟨Sum.elim y z, fun | .inl j => hy j | .inr j => hz j, hk, hp⟩

theorem matrix_eq_lem_1836 (a : ν → T) (k : Matrix μ ν R) : IsSubmoduleMatrixMatrixIffPred U a k (0 : Matrix ι ν R) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨y, -, -, rfl⟩ := matrix_linear_iff_of_matrix_lem_32.1 hx
  exact (Submodule.mem_bot R).2 (matrix_eq_zero_lem_84 y)

theorem matrix_linear_eq_of_matrix_lem_218 [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R)
    (t : Matrix κ ι R) :
    (IsSubmoduleMatrixMatrixIffPred U a k p).map (arithmeticAction W t) = IsSubmoduleMatrixMatrixIffPred U a k (t * p) := by
  rw [IsSubmoduleMatrixMatrixIffPred, IsSubmoduleMatrixMatrixIffPred, polynomial_rings_eq_lem_878, Submodule.map_comp]

theorem submodule_eq_of_matrix_lem [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R)
    (t : Matrix κ ι R) :
    IsSubmoduleMatrixMatrixIffPred U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (arithmeticAction W t) = IsSubmoduleMatrixMatrixIffPred U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, matrix_linear_iff_of_matrix_lem_32,
    matrix_linear_iff_of_matrix_lem_48, core_arithmetic_eq_lem_24950]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, ht⟩
    exact ⟨y, hy, ⟨hk, ht⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, ht⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, ht⟩

theorem matrix_linear_eq_of_matrix_lem_1398 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R)
    (p : Matrix ι ν R) (p' : Matrix ι ν' R) :
    IsSubmoduleMatrixMatrixIffPred U a k p ⊔ IsSubmoduleMatrixMatrixIffPred U a' k' p' =
      IsSubmoduleMatrixMatrixIffPred U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  rw [Submodule.mem_sup, matrix_linear_iff_of_matrix_lem_4]
  simp only [matrix_linear_iff_of_matrix_lem_24, matrix_eq_lem_122, Sum.elim_inl, Sum.elim_inr, matrix_linear_iff_of_matrix_lem_32]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, rfl⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, rfl⟩

theorem matrix_linear_eq_of_matrix_lem_942 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R)
    (p : Matrix ι ν R) (p' : Matrix ι ν' R) : IsSubmoduleMatrixMatrixIffPred U a k p ⊓ IsSubmoduleMatrixMatrixIffPred U a' k' p' =
      IsSubmoduleMatrixMatrixIffPred U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  rw [Submodule.mem_inf, matrix_linear_iff_of_matrix_lem_4, matrix_linear_iff_of_matrix_lem_32, matrix_linear_iff_of_matrix_lem_32]
  simp only [matrix_linear_iff_of_matrix_lem_48, matrix_linear_iff_of_matrix_lem_24, matrix_eq_lem_122, polynomial_rings_eq_lem_5172, matrix_eq_zero_lem_84, add_zero,
    add_neg_eq_zero, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, z, hz, hk', hz'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, hz'.symm⟩, rfl⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, he⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, z, hz, hk', he.symm⟩

theorem matrix_linear_eq_of_matrix_lem_646 [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T)
    (k : Matrix μ ν R) (p : Matrix κ ν R) (t : Matrix κ ι R) : (IsSubmoduleMatrixMatrixIffPred U a k p).comap (arithmeticAction W t) =
      IsSubmoduleMatrixMatrixIffPred U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t)))
        (fromCols 0 1) := by
  ext x
  rw [Submodule.mem_comap, matrix_linear_iff_of_matrix_lem_32, matrix_linear_iff_of_matrix_lem_4]
  simp only [matrix_linear_iff_of_matrix_lem_48, matrix_eq_lem_122, polynomial_rings_eq_lem_5172, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248, add_zero, zero_add,
    add_neg_eq_zero, Sum.elim_inl, Sum.elim_inr, h₀, Submodule.mem_top, implies_true, true_and]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    exact ⟨y, x, hy, ⟨hk, hp⟩, rfl⟩
  · rintro ⟨y, z, hy, ⟨hk, hp⟩, rfl⟩
    exact ⟨y, hy, hk, hp⟩

structure CoreArithmeticNs1386 (R T ι : Type) : Type 1 where
  {ν μ : Type}
  [val_fld_2982 : Fintype ν]
  [val_fld_1564 : Fintype μ]
  a : ν → T
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] CoreArithmeticNs1386.val_fld_2982 CoreArithmeticNs1386.val_fld_1564

variable (U) in
def CoreArithmeticNs1386.val (w : CoreArithmeticNs1386 R T ι) : Submodule R (ι → W) := IsSubmoduleMatrixMatrixIffPred U w.a w.k w.p

theorem matrix_linear_eq_lem_814 {t₀ : T} (h₀ : U t₀ = ⊤) :
    SubmoduleStruct54 R W fun ι => Set.range (CoreArithmeticNs1386.val U : CoreArithmeticNs1386 R T ι → _) := by
  classical
  refine ⟨fun ι _ => ⟨CoreArithmeticNs1386.mk (Empty.elim : Empty → T) (0 : Matrix Empty Empty R) 0, matrix_eq_lem_1836 _ _⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    exact ⟨CoreArithmeticNs1386.mk (Sum.elim w.a v.a) (fromRows (fromBlocks w.k 0 0 v.k) (fromCols w.p (-v.p)))
      (fromCols w.p 0), (matrix_linear_eq_of_matrix_lem_942 _ _ _ _ _ _).symm⟩
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    exact ⟨CoreArithmeticNs1386.mk (Sum.elim w.a v.a) (fromBlocks w.k 0 0 v.k) (fromCols w.p v.p),
      (matrix_linear_eq_of_matrix_lem_1398 _ _ _ _ _ _).symm⟩
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨CoreArithmeticNs1386.mk w.a w.k (t * w.p), (matrix_linear_eq_of_matrix_lem_218 _ _ _ _).symm⟩
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨CoreArithmeticNs1386.mk (Sum.elim w.a fun _ : ι => t₀) (fromRows (fromCols w.k 0) (fromCols w.p (-t)))
      (fromCols 0 1), (matrix_linear_eq_of_matrix_lem_646 h₀ _ _ _ _).symm⟩

theorem matrix_eq_lem_1972 (a : ν → T) (t : Matrix κ ν R) : IsSubmoduleMatrixMatrixIffPred U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  have hk : LinearMap.ker (arithmeticAction W (0 : Matrix Empty ν R)) = ⊤ := by
    rw [matrix_eq_zero_lem_194, LinearMap.ker_zero]
  rw [IsSubmoduleMatrixMatrixIffPred, hk, inf_top_eq, ← Submodule.iSup_map_single, Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  rw [← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun w => funext fun j => ?_
  simp [matrix_sum_iff_lem_12, Pi.single_apply]

end PlacedTensorLiouville.MatrixLinearNs1682
