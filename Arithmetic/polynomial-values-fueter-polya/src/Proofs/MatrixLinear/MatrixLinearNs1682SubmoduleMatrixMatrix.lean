module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExt
public import Proofs.MatrixLinear.MatrixLinearNs1682SubmoduleMatrixMatrixPart2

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
  simp only [IsSubmoduleMatrixMatrixIffPred, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, forall_const,
    LinearMap.mem_ker, and_assoc]

theorem matrix_linear_iff_of_matrix_lem_48 {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    arithmeticAction W (fromRows k k') y = 0 ↔ arithmeticAction W k y = 0 ∧ arithmeticAction W k' y = 0 := by
  simp only [matrix_eq_lem_2080, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]

theorem matrix_linear_iff_of_matrix_lem_24 {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    arithmeticAction W (fromBlocks k 0 0 k') y = 0 ↔ arithmeticAction W k (fun j => y (.inl j)) = 0 ∧ arithmeticAction W k' (fun j => y (.inr j)) = 0 := by
  simp only [matrix_eq_lem_1444, matrix_eq_zero_lem_84, add_zero, zero_add, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply]

theorem matrix_linear_iff_of_matrix_lem_4 {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R} {x : ι → W} :
    x ∈ IsSubmoduleMatrixMatrixIffPred U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      arithmeticAction W k (Sum.elim y z) = 0 ∧ arithmeticAction W p (Sum.elim y z) = x := by
  rw [matrix_linear_iff_of_matrix_lem_32]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    refine ⟨y ∘ .inl, y ∘ .inr, fun j => hy (.inl j), fun j => hy (.inr j), ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨hk, hp⟩
  · rintro ⟨y, z, hy, hz, h⟩
    exact ⟨Sum.elim y z, Sum.rec hy hz, h⟩

theorem matrix_eq_lem_1836 (a : ν → T) (k : Matrix μ ν R) : IsSubmoduleMatrixMatrixIffPred U a k (0 : Matrix ι ν R) = ⊥ := by simp [IsSubmoduleMatrixMatrixIffPred]

theorem matrix_linear_eq_of_matrix_lem_218 [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    (IsSubmoduleMatrixMatrixIffPred U a k p).map (arithmeticAction W t) = IsSubmoduleMatrixMatrixIffPred U a k (t * p) := by
  rw [IsSubmoduleMatrixMatrixIffPred, IsSubmoduleMatrixMatrixIffPred, polynomial_rings_eq_lem_878, Submodule.map_comp]

theorem submodule_eq_of_matrix_lem [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    IsSubmoduleMatrixMatrixIffPred U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (arithmeticAction W t) = IsSubmoduleMatrixMatrixIffPred U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, matrix_linear_iff_of_matrix_lem_32, matrix_linear_iff_of_matrix_lem_48, core_arithmetic_eq_lem_24950]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, h⟩
    exact ⟨y, hy, ⟨hk, h⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, h⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, h⟩

theorem matrix_linear_eq_of_matrix_lem_1398 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) :
    IsSubmoduleMatrixMatrixIffPred U a k p ⊔ IsSubmoduleMatrixMatrixIffPred U a' k' p' = IsSubmoduleMatrixMatrixIffPred U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  simp only [Submodule.mem_sup, matrix_linear_iff_of_matrix_lem_4, matrix_linear_iff_of_matrix_lem_24, matrix_eq_lem_122, Sum.elim_inl, Sum.elim_inr]
  simp only [matrix_linear_iff_of_matrix_lem_32]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩

theorem matrix_linear_eq_of_matrix_lem_942 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) : IsSubmoduleMatrixMatrixIffPred U a k p ⊓ IsSubmoduleMatrixMatrixIffPred U a' k' p' =
      IsSubmoduleMatrixMatrixIffPred U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  simp only [Submodule.mem_inf, matrix_linear_iff_of_matrix_lem_4, matrix_linear_iff_of_matrix_lem_48, matrix_linear_iff_of_matrix_lem_24, matrix_eq_lem_122, Sum.elim_inl,
    Sum.elim_inr, polynomial_rings_eq_lem_5172, matrix_eq_zero_lem_84, add_zero, add_neg_eq_zero]
  simp only [matrix_linear_iff_of_matrix_lem_32]
  constructor
  · rintro ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e.trans e'.symm⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e'⟩, e⟩
    exact ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'.symm.trans e⟩

theorem matrix_linear_eq_of_matrix_lem_646 [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T) (k : Matrix μ ν R)
    (p : Matrix κ ν R) (t : Matrix κ ι R) : (IsSubmoduleMatrixMatrixIffPred U a k p).comap (arithmeticAction W t) =
      IsSubmoduleMatrixMatrixIffPred U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t))) (fromCols 0 1) := by
  ext x
  simp only [Submodule.mem_comap, matrix_linear_iff_of_matrix_lem_4, matrix_linear_iff_of_matrix_lem_48, matrix_eq_lem_122, Sum.elim_inl,
    Sum.elim_inr, polynomial_rings_eq_lem_5172, matrix_eq_zero_lem_84, core_arithmetic_eq_lem_248, add_zero, zero_add, add_neg_eq_zero, h₀, Submodule.mem_top]
  simp only [matrix_linear_iff_of_matrix_lem_32]
  constructor
  · rintro ⟨y, hy, hk, e⟩
    exact ⟨y, x, hy, fun _ => trivial, ⟨hk, e⟩, rfl⟩
  · rintro ⟨y, z, hy, -, ⟨hk, e⟩, rfl⟩
    exact ⟨y, hy, hk, e⟩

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

theorem matrix_linear_eq_lem_814 {t₀ : T} (h₀ : U t₀ = ⊤) : SubmoduleStruct54 R W fun ι => Set.range (CoreArithmeticNs1386.val U : CoreArithmeticNs1386 R T ι → _) where
  bot_mem ι _ := ⟨⟨(Empty.elim : Empty → T), (0 : Matrix Empty Empty R), 0⟩, matrix_eq_lem_1836 _ _⟩
  inf_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (matrix_linear_eq_of_matrix_lem_942 w.a w'.a w.k w'.k w.p w'.p).symm⟩
  sup_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (matrix_linear_eq_of_matrix_lem_1398 w.a w'.a w.k w'.k w.p w'.p).symm⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (matrix_linear_eq_of_matrix_lem_218 w.a w.k w.p t).symm⟩
  polynomial_rings_mem_lem_380 := by
    classical
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (matrix_linear_eq_of_matrix_lem_646 h₀ w.a w.k w.p t).symm⟩

theorem matrix_eq_lem_1972 (a : ν → T) (t : Matrix κ ν R) : IsSubmoduleMatrixMatrixIffPred U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  refine le_antisymm (fun x hx => ?_) (iSup_le fun i => ?_)
  · obtain ⟨y, hy, -, rfl⟩ := matrix_linear_iff_of_matrix_lem_32.1 hx
    have : arithmeticAction W t y = ∑ i, (LinearMap.pi fun k => t k i • LinearMap.id : W →ₗ[R] κ → W) (y i) := by
      funext k
      simp [matrix_sum_iff_lem_12]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨y i, hy i, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine matrix_linear_iff_of_matrix_lem_32.2 ⟨Pi.single i u, fun j => ?_, matrix_eq_zero_lem_84 _, ?_⟩
    · by_cases h : j = i
      · rwa [h, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]
        exact Submodule.zero_mem _
    · funext k
      simp [matrix_sum_iff_lem_12, Pi.single_apply]

end PlacedTensorLiouville.MatrixLinearNs1682
