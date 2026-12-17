module

public import Proofs.Measure.MeasureMatrixSubmoduleIff
public import Proofs.Matrix.MatrixSubmoduleLinearMap22

@[expose] public section

open Matrix
noncomputable section
namespace aux_sym_4249.AuxNs4180

variable {R T W : Type} [CommRing R] [AddCommGroup W] [Module R W] (U : T → Submodule R W)
  {ι κ ν ν' μ μ' : Type} [Fintype ν] [Fintype ν']

def aux_sym_3958 (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) : Submodule R (ι → W) :=
  (Submodule.pi Set.univ (fun j => U (a j)) ⊓ LinearMap.ker (aux_sym_47 W k)).map (aux_sym_47 W p)

variable {U}

theorem iff_of_matrix_lem_24 {a : ν → T} {k : Matrix μ ν R} {p : Matrix ι ν R} {x : ι → W} :
    x ∈ aux_sym_3958 U a k p ↔ ∃ y, (∀ j, y j ∈ U (a j)) ∧ aux_sym_47 W k y = 0 ∧ aux_sym_47 W p y = x := by
  simp only [aux_sym_3958, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ, forall_const,
    LinearMap.mem_ker, and_assoc]

theorem iff_of_matrix_lem_35 {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    aux_sym_47 W (fromRows k k') y = 0 ↔ aux_sym_47 W k y = 0 ∧ aux_sym_47 W k' y = 0 := by
  simp only [aux_sym_7577, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply]

theorem iff_of_matrix_lem_21 {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    aux_sym_47 W (fromBlocks k 0 0 k') y = 0 ↔ aux_sym_47 W k (fun j => y (.inl j)) = 0 ∧ aux_sym_47 W k' (fun j => y (.inr j)) = 0 := by
  simp only [aux_sym_5362, aux_sym_2933, add_zero, zero_add, funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply]

theorem iff_of_matrix_lem_6 {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R} {x : ι → W} :
    x ∈ aux_sym_3958 U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      aux_sym_47 W k (Sum.elim y z) = 0 ∧ aux_sym_47 W p (Sum.elim y z) = x := by
  rw [iff_of_matrix_lem_24]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    refine ⟨y ∘ .inl, y ∘ .inr, fun j => hy (.inl j), fun j => hy (.inr j), ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨hk, hp⟩
  · rintro ⟨y, z, hy, hz, h⟩
    exact ⟨Sum.elim y z, Sum.rec hy hz, h⟩

theorem matrix_eq_lem_208 (a : ν → T) (k : Matrix μ ν R) : aux_sym_3958 U a k (0 : Matrix ι ν R) = ⊥ := by simp [aux_sym_3958]

theorem aux_lem_4806 [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    (aux_sym_3958 U a k p).map (aux_sym_47 W t) = aux_sym_3958 U a k (t * p) := by
  rw [aux_sym_3958, aux_sym_3958, aux_eq_lem_2185, Submodule.map_comp]

theorem submodule_comap_eq_of_matrix_lem [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R) (t : Matrix κ ι R) :
    aux_sym_3958 U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (aux_sym_47 W t) = aux_sym_3958 U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, iff_of_matrix_lem_24, iff_of_matrix_lem_35, aux_sym_10662]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, h⟩
    exact ⟨y, hy, ⟨hk, h⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, h⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, h⟩

theorem of_matrix_lem_374 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) :
    aux_sym_3958 U a k p ⊔ aux_sym_3958 U a' k' p' = aux_sym_3958 U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  simp only [Submodule.mem_sup, iff_of_matrix_lem_6, iff_of_matrix_lem_21, aux_sym_573, Sum.elim_inl, Sum.elim_inr]
  simp only [iff_of_matrix_lem_24]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, e⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, e⟩

theorem of_matrix_lem_259 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R) (p : Matrix ι ν R)
    (p' : Matrix ι ν' R) : aux_sym_3958 U a k p ⊓ aux_sym_3958 U a' k' p' =
      aux_sym_3958 U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  simp only [Submodule.mem_inf, iff_of_matrix_lem_6, iff_of_matrix_lem_35, iff_of_matrix_lem_21, aux_sym_573, Sum.elim_inl,
    Sum.elim_inr, aux_sym_7709, aux_sym_2933, add_zero, add_neg_eq_zero]
  simp only [iff_of_matrix_lem_24]
  constructor
  · rintro ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e.trans e'.symm⟩, e⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, e'⟩, e⟩
    exact ⟨⟨y, hy, hk, e⟩, z, hz, hk', e'.symm.trans e⟩

theorem comap_of_matrix_lem_2 [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T) (k : Matrix μ ν R)
    (p : Matrix κ ν R) (t : Matrix κ ι R) : (aux_sym_3958 U a k p).comap (aux_sym_47 W t) =
      aux_sym_3958 U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t))) (fromCols 0 1) := by
  ext x
  simp only [Submodule.mem_comap, iff_of_matrix_lem_6, iff_of_matrix_lem_35, aux_sym_573, Sum.elim_inl,
    Sum.elim_inr, aux_sym_7709, aux_sym_2933, aux_sym_324, add_zero, zero_add, add_neg_eq_zero, h₀, Submodule.mem_top]
  simp only [iff_of_matrix_lem_24]
  constructor
  · rintro ⟨y, hy, hk, e⟩
    exact ⟨y, x, hy, fun _ => trivial, ⟨hk, e⟩, rfl⟩
  · rintro ⟨y, z, hy, -, ⟨hk, e⟩, rfl⟩
    exact ⟨y, hy, hk, e⟩

structure AuxNs2430 (R T ι : Type) : Type 1 where
  {ν μ : Type}
  [h_step_24063 : Fintype ν]
  [h_step_12625 : Fintype μ]
  a : ν → T
  k : Matrix μ ν R
  p : Matrix ι ν R
attribute [instance] AuxNs2430.h_step_24063 AuxNs2430.h_step_12625

variable (U) in
def AuxNs2430.val (w : AuxNs2430 R T ι) : Submodule R (ι → W) := aux_sym_3958 U w.a w.k w.p

theorem aux_lem_2001 {t₀ : T} (h₀ : U t₀ = ⊤) : MatrixSubmoduleComapStruct R W fun ι => Set.range (AuxNs2430.val U : AuxNs2430 R T ι → _) where
  bot_mem ι _ := ⟨⟨(Empty.elim : Empty → T), (0 : Matrix Empty Empty R), 0⟩, matrix_eq_lem_208 _ _⟩
  inf_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (of_matrix_lem_259 w.a w'.a w.k w'.k w.p w'.p).symm⟩
  sup_mem := by
    rintro ι _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩
    exact ⟨⟨_, _, _⟩, (of_matrix_lem_374 w.a w'.a w.k w'.k w.p w'.p).symm⟩
  map_mem := by
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (aux_lem_4806 w.a w.k w.p t).symm⟩
  aux_sym_6550 := by
    classical
    rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨⟨_, _, _⟩, (comap_of_matrix_lem_2 h₀ w.a w.k w.p t).symm⟩

theorem matrix_linear_map_lem_2 (a : ν → T) (t : Matrix κ ν R) : aux_sym_3958 U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  refine le_antisymm (fun x hx => ?_) (iSup_le fun i => ?_)
  · obtain ⟨y, hy, -, rfl⟩ := iff_of_matrix_lem_24.1 hx
    have : aux_sym_47 W t y = ∑ i, (LinearMap.pi fun k => t k i • LinearMap.id : W →ₗ[R] κ → W) (y i) := by
      funext k
      simp [aux_sym_9294]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨y i, hy i, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine iff_of_matrix_lem_24.2 ⟨Pi.single i u, fun j => ?_, aux_sym_2933 _, ?_⟩
    · by_cases h : j = i
      · rwa [h, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h]
        exact Submodule.zero_mem _
    · funext k
      simp [aux_sym_9294, Pi.single_apply]

end aux_sym_4249.AuxNs4180
