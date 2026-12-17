module

public import Proofs.Measure.MeasureMatrixSubmoduleIff2
public import Proofs.Matrix.MatrixSubmoduleLinearMap52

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
  simp only [aux_sym_3958, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi, Set.mem_univ,
    true_implies, LinearMap.mem_ker, and_assoc]

private theorem aux_iff_lem_161 {α β M : Type*} [Zero M] {f : α → M} {g : β → M} :
    Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 :=
  ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun ⟨hf, hg⟩ => hf ▸ hg ▸ Sum.elim_zero_zero⟩

theorem iff_of_matrix_lem_35 {k : Matrix μ ν R} {k' : Matrix μ' ν R} {y : ν → W} :
    aux_sym_47 W (fromRows k k') y = 0 ↔ aux_sym_47 W k y = 0 ∧ aux_sym_47 W k' y = 0 := by
  rw [aux_sym_7577]
  exact aux_iff_lem_161

theorem iff_of_matrix_lem_21 {k : Matrix μ ν R} {k' : Matrix μ' ν' R} {y : ν ⊕ ν' → W} :
    aux_sym_47 W (fromBlocks k 0 0 k') y = 0 ↔
      aux_sym_47 W k (fun j => y (.inl j)) = 0 ∧ aux_sym_47 W k' (fun j => y (.inr j)) = 0 := by
  rw [aux_sym_5362]
  simp only [aux_sym_2933, add_zero, zero_add]
  exact aux_iff_lem_161

theorem iff_of_matrix_lem_6 {a : ν → T} {a' : ν' → T} {k : Matrix μ (ν ⊕ ν') R} {p : Matrix ι (ν ⊕ ν') R}
    {x : ι → W} :
    x ∈ aux_sym_3958 U (Sum.elim a a') k p ↔ ∃ y z, (∀ j, y j ∈ U (a j)) ∧ (∀ j, z j ∈ U (a' j)) ∧
      aux_sym_47 W k (Sum.elim y z) = 0 ∧ aux_sym_47 W p (Sum.elim y z) = x := by
  rw [iff_of_matrix_lem_24]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    have e : Sum.elim (fun j => y (.inl j)) (fun j => y (.inr j)) = y := Sum.elim_comp_inl_inr y
    exact ⟨_, _, fun j => hy (.inl j), fun j => hy (.inr j), e ▸ hk, e ▸ hp⟩
  · rintro ⟨y, z, hy, hz, hk, hp⟩
    exact ⟨Sum.elim y z, fun | .inl j => hy j | .inr j => hz j, hk, hp⟩

theorem matrix_eq_lem_208 (a : ν → T) (k : Matrix μ ν R) : aux_sym_3958 U a k (0 : Matrix ι ν R) = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  obtain ⟨y, -, -, rfl⟩ := iff_of_matrix_lem_24.1 hx
  exact (Submodule.mem_bot R).2 (aux_sym_2933 y)

theorem aux_lem_4806 [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R)
    (t : Matrix κ ι R) :
    (aux_sym_3958 U a k p).map (aux_sym_47 W t) = aux_sym_3958 U a k (t * p) := by
  rw [aux_sym_3958, aux_sym_3958, aux_eq_lem_2185, Submodule.map_comp]

theorem submodule_comap_eq_of_matrix_lem [Fintype ι] (a : ν → T) (k : Matrix μ ν R) (p : Matrix ι ν R)
    (t : Matrix κ ι R) :
    aux_sym_3958 U a k p ⊓ (⊥ : Submodule R (κ → W)).comap (aux_sym_47 W t) = aux_sym_3958 U a (fromRows k (t * p)) p := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_bot, iff_of_matrix_lem_24,
    iff_of_matrix_lem_35, aux_sym_10662]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, ht⟩
    exact ⟨y, hy, ⟨hk, ht⟩, rfl⟩
  · rintro ⟨y, hy, ⟨hk, ht⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, ht⟩

theorem of_matrix_lem_374 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R)
    (p : Matrix ι ν R) (p' : Matrix ι ν' R) :
    aux_sym_3958 U a k p ⊔ aux_sym_3958 U a' k' p' =
      aux_sym_3958 U (Sum.elim a a') (fromBlocks k 0 0 k') (fromCols p p') := by
  ext x
  rw [Submodule.mem_sup, iff_of_matrix_lem_6]
  simp only [iff_of_matrix_lem_21, aux_sym_573, Sum.elim_inl, Sum.elim_inr, iff_of_matrix_lem_24]
  constructor
  · rintro ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, rfl⟩
    exact ⟨y, z, hy, hz, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨y, z, hy, hz, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨y, hy, hk, rfl⟩, _, ⟨z, hz, hk', rfl⟩, rfl⟩

theorem of_matrix_lem_259 (a : ν → T) (a' : ν' → T) (k : Matrix μ ν R) (k' : Matrix μ' ν' R)
    (p : Matrix ι ν R) (p' : Matrix ι ν' R) : aux_sym_3958 U a k p ⊓ aux_sym_3958 U a' k' p' =
      aux_sym_3958 U (Sum.elim a a') (fromRows (fromBlocks k 0 0 k') (fromCols p (-p'))) (fromCols p 0) := by
  ext x
  rw [Submodule.mem_inf, iff_of_matrix_lem_6, iff_of_matrix_lem_24, iff_of_matrix_lem_24]
  simp only [iff_of_matrix_lem_35, iff_of_matrix_lem_21, aux_sym_573, aux_sym_7709, aux_sym_2933, add_zero,
    add_neg_eq_zero, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨y, hy, hk, rfl⟩, z, hz, hk', hz'⟩
    exact ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, hz'.symm⟩, rfl⟩
  · rintro ⟨y, z, hy, hz, ⟨⟨hk, hk'⟩, he⟩, rfl⟩
    exact ⟨⟨y, hy, hk, rfl⟩, z, hz, hk', he.symm⟩

theorem comap_of_matrix_lem_2 [Fintype ι] [DecidableEq ι] {t₀ : T} (h₀ : U t₀ = ⊤) (a : ν → T)
    (k : Matrix μ ν R) (p : Matrix κ ν R) (t : Matrix κ ι R) : (aux_sym_3958 U a k p).comap (aux_sym_47 W t) =
      aux_sym_3958 U (Sum.elim a fun _ : ι => t₀) (fromRows (fromCols k 0) (fromCols p (-t)))
        (fromCols 0 1) := by
  ext x
  rw [Submodule.mem_comap, iff_of_matrix_lem_24, iff_of_matrix_lem_6]
  simp only [iff_of_matrix_lem_35, aux_sym_573, aux_sym_7709, aux_sym_2933, aux_sym_324, add_zero, zero_add,
    add_neg_eq_zero, Sum.elim_inl, Sum.elim_inr, h₀, Submodule.mem_top, implies_true, true_and]
  constructor
  · rintro ⟨y, hy, hk, hp⟩
    exact ⟨y, x, hy, ⟨hk, hp⟩, rfl⟩
  · rintro ⟨y, z, hy, ⟨hk, hp⟩, rfl⟩
    exact ⟨y, hy, hk, hp⟩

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

theorem aux_lem_2001 {t₀ : T} (h₀ : U t₀ = ⊤) :
    MatrixSubmoduleComapStruct R W fun ι => Set.range (AuxNs2430.val U : AuxNs2430 R T ι → _) := by
  classical
  refine ⟨fun ι _ => ⟨AuxNs2430.mk (Empty.elim : Empty → T) (0 : Matrix Empty Empty R) 0, matrix_eq_lem_208 _ _⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    exact ⟨AuxNs2430.mk (Sum.elim w.a v.a) (fromRows (fromBlocks w.k 0 0 v.k) (fromCols w.p (-v.p)))
      (fromCols w.p 0), (of_matrix_lem_259 _ _ _ _ _ _).symm⟩
  · rintro ι _ _ _ ⟨w, rfl⟩ ⟨v, rfl⟩
    exact ⟨AuxNs2430.mk (Sum.elim w.a v.a) (fromBlocks w.k 0 0 v.k) (fromCols w.p v.p),
      (of_matrix_lem_374 _ _ _ _ _ _).symm⟩
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨AuxNs2430.mk w.a w.k (t * w.p), (aux_lem_4806 _ _ _ _).symm⟩
  · rintro ι κ _ _ t _ ⟨w, rfl⟩
    exact ⟨AuxNs2430.mk (Sum.elim w.a fun _ : ι => t₀) (fromRows (fromCols w.k 0) (fromCols w.p (-t)))
      (fromCols 0 1), (comap_of_matrix_lem_2 h₀ _ _ _ _).symm⟩

theorem matrix_linear_map_lem_2 (a : ν → T) (t : Matrix κ ν R) : aux_sym_3958 U a (0 : Matrix Empty ν R) t =
    ⨆ i, (U (a i)).map (LinearMap.pi fun k => t k i • LinearMap.id) := by
  classical
  have hk : LinearMap.ker (aux_sym_47 W (0 : Matrix Empty ν R)) = ⊤ := by
    rw [matrix_eq_zero_lem_16, LinearMap.ker_zero]
  rw [aux_sym_3958, hk, inf_top_eq, ← Submodule.iSup_map_single, Submodule.map_iSup]
  refine iSup_congr fun i => ?_
  rw [← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun w => funext fun j => ?_
  simp [aux_sym_9294, Pi.single_apply]

end aux_sym_4249.AuxNs4180
