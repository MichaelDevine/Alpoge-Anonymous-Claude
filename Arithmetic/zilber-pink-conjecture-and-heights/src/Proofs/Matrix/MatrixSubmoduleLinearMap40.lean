module

public import Proofs.Matrix.MatrixFinsetEq4

@[expose] public section

open Matrix Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2498
open AuxStruct26 AuxStruct26.Sub

section prod
variable {I : Type} {M : I → AuxStruct26.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def submoduleLinearMapComapDef_2 (S : ∀ i, (M i).Sub ι) : (AuxStruct26.aux_decl_151 M).Sub ι :=
  ⟨Submodule.comap (LinearMap.pi fun i => LinearMap.pi fun k =>
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k)
      (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem aux_iff_lem_944 (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (submoduleLinearMapComapDef_2 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem eq_of_matrix_lem_319 (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => aux_sym_47 (∀ i, (M i).W) t x k i) = aux_sym_47 (M i).W t fun k => x k i := by
  funext k; simp [aux_sym_47, Finset.sum_apply]

theorem aux_eq_lem_4047 : submoduleLinearMapComapDef_2 (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  aux_eq_lem_16641 fun x => (aux_iff_lem_944 _ x).trans <| by
    simp [funext_iff, forall_comm (α := I)]
    exact ⟨fun h k => funext (h k), fun h k i => congrFun (h k) i⟩

theorem aux_eq_lem_291 : submoduleLinearMapComapDef_2 (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  aux_eq_lem_16641 fun x => (aux_iff_lem_944 _ x).trans (by simp)

theorem aux_eq_lem_9522 (S T : ∀ i, (M i).Sub ι) :
    submoduleLinearMapComapDef_2 (fun i => S i ⊓ T i) = submoduleLinearMapComapDef_2 S ⊓ submoduleLinearMapComapDef_2 T :=
  aux_eq_lem_16641 fun x => (aux_iff_lem_944 _ x).trans <| by
    simp [forall_and]; exact (and_congr (aux_iff_lem_944 S x) (aux_iff_lem_944 T x)).symm

theorem aux_eq_lem_13618 (S T : ∀ i, (M i).Sub ι) :
    submoduleLinearMapComapDef_2 (fun i => S i ⊔ T i) = submoduleLinearMapComapDef_2 S ⊔ submoduleLinearMapComapDef_2 T := by
  refine aux_eq_lem_16641 fun x => (aux_iff_lem_944 _ x).trans ?_
  simp only [aux_eq_lem_241, Submodule.mem_sup]
  constructor
  · intro h; choose y hy z hz e using h
    exact ⟨fun k i => y i k, (aux_iff_lem_944 S _).2 hy, fun k i => z i k, (aux_iff_lem_944 T _).2 hz,
      funext fun k => funext fun i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact ⟨_, (aux_iff_lem_944 S y).1 hy i, _, (aux_iff_lem_944 T z).1 hz i, rfl⟩

theorem eq_of_matrix_lem_538 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    submoduleLinearMapComapDef_2 (fun i => (S i).map t) = (submoduleLinearMapComapDef_2 S).map t := by
  refine aux_eq_lem_16641 fun x => (aux_iff_lem_944 _ x).trans ?_
  simp only [eq_of_matrix_lem_4, Submodule.mem_map]
  constructor
  · intro h; choose y hy e using h
    refine ⟨fun k i => y i k, (aux_iff_lem_944 S _).2 hy, funext fun k => funext fun i => ?_⟩
    exact (congrFun (eq_of_matrix_lem_319 t (fun k i => y i k) i) k).trans (congrFun (e i) k)
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (aux_iff_lem_944 S y).1 hy i, (eq_of_matrix_lem_319 t y i).symm⟩

theorem eq_of_matrix_lem_870 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    submoduleLinearMapComapDef_2 (fun i => (S i).aux_sym_254 t) = (submoduleLinearMapComapDef_2 S).aux_sym_254 t :=
  aux_eq_lem_16641 fun x => (aux_iff_lem_944 _ x).trans <| Iff.symm <| (aux_iff_lem_944 S _).trans <|
    forall_congr' fun i => by
      rw [show (fun k => aux_sym_47 (AuxStruct26.aux_decl_151 M).W t x k i) = _ from eq_of_matrix_lem_319 t x i]; rfl

private theorem eq_of_finset_lem_325 {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    submoduleLinearMapComapDef_2 (fun i => s.sup fun j => F j i) = s.sup fun j => submoduleLinearMapComapDef_2 (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact aux_eq_lem_4047
  | cons a s _ ih => simp only [Finset.sup_cons]; rw [aux_eq_lem_13618, ih]

private theorem eq_of_finset_lem_231 {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    submoduleLinearMapComapDef_2 (fun i => s.inf fun j => F j i) = s.inf fun j => submoduleLinearMapComapDef_2 (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact aux_eq_lem_291
  | cons a s _ ih => simp only [Finset.inf_cons]; rw [aux_eq_lem_9522, ih]

theorem eq_of_matrix_lem_656 (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    submoduleLinearMapComapDef_2 (fun i => aux_sym_3327 q fun j => U j i) = aux_sym_3327 q fun j => submoduleLinearMapComapDef_2 (U j) :=
  (eq_of_finset_lem_325 _ _).trans (congrArg _ (funext fun _ => eq_of_matrix_lem_538 _ _))

theorem eq_of_matrix_lem_417 (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    submoduleLinearMapComapDef_2 (fun i => aux_sym_6674 p fun j => K j i) = aux_sym_6674 p fun j => submoduleLinearMapComapDef_2 (K j) :=
  (eq_of_finset_lem_231 _ _).trans (congrArg _ (funext fun _ => eq_of_matrix_lem_870 _ _))
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : AuxNs1445 C R)

theorem nonempty_of_matrix_eventually_lem {I : Type} (𝒰 : Ultrafilter I)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → AuxStruct318.{0} ℚ) (U : C → ∀ i, (M i).toAuxStruct26.Sub Unit) (K : R → ∀ i, (M i).toAuxStruct26.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (aux_sym_3327 q fun j => U (a j) i) (aux_sym_6674 p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (AuxNs2179 r) := by
  obtain ⟨N, φ, -, hφ⟩ := aux_sym_3844.tendsto_nhds_iff_of_i_inter_lem 𝒰 M hc
  have lim {ι : Type} [Fintype ι] (S T : ∀ i, (M i).toAuxStruct26.Sub ι) (v : ℝ≥0∞)
      (h : ∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = v) :
      N.rel (φ.app ι (submoduleLinearMapComapDef_2 S)) (φ.app ι (submoduleLinearMapComapDef_2 T)) = v :=
    tendsto_nhds_unique (hφ ι S T _ _ (aux_iff_lem_944 S) (aux_iff_lem_944 T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (submoduleLinearMapComapDef_2 (U a)), fun b => φ.app Unit (submoduleLinearMapComapDef_2 (K b)),
    fun a a' e => N.strict (lim _ _ 0 ((hU a a' e).mono fun _ => (M _).aux_sym_7315)),
    fun b b' e => N.strict (lim _ _ 0 ((hK b b' e).mono fun _ => (M _).aux_sym_7315)),
    fun a b p q => ?_⟩⟩
  exact (congrArg₂ N.rel (by rw [eq_of_matrix_lem_656, eq_of_matrix_lem_493]; rfl)
    (by rw [eq_of_matrix_lem_417, aux_eq_lem_14129]; rfl)).trans (lim _ _ _ (hN a b p q))

def aux_sym_362 (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem nonempty_of_finset_lem_6
    (h : ∀ (s : Finset C) (t : Finset R), Nonempty (AuxNs2179 (r.pull (aux_sym_362 s) (aux_sym_362 t)))) :
    Nonempty (AuxNs2179 r) := by
  classical
  let ρ := fun i : Finset C × Finset R × ℕ => (h i.1 i.2.1).some
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset C × Finset R × ℕ))
  have ev (x : Finset C × Finset R × ℕ) : ∀ᶠ i in (𝒰 : Filter _), x ≤ i :=
    Ultrafilter.of_le _ (eventually_ge_atTop x)
  refine nonempty_of_matrix_eventually_lem r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => (ev (∅, ∅, n)).mono
      fun _ e => e.2.2, Set.eq_empty_of_forall_notMem fun i hi => by
        simpa using Set.mem_iInter.1 hi (i.2.2 + 1)⟩ (fun i => (ρ i).M.toAuxStruct318)
    (fun a i => if ha : a ∈ i.1 then (ρ i).U ⟨a, ha⟩ else ⊥)
    (fun b i => if hb : b ∈ i.2.1 then (ρ i).K ⟨b, hb⟩ else ⊤) (fun a a' e => ?_) (fun b b' e => ?_)
    fun a b p q => ?_
  · filter_upwards [ev ({a, a'}, ∅, 0)] with i hi
    simp only [hi.1 (by simp : a ∈ _), hi.1 (by simp : a' ∈ _), ↓reduceDIte]
    exact (ρ i).fld_2986 e
  · filter_upwards [ev (∅, {b, b'}, 0)] with i hi
    simp only [hi.2.1 (by simp : b ∈ _), hi.2.1 (by simp : b' ∈ _), ↓reduceDIte]
    exact (ρ i).fld_1361 e
  · filter_upwards [ev (Finset.univ.image a, Finset.univ.image b, 0)] with i hi
    have ha j : a j ∈ i.1 := hi.1 (by simp)
    have hb k : b k ∈ i.2.1 := hi.2.1 (by simp)
    simp only [ha, hb, ↓reduceDIte]
    exact (ρ i).rel_eq (fun j => ⟨a j, ha j⟩) (fun k => ⟨b k, hb k⟩) p q

end aux_sym_4249.AuxNs65.AuxNs2498
