module

public import Proofs.Matrix.MatrixFinsetSumEq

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
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k) (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem aux_iff_lem_944 (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (submoduleLinearMapComapDef_2 S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 := ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem eq_of_matrix_lem_319 (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => aux_sym_47 (∀ i, (M i).W) t x k i) = aux_sym_47 (M i).W t fun k => x k i := by
  funext k
  simp [aux_sym_9294]

theorem aux_eq_lem_4047 : submoduleLinearMapComapDef_2 (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  le_bot_iff.1 fun x hx => aux_sym_334.2 (funext₂ fun k i => congrFun (aux_sym_334.1 ((aux_iff_lem_944 _ x).1 hx i)) k)

theorem aux_eq_lem_291 : submoduleLinearMapComapDef_2 (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  top_le_iff.1 fun x _ => (aux_iff_lem_944 _ x).2 fun _ => aux_lem_554 _

theorem aux_eq_lem_9522 (S T : ∀ i, (M i).Sub ι) : submoduleLinearMapComapDef_2 (fun i => S i ⊓ T i) = submoduleLinearMapComapDef_2 S ⊓ submoduleLinearMapComapDef_2 T :=
  aux_eq_lem_16641 fun x => (aux_iff_lem_944 _ x).trans <|
    forall_and.trans (and_congr (aux_iff_lem_944 S x).symm (aux_iff_lem_944 T x).symm)

theorem aux_eq_lem_13618 (S T : ∀ i, (M i).Sub ι) : submoduleLinearMapComapDef_2 (fun i => S i ⊔ T i) = submoduleLinearMapComapDef_2 S ⊔ submoduleLinearMapComapDef_2 T := by
  refine aux_eq_lem_16641 fun x => (aux_iff_lem_944 _ x).trans (Iff.trans ⟨fun h => ?_, ?_⟩ aux_iff_lem_4.symm)
  · choose y hy z hz e using fun i => aux_iff_lem_4.1 (h i)
    exact ⟨fun k i => y i k, (aux_iff_lem_944 _ _).2 hy, fun k i => z i k, (aux_iff_lem_944 _ _).2 hz,
      funext₂ fun k i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact aux_iff_lem_4.2 ⟨_, (aux_iff_lem_944 _ _).1 hy i, _, (aux_iff_lem_944 _ _).1 hz i, rfl⟩

theorem eq_of_matrix_lem_538 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    submoduleLinearMapComapDef_2 (fun i => (S i).map t) = (submoduleLinearMapComapDef_2 S).map t := by
  refine aux_eq_lem_16641 fun x => (aux_iff_lem_944 _ x).trans ⟨fun h => ?_, ?_⟩
  · choose y hy e using fun i => aux_sym_206.1 (h i)
    exact ⟨fun k i => y i k, (aux_iff_lem_944 _ _).2 hy,
      funext₂ fun k i => congrFun ((eq_of_matrix_lem_319 t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (aux_iff_lem_944 _ _).1 hy i, (eq_of_matrix_lem_319 t y i).symm⟩

theorem eq_of_matrix_lem_870 (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    submoduleLinearMapComapDef_2 (fun i => (S i).aux_sym_254 t) = (submoduleLinearMapComapDef_2 S).aux_sym_254 t :=
  aux_eq_lem_16641 fun x => (aux_iff_lem_944 _ x).trans <| Iff.trans
    (forall_congr' fun i => by rw [eq_of_matrix_lem_319 t x i]; exact iff_of_matrix_lem) (aux_iff_lem_944 S (aux_sym_47 _ t x)).symm

theorem eq_of_matrix_lem_656 (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    submoduleLinearMapComapDef_2 (fun i => aux_sym_3327 q fun j => U j i) = aux_sym_3327 q fun j => submoduleLinearMapComapDef_2 (U j) := by
  classical
  unfold aux_sym_3327
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => exact aux_eq_lem_4047
  | insert j s _ ih =>
    simp only [Finset.sup_insert]
    rw [aux_eq_lem_13618, ih]
    exact congrArg (· ⊔ _) (eq_of_matrix_lem_538 _ _)

theorem eq_of_matrix_lem_417 (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    submoduleLinearMapComapDef_2 (fun i => aux_sym_6674 p fun j => K j i) = aux_sym_6674 p fun j => submoduleLinearMapComapDef_2 (K j) := by
  classical
  unfold aux_sym_6674
  induction (Finset.univ : Finset κ) using Finset.induction_on with
  | empty => exact aux_eq_lem_291
  | insert j s _ ih =>
    simp only [Finset.inf_insert]
    rw [aux_eq_lem_9522, ih]
    exact congrArg (· ⊓ _) (eq_of_matrix_lem_870 _ _)
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : AuxNs1445 C R)

theorem nonempty_of_matrix_eventually_lem {I : Type} (𝒰 : Ultrafilter I) (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → AuxStruct318.{0} ℚ) (U : C → ∀ i, (M i).toAuxStruct26.Sub Unit) (K : R → ∀ i, (M i).toAuxStruct26.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (aux_sym_3327 q fun j => U (a j) i) (aux_sym_6674 p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (AuxNs2179 r) := by
  obtain ⟨N, φ, -, hφ⟩ := aux_sym_3844.tendsto_nhds_iff_of_i_inter_lem 𝒰 M hc
  have key : ∀ (ι : Type) [Fintype ι] (S T : ∀ i, (M i).toAuxStruct26.Sub ι) (c : ℝ≥0∞),
      (∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = c) →
        N.rel (φ.app ι (submoduleLinearMapComapDef_2 S)) (φ.app ι (submoduleLinearMapComapDef_2 T)) = c := fun ι _ S T c h =>
    tendsto_nhds_unique (hφ ι S T _ _ (aux_iff_lem_944 S) (aux_iff_lem_944 T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (submoduleLinearMapComapDef_2 (U a)), fun b => φ.app Unit (submoduleLinearMapComapDef_2 (K b)),
    fun a a' h => N.strict (key _ _ _ _ ((hU a a' h).mono fun i => (M i).aux_sym_7315)),
    fun b b' h => N.strict (key _ _ _ _ ((hK b b' h).mono fun i => (M i).aux_sym_7315)), fun a b p q => ?_⟩⟩
  have := key _ _ _ _ (hN a b p q)
  rwa [eq_of_matrix_lem_656, eq_of_matrix_lem_417, eq_of_matrix_lem_493, aux_eq_lem_14129] at this

def aux_sym_362 (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem nonempty_of_finset_lem_6 (h : ∀ (s : Finset C) (t : Finset R), Nonempty (AuxNs2179 (r.pull (aux_sym_362 s) (aux_sym_362 t)))) :
    Nonempty (AuxNs2179 r) := by
  classical
  let I := Finset C × Finset R × ℕ
  let 𝒰 : Ultrafilter I := Ultrafilter.of atTop
  have h𝒰 : ∀ i₀ : I, ∀ᶠ i in (𝒰 : Filter I), i₀ ≤ i := fun i₀ => Ultrafilter.of_le atTop (eventually_ge_atTop i₀)
  have hC : ∀ a : C, ∀ᶠ i in (𝒰 : Filter I), a ∈ i.1 := fun a =>
    (h𝒰 ({a}, ∅, 0)).mono fun i hi => hi.1 (Finset.mem_singleton_self a)
  have hR : ∀ b : R, ∀ᶠ i in (𝒰 : Filter I), b ∈ i.2.1 := fun b =>
    (h𝒰 (∅, {b}, 0)).mono fun i hi => hi.2.1 (Finset.mem_singleton_self b)
  let ρ : ∀ i : I, AuxNs2179 (r.pull (aux_sym_362 i.1) (aux_sym_362 i.2.1)) := fun i => (h i.1 i.2.1).some
  refine nonempty_of_matrix_eventually_lem r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => ?_, ?_⟩ (fun i => (ρ i).M.toAuxStruct318)
    (fun a i => if h : a ∈ i.1 then (ρ i).U ⟨a, h⟩ else ⊥) (fun b i => if h : b ∈ i.2.1 then (ρ i).K ⟨b, h⟩ else ⊤)
    (fun a a' e => ?_) (fun b b' e => ?_) fun a b p q => ?_
  · exact (h𝒰 (∅, ∅, n)).mono fun i hi => hi.2.2
  · exact Set.eq_empty_of_forall_notMem fun i hi => Nat.not_succ_le_self _ (Set.mem_iInter.1 hi (i.2.2 + 1))
  · filter_upwards [hC a, hC a'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).fld_2986 e
  · filter_upwards [hR b, hR b'] with i h h'
    rw [dite_eq_left h, dite_eq_left h']
    exact (ρ i).fld_1361 e
  · filter_upwards [eventually_all.2 fun j => hC (a j), eventually_all.2 fun k => hR (b k)] with i h h'
    simp only [h, h', dite_eq_left]
    exact (ρ i).rel_eq (fun j => ⟨a j, h j⟩) (fun k => ⟨b k, h' k⟩) p q

end aux_sym_4249.AuxNs65.AuxNs2498
