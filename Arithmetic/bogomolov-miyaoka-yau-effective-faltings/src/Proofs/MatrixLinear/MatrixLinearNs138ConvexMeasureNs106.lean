module

public import Proofs.MatrixLinear.MatrixLinearNs138ComputableSurjCoeff

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs138
open CoreArithmeticNs170 Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

inductive ConvexMeasureNs106 (M : CoreArithmeticNs170.{u} R) : Type u
  | coeff_nat_deg_sum_iff_lem (n m : ℕ) (T : M.Sub (Fin n ⊕ Fin m)) (x : Fin n → ConvexMeasureNs106 M) (j : Fin m) : ConvexMeasureNs106 M

structure MatrixLinearNs10 (M : CoreArithmeticNs170.{u} R) : Type u where
  n : ℕ
  m : ℕ
  T : M.Sub (Fin n ⊕ Fin m)
  x : Fin n → ConvexMeasureNs106 M

variable {M : CoreArithmeticNs170.{u} R}

def ConvexMeasureNs106.depth : ConvexMeasureNs106 M → ℕ
  | .coeff_nat_deg_sum_iff_lem _ _ _ x _ => (Finset.univ.sup fun i => (x i).depth) + 1

def ConvexMeasureNs106.absDef_10 : ConvexMeasureNs106 M → MatrixLinearNs10 M
  | .coeff_nat_deg_sum_iff_lem n m T x _ => ⟨n, m, T, x⟩

namespace MatrixLinearNs10
variable (g : MatrixLinearNs10 M)

def coeff_nat_deg_sum_iff_lem (j : Fin g.m) : ConvexMeasureNs106 M := .coeff_nat_deg_sum_iff_lem g.n g.m g.T g.x j

def depth : ℕ := Finset.univ.sup fun i => (g.x i).depth

def sum_eq_lem_32 : Submodule R (ConvexMeasureNs106 M → M.W) := pull (Sum.elim g.x g.coeff_nat_deg_sum_iff_lem) g.T

def pre : Submodule R (ConvexMeasureNs106 M → M.W) := pull g.x (g.T.map (IsCoreArithmeticExistsPred526 R Sum.inl))

@[simp] theorem inj_eq_lem_74 (j : Fin g.m) : (g.coeff_nat_deg_sum_iff_lem j).absDef_10 = g := rfl

theorem inj_lt_lem_30 : Injective g.coeff_nat_deg_sum_iff_lem := fun _ _ h => by simpa [coeff_nat_deg_sum_iff_lem] using h

theorem matrix_linear_lt_lem_22 (i : Fin g.n) : (g.x i).absDef_10.depth < g.depth := by
  have h : (g.x i).depth = (g.x i).absDef_10.depth + 1 := by cases g.x i; rfl
  exact Nat.lt_of_add_one_le (h ▸ Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def IsAbsNePred : Set (ConvexMeasureNs106 M) := {a | a.absDef_10 ≠ g}

variable {g} {h : MatrixLinearNs10 M}

theorem matrix_linear_ne_lem_62 (hd : h.depth ≤ g.depth) : range h.x ⊆ g.IsAbsNePred := by
  rintro _ ⟨i, rfl⟩ e
  exact absurd (e ▸ h.matrix_linear_lt_lem_22 i) (not_lt.2 hd)

theorem submodule_eq_lem_110 (hd : h.depth ≤ g.depth) (coeff_ne_zero_of_val_lem : h ≠ g) : ArtinGaloisNs2186 M g.IsAbsNePred h.sum_eq_lem_32 :=
  matrix_linear_subset_lem_8 (by rw [Sum.range_eq]; exact union_subset (matrix_linear_ne_lem_62 hd) (range_subset_iff.2 fun _ => coeff_ne_zero_of_val_lem)) _

end MatrixLinearNs10

variable (c : M.IsAbsEqPred2)

def conj (G : Finset (MatrixLinearNs10 M)) : Submodule R (ConvexMeasureNs106 M → M.W) := G.inf MatrixLinearNs10.sum_eq_lem_32

theorem matrix_linear_le_lem_870 {G H : Finset (MatrixLinearNs10 M)} (h : G ⊆ H) : conj H ≤ conj G := Finset.inf_mono h

def CoreArithmeticNs3170 (G : Finset (MatrixLinearNs10 M)) : Prop := ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (MatrixLinearNs10 M)} {A B : Submodule R (ConvexMeasureNs106 M → M.W)}

theorem CoreArithmeticNs3170.convex_measure_prop_of_measurable_lem [DecidableEq (MatrixLinearNs10 M)] (hG : CoreArithmeticNs3170 c G) (hH : CoreArithmeticNs3170 c H) : CoreArithmeticNs3170 c (G ∪ H) := by
  intro g hg
  rcases Finset.mem_union.1 hg with h | h
  · exact (hG g h).core_arithmetic_le_lem_80 (matrix_linear_le_lem_870 (Finset.filter_subset_filter _ Finset.subset_union_left))
  · exact (hH g h).core_arithmetic_le_lem_80 (matrix_linear_le_lem_870 (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem CoreArithmeticNs3170.matrix_linear_prop_lem_14 [DecidableEq (MatrixLinearNs10 M)] (hG : CoreArithmeticNs3170 c G) {g : MatrixLinearNs10 M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : CoreArithmeticNs3170 c (insert g G) := by
  intro h hh
  refine Le.core_arithmetic_le_lem_80 ?_ (matrix_linear_le_lem_870 (Finset.filter_subset_filter _ (Finset.subset_insert g G)))
  rcases Finset.mem_insert.1 hh with rfl | hh
  · exact hg
  · exact hG h hh

theorem CoreArithmeticNs3170.matrix_linear_eq_lem_108 (hG : CoreArithmeticNs3170 c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : CoreArithmeticNs3170 c H := by
  refine fun h hh => (hG h (hHG hh)).core_arithmetic_le_lem_80 (matrix_linear_le_lem_870 fun g hg => ?_)
  obtain ⟨hg, hlt⟩ := Finset.mem_filter.1 hg
  exact Finset.mem_filter.2 ⟨by_contra fun hn => absurd hlt (not_lt.2 (hd g hg hn h hh)), hlt⟩

theorem CoreArithmeticNs3170.matrix_linear_prop_lem_38 [DecidableEq (MatrixLinearNs10 M)] (hG : CoreArithmeticNs3170 c G) {g : MatrixLinearNs10 M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : ArtinGaloisNs2186 M g.IsAbsNePred A) (h : Le c (conj G) A) : Le c (conj (G.erase g)) A := by
  have hC : ArtinGaloisNs2186 M g.IsAbsNePred (conj (G.erase g)) := matrix_linear_prop_of_submodule_lem_44 _ fun h hh =>
    MatrixLinearNs10.submodule_eq_lem_110 (hd h (Finset.mem_of_mem_erase hh)) (Finset.ne_of_mem_erase hh)
  have e : conj G = conj (G.erase g) ⊓ g.sum_eq_lem_32 := by
    rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).core_arithmetic_le_lem_80 <| matrix_linear_le_lem_870 fun h hh => by
    obtain ⟨hh, hlt⟩ := Finset.mem_filter.1 hh
    exact Finset.mem_erase.2 ⟨fun e => absurd (e ▸ hlt) (lt_irrefl _), hh⟩
  have key := Le.elim hC hA (MatrixLinearNs10.matrix_linear_ne_lem_62 le_rfl) g.inj_lt_lem_30 (fun j h => h rfl) (e ▸ h)
  exact (hC.matrix_linear_eq_lem_54.convex_measure_prop_lem_8 hpre).trans key

theorem CoreArithmeticNs3170.matrix_linear_prop_lem_2342 (hG : CoreArithmeticNs3170 c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → ArtinGaloisNs2186 M g.IsAbsNePred A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction G using Finset.strongInduction with
  | H G ih =>
    rcases (G \ H).eq_empty_or_nonempty with e | coeff_ne_zero_of_val_lem
    · exact h.core_arithmetic_le_lem_80 (matrix_linear_le_lem_870 (Finset.sdiff_eq_empty_iff_subset.1 e))
    · obtain ⟨g, hg, hmax⟩ := (G \ H).exists_max_image MatrixLinearNs10.depth coeff_ne_zero_of_val_lem
      obtain ⟨hg, h_le_hyp_6738⟩ := Finset.mem_sdiff.1 hg
      have h_log_hyp_54 : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk => by
        by_cases h_le_hyp_1824 : k ∈ H
        · exact hd g hg h_le_hyp_6738 k h_le_hyp_1824
        · exact hmax k (Finset.mem_sdiff.2 ⟨hk, h_le_hyp_1824⟩)
      have hsub := Finset.erase_subset g G
      have h_step_hyp_58940 : CoreArithmeticNs3170 c (G.erase g) := hG.matrix_linear_eq_lem_108 hsub fun k hk hn l hl => by
        obtain rfl : k = g := by_contra fun coeff_ne_zero_of_val_lem => hn (Finset.mem_erase.2 ⟨coeff_ne_zero_of_val_lem, hk⟩)
        exact h_log_hyp_54 l (hsub hl)
      exact ih _ (Finset.erase_ssubset hg) h_step_hyp_58940 (Finset.subset_erase.2 ⟨hHG, h_le_hyp_6738⟩)
        (fun k hk => hd k (hsub hk)) (fun k hk => hA k (hsub hk)) (hG.matrix_linear_prop_lem_38 hg h_log_hyp_54 (hA g hg h_le_hyp_6738) h)

def MatrixLinearNs622 (c : M.IsAbsEqPred2) (A : Submodule R (ConvexMeasureNs106 M → M.W)) : Prop := ∃ G, CoreArithmeticNs3170 c G ∧ Le c (conj G) A

theorem matrix_linear_eq_lem_6406 : MatrixLinearNs622 c ⊤ := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), matrix_linear_eq_lem_12196⟩

theorem MatrixLinearNs622.matrix_linear_eq_lem_7968 (h : MatrixLinearNs622 c A) (hAB : Le c A B) : MatrixLinearNs622 c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.trans hAB⟩

theorem MatrixLinearNs622.mono (h : MatrixLinearNs622 c A) (hAB : A ≤ B) : MatrixLinearNs622 c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.matrix_linear_eq_lem_150 hAB⟩

theorem MatrixLinearNs622.convex_measure_prop_lem_8 (hA : MatrixLinearNs622 c A) (hB : MatrixLinearNs622 c B) : MatrixLinearNs622 c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, hA⟩ := hA
  obtain ⟨H, hH, hB⟩ := hB
  exact ⟨G ∪ H, hG.convex_measure_prop_of_measurable_lem hH, (hA.core_arithmetic_le_lem_80 (matrix_linear_le_lem_870 Finset.subset_union_left)).convex_measure_prop_lem_8
    (hB.core_arithmetic_le_lem_80 (matrix_linear_le_lem_870 Finset.subset_union_right))⟩

theorem matrix_linear_eq_lem_1008 {g : MatrixLinearNs10 M} (hg : g ∈ G) : Le c (conj G) g.sum_eq_lem_32 :=
  (matrix_linear_subset_lem_8 (subset_univ _) g.T).matrix_linear_eq_lem_54.core_arithmetic_le_lem_80 (Finset.inf_le hg)

theorem MatrixLinearNs622.sum_eq_lem_32 {g : MatrixLinearNs10 M} (h : MatrixLinearNs622 c g.pre) : MatrixLinearNs622 c g.sum_eq_lem_32 := by
  classical
  obtain ⟨G, hG, h⟩ := h
  refine ⟨insert g G, hG.matrix_linear_prop_lem_14 (hG.matrix_linear_prop_lem_2342 (Finset.filter_subset _ _) ?_ ?_ h),
    matrix_linear_eq_lem_1008 (Finset.mem_insert_self g G)⟩
  · intro k hk hn l hl
    have h_lt_hyp_224 : ¬k.depth < g.depth := fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩)
    exact (Finset.mem_filter.1 hl).2.le.trans (not_lt.1 h_lt_hyp_224)
  · intro k hk hn
    exact matrix_linear_subset_lem_8 (MatrixLinearNs10.matrix_linear_ne_lem_62 (not_lt.1 fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩))) _

theorem MatrixLinearNs622.matrix_linear_eq_lem_214 {g : MatrixLinearNs10 M} (hg : g.n = 0) (hA : ArtinGaloisNs2186 M (range g.coeff_nat_deg_sum_iff_lem) A) (h : MatrixLinearNs622 c A) : Le c g.sum_eq_lem_32 A := by
  classical
  have : IsEmpty (Fin g.n) := hg ▸ Fin.isEmpty'
  have hd : g.depth = 0 := by simp [MatrixLinearNs10.depth]
  have hpre : g.pre = ⊤ := top_unique fun ω _ => by
    rw [MatrixLinearNs10.pre, matrix_linear_mem_lem_850, Subsingleton.elim (ω ∘ g.x) 0]
    exact zero_mem _
  obtain ⟨G, hG, h⟩ := h
  have hG' : CoreArithmeticNs3170 c (insert g G) := hG.matrix_linear_prop_lem_14 (hpre ▸ matrix_linear_eq_lem_12196)
  have key := hG'.matrix_linear_prop_lem_2342 (H := {g}) (by simp) (by simp [hd]) ?_ (h.core_arithmetic_le_lem_80 (matrix_linear_le_lem_870 (G.subset_insert g)))
  · simpa [conj] using key
  · intro k _ hk
    exact hA.mono (range_subset_iff.2 fun j e => hk (Finset.mem_singleton.2 e.symm))

end PlacedTensorLiouville.MatrixLinearNs138
