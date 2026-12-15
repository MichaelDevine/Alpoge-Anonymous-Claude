module

public import Proofs.MatrixLinear.MatrixLinearNs138ComputableSurjCoeffPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs138
open CoreArithmeticNs170 Function Set
universe u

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

private theorem submodule_eq_lem_338 (v : ConvexMeasureNs106 M) : v.absDef_10.depth + 1 = v.depth := by
  cases v; rfl

def sum_eq_lem_32 : Submodule R (ConvexMeasureNs106 M → M.W) := pull (Sum.elim g.x g.coeff_nat_deg_sum_iff_lem) g.T

def pre : Submodule R (ConvexMeasureNs106 M → M.W) := pull g.x (g.T.map (IsCoreArithmeticExistsPred526 R Sum.inl))

@[simp] theorem inj_eq_lem_74 (j : Fin g.m) : (g.coeff_nat_deg_sum_iff_lem j).absDef_10 = g := rfl

theorem inj_lt_lem_30 : Injective g.coeff_nat_deg_sum_iff_lem := by
  intro a b hab
  simpa [coeff_nat_deg_sum_iff_lem] using hab

theorem matrix_linear_lt_lem_22 (i : Fin g.n) : (g.x i).absDef_10.depth < g.depth :=
  (submodule_eq_lem_338 (g.x i)).trans_le (Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def IsAbsNePred : Set (ConvexMeasureNs106 M) := {a | a.absDef_10 ≠ g}

variable {g} {h : MatrixLinearNs10 M}

theorem matrix_linear_ne_lem_62 (hd : h.depth ≤ g.depth) : range h.x ⊆ g.IsAbsNePred := by
  rintro _ ⟨i, rfl⟩ (e : _ = g)
  exact (hd.trans_lt (e ▸ matrix_linear_lt_lem_22 h i)).false

theorem submodule_eq_lem_110 (hd : h.depth ≤ g.depth) (coeff_ne_zero_of_val_lem : h ≠ g) : ArtinGaloisNs2186 M g.IsAbsNePred h.sum_eq_lem_32 :=
  matrix_linear_subset_lem_8 (by rintro _ ⟨i | j, rfl⟩; exacts [matrix_linear_ne_lem_62 hd ⟨i, rfl⟩, coeff_ne_zero_of_val_lem]) _

end MatrixLinearNs10

variable (c : M.IsAbsEqPred2)

def conj (G : Finset (MatrixLinearNs10 M)) : Submodule R (ConvexMeasureNs106 M → M.W) := G.inf MatrixLinearNs10.sum_eq_lem_32

theorem matrix_linear_le_lem_870 {G H : Finset (MatrixLinearNs10 M)} (h : G ⊆ H) : conj H ≤ conj G :=
  Finset.inf_mono h

def CoreArithmeticNs3170 (G : Finset (MatrixLinearNs10 M)) : Prop :=
  ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (MatrixLinearNs10 M)} {A B : Submodule R (ConvexMeasureNs106 M → M.W)}

theorem CoreArithmeticNs3170.convex_measure_prop_of_measurable_lem [DecidableEq (MatrixLinearNs10 M)] (hG : CoreArithmeticNs3170 c G) (hH : CoreArithmeticNs3170 c H) :
    CoreArithmeticNs3170 c (G ∪ H) := fun g hg => (Finset.mem_union.1 hg).elim
  (fun hg => (hG g hg).core_arithmetic_le_lem_80
    (matrix_linear_le_lem_870 (Finset.filter_subset_filter _ Finset.subset_union_left)))
  fun hg => (hH g hg).core_arithmetic_le_lem_80
    (matrix_linear_le_lem_870 (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem CoreArithmeticNs3170.matrix_linear_prop_lem_14 [DecidableEq (MatrixLinearNs10 M)] (hG : CoreArithmeticNs3170 c G) {g : MatrixLinearNs10 M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : CoreArithmeticNs3170 c (insert g G) := by
  intro k hk
  have hs := matrix_linear_le_lem_870 (Finset.filter_subset_filter (·.depth < k.depth) (Finset.subset_insert g G))
  rcases Finset.mem_insert.1 hk with rfl | hk
  exacts [hg.core_arithmetic_le_lem_80 hs, (hG k hk).core_arithmetic_le_lem_80 hs]

theorem CoreArithmeticNs3170.matrix_linear_eq_lem_108 (hG : CoreArithmeticNs3170 c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : CoreArithmeticNs3170 c H := by
  intro g hg
  refine (hG g (hHG hg)).core_arithmetic_le_lem_80 (matrix_linear_le_lem_870 fun k hk => ?_)
  obtain ⟨hk, hlt⟩ := Finset.mem_filter.1 hk
  exact Finset.mem_filter.2 ⟨by_contra fun h_le_hyp_1824 => not_le.2 hlt (hd k hk h_le_hyp_1824 g hg), hlt⟩

theorem CoreArithmeticNs3170.matrix_linear_prop_lem_38 [DecidableEq (MatrixLinearNs10 M)] (hG : CoreArithmeticNs3170 c G) {g : MatrixLinearNs10 M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : ArtinGaloisNs2186 M g.IsAbsNePred A) (h : Le c (conj G) A) :
    Le c (conj (G.erase g)) A := by
  have hC : ArtinGaloisNs2186 M g.IsAbsNePred (conj (G.erase g)) :=
    matrix_linear_prop_of_submodule_lem_44 _ fun k hk => MatrixLinearNs10.submodule_eq_lem_110 (hd k (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)
  have he := Le.elim hC hA (MatrixLinearNs10.matrix_linear_ne_lem_62 le_rfl) g.inj_lt_lem_30
    (fun j (hj : (g.coeff_nat_deg_sum_iff_lem j).absDef_10 ≠ g) => hj rfl) (h.core_arithmetic_le_lem_80 (by
      rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]) :
        Le c (conj (G.erase g) ⊓ g.sum_eq_lem_32) A)
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).core_arithmetic_le_lem_80 (matrix_linear_le_lem_870 fun k hk =>
    let ⟨hk, hlt⟩ := Finset.mem_filter.1 hk; Finset.mem_erase.2 ⟨ne_of_apply_ne _ hlt.ne, hk⟩)
  exact (hC.matrix_linear_eq_lem_54.convex_measure_prop_lem_8 hpre).trans he

theorem CoreArithmeticNs3170.matrix_linear_prop_lem_2342 (hG : CoreArithmeticNs3170 c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → ArtinGaloisNs2186 M g.IsAbsNePred A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction hn : (G \ H).card generalizing G with
  | zero =>
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    exact h.core_arithmetic_le_lem_80 (matrix_linear_le_lem_870 hn)
  | succ n ih =>
    obtain ⟨g, h_mem_hyp_16, hmax⟩ :=
      Finset.exists_max_image (G \ H) MatrixLinearNs10.depth (Finset.card_pos.1 (by omega))
    obtain ⟨h_le_hyp_13138, h_le_hyp_6738⟩ := Finset.mem_sdiff.1 h_mem_hyp_16
    have matrix_linear_eq_lem_5466 : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk =>
      if h_le_hyp_1824 : k ∈ H then hd g h_le_hyp_13138 h_le_hyp_6738 k h_le_hyp_1824 else hmax k (Finset.mem_sdiff.2 ⟨hk, h_le_hyp_1824⟩)
    have hE : CoreArithmeticNs3170 c (G.erase g) := hG.matrix_linear_eq_lem_108 (Finset.erase_subset _ _) fun k hk hk' l hl => by
      obtain rfl : k = g := by_contra fun e => hk' (Finset.mem_erase_of_ne_of_mem e hk)
      exact matrix_linear_eq_lem_5466 l (Finset.mem_of_mem_erase hl)
    refine ih hE (Finset.subset_erase.2 ⟨hHG, h_le_hyp_6738⟩) (fun k hk => hd k (Finset.mem_of_mem_erase hk))
      (fun k hk => hA k (Finset.mem_of_mem_erase hk))
      (hG.matrix_linear_prop_lem_38 h_le_hyp_13138 matrix_linear_eq_lem_5466 (hA g h_le_hyp_13138 h_le_hyp_6738) h) ?_
    simp [Finset.erase_sdiff_comm, Finset.card_erase_of_mem h_mem_hyp_16, hn]

def MatrixLinearNs622 (c : M.IsAbsEqPred2) (A : Submodule R (ConvexMeasureNs106 M → M.W)) : Prop :=
  ∃ G, CoreArithmeticNs3170 c G ∧ Le c (conj G) A

theorem matrix_linear_eq_lem_6406 : MatrixLinearNs622 c ⊤ :=
  ⟨∅, fun g hg => by simp at hg, matrix_linear_eq_lem_12196⟩

theorem MatrixLinearNs622.matrix_linear_eq_lem_7968 (h : MatrixLinearNs622 c A) (hAB : Le c A B) : MatrixLinearNs622 c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.trans hAB⟩

theorem MatrixLinearNs622.mono (h : MatrixLinearNs622 c A) (hAB : A ≤ B) : MatrixLinearNs622 c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.matrix_linear_eq_lem_150 hAB⟩

theorem MatrixLinearNs622.convex_measure_prop_lem_8 (hA : MatrixLinearNs622 c A) (hB : MatrixLinearNs622 c B) : MatrixLinearNs622 c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, h_mem_hyp_440⟩ := hA
  obtain ⟨H, hH, h_le_hyp_3870⟩ := hB
  exact ⟨G ∪ H, hG.convex_measure_prop_of_measurable_lem hH, (h_mem_hyp_440.core_arithmetic_le_lem_80 (matrix_linear_le_lem_870 Finset.subset_union_left)).convex_measure_prop_lem_8
    (h_le_hyp_3870.core_arithmetic_le_lem_80 (matrix_linear_le_lem_870 Finset.subset_union_right))⟩

theorem matrix_linear_eq_lem_1008 {g : MatrixLinearNs10 M} (hg : g ∈ G) : Le c (conj G) g.sum_eq_lem_32 :=
  (ArtinGaloisNs2186.matrix_linear_eq_lem_54 (matrix_linear_subset_lem_8 (s := range (Sum.elim g.x g.coeff_nat_deg_sum_iff_lem)) subset_rfl g.T)).core_arithmetic_le_lem_80
    (Finset.inf_le hg)

theorem MatrixLinearNs622.sum_eq_lem_32 {g : MatrixLinearNs10 M} (h : MatrixLinearNs622 c g.pre) : MatrixLinearNs622 c g.sum_eq_lem_32 := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  set F := G.filter fun k => k.depth < g.depth
  have IsSumExistsPred28 : ∀ k ∈ G, k ∉ F → g.depth ≤ k.depth := fun k hk h_le_hyp_1824 =>
    not_lt.1 fun e => h_le_hyp_1824 (Finset.mem_filter.2 ⟨hk, e⟩)
  have hd : ∀ k ∈ G, k ∉ F → ∀ l ∈ F, l.depth ≤ k.depth := fun k hk h_le_hyp_1824 l hl =>
    (Finset.mem_filter.1 hl).2.le.trans (IsSumExistsPred28 k hk h_le_hyp_1824)
  refine ⟨insert g F, (hG.matrix_linear_eq_lem_108 (Finset.filter_subset _ _) hd).matrix_linear_prop_lem_14 ?_,
    matrix_linear_eq_lem_1008 (Finset.mem_insert_self _ _)⟩
  simpa only [F, Finset.filter_filter, and_self, MatrixLinearNs10.pre] using
    hG.matrix_linear_prop_lem_2342 (Finset.filter_subset _ _) hd
      (fun k hk h_le_hyp_1824 => matrix_linear_subset_lem_8 (MatrixLinearNs10.matrix_linear_ne_lem_62 (IsSumExistsPred28 k hk h_le_hyp_1824)) _) hle

theorem MatrixLinearNs622.matrix_linear_eq_lem_214 {g : MatrixLinearNs10 M} (hg : g.n = 0) (hA : ArtinGaloisNs2186 M (range g.coeff_nat_deg_sum_iff_lem) A) (h : MatrixLinearNs622 c A) :
    Le c g.sum_eq_lem_32 A := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  have h0 : g.depth = 0 :=
    Nat.le_zero.1 (Finset.sup_le fun i _ => (Fin.cast hg i).elim0)
  have hpre : g.pre = ⊤ := eq_top_iff.2 fun ω _ => by
    rw [MatrixLinearNs10.pre, matrix_linear_mem_lem_850, show ω ∘ g.x = 0 from funext fun i => (Fin.cast hg i).elim0]
    exact Submodule.zero_mem _
  have := (hG.matrix_linear_prop_lem_14 (hpre ▸ matrix_linear_eq_lem_12196)).matrix_linear_prop_lem_2342
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    (fun _ _ _ l hl => Finset.mem_singleton.1 hl ▸ h0 ▸ Nat.zero_le _)
    (fun k _ hk => hA.mono (by rintro _ ⟨j, rfl⟩ e; exact hk (Finset.mem_singleton.2 e.symm)))
    (hle.core_arithmetic_le_lem_80 (matrix_linear_le_lem_870 (Finset.subset_insert _ _)))
  rwa [conj, Finset.inf_singleton] at this

end PlacedTensorLiouville.MatrixLinearNs138
