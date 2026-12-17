module

public import Proofs.Matrix.MatrixSubmoduleLinearMapEq11

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs467
open AuxStruct26 Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

inductive aux_sym_384 (M : AuxStruct26.{u} R) : Type u
  | aux_sym_7314 (n m : ℕ) (T : M.Sub (Fin n ⊕ Fin m)) (x : Fin n → aux_sym_384 M) (j : Fin m) : aux_sym_384 M

structure AuxNs45 (M : AuxStruct26.{u} R) : Type u where
  n : ℕ
  m : ℕ
  T : M.Sub (Fin n ⊕ Fin m)
  x : Fin n → aux_sym_384 M

variable {M : AuxStruct26.{u} R}

def aux_sym_384.depth : aux_sym_384 M → ℕ
  | .aux_sym_7314 _ _ _ x _ => (Finset.univ.sup fun i => (x i).depth) + 1

def aux_sym_384.auxDef_94 : aux_sym_384 M → AuxNs45 M
  | .aux_sym_7314 n m T x _ => ⟨n, m, T, x⟩

namespace AuxNs45
variable (g : AuxNs45 M)

def aux_sym_7314 (j : Fin g.m) : aux_sym_384 M := .aux_sym_7314 g.n g.m g.T g.x j

def depth : ℕ := Finset.univ.sup fun i => (g.x i).depth

def aux_sym_198 : Submodule R (aux_sym_384 M → M.W) := pull (Sum.elim g.x g.aux_sym_7314) g.T

def pre : Submodule R (aux_sym_384 M → M.W) := pull g.x (g.T.map (aux_sym_10991 R Sum.inl))

@[simp] theorem aux_eq_lem_1652 (j : Fin g.m) : (g.aux_sym_7314 j).auxDef_94 = g := rfl

theorem aux_injective_lem_288 : Injective g.aux_sym_7314 := fun _ _ h => by simpa [aux_sym_7314] using h

theorem aux_lt_lem_68 (i : Fin g.n) : (g.x i).auxDef_94.depth < g.depth := by
  have h : (g.x i).depth = (g.x i).auxDef_94.depth + 1 := by cases g.x i; rfl
  exact Nat.lt_of_add_one_le (h ▸ Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def auxDef_259 : Set (aux_sym_384 M) := {a | a.auxDef_94 ≠ g}

variable {g} {h : AuxNs45 M}

theorem aux_sym_4996 (hd : h.depth ≤ g.depth) : range h.x ⊆ g.auxDef_259 := by
  rintro _ ⟨i, rfl⟩ e
  exact absurd (e ▸ h.aux_lt_lem_68 i) (not_lt.2 hd)

theorem aux_lem_7307 (hd : h.depth ≤ g.depth) (aux_sym_8036 : h ≠ g) : aux_sym_7508 M g.auxDef_259 h.aux_sym_198 :=
  aux_lem_2805 (by rw [Sum.range_eq]; exact union_subset (aux_sym_4996 hd) (range_subset_iff.2 fun _ => aux_sym_8036)) _

end AuxNs45

variable (c : M.aux_decl_141)

def conj (G : Finset (AuxNs45 M)) : Submodule R (aux_sym_384 M → M.W) := G.inf AuxNs45.aux_sym_198

theorem le_of_finset_lem_47 {G H : Finset (AuxNs45 M)} (h : G ⊆ H) : conj H ≤ conj G := Finset.inf_mono h

def aux_sym_8606 (G : Finset (AuxNs45 M)) : Prop := ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (AuxNs45 M)} {A B : Submodule R (aux_sym_384 M → M.W)}

theorem aux_sym_8606.aux_lem_9 [DecidableEq (AuxNs45 M)] (hG : aux_sym_8606 c G) (hH : aux_sym_8606 c H) : aux_sym_8606 c (G ∪ H) := by
  intro g hg
  rcases Finset.mem_union.1 hg with h | h
  · exact (hG g h).aux_lem_352 (le_of_finset_lem_47 (Finset.filter_subset_filter _ Finset.subset_union_left))
  · exact (hH g h).aux_lem_352 (le_of_finset_lem_47 (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem aux_sym_8606.aux_lem_218 [DecidableEq (AuxNs45 M)] (hG : aux_sym_8606 c G) {g : AuxNs45 M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : aux_sym_8606 c (insert g G) := by
  intro h hh
  refine Le.aux_lem_352 ?_ (le_of_finset_lem_47 (Finset.filter_subset_filter _ (Finset.subset_insert g G)))
  rcases Finset.mem_insert.1 hh with rfl | hh
  · exact hg
  · exact hG h hh

theorem aux_sym_8606.aux_lem_270 (hG : aux_sym_8606 c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : aux_sym_8606 c H := by
  refine fun h hh => (hG h (hHG hh)).aux_lem_352 (le_of_finset_lem_47 fun g hg => ?_)
  obtain ⟨hg, hlt⟩ := Finset.mem_filter.1 hg
  exact Finset.mem_filter.2 ⟨by_contra fun hn => absurd hlt (not_lt.2 (hd g hg hn h hh)), hlt⟩

theorem aux_sym_8606.aux_lem_532 [DecidableEq (AuxNs45 M)] (hG : aux_sym_8606 c G) {g : AuxNs45 M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : aux_sym_7508 M g.auxDef_259 A) (h : Le c (conj G) A) : Le c (conj (G.erase g)) A := by
  have hC : aux_sym_7508 M g.auxDef_259 (conj (G.erase g)) := of_submodule_finset_lem _ fun h hh =>
    AuxNs45.aux_lem_7307 (hd h (Finset.mem_of_mem_erase hh)) (Finset.ne_of_mem_erase hh)
  have e : conj G = conj (G.erase g) ⊓ g.aux_sym_198 := by
    rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).aux_lem_352 <| le_of_finset_lem_47 fun h hh => by
    obtain ⟨hh, hlt⟩ := Finset.mem_filter.1 hh
    exact Finset.mem_erase.2 ⟨fun e => absurd (e ▸ hlt) (lt_irrefl _), hh⟩
  have key := Le.elim hC hA (AuxNs45.aux_sym_4996 le_rfl) g.aux_injective_lem_288 (fun j h => h rfl) (e ▸ h)
  exact (hC.aux_lem_174.aux_decl_208 hpre).trans key

theorem aux_sym_8606.aux_lem_30341 (hG : aux_sym_8606 c G) (hHG : H ⊆ G) (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → aux_sym_7508 M g.auxDef_259 A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction G using Finset.strongInduction with
  | H G ih =>
    rcases (G \ H).eq_empty_or_nonempty with e | aux_sym_8036
    · exact h.aux_lem_352 (le_of_finset_lem_47 (Finset.sdiff_eq_empty_iff_subset.1 e))
    · obtain ⟨g, hg, hmax⟩ := (G \ H).exists_max_image AuxNs45.depth aux_sym_8036
      obtain ⟨hg, h_step_24178⟩ := Finset.mem_sdiff.1 hg
      have h_step_5434 : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk => by
        by_cases h_step_6777 : k ∈ H
        · exact hd g hg h_step_24178 k h_step_6777
        · exact hmax k (Finset.mem_sdiff.2 ⟨hk, h_step_6777⟩)
      have hsub := Finset.erase_subset g G
      have h_step_52168 : aux_sym_8606 c (G.erase g) := hG.aux_lem_270 hsub fun k hk hn l hl => by
        obtain rfl : k = g := by_contra fun aux_sym_8036 => hn (Finset.mem_erase.2 ⟨aux_sym_8036, hk⟩)
        exact h_step_5434 l (hsub hl)
      exact ih _ (Finset.erase_ssubset hg) h_step_52168 (Finset.subset_erase.2 ⟨hHG, h_step_24178⟩)
        (fun k hk => hd k (hsub hk)) (fun k hk => hA k (hsub hk)) (hG.aux_lem_532 hg h_step_5434 (hA g hg h_step_24178) h)

def AuxNs1608 (c : M.aux_decl_141) (A : Submodule R (aux_sym_384 M → M.W)) : Prop := ∃ G, aux_sym_8606 c G ∧ Le c (conj G) A

theorem aux_lem_15111 : AuxNs1608 c ⊤ := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), aux_lem_28926⟩

theorem AuxNs1608.aux_lem_18768 (h : AuxNs1608 c A) (hAB : Le c A B) : AuxNs1608 c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.trans hAB⟩

theorem AuxNs1608.mono (h : AuxNs1608 c A) (hAB : A ≤ B) : AuxNs1608 c B :=
  let ⟨G, hG, h⟩ := h
  ⟨G, hG, h.aux_lem_400 hAB⟩

theorem AuxNs1608.aux_decl_208 (hA : AuxNs1608 c A) (hB : AuxNs1608 c B) : AuxNs1608 c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, hA⟩ := hA
  obtain ⟨H, hH, hB⟩ := hB
  exact ⟨G ∪ H, hG.aux_lem_9 hH, (hA.aux_lem_352 (le_of_finset_lem_47 Finset.subset_union_left)).aux_decl_208
    (hB.aux_lem_352 (le_of_finset_lem_47 Finset.subset_union_right))⟩

theorem aux_lem_2447 {g : AuxNs45 M} (hg : g ∈ G) : Le c (conj G) g.aux_sym_198 :=
  (aux_lem_2805 (subset_univ _) g.T).aux_lem_174.aux_lem_352 (Finset.inf_le hg)

theorem AuxNs1608.aux_sym_198 {g : AuxNs45 M} (h : AuxNs1608 c g.pre) : AuxNs1608 c g.aux_sym_198 := by
  classical
  obtain ⟨G, hG, h⟩ := h
  refine ⟨insert g G, hG.aux_lem_218 (hG.aux_lem_30341 (Finset.filter_subset _ _) ?_ ?_ h),
    aux_lem_2447 (Finset.mem_insert_self g G)⟩
  · intro k hk hn l hl
    have h_step_5822 : ¬k.depth < g.depth := fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩)
    exact (Finset.mem_filter.1 hl).2.le.trans (not_lt.1 h_step_5822)
  · intro k hk hn
    exact aux_lem_2805 (AuxNs45.aux_sym_4996 (not_lt.1 fun hlt => hn (Finset.mem_filter.2 ⟨hk, hlt⟩))) _

theorem AuxNs1608.aux_lem_567 {g : AuxNs45 M} (hg : g.n = 0) (hA : aux_sym_7508 M (range g.aux_sym_7314) A) (h : AuxNs1608 c A) : Le c g.aux_sym_198 A := by
  classical
  have : IsEmpty (Fin g.n) := hg ▸ Fin.isEmpty'
  have hd : g.depth = 0 := by simp [AuxNs45.depth]
  have hpre : g.pre = ⊤ := top_unique fun ω _ => by
    rw [AuxNs45.pre, aux_iff_lem_685, Subsingleton.elim (ω ∘ g.x) 0]
    exact zero_mem _
  obtain ⟨G, hG, h⟩ := h
  have hG' : aux_sym_8606 c (insert g G) := hG.aux_lem_218 (hpre ▸ aux_lem_28926)
  have key := hG'.aux_lem_30341 (H := {g}) (by simp) (by simp [hd]) ?_ (h.aux_lem_352 (le_of_finset_lem_47 (G.subset_insert g)))
  · simpa [conj] using key
  · intro k _ hk
    exact hA.mono (range_subset_iff.2 fun j e => hk (Finset.mem_singleton.2 e.symm))

end aux_sym_4249.AuxNs467
