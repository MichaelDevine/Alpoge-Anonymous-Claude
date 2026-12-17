module

public import Proofs.Matrix.MatrixSubmoduleLinearMapEq20

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs467
open AuxStruct26 Function Set
universe u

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

private theorem aux_eq_lem_12087 (v : aux_sym_384 M) : v.auxDef_94.depth + 1 = v.depth := by
  cases v; rfl

def aux_sym_198 : Submodule R (aux_sym_384 M → M.W) := pull (Sum.elim g.x g.aux_sym_7314) g.T

def pre : Submodule R (aux_sym_384 M → M.W) := pull g.x (g.T.map (aux_sym_10991 R Sum.inl))

@[simp] theorem aux_eq_lem_1652 (j : Fin g.m) : (g.aux_sym_7314 j).auxDef_94 = g := rfl

theorem aux_injective_lem_288 : Injective g.aux_sym_7314 := by
  intro a b hab
  simpa [aux_sym_7314] using hab

theorem aux_lt_lem_68 (i : Fin g.n) : (g.x i).auxDef_94.depth < g.depth :=
  (aux_eq_lem_12087 (g.x i)).trans_le (Finset.le_sup (f := fun i => (g.x i).depth) (Finset.mem_univ i))

def auxDef_259 : Set (aux_sym_384 M) := {a | a.auxDef_94 ≠ g}

variable {g} {h : AuxNs45 M}

theorem aux_sym_4996 (hd : h.depth ≤ g.depth) : range h.x ⊆ g.auxDef_259 := by
  rintro _ ⟨i, rfl⟩ (e : _ = g)
  exact (hd.trans_lt (e ▸ aux_lt_lem_68 h i)).false

theorem aux_lem_7307 (hd : h.depth ≤ g.depth) (aux_sym_8036 : h ≠ g) : aux_sym_7508 M g.auxDef_259 h.aux_sym_198 :=
  aux_lem_2805 (by rintro _ ⟨i | j, rfl⟩; exacts [aux_sym_4996 hd ⟨i, rfl⟩, aux_sym_8036]) _

end AuxNs45

variable (c : M.aux_decl_141)

def conj (G : Finset (AuxNs45 M)) : Submodule R (aux_sym_384 M → M.W) := G.inf AuxNs45.aux_sym_198

theorem le_of_finset_lem_47 {G H : Finset (AuxNs45 M)} (h : G ⊆ H) : conj H ≤ conj G :=
  Finset.inf_mono h

def aux_sym_8606 (G : Finset (AuxNs45 M)) : Prop :=
  ∀ g ∈ G, Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre

variable {c} {G H : Finset (AuxNs45 M)} {A B : Submodule R (aux_sym_384 M → M.W)}

theorem aux_sym_8606.aux_lem_9 [DecidableEq (AuxNs45 M)] (hG : aux_sym_8606 c G) (hH : aux_sym_8606 c H) :
    aux_sym_8606 c (G ∪ H) := fun g hg => (Finset.mem_union.1 hg).elim
  (fun hg => (hG g hg).aux_lem_352
    (le_of_finset_lem_47 (Finset.filter_subset_filter _ Finset.subset_union_left)))
  fun hg => (hH g hg).aux_lem_352
    (le_of_finset_lem_47 (Finset.filter_subset_filter _ Finset.subset_union_right))

theorem aux_sym_8606.aux_lem_218 [DecidableEq (AuxNs45 M)] (hG : aux_sym_8606 c G) {g : AuxNs45 M}
    (hg : Le c (conj (G.filter fun h => h.depth < g.depth)) g.pre) : aux_sym_8606 c (insert g G) := by
  intro k hk
  have hs := le_of_finset_lem_47 (Finset.filter_subset_filter (·.depth < k.depth) (Finset.subset_insert g G))
  rcases Finset.mem_insert.1 hk with rfl | hk
  exacts [hg.aux_lem_352 hs, (hG k hk).aux_lem_352 hs]

theorem aux_sym_8606.aux_lem_270 (hG : aux_sym_8606 c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth) : aux_sym_8606 c H := by
  intro g hg
  refine (hG g (hHG hg)).aux_lem_352 (le_of_finset_lem_47 fun k hk => ?_)
  obtain ⟨hk, hlt⟩ := Finset.mem_filter.1 hk
  exact Finset.mem_filter.2 ⟨by_contra fun h_step_6777 => not_le.2 hlt (hd k hk h_step_6777 g hg), hlt⟩

theorem aux_sym_8606.aux_lem_532 [DecidableEq (AuxNs45 M)] (hG : aux_sym_8606 c G) {g : AuxNs45 M} (hg : g ∈ G)
    (hd : ∀ h ∈ G, h.depth ≤ g.depth) (hA : aux_sym_7508 M g.auxDef_259 A) (h : Le c (conj G) A) :
    Le c (conj (G.erase g)) A := by
  have hC : aux_sym_7508 M g.auxDef_259 (conj (G.erase g)) :=
    of_submodule_finset_lem _ fun k hk => AuxNs45.aux_lem_7307 (hd k (Finset.mem_of_mem_erase hk))
      (Finset.ne_of_mem_erase hk)
  have he := Le.elim hC hA (AuxNs45.aux_sym_4996 le_rfl) g.aux_injective_lem_288
    (fun j (hj : (g.aux_sym_7314 j).auxDef_94 ≠ g) => hj rfl) (h.aux_lem_352 (by
      rw [inf_comm, conj, conj, ← Finset.inf_insert, Finset.insert_erase hg]) :
        Le c (conj (G.erase g) ⊓ g.aux_sym_198) A)
  have hpre : Le c (conj (G.erase g)) g.pre := (hG g hg).aux_lem_352 (le_of_finset_lem_47 fun k hk =>
    let ⟨hk, hlt⟩ := Finset.mem_filter.1 hk; Finset.mem_erase.2 ⟨ne_of_apply_ne _ hlt.ne, hk⟩)
  exact (hC.aux_lem_174.aux_decl_208 hpre).trans he

theorem aux_sym_8606.aux_lem_30341 (hG : aux_sym_8606 c G) (hHG : H ⊆ G)
    (hd : ∀ g ∈ G, g ∉ H → ∀ h ∈ H, h.depth ≤ g.depth)
    (hA : ∀ g ∈ G, g ∉ H → aux_sym_7508 M g.auxDef_259 A) (h : Le c (conj G) A) : Le c (conj H) A := by
  classical
  induction hn : (G \ H).card generalizing G with
  | zero =>
    rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hn
    exact h.aux_lem_352 (le_of_finset_lem_47 hn)
  | succ n ih =>
    obtain ⟨g, h_step_234, hmax⟩ :=
      Finset.exists_max_image (G \ H) AuxNs45.depth (Finset.card_pos.1 (by omega))
    obtain ⟨h_step_47354, h_step_24178⟩ := Finset.mem_sdiff.1 h_step_234
    have aux_sym_4448 : ∀ k ∈ G, k.depth ≤ g.depth := fun k hk =>
      if h_step_6777 : k ∈ H then hd g h_step_47354 h_step_24178 k h_step_6777 else hmax k (Finset.mem_sdiff.2 ⟨hk, h_step_6777⟩)
    have hE : aux_sym_8606 c (G.erase g) := hG.aux_lem_270 (Finset.erase_subset _ _) fun k hk hk' l hl => by
      obtain rfl : k = g := by_contra fun e => hk' (Finset.mem_erase_of_ne_of_mem e hk)
      exact aux_sym_4448 l (Finset.mem_of_mem_erase hl)
    refine ih hE (Finset.subset_erase.2 ⟨hHG, h_step_24178⟩) (fun k hk => hd k (Finset.mem_of_mem_erase hk))
      (fun k hk => hA k (Finset.mem_of_mem_erase hk))
      (hG.aux_lem_532 h_step_47354 aux_sym_4448 (hA g h_step_47354 h_step_24178) h) ?_
    simp [Finset.erase_sdiff_comm, Finset.card_erase_of_mem h_step_234, hn]

def AuxNs1608 (c : M.aux_decl_141) (A : Submodule R (aux_sym_384 M → M.W)) : Prop :=
  ∃ G, aux_sym_8606 c G ∧ Le c (conj G) A

theorem aux_lem_15111 : AuxNs1608 c ⊤ :=
  ⟨∅, fun g hg => by simp at hg, aux_lem_28926⟩

theorem AuxNs1608.aux_lem_18768 (h : AuxNs1608 c A) (hAB : Le c A B) : AuxNs1608 c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.trans hAB⟩

theorem AuxNs1608.mono (h : AuxNs1608 c A) (hAB : A ≤ B) : AuxNs1608 c B :=
  h.imp fun _ ⟨hG, hle⟩ => ⟨hG, hle.aux_lem_400 hAB⟩

theorem AuxNs1608.aux_decl_208 (hA : AuxNs1608 c A) (hB : AuxNs1608 c B) : AuxNs1608 c (A ⊓ B) := by
  classical
  obtain ⟨G, hG, h_step_5078⟩ := hA
  obtain ⟨H, hH, h_step_14151⟩ := hB
  exact ⟨G ∪ H, hG.aux_lem_9 hH, (h_step_5078.aux_lem_352 (le_of_finset_lem_47 Finset.subset_union_left)).aux_decl_208
    (h_step_14151.aux_lem_352 (le_of_finset_lem_47 Finset.subset_union_right))⟩

theorem aux_lem_2447 {g : AuxNs45 M} (hg : g ∈ G) : Le c (conj G) g.aux_sym_198 :=
  (aux_sym_7508.aux_lem_174 (aux_lem_2805 (s := range (Sum.elim g.x g.aux_sym_7314)) subset_rfl g.T)).aux_lem_352
    (Finset.inf_le hg)

theorem AuxNs1608.aux_sym_198 {g : AuxNs45 M} (h : AuxNs1608 c g.pre) : AuxNs1608 c g.aux_sym_198 := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  set F := G.filter fun k => k.depth < g.depth
  have aux_sym_1561 : ∀ k ∈ G, k ∉ F → g.depth ≤ k.depth := fun k hk h_step_6777 =>
    not_lt.1 fun e => h_step_6777 (Finset.mem_filter.2 ⟨hk, e⟩)
  have hd : ∀ k ∈ G, k ∉ F → ∀ l ∈ F, l.depth ≤ k.depth := fun k hk h_step_6777 l hl =>
    (Finset.mem_filter.1 hl).2.le.trans (aux_sym_1561 k hk h_step_6777)
  refine ⟨insert g F, (hG.aux_lem_270 (Finset.filter_subset _ _) hd).aux_lem_218 ?_,
    aux_lem_2447 (Finset.mem_insert_self _ _)⟩
  simpa only [F, Finset.filter_filter, and_self, AuxNs45.pre] using
    hG.aux_lem_30341 (Finset.filter_subset _ _) hd
      (fun k hk h_step_6777 => aux_lem_2805 (AuxNs45.aux_sym_4996 (aux_sym_1561 k hk h_step_6777)) _) hle

theorem AuxNs1608.aux_lem_567 {g : AuxNs45 M} (hg : g.n = 0) (hA : aux_sym_7508 M (range g.aux_sym_7314) A) (h : AuxNs1608 c A) :
    Le c g.aux_sym_198 A := by
  classical
  obtain ⟨G, hG, hle⟩ := h
  have h0 : g.depth = 0 :=
    Nat.le_zero.1 (Finset.sup_le fun i _ => (Fin.cast hg i).elim0)
  have hpre : g.pre = ⊤ := eq_top_iff.2 fun ω _ => by
    rw [AuxNs45.pre, aux_iff_lem_685, show ω ∘ g.x = 0 from funext fun i => (Fin.cast hg i).elim0]
    exact Submodule.zero_mem _
  have := (hG.aux_lem_218 (hpre ▸ aux_lem_28926)).aux_lem_30341
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _))
    (fun _ _ _ l hl => Finset.mem_singleton.1 hl ▸ h0 ▸ Nat.zero_le _)
    (fun k _ hk => hA.mono (by rintro _ ⟨j, rfl⟩ e; exact hk (Finset.mem_singleton.2 e.symm)))
    (hle.aux_lem_352 (le_of_finset_lem_47 (Finset.subset_insert _ _)))
  rwa [conj, Finset.inf_singleton] at this

end aux_sym_4249.AuxNs467
