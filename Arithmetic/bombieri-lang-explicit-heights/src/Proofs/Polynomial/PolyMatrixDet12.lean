module

public import Proofs.Polynomial.PolyMatrixDetIff3
public import Proofs.General.AuxLeLemmas25

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs1315
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def AuxNs339 (p : M.W →ₗ[K] M.W) (c c' : AuxNs66 M) : Prop :=
  (∀ m, ∀ w ∈ (aux_sym_212 c.z m).aux_sym_241, p w ∈ (aux_sym_212 c'.z m).aux_sym_241) ∧ ∀ m, ∀ w ∈ (aux_sym_212 c.z' m).aux_sym_241, p w ∈ (aux_sym_212 c'.z' m).aux_sym_241

theorem AuxNs339.swap {p : M.W →ₗ[K] M.W} {c c' : AuxNs66 M} (h : AuxNs339 p c c') : AuxNs339 p (swap c) (swap c') := h.symm

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.aux_sym_241 ↔ p w = 0) (aux_sym_5108 : ∀ w, w - p w ∈ B.aux_sym_241)
  {c c' : AuxNs66 M} (h : AuxNs339 p c c') (h' : AuxNs339 p c' c')

include ker h' in
private theorem aux_eq_lem_9308 : c'.aux_decl_958 Unit B = B := by
  refine aux_sym_3844.aux_eq_lem_8229 ?_ (c'.aux_eq_lem_15836 _ B).ge
  rw [i_sup_eq_lem_53]
  refine iSup_le fun m => aux_le_lem_9455 fun w hw => (ker w).2 (aux_eq_zero_lem_322 (m := m) ?_ (h'.2 _ w hw.2))
  obtain ⟨b, hb, ht⟩ := aux_iff_lem_1491.1 hw.1
  simpa only [map_sub, (ker b).1 hb.1, sub_zero] using h'.1 _ _ ht

include ker aux_sym_5108 h h' in
private theorem aux_le_lem_4762 {V : M.Sub Unit} (hV : B ≤ V) : c.aux_decl_958 Unit V ≤ c'.aux_decl_958 Unit V := by
  rw [i_sup_eq_lem_53 c]
  refine iSup_le fun m => aux_le_lem_9455 fun w hw => ?_
  obtain ⟨v, aux_sym_6589, ht⟩ := aux_iff_lem_1491.1 hw.1
  rw [← sub_add_cancel w (p w)]
  refine Submodule.add_mem _ (aux_lem_11169 ((aux_eq_lem_9308 ker h').ge.trans (c'.aux_mono_lem_64 _ hV)) (aux_sym_5108 w)) ?_
  rw [i_sup_eq_lem_53]
  refine aux_lem_11169 (le_iSup (fun m => ((V ⊓ aux_sym_212 c'.z m) ⊔ aux_sym_212 c'.z (m + 1)) ⊓ aux_sym_212 c'.z' (-m)) m) (aux_iff_lem_830.2
    ⟨aux_iff_lem_1491.2 ⟨p v, aux_iff_lem_830.2 ⟨?_, h.1 _ v aux_sym_6589.2⟩, map_sub p w v ▸ h.1 _ _ ht⟩, h.2 _ w hw.2⟩)
  rw [← sub_sub_cancel v (p v)]
  exact Submodule.sub_mem _ aux_sym_6589.1 (aux_lem_11169 hV (aux_sym_5108 v))

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem aux_le_lem_874 {E : M.Sub (Fin n)} (hE : E ≤ aux_sym_3054 (aux_sym_212 c.z) n N) (h_step_42058 : E ≤ aux_sym_3054 (aux_sym_212 c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := aux_le_lem_9455 fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (aux_iff_lem_1583 hE).1 hw
  refine aux_iff_lem_1491.2 ⟨_, (aux_iff_lem_1583 h_step_42058).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [sumDef_129, sumDef_129, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun i _ => (ker _).2 (aux_eq_zero_lem_322 (c := c') (m := N - i) ?_ ?_)
  · rw [← sub_sub_sub_cancel_left _ _ (x i), map_sub]
    exact Submodule.sub_mem _ (h'.1 _ _ (aux_mem_lem_1949 (aux_lem_5941.1 (h_step_42058 hx) i)))
      (h.1 _ _ (aux_mem_lem_1949 (aux_lem_5941.1 (hE hx) i)))
  · rw [map_sub]
    exact Submodule.sub_mem _ (h.2 _ _ (aux_mem_lem_2584 c _ _)) (h'.2 _ _ (aux_mem_lem_2584 c' _ _))

include aux_sym_5108 h in
private theorem aux_le_lem_6007 (m : ℤ) :
    aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_212 c.z (m + 1) ⊓ aux_sym_212 c'.z m) - aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_212 c.z (m + 1) ⊓ aux_sym_212 c'.z (m + 1)) ≤
      aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_212 c'.z m ⊓ B) - aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_212 c'.z (m + 1) ⊓ B) := by
  have anti : aux_sym_212 c'.z (m + 1) ≤ aux_sym_212 c'.z m := aux_lem_13597 _ (by omega)
  have h₁ : aux_sym_212 c.z (m + 1) ⊓ aux_sym_212 c'.z m ≤ aux_sym_212 c.z (m + 1) ⊓ (aux_sym_212 c'.z (m + 1) ⊔ aux_sym_212 c'.z m ⊓ B) :=
    le_inf inf_le_left (aux_le_lem_9455 fun w hw => aux_iff_lem_1491.2 ⟨p w, h.1 _ w hw.1,
      aux_iff_lem_830.2 ⟨Submodule.sub_mem _ hw.2 (aux_lem_11169 anti (h.1 _ w hw.1)), aux_sym_5108 w⟩⟩)
  have h₂ := AuxStruct315.aux_le_lem_2061 (L := M.Sub Unit) (aux_sym_212 c.z (m + 1))
    (le_sup_left : aux_sym_212 c'.z (m + 1) ≤ aux_sym_212 c'.z (m + 1) ⊔ aux_sym_212 c'.z m ⊓ B)
  have h₃ := aux_sym_3844.aux_eq_lem_14465 (aux_sym_212 c'.z (m + 1)) (aux_sym_212 c'.z m ⊓ B)
  rw [← inf_assoc, inf_eq_left.2 anti] at h₃
  simp only [aux_sym_3844.aux_eq_lem_4150] at h₂
  linarith [aux_sym_3844.aux_le_lem_1915 h₁]

include aux_sym_5108 h in
private theorem aux_le_lem_10419 : aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_3054 (fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c'.z m) n N ⊓ aux_sym_3054 (aux_sym_212 c.z) n (N + 1)) -
    aux_sym_3844.aux_sym_6360 (aux_sym_3054 (fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c'.z m) n (N + 1)) ≤ aux_sym_3844.aux_sym_6360 B := by
  let F : ℕ → ℝ := fun i => aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_212 c'.z (N + 1 - i) ⊓ B)
  have aux_sym_749 : ∑ i : Fin n, (F (i + 1) - F i) ≤ aux_sym_3844.aux_sym_6360 B := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F (i + 1) - F i), Finset.sum_range_sub]
    linarith [aux_sym_3844.aux_le_lem_9167 (M := M) (aux_sym_212 c'.z (N + 1 - (0 : ℕ)) ⊓ B),
      aux_sym_3844.aux_le_lem_1915 (inf_le_right : aux_sym_212 c'.z (N + 1 - n) ⊓ B ≤ B)]
  refine le_trans ?_ aux_sym_749
  rw [aux_sym_3054, aux_sym_3054, aux_sym_3054, aux_eq_lem_2707, sum_eq_lem_866, sum_eq_lem_866, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have anti : aux_sym_212 c.z (N - i + 1) ≤ aux_sym_212 c.z (N - i) := aux_lem_13597 _ (by omega)
  simp only [F, Nat.cast_succ, add_sub_add_right_eq_sub]
  simp only [add_sub_right_comm]
  rw [inf_right_comm, inf_eq_right.2 anti]
  exact aux_le_lem_6007 aux_sym_5108 h _

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M)

include hg aux_sym_5108 h in
private theorem aux_le_lem_8062 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (lead c (n + 1) N (aux_decl_349 𝔟 (fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c'.z m) g (n + 1) N)) ≤ aux_sym_3844.aux_sym_6360 B := by
  have full := aux_eq_lem_15658 𝔟 (fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c'.z m) hg (N := N) (n := n)
    (by rw [aux_eq_lem_14655 c.int (by omega), bot_inf_eq]) (by rw [aux_eq_lem_2535 c.int h₁, aux_eq_lem_2535 c'.int h₁', inf_idem])
  have le : aux_sym_3054 (fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c'.z m) (n + 1) (N + 1) ≤
      aux_sym_3054 (fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c'.z m) (n + 1) N ⊓ aux_sym_3054 (aux_sym_212 c.z) (n + 1) (N + 1) :=
    le_inf (aux_le_lem_3619 ((aux_lem_13597 _).inf (aux_lem_13597 _)) _ _) (aux_le_lem_7601 fun _ => inf_le_left)
  have aux_sym_10973 := AuxStruct315.aux_le_lem_2061 (L := M.Sub (Fin (n + 1))) (𝔟.aux_sym_3864 g (n + 1)) le
  rw [aux_lem_2339 ((aux_le_lem_6196 _ _).trans (aux_le_lem_7601 fun _ => inf_le_left)), aux_decl_349, inf_assoc]
  simp only [aux_sym_3844.aux_eq_lem_4150, aux_decl_349] at aux_sym_10973 full
  linarith [aux_le_lem_10419 (n := n + 1) (N := N) aux_sym_5108 h]

include hg ker aux_sym_5108 h h' in
private theorem aux_le_lem_194 : AuxStruct315.rel (𝔟.auxDef_6872 g c) (𝔟.auxDef_6872 g c') ≤ 2 * aux_sym_3844.aux_sym_6360 B := by
  obtain ⟨N, n, h₀, h₀', h₁, h₁'⟩ : ∃ (N : ℤ) (n : ℕ), c.R ≤ N ∧ c'.R ≤ N ∧ N - n ≤ -c.R ∧ N - n ≤ -c'.R :=
    ⟨c.R + c'.R, 2 * (c.R + c'.R), by omega⟩
  set E := aux_decl_349 𝔟 (fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c'.z m) g (n + 1) N
  have hE : E ≤ aux_decl_349 𝔟 (aux_sym_212 c.z) g (n + 1) N := inf_le_inf_left _ (aux_le_lem_7601 fun _ => inf_le_left)
  have h_step_42058 : E ≤ aux_decl_349 𝔟 (aux_sym_212 c'.z) g (n + 1) N := inf_le_inf_left _ (aux_le_lem_7601 fun _ => inf_le_right)
  have hS : lead c (n + 1) N E ≤ aux_sym_124 𝔟 g c := (aux_lem_29006 hE).trans (aux_lem_19918 𝔟 hg h₀ (by omega)).le
  have hS' : lead c (n + 1) N E ≤ aux_sym_124 𝔟 g c' ⊔ B :=
    (aux_le_lem_874 ker h h' (hE.trans (aux_le_lem_6196 _ _)) (h_step_42058.trans (aux_le_lem_6196 _ _))).trans
      (sup_le_sup_right ((aux_lem_29006 h_step_42058).trans (aux_lem_19918 𝔟 hg h₀' (by omega)).le) _)
  have first : AuxStruct315.rel (𝔟.auxDef_6872 g c) ((swap c).aux_decl_958 Unit (lead c (n + 1) N E)) ≤ aux_sym_3844.aux_sym_6360 B := by
    rw [AuxStruct315.rel, eq_of_matrix_lem_95, inf_eq_right.2 ((swap c).aux_mono_lem_64 _ hS), aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150,
      AuxNs66.aux_eq_lem_15836, AuxNs66.aux_eq_lem_15836, aux_eq_lem_6577 𝔟 hg]
    exact aux_le_lem_8062 aux_sym_5108 h hg 𝔟 h₀ h₁ h₁'
  have second : AuxStruct315.rel ((swap c).aux_decl_958 Unit (lead c (n + 1) N E)) (𝔟.auxDef_6872 g c') ≤ aux_sym_3844.aux_sym_6360 B := by
    refine (AuxStruct315.aux_le_lem_5168 (((swap c).aux_mono_lem_64 _ hS').trans
      (aux_le_lem_4762 ker aux_sym_5108 h.swap h'.swap le_sup_right)) _).trans ?_
    rw [AuxStruct315.rel, eq_of_matrix_lem_95, inf_eq_right.2 ((swap c').aux_mono_lem_64 _ le_sup_left), aux_sym_3844.aux_eq_lem_4150,
      aux_sym_3844.aux_eq_lem_4150, AuxNs66.aux_eq_lem_15836, AuxNs66.aux_eq_lem_15836]
    linarith [aux_sym_3844.aux_eq_lem_14465 (aux_sym_124 𝔟 g c') B, aux_sym_3844.aux_le_lem_9167 (M := M) (aux_sym_124 𝔟 g c' ⊓ B)]
  linarith [AuxStruct315.aux_le_lem_7259 (𝔟.auxDef_6872 g c) ((swap c).aux_decl_958 Unit (lead c (n + 1) N E)) (𝔟.auxDef_6872 g c')]
end Projection

theorem aux_le_lem_8911 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) (c c' : AuxNs66 M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    AuxStruct315.aux_decl_247 (𝔟.auxDef_6872 g c) (𝔟.auxDef_6872 g c') ≤ 4 * aux_sym_3844.aux_sym_6360 B := by
  have compl : IsCompl A.aux_sym_241 B.aux_sym_241 :=
    ⟨Submodule.disjoint_def.2 fun w ha hb => aux_sym_7702.1 (aux_lem_11169 hAB.inf_eq_bot.le (aux_iff_lem_830.2 ⟨ha, hb⟩)),
      codisjoint_iff_le_sup.2 fun w _ => Submodule.mem_sup.2 (aux_iff_lem_143.1 (aux_lem_11169 hAB.sup_eq_top.ge trivial))⟩
  let p := A.aux_sym_241.projection B.aux_sym_241 compl
  have ker : ∀ w, w ∈ B.aux_sym_241 ↔ p w = 0 := fun w => (Submodule.projection_apply_eq_zero_iff compl).symm
  have aux_sym_5108 : ∀ w, w - p w ∈ B.aux_sym_241 := Submodule.sub_projection_mem compl
  have carry : ∀ {S S' : M.Sub Unit}, S = (S ⊓ A) ⊔ (S ⊓ B) → S ⊓ A = S' ⊓ A → ∀ w ∈ S.aux_sym_241, p w ∈ S'.aux_sym_241 := by
    intro S S' split e w hw
    rw [split] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := aux_iff_lem_143.1 hw
    rw [map_add, (ker b).1 hb.2, add_zero, Submodule.projection_apply_left compl ⟨a, ha.2⟩]
    exact (aux_lem_11169 e.le ha).1
  have h₁ : AuxNs339 p c c' :=
    ⟨fun m => carry (hs m _ (by simp [aux_sym_212])) (he m).1, fun m => carry (hs m _ (by simp [aux_sym_212])) (he m).2⟩
  have h₂ : AuxNs339 p c' c :=
    ⟨fun m => carry (hs m _ (by simp [aux_sym_212])) (he m).1.symm, fun m => carry (hs m _ (by simp [aux_sym_212])) (he m).2.symm⟩
  have h₃ : AuxNs339 p c c := ⟨fun m => carry (hs m _ (by simp [aux_sym_212])) rfl, fun m => carry (hs m _ (by simp [aux_sym_212])) rfl⟩
  have h₄ : AuxNs339 p c' c' := ⟨fun m => carry (hs m _ (by simp [aux_sym_212])) rfl, fun m => carry (hs m _ (by simp [aux_sym_212])) rfl⟩
  rw [AuxStruct315.aux_eq_lem_3486]
  linarith [aux_le_lem_194 ker aux_sym_5108 h₁ h₄ hg 𝔟, aux_le_lem_194 ker aux_sym_5108 h₂ h₃ hg 𝔟]

end aux_sym_10033.AuxNs1315
end aux_sym_4249
