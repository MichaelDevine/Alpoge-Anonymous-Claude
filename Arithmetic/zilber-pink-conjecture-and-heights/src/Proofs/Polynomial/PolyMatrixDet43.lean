module
public import Proofs.Polynomial.PolyMatrixDetIff9
public import Proofs.General.AuxLeLemmas180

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

theorem AuxNs339.swap {p : M.W →ₗ[K] M.W} {c c' : AuxNs66 M} (h : AuxNs339 p c c') : AuxNs339 p (swap c) (swap c') :=
    ⟨h.2, h.1⟩

private theorem aux_le_lem_1502 {ι : Type} [Fintype ι] {U X Y : M.Sub ι} (h : U ≤ X ⊔ Y) :
    aux_sym_3844.aux_sym_6360 U - aux_sym_3844.aux_sym_6360 (U ⊓ X) ≤ aux_sym_3844.aux_sym_6360 Y - aux_sym_3844.aux_sym_6360 (X ⊓ Y) := by
  have := aux_sym_3844.aux_eq_lem_14465 U X; have := aux_sym_3844.aux_eq_lem_14465 X Y
  have := aux_sym_3844.aux_sym_4351.monotone (sup_le h (le_sup_left : X ≤ X ⊔ Y))
  linarith

private theorem aux_le_lem_3501 {ι : Type} [Fintype ι] (J : M.Sub ι) {X Y : M.Sub ι} (h : Y ≤ X) :
    aux_sym_3844.aux_sym_6360 (J ⊓ X) - aux_sym_3844.aux_sym_6360 (J ⊓ Y) ≤ aux_sym_3844.aux_sym_6360 X - aux_sym_3844.aux_sym_6360 Y := by
  have := aux_le_lem_1502 (U := J ⊓ X) (X := Y) (Y := X) (inf_le_right.trans le_sup_right)
  rwa [inf_assoc, inf_eq_right.2 h, inf_eq_left.2 h] at this

section Projection
variable {p : M.W →ₗ[K] M.W} {B : M.Sub Unit} (ker : ∀ w, w ∈ B.aux_sym_241 ↔ p w = 0) (aux_sym_5108 : ∀ w, w - p w ∈ B.aux_sym_241)
  {c c' : AuxNs66 M} (h : AuxNs339 p c c') (h' : AuxNs339 p c' c')

include h in
private theorem aux_eq_lem_11451 (m : ℤ) (w : M.W) : p (aux_sym_297 c m w) = aux_sym_297 c' m (p w) := by
  have hc : ∀ l, aux_sym_297 c' l (p (aux_sym_297 c l w)) = p (aux_sym_297 c l w) := fun l =>
    aux_eq_lem_15767 (h.1 l _ (aux_mem_lem_2020 c l w)) (h.2 (-l) _ (aux_mem_lem_2584 c l w))
  conv_rhs => rw [← sum_eq_lem_669 c w]
  simp only [map_sum]
  rw [Finset.sum_eq_single m (fun l _ hl => by rw [← hc l, aux_eq_zero_lem_1608 c' hl.symm]) fun hm => ?_]
  · exact (hc m).symm
  · simp only [Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hm | hm <;> simp [aux_sym_8864, aux_sym_6552, hm]

include ker aux_sym_5108 h h' in
private theorem aux_le_lem_4762 {V : M.Sub Unit} (hV : B ≤ V) : c.aux_decl_958 Unit V ≤ c'.aux_decl_958 Unit V := by
  have hB : B ≤ c'.aux_decl_958 Unit V := aux_le_lem_9455 fun b hb => by
    rw [← sum_eq_lem_669 c' b]
    refine Submodule.sum_mem _ fun m _ => ?_
    have h_step_9677 : aux_sym_297 c' m b ∈ B.aux_sym_241 := (ker _).2 (by rw [aux_eq_lem_11451 h', (ker b).1 hb, map_zero])
    simpa only [aux_eq_lem_2514] using aux_mem_lem_2755 (aux_lem_11169 hV h_step_9677) (aux_mem_lem_2020 c' m b)
  have aux_sym_1632 : ∀ a ∈ V.aux_sym_241, p a ∈ V.aux_sym_241 := fun a ha => by simpa using sub_mem ha (aux_lem_11169 hV (aux_sym_5108 a))
  rw [i_sup_eq_lem_53 c V]
  refine iSup_le fun m => aux_le_lem_9455 fun w hw => ?_
  obtain ⟨hw1, aux_sym_5848⟩ := aux_iff_lem_830.1 hw
  obtain ⟨a, ha, b, hb, rfl⟩ := aux_iff_lem_143.1 hw1
  obtain ⟨h_step_34449, ham⟩ := aux_iff_lem_830.1 ha
  have h_step_31256 : a + b ∈ (aux_sym_212 c.z m).aux_sym_241 := add_mem ham (aux_lem_11169 (aux_lem_13597 c.z (by omega)) hb)
  have e : a + b = aux_sym_297 c m a := by
    rw [← aux_eq_lem_15767 h_step_31256 aux_sym_5848, map_add, (aux_iff_lem_744.1 hb) m (by omega), add_zero]
  rw [e, ← sub_add_cancel (aux_sym_297 c m a) (p (aux_sym_297 c m a))]
  refine add_mem (aux_lem_11169 hB (aux_sym_5108 _)) ?_
  rw [aux_eq_lem_11451 h]
  exact aux_mem_lem_2755 (aux_sym_1632 a h_step_34449) (h.1 m a ham)

variable {n : ℕ} {N : ℤ}

include ker h h' in
private theorem aux_le_lem_874 {E : M.Sub (Fin n)} (hE : E ≤ aux_sym_3054 (aux_sym_212 c.z) n N) (h_step_42058 : E ≤ aux_sym_3054 (aux_sym_212 c'.z) n N) :
    lead c n N E ≤ lead c' n N E ⊔ B := aux_le_lem_9455 fun w hw => by
  obtain ⟨x, hx, rfl⟩ := (aux_iff_lem_1583 hE).1 hw
  refine aux_iff_lem_1491.2 ⟨sumDef_129 c' n N x, (aux_iff_lem_1583 h_step_42058).2 ⟨x, hx, rfl⟩, ?_⟩
  rw [sumDef_129, sumDef_129, ← Finset.sum_sub_distrib]
  exact Submodule.sum_mem _ fun i _ => (ker _).2 (by rw [map_sub, aux_eq_lem_11451 h, aux_eq_lem_11451 h', sub_self])

include aux_sym_5108 h in
private theorem aux_le_lem_6007 (m : ℤ) :
    aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_212 c.z (m + 1) ⊓ aux_sym_212 c'.z m) - aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_212 c.z (m + 1) ⊓ aux_sym_212 c'.z (m + 1)) ≤
      aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_212 c'.z m ⊓ B) - aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_212 c'.z (m + 1) ⊓ B) := by
  have hs : aux_sym_212 c'.z (m + 1) ≤ aux_sym_212 c'.z m := aux_lem_13597 c'.z (by omega)
  have := aux_le_lem_1502 (U := aux_sym_212 c.z (m + 1) ⊓ aux_sym_212 c'.z m) (X := aux_sym_212 c'.z (m + 1)) (Y := aux_sym_212 c'.z m ⊓ B)
    (aux_le_lem_9455 fun w hw => aux_iff_lem_1491.2 ⟨p w, h.1 (m + 1) w (aux_iff_lem_830.1 hw).1,
      aux_iff_lem_830.2 ⟨sub_mem (aux_iff_lem_830.1 hw).2
        (aux_lem_11169 hs (h.1 (m + 1) w (aux_iff_lem_830.1 hw).1)), aux_sym_5108 w⟩⟩)
  rwa [inf_assoc, inf_eq_right.2 hs, ← inf_assoc, inf_eq_left.2 hs] at this

include aux_sym_5108 h in
private theorem aux_le_lem_10419 : aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_3054 (fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c'.z m) n N ⊓ aux_sym_3054 (aux_sym_212 c.z) n (N + 1)) -
    aux_sym_3844.aux_sym_6360 (aux_sym_3054 (fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c'.z m) n (N + 1)) ≤ aux_sym_3844.aux_sym_6360 B := by
  let f : ℕ → ℝ := fun i => aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_212 c'.z (N + 1 - i) ⊓ B)
  have key : ∀ i : ℕ, aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_212 c.z (N - i) ⊓ aux_sym_212 c'.z (N - i) ⊓ aux_sym_212 c.z (N + 1 - i)) -
      aux_sym_3844.aux_sym_6360 (M := M) (aux_sym_212 c.z (N + 1 - i) ⊓ aux_sym_212 c'.z (N + 1 - i)) ≤ f (i + 1) - f i := fun i => by
    have e : N + 1 - (i : ℤ) = N - i + 1 := by ring
    have e' : N + 1 - ((i + 1 : ℕ) : ℤ) = N - i := by push_cast; ring
    simp only [f, e, e', inf_right_comm _ (aux_sym_212 c'.z _),
      inf_eq_right.2 (aux_lem_13597 c.z (by omega : N - i ≤ N - i + 1))]
    linarith [aux_le_lem_6007 aux_sym_5108 h (N - i)]
  simp only [aux_sym_3054, aux_eq_lem_2707, sum_eq_lem_866, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ i : Fin n, (f (i + 1) - f i) := Finset.sum_le_sum fun i _ => key i
    _ = f n - f 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i), Finset.sum_range_sub]
    _ ≤ aux_sym_3844.aux_sym_6360 B :=
      (sub_le_self _ ENNReal.toReal_nonneg).trans (aux_sym_3844.aux_sym_4351.monotone inf_le_right)

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M)

include hg aux_sym_5108 h in
private theorem aux_le_lem_8062 (h₀ : (c.R : ℤ) ≤ N) (h₁ : N - n ≤ -c.R) (h₁' : N - n ≤ -c'.R) :
    𝔟.aux_sym_332 - aux_sym_3844.aux_sym_6360 (lead c (n + 1) N (aux_decl_349 𝔟 (fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c'.z m) g (n + 1) N)) ≤ aux_sym_3844.aux_sym_6360 B := by
  have hΓ : Antitone fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c'.z m := fun a b hab =>
    inf_le_inf (aux_lem_13597 _ hab) (aux_lem_13597 _ hab)
  have hS : aux_decl_349 𝔟 (fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c'.z m) g (n + 1) N ≤ aux_sym_3054 (aux_sym_212 c.z) (n + 1) N :=
    (aux_le_lem_6196 𝔟 _).trans (aux_le_lem_7601 fun _ => inf_le_left)
  have e := aux_eq_lem_15658 𝔟 (fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c'.z m) hg (n := n) (N := N)
    (by simp only [aux_eq_lem_14655 c.int (by omega : (c.R : ℤ) < N + 1), bot_inf_eq])
    (by simp only [aux_eq_lem_2535 c.int h₁, aux_eq_lem_2535 c'.int h₁', inf_top_eq])
  have := aux_le_lem_3501 (𝔟.aux_sym_3864 g (n + 1))
    (le_inf (aux_le_lem_3619 hΓ (n + 1) N) (aux_le_lem_7601 (s' := aux_sym_212 c.z) fun _ => inf_le_left))
  have := aux_le_lem_10419 aux_sym_5108 h (n := n + 1) (N := N)
  rw [aux_lem_2339 hS]
  simp only [aux_decl_349, inf_assoc] at e this ⊢
  linarith

include hg ker aux_sym_5108 h h' in
private theorem aux_le_lem_194 : AuxStruct315.rel (𝔟.auxDef_6872 g c) (𝔟.auxDef_6872 g c') ≤ 2 * aux_sym_3844.aux_sym_6360 B := by
  obtain ⟨R, hR, hR'⟩ : ∃ R : ℕ, c.R ≤ R ∧ c'.R ≤ R := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have hlg := aux_le_lem_8062 aux_sym_5108 h hg 𝔟 (n := 2 * R) (N := R) (by omega) (by omega) (by omega)
  rw [← aux_eq_lem_6577 𝔟 hg c] at hlg
  set E := aux_decl_349 𝔟 (fun m => aux_sym_212 c.z m ⊓ aux_sym_212 c'.z m) g (2 * R + 1) R
  have hE : E ≤ aux_sym_3054 (aux_sym_212 c.z) (2 * R + 1) R :=
    (aux_le_lem_6196 𝔟 _).trans (aux_le_lem_7601 fun _ => inf_le_left)
  have h_step_42058 : E ≤ aux_sym_3054 (aux_sym_212 c'.z) (2 * R + 1) R :=
    (aux_le_lem_6196 𝔟 _).trans (aux_le_lem_7601 fun _ => inf_le_right)
  have hG : lead c (2 * R + 1) R E ≤ aux_sym_124 𝔟 g c := by
    rw [← aux_lem_19918 (c := c) (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact aux_lem_29006 (inf_le_inf_left _ (aux_le_lem_7601 fun _ => inf_le_left))
  have hG' : lead c' (2 * R + 1) R E ≤ aux_sym_124 𝔟 g c' := by
    rw [← aux_lem_19918 (c := c') (n := 2 * R + 1) (N := R) 𝔟 hg (by omega) (by omega)]
    exact aux_lem_29006 (inf_le_inf_left _ (aux_le_lem_7601 fun _ => inf_le_right))
  replace hG' := (aux_le_lem_874 ker h h' hE h_step_42058).trans (sup_le_sup_right hG' B)
  rw [eq_of_matrix_lem_95, eq_of_matrix_lem_95]
  have hY := ((swap c).aux_mono_lem_64 Unit hG').trans
    (aux_le_lem_4762 ker aux_sym_5108 h.swap h'.swap le_sup_right)
  have h1 := aux_le_lem_3501 ((swap c).aux_decl_958 Unit (aux_sym_124 𝔟 g c)) ((swap c').aux_mono_lem_64 Unit
    (le_sup_left : aux_sym_124 𝔟 g c' ≤ aux_sym_124 𝔟 g c' ⊔ B))
  have h2 := aux_sym_3844.aux_sym_4351.monotone (le_inf ((swap c).aux_mono_lem_64 Unit hG) hY)
  have h3 := aux_sym_3844.aux_eq_lem_14465 (aux_sym_124 𝔟 g c') B
  have h4 : 0 ≤ aux_sym_3844.aux_sym_6360 (aux_sym_124 𝔟 g c' ⊓ B) := ENNReal.toReal_nonneg
  simp only [AuxNs66.aux_eq_lem_15836] at h1 h2
  rw [AuxStruct315.rel, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, AuxNs66.aux_eq_lem_15836]
  linarith

end Projection

theorem aux_le_lem_8911 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : AuxNs4727 M) (c c' : AuxNs66 M)
    {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a], S = (S ⊓ A) ⊔ (S ⊓ B))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    AuxStruct315.aux_decl_247 (𝔟.auxDef_6872 g c) (𝔟.auxDef_6872 g c') ≤ 4 * aux_sym_3844.aux_sym_6360 B := by
  obtain ⟨p, h_step_47421, ker, aux_sym_5108⟩ : ∃ p : M.W →ₗ[K] M.W, (∀ a ∈ A.aux_sym_241, p a = a) ∧
      (∀ w, w ∈ B.aux_sym_241 ↔ p w = 0) ∧ ∀ w, w - p w ∈ B.aux_sym_241 := by
    have hc : IsCompl A.1 B.1 := ⟨disjoint_iff.2 (congrArg Subtype.val hAB.inf_eq_bot),
      codisjoint_iff.2 (congrArg Subtype.val hAB.sup_eq_top)⟩
    refine ⟨LinearMap.proj () ∘ₗ A.1.projection B.1 hc ∘ₗ LinearMap.pi fun _ => LinearMap.id,
      fun a ha => congrFun (A.1.projection_apply_of_mem_left hc (x := fun _ => a) ha) (),
      fun w => ?_,
      fun w => aux_iff_lem_1499.1 (A.1.sub_projection_mem hc (fun _ => w))⟩
    refine (A.1.projection_apply_eq_zero_iff hc (x := fun _ => w)).symm.trans
      ⟨fun h0 => ?_, fun h0 => ?_⟩
    · exact congrFun h0 ()
    · exact funext fun _ => h0
  have key : ∀ (a : ℝ), ∀ S ∈ [c.z.step a, c.z'.step a, c'.z.step a, c'.z'.step a],
      ∀ S' : M.Sub Unit, S ⊓ A ≤ S' → ∀ w ∈ S.aux_sym_241, p w ∈ S'.aux_sym_241 := by
    intro a S hS S' hS' w hw
    rw [hs a S hS] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := aux_iff_lem_143.1 hw
    rw [map_add, (ker b).1 (aux_iff_lem_830.1 hb).2, add_zero, h_step_47421 a (aux_iff_lem_830.1 ha).2]
    exact aux_lem_11169 hS' ha
  have h1 := aux_le_lem_194 ker aux_sym_5108
    ⟨fun m => key m _ (by simp [aux_sym_212]) _ ((he m).1.le.trans inf_le_left),
      fun m => key m _ (by simp [aux_sym_212]) _ ((he m).2.le.trans inf_le_left)⟩
    ⟨fun m => key m _ (by simp [aux_sym_212]) _ inf_le_left,
      fun m => key m _ (by simp [aux_sym_212]) _ inf_le_left⟩ hg 𝔟
  have h2 := aux_le_lem_194 ker aux_sym_5108
    ⟨fun m => key m _ (by simp [aux_sym_212]) _ ((he m).1.ge.trans inf_le_left),
      fun m => key m _ (by simp [aux_sym_212]) _ ((he m).2.ge.trans inf_le_left)⟩
    ⟨fun m => key m _ (by simp [aux_sym_212]) _ inf_le_left,
      fun m => key m _ (by simp [aux_sym_212]) _ inf_le_left⟩ hg 𝔟
  have hm := aux_sym_3844.aux_eq_lem_14465 (𝔟.auxDef_6872 g c) (𝔟.auxDef_6872 g c')
  rw [AuxStruct315.rel, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150] at h1 h2
  rw [inf_comm] at h2
  rw [AuxStruct315.aux_decl_247, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150]
  linarith

end aux_sym_10033.AuxNs1315
end aux_sym_4249
