module

public import Proofs.Measure.MeasureMatrixSubmoduleIff

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs467
open AuxStruct26 Function Set
universe u v
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem aux_lem_22614 {t : Set X} (ht : t.Finite) : ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, w, hw⟩ := ht.fin_embedding
  exact ⟨n, w, w.injective, hw⟩

theorem aux_lem_6728 {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) : ∃ f : α → β, x = w ∘ f := by
  choose f hf using fun i => h (mem_range_self i)
  exact ⟨f, funext fun i => (hf i).symm⟩

theorem aux_lem_6477 (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n), Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, e⟩ := aux_lem_22614 ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := aux_lem_6728 (x := x) (w := w) (e ▸ subset_union_left)
  obtain ⟨g, hg⟩ := aux_lem_6728 (x := y) (w := w) (e ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem aux_eq_lem_2319 {f : ι → κ} (hf : Injective f) (S : M.Sub ι) : (S.aux_sym_254 (aux_sym_10991 R f)).map (aux_sym_10991 R f) = S := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.aux_iff_lem_1537.1 h
    exact Sub.aux_iff_lem_777.1 hx
  · have e : extend f y 0 ∘ f = y := extend_comp hf y 0
    exact Sub.aux_iff_lem_1537.2 ⟨_, Sub.aux_iff_lem_777.2 (e.symm ▸ h), e⟩

theorem aux_lem_33130 (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.aux_sym_254 (aux_sym_10991 R (Sum.map f id))).map (aux_sym_10991 R Sum.inl) = (T.map (aux_sym_10991 R Sum.inl)).aux_sym_254 (aux_sym_10991 R f) := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.aux_iff_lem_1537.1 h
    exact Sub.aux_iff_lem_777.2 (Sub.aux_iff_lem_1537.2 ⟨_, Sub.aux_iff_lem_777.1 hx, rfl⟩)
  · obtain ⟨x, hx, e⟩ := Sub.aux_iff_lem_1537.1 (Sub.aux_iff_lem_777.1 h)
    refine Sub.aux_iff_lem_1537.2 ⟨Sum.elim y (x ∘ Sum.inr), Sub.aux_iff_lem_777.2 ?_, rfl⟩
    convert hx using 1
    funext k
    cases k with
    | inl i => exact (congrFun e i).symm
    | inr j => rfl

theorem aux_lem_24998 (c : M.aux_decl_141) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') : c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T S', inf_comm T T']
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (LinearMap.funLeft R M.W x)

theorem aux_iff_lem_685 {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 := Iff.rfl

theorem aux_eq_lem_8272 (z : κ → X) (f : ι → κ) (S : M.Sub ι) : pull (z ∘ f) S = pull z (S.aux_sym_254 (aux_sym_10991 R f)) :=
  Submodule.ext fun _ => by rw [aux_iff_lem_685, aux_iff_lem_685, Sub.aux_iff_lem_777]; rfl

theorem aux_eq_lem_2402 (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

theorem aux_le_lem_10633 {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) : S ≤ T := by
  intro y hy
  have e : extend z y 0 ∘ z = y := extend_comp hz y 0
  have := aux_iff_lem_685.1 (h (aux_iff_lem_685.2 (e.symm ▸ hy)))
  rwa [e] at this

def aux_sym_7508 (M : AuxStruct26.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem aux_lem_2805 {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : aux_sym_7508 M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem aux_sym_7508.mono {s t : Set X} {A} (h : aux_sym_7508 M s A) (hst : s ⊆ t) : aux_sym_7508 M t A := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := h
  exact aux_lem_2805 (hx.trans hst) S

theorem aux_lem_7423 (s : Set X) : aux_sym_7508 M s ⊤ := ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨e, _⟩ => e.elim, rfl⟩

theorem aux_sym_7508.aux_decl_208 {s : Set X} {A B} (hA : aux_sym_7508 M s A) (hB : aux_sym_7508 M s B) : aux_sym_7508 M s (A ⊓ B) := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ, _, y, T, hy, rfl⟩ := hB
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim x y, S.aux_sym_6126 T, by simp [hx, hy], rfl⟩

theorem of_submodule_finset_lem {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, aux_sym_7508 M s (A j)) : aux_sym_7508 M s (G.inf A) :=
  Finset.inf_induction (aux_lem_7423 s) (fun _ a _ b => a.aux_decl_208 b) h

def Le (c : M.aux_decl_141) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.aux_decl_141} {A B C : Submodule R (X → M.W)}

theorem aux_lem_29149 (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, _, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.aux_lem_352 (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, hAB.trans h₁, h₂, h₃⟩

theorem Le.aux_lem_400 (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, h₁, h₂, h₃.trans hBC⟩

theorem aux_sym_7508.aux_lem_174 {s : Set X} (h : aux_sym_7508 M s A) : Le c A A := by
  obtain ⟨ι, _, x, S, -, rfl⟩ := h
  exact aux_lem_29149 x (c.of_le le_rfl)

theorem aux_lem_28926 : Le c A ⊤ := (aux_lem_7423 univ).aux_lem_174.aux_lem_352 le_top

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := aux_lem_6477 x y
  simp only [aux_eq_lem_8272] at h₁ h₃ h₁' h₃'
  have mid := c.of_le (aux_le_lem_10633 hw (h₃.trans h₁'))
  exact ⟨_, _, w, _, _, h₁, c.trans (c.comap _ h₂) (c.trans mid (c.comap _ h₂')), h₃'⟩

theorem Le.aux_decl_208 (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, -, rfl, rfl⟩ := aux_lem_6477 x y
  simp only [aux_eq_lem_8272] at h₁ h₃ h₁' h₃'
  exact ((aux_lem_29149 w (aux_lem_24998 c (c.comap _ h₂) (c.comap _ h₂'))).aux_lem_352 (le_inf h₁ h₁')).aux_lem_400
    (inf_le_inf h₃ h₃')

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) : c.le S T := by
  obtain ⟨κ, _, y, S', T', h₁, h₂, h₃⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := aux_lem_6477 z y
  simp only [aux_eq_lem_8272] at h₁ h₃
  have h := c.trans (c.of_le (aux_le_lem_10633 hw h₁)) (c.trans (c.comap _ h₂) (c.of_le (aux_le_lem_10633 hw h₃)))
  simpa only [aux_eq_lem_2319 hz.of_comp] using c.map (aux_sym_10991 R f) h

theorem Le.elim {s : Set X} (hC : aux_sym_7508 M s C) (hA : aux_sym_7508 M s A) {x : ι → X} (hx : range x ⊆ s) {y : μ → X}
    (hy : Injective y) (aux_sym_3988 : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)} (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (aux_sym_10991 R Sum.inl))) A := by
  obtain ⟨α, _, a, C', ha, rfl⟩ := hC
  obtain ⟨β, _, b, A', hb, rfl⟩ := hA
  obtain ⟨n, w, hw, e⟩ := aux_lem_22614 (((finite_range a).union (finite_range b)).union (finite_range x))
  have hws : range w ⊆ s := e ▸ union_subset (union_subset ha hb) hx
  obtain ⟨fa, rfl⟩ := aux_lem_6728 (x := a) (w := w) (e ▸ subset_union_left.trans subset_union_left)
  obtain ⟨fb, rfl⟩ := aux_lem_6728 (x := b) (w := w) (e ▸ subset_union_right.trans subset_union_left)
  obtain ⟨f, rfl⟩ := aux_lem_6728 (x := x) (w := w) (e ▸ subset_union_right)
  have hwy : Injective (Sum.elim w y) := hw.sumElim hy fun i j h => aux_sym_3988 j (hws ⟨i, h⟩)
  have e₁ : ∀ S : M.Sub (Fin n), pull w S = pull (Sum.elim w y) (S.aux_sym_254 (aux_sym_10991 R Sum.inl)) := fun S =>
    aux_eq_lem_8272 (Sum.elim w y) Sum.inl S
  have e₂ : Sum.elim (w ∘ f) y = Sum.elim w y ∘ Sum.map f id := by rw [Sum.elim_comp_map]; rfl
  rw [e₂] at h
  simp only [aux_eq_lem_8272] at h ⊢
  rw [e₁, e₁, ← aux_eq_lem_2402] at h
  have h' := c.map (aux_sym_10991 R Sum.inl) (h.congr hwy)
  rw [aux_eq_lem_2319 Sum.inl_injective, inf_comm, Sub.eq_of_matrix_lem_378, aux_lem_33130, inf_comm] at h'
  exact aux_lem_29149 w h'

def ev (M : AuxStruct26.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' r ω := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm r]

theorem aux_eq_lem_10329 {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def aux_decl_459 (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R := fun i => Finsupp.single (x i) 1

theorem aux_eq_lem_6340 {α : Type} (x : α → X) (ω : X → M.W) : ev M (aux_decl_459 R x) ω = ω ∘ x := by
  funext i; simp [aux_eq_lem_10329, aux_decl_459]

theorem eq_of_matrix_lem_230 (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (aux_sym_47 (X →₀ R) t v) ω = aux_sym_47 M.W t (ev M v ω) := by
  funext k; simp [aux_eq_lem_10329, aux_sym_9294]

theorem aux_sym_3258 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v + v') ω = ev M v ω + ev M v' ω := by
  funext i; simp [aux_eq_lem_10329]

theorem aux_lem_20678 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v - v') ω = ev M v ω - ev M v' ω := by
  funext i; simp [aux_eq_lem_10329]

theorem aux_eq_lem_10476 {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) : ev M (r • v) ω = r • ev M v ω := by
  funext i; simp [aux_eq_lem_10329]

theorem aux_lem_19101 {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 := by
  funext i; simp [aux_eq_lem_10329]

theorem matrix_lem_41 (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = aux_sym_47 (X →₀ R) V (aux_decl_459 R x) := by
  classical
  obtain ⟨n, x, hx, e⟩ := aux_lem_22614 (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, x, Matrix.of fun i k => v i (x k), funext fun i => Finsupp.ext fun a => ?_⟩
  simp only [aux_sym_9294, aux_decl_459, Matrix.of_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases ha : a ∈ range x
  · obtain ⟨k, rfl⟩ := ha
    simp [hx.eq_iff]
  · have h0 : v i a = 0 := by
      by_contra h
      exact ha (e ▸ mem_iUnion.2 ⟨i, Finsupp.mem_support_iff.2 h⟩)
    have : ∀ k, x k ≠ a := fun k h => ha ⟨k, h⟩
    simp [h0, this]

def aux_sym_60 {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem aux_lem_378 {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} : ω ∈ aux_sym_60 v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem aux_eq_lem_1462 {α : Type} (x : α → X) (S : M.Sub α) : aux_sym_60 (aux_decl_459 R x) S = pull x S :=
  Submodule.ext fun ω => by rw [aux_lem_378, aux_eq_lem_6340, aux_iff_lem_685]

theorem eq_of_matrix_lem_343 (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    aux_sym_60 (aux_sym_47 (X →₀ R) t v) S = aux_sym_60 v (S.aux_sym_254 t) :=
  Submodule.ext fun ω => by rw [aux_lem_378, eq_of_matrix_lem_230, aux_lem_378, Sub.iff_of_matrix_lem]

theorem aux_lem_350 (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (aux_sym_60 v S) (aux_sym_60 v T) := by
  obtain ⟨n, x, V, rfl⟩ := matrix_lem_41 v
  rw [eq_of_matrix_lem_343, eq_of_matrix_lem_343, aux_eq_lem_1462, aux_eq_lem_1462]
  exact aux_lem_29149 x (c.comap V h)

end aux_sym_4249.AuxNs467
