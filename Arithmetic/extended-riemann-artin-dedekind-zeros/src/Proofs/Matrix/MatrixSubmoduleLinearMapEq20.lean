module

public import Proofs.Measure.MeasureMatrixSubmoduleIff2

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs467
open AuxStruct26 Function Set
universe u v

variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

theorem aux_lem_22614 {t : Set X} (ht : t.Finite) :
    ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, f, hf⟩ := ht.fin_embedding
  exact ⟨n, f, f.injective, hf⟩

theorem aux_lem_6728 {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) :
    ∃ f : α → β, x = w ∘ f := by
  exact ⟨fun a => (h ⟨a, rfl⟩).choose, funext fun a => (h ⟨a, rfl⟩).choose_spec.symm⟩

theorem aux_lem_6477 (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n),
      Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, hr⟩ := aux_lem_22614 ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := aux_lem_6728 (x := x) (w := w) (hr ▸ subset_union_left)
  obtain ⟨g, hg⟩ := aux_lem_6728 (x := y) (w := w) (hr ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem aux_eq_lem_2319 {f : ι → κ} (hf : Injective f) (S : M.Sub ι) :
    (S.aux_sym_254 (aux_sym_10991 R f)).map (aux_sym_10991 R f) = S := by
  ext z
  rw [Sub.aux_iff_lem_1537]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ Sub.aux_iff_lem_777.1 hx,
    fun hz => ⟨extend f z 0, Sub.aux_iff_lem_777.2 (by rwa [extend_comp hf]), extend_comp hf z 0⟩⟩

private theorem aux_lem_15712 {ν : Type} [Fintype ν] (f : ι → κ) {g : μ → ν} (hg : Injective g)
    (T : M.Sub (ι ⊕ μ)) :
    (T.aux_sym_254 (aux_sym_10991 R (Sum.map f g))).map (aux_sym_10991 R Sum.inl) =
      (T.map (aux_sym_10991 R Sum.inl)).aux_sym_254 (aux_sym_10991 R f) := by
  ext y
  simp only [Sub.aux_iff_lem_1537, Sub.aux_iff_lem_777]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨Sum.elim y (extend g (x ∘ Sum.inr) 0), ?_, rfl⟩
    rwa [Sum.elim_comp_map, extend_comp hg, ← hxy, Sum.elim_comp_inl_inr]

theorem aux_lem_33130 (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.aux_sym_254 (aux_sym_10991 R (Sum.map f id))).map (aux_sym_10991 R Sum.inl) =
      (T.map (aux_sym_10991 R Sum.inl)).aux_sym_254 (aux_sym_10991 R f) :=
  aux_lem_15712 f injective_id T

theorem aux_lem_24998 (c : M.aux_decl_141) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') :
    c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T, inf_comm T]
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) :=
  S.1.comap (LinearMap.funLeft R M.W x)

theorem aux_iff_lem_685 {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 :=
  Iff.rfl

theorem aux_eq_lem_8272 (z : κ → X) (f : ι → κ) (S : M.Sub ι) :
    pull (z ∘ f) S = pull z (S.aux_sym_254 (aux_sym_10991 R f)) :=
  Submodule.ext fun ω => (Sub.aux_iff_lem_777 (x := ω ∘ z)).symm

theorem aux_eq_lem_2402 (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

private theorem aux_eq_lem_6263 {α : Type} [Fintype α] (x : α → X) : pull x (⊤ : M.Sub α) = ⊤ :=
  Submodule.comap_top _

theorem aux_le_lem_10633 {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) :
    S ≤ T := by
  rw [Sub.aux_iff_lem_16]
  intro x hx
  have hm := h (x := extend z x 0) (by rwa [aux_iff_lem_685, extend_comp hz])
  rwa [aux_iff_lem_685, extend_comp hz] at hm

def aux_sym_7508 (M : AuxStruct26.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem aux_lem_2805 {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : aux_sym_7508 M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem aux_sym_7508.mono {s t : Set X} {A} (h : aux_sym_7508 M s A) (hst : s ⊆ t) : aux_sym_7508 M t A := by
  obtain ⟨ι', _, x, S, hx, rfl⟩ := h
  exact ⟨ι', inferInstance, x, S, hx.trans hst, rfl⟩

theorem aux_lem_7423 (s : Set X) : aux_sym_7508 M s ⊤ := by
  exact ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨i, _⟩ => i.elim, (aux_eq_lem_6263 _).symm⟩

theorem aux_sym_7508.aux_decl_208 {s : Set X} {A B} (hA : aux_sym_7508 M s A) (hB : aux_sym_7508 M s B) : aux_sym_7508 M s (A ⊓ B) := by
  obtain ⟨ι', _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ', _, y, T, hy, rfl⟩ := hB
  refine ⟨ι' ⊕ κ', inferInstance, Sum.elim x y,
    S.aux_sym_254 (aux_sym_10991 R Sum.inl) ⊓ T.aux_sym_254 (aux_sym_10991 R Sum.inr), Sum.elim_range x y ▸ union_subset hx hy,
    by rw [aux_eq_lem_2402, ← aux_eq_lem_8272, ← aux_eq_lem_8272]; rfl⟩

theorem of_submodule_finset_lem {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, aux_sym_7508 M s (A j)) : aux_sym_7508 M s (G.inf A) := by
  exact Finset.inf_induction (p := aux_sym_7508 M s) (aux_lem_7423 s) (fun _ ha _ hb => ha.aux_decl_208 hb) h

def Le (c : M.aux_decl_141) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.aux_decl_141} {A B C : Submodule R (X → M.W)}

theorem aux_lem_29149 (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, inferInstance, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.aux_lem_352 (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  exact ⟨ι', inferInstance, x, S, T, hAB.trans h1, h2, h3⟩

theorem Le.aux_lem_400 (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  exact ⟨ι', inferInstance, x, S, T, h1, h2, h3.trans hBC⟩

theorem aux_sym_7508.aux_lem_174 {s : Set X} (h : aux_sym_7508 M s A) : Le c A A := by
  obtain ⟨ι', _, x, S, _, rfl⟩ := h
  exact aux_lem_29149 x (c.of_le le_rfl)

theorem aux_lem_28926 : Le c A ⊤ :=
  ⟨Empty, inferInstance, Empty.elim, ⊤, ⊤, by rw [aux_eq_lem_6263]; exact le_top, c.of_le le_rfl, le_top⟩

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, aux_sym_10106⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := aux_lem_6477 x y
  rw [aux_eq_lem_8272] at h1 h3 h4 aux_sym_10106
  refine ⟨Fin n, inferInstance, w, S.aux_sym_254 (aux_sym_10991 R f), T'.aux_sym_254 (aux_sym_10991 R g), h1, ?_, aux_sym_10106⟩
  exact c.trans (c.comap _ h2) (c.trans (c.of_le (aux_le_lem_10633 hw (h3.trans h4))) (c.comap _ h5))

theorem Le.aux_decl_208 (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, aux_sym_10106⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := aux_lem_6477 x y
  rw [aux_eq_lem_8272] at h1 h3 h4 aux_sym_10106
  refine ⟨Fin n, inferInstance, w, S.aux_sym_254 (aux_sym_10991 R f) ⊓ S'.aux_sym_254 (aux_sym_10991 R g),
    T.aux_sym_254 (aux_sym_10991 R f) ⊓ T'.aux_sym_254 (aux_sym_10991 R g), ?_, aux_lem_24998 c (c.comap _ h2) (c.comap _ h5), ?_⟩
  · rw [aux_eq_lem_2402]
    exact le_inf h1 h4
  · rw [aux_eq_lem_2402]
    exact inf_le_inf h3 aux_sym_10106

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) :
    c.le S T := by
  obtain ⟨κ', _, x, S', T', h1, h2, h3⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := aux_lem_6477 z x
  have hf : Injective f := hz.of_comp
  rw [aux_eq_lem_8272, aux_eq_lem_8272] at h1 h3
  simpa only [aux_eq_lem_2319 hf] using c.map (aux_sym_10991 R f) <|
    c.trans (c.of_le (aux_le_lem_10633 hw h1)) (c.trans (c.comap _ h2) (c.of_le (aux_le_lem_10633 hw h3)))

theorem Le.elim {s : Set X} (hC : aux_sym_7508 M s C) (hA : aux_sym_7508 M s A) {x : ι → X} (hx : range x ⊆ s)
    {y : μ → X} (hy : Injective y) (aux_sym_3988 : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)}
    (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (aux_sym_10991 R Sum.inl))) A := by
  obtain ⟨α, _, a, P, ha, rfl⟩ := hC
  obtain ⟨β, _, b, Q, hb, rfl⟩ := hA
  obtain ⟨κ', _, u, S', T', h1, h2, h3⟩ := h
  have tfin := (((((finite_range a).union (finite_range b)).union (finite_range x)).union
    (finite_range u)).union (finite_range y))
  obtain ⟨k, d, hd, hdr⟩ := aux_lem_22614 (tfin.inter_of_left s)
  obtain ⟨m, e, he, aux_sym_3326⟩ := aux_lem_22614 (tfin.sdiff (t := s))
  have hz : Injective (Sum.elim d e) :=
    hd.sumElim he fun i j hij => (aux_sym_3326.le ⟨j, rfl⟩).2 (hij ▸ (hdr.le ⟨i, rfl⟩).2)
  obtain ⟨fa, rfl⟩ := aux_lem_6728 (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) ha)
  obtain ⟨fb, rfl⟩ := aux_lem_6728 (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) hb)
  obtain ⟨fx, rfl⟩ := aux_lem_6728 (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) hx)
  obtain ⟨gy, rfl⟩ := aux_lem_6728 (x := y) (w := e) (by
    rw [aux_sym_3326]
    rintro _ ⟨j, rfl⟩
    exact ⟨subset_union_right ⟨j, rfl⟩, aux_sym_3988 j⟩)
  obtain ⟨hu, rfl⟩ := aux_lem_6728 (x := u) (w := Sum.elim d e) (by
    rw [Sum.elim_range, hdr, aux_sym_3326, inter_union_sdiff]
    exact subset_union_right.trans subset_union_left)
  have hg : Injective gy := hy.of_comp
  rw [← Sum.elim_comp_map] at h1
  have h_step_48525 : pull (Sum.elim d e ∘ (Sum.inl ∘ fa)) P ⊓ pull (Sum.elim d e ∘ Sum.map fx gy) T ≤
      pull (Sum.elim d e ∘ hu) S' := h1
  have h_step_54981 : pull (Sum.elim d e ∘ hu) T' ≤ pull (Sum.elim d e ∘ (Sum.inl ∘ fb)) Q := h3
  rw [aux_eq_lem_8272, aux_eq_lem_8272, aux_eq_lem_8272, ← aux_eq_lem_2402] at h_step_48525
  rw [aux_eq_lem_8272, aux_eq_lem_8272] at h_step_54981
  rw [← aux_eq_lem_16193, ← Sub.aux_eq_lem_255] at h_step_48525 h_step_54981
  have key := c.map (aux_sym_10991 R Sum.inl) (c.trans (c.of_le (aux_le_lem_10633 hz h_step_48525))
    (c.trans (c.comap (aux_sym_10991 R hu) h2) (c.of_le (aux_le_lem_10633 hz h_step_54981))))
  rw [aux_eq_lem_2319 Sum.inl_injective, inf_comm, Sub.eq_of_matrix_lem_378,
    aux_lem_15712 fx hg] at key
  refine ⟨Fin k, inferInstance, d, (T.map (aux_sym_10991 R Sum.inl)).aux_sym_254 (aux_sym_10991 R fx) ⊓ P.aux_sym_254 (aux_sym_10991 R fa),
    Q.aux_sym_254 (aux_sym_10991 R fb), ?_, key, ?_⟩
  · rw [aux_eq_lem_2402, ← aux_eq_lem_8272, ← aux_eq_lem_8272, inf_comm]
  · rw [← aux_eq_lem_8272]

def ev (M : AuxStruct26.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := funext fun i => by simp [Finsupp.linearCombination_apply, Finsupp.sum_add]
  map_smul' r ω := funext fun i => by
    simp [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_smul, mul_comm]

theorem aux_eq_lem_10329 {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def aux_decl_459 (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R :=
  fun i => Finsupp.single (x i) 1

theorem aux_eq_lem_6340 {α : Type} (x : α → X) (ω : X → M.W) : ev M (aux_decl_459 R x) ω = ω ∘ x :=
  funext fun i => by simp [aux_eq_lem_10329, aux_decl_459]

theorem eq_of_matrix_lem_230 (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (aux_sym_47 (X →₀ R) t v) ω = aux_sym_47 M.W t (ev M v ω) :=
  funext fun k => by simp [aux_eq_lem_10329, aux_sym_9294, map_sum, map_smul]

theorem aux_sym_3258 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v + v') ω = ev M v ω + ev M v' ω :=
  funext fun i => by simp [aux_eq_lem_10329]

theorem aux_lem_20678 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v - v') ω = ev M v ω - ev M v' ω :=
  funext fun i => by simp [aux_eq_lem_10329]

theorem aux_eq_lem_10476 {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) :
    ev M (r • v) ω = r • ev M v ω :=
  funext fun i => by simp [aux_eq_lem_10329]

theorem aux_lem_19101 {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 :=
  funext fun i => by simp [aux_eq_lem_10329]

theorem matrix_lem_41 (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = aux_sym_47 (X →₀ R) V (aux_decl_459 R x) := by
  classical
  obtain ⟨n, w, hw, hr⟩ := aux_lem_22614 (t := ⋃ i, ((v i).support : Set X))
    (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, w, Matrix.of fun i j => v i (w j), funext fun i => ?_⟩
  conv_lhs => rw [← (v i).sum_single]
  rw [aux_sym_9294, Finsupp.sum_of_support_subset (v i) (s := Finset.univ.map ⟨w, hw⟩) ?_ _ (by simp),
    Finset.sum_map]
  · simp [aux_decl_459]
  · intro a ha
    have : a ∈ range w := hr ▸ mem_iUnion.2 ⟨i, ha⟩
    simpa using this

def aux_sym_60 {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem aux_lem_378 {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} :
    ω ∈ aux_sym_60 v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem aux_eq_lem_1462 {α : Type} (x : α → X) (S : M.Sub α) : aux_sym_60 (aux_decl_459 R x) S = pull x S :=
  Submodule.ext fun ω => by rw [aux_lem_378, aux_iff_lem_685, aux_eq_lem_6340]

theorem eq_of_matrix_lem_343 (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    aux_sym_60 (aux_sym_47 (X →₀ R) t v) S = aux_sym_60 v (S.aux_sym_254 t) :=
  Submodule.ext fun ω => by rw [aux_lem_378, aux_lem_378, eq_of_matrix_lem_230, Sub.iff_of_matrix_lem]

theorem aux_lem_350 (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (aux_sym_60 v S) (aux_sym_60 v T) := by
  obtain ⟨n, x, V, rfl⟩ := matrix_lem_41 v
  rw [eq_of_matrix_lem_343, eq_of_matrix_lem_343, aux_eq_lem_1462, aux_eq_lem_1462]
  exact aux_lem_29149 x (c.comap V h)

end aux_sym_4249.AuxNs467
