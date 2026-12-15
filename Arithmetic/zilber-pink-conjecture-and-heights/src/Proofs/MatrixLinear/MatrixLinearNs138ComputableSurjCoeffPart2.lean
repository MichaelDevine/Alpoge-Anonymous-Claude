module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExtPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs138
open CoreArithmeticNs170 Function Set
universe u v

variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ]

theorem computable_surj_coeff_exists_lem {t : Set X} (ht : t.Finite) :
    ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, f, hf⟩ := ht.fin_embedding
  exact ⟨n, f, f.injective, hf⟩

theorem factor_zeros_in_closed_ball {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) :
    ∃ f : α → β, x = w ∘ f := by
  exact ⟨fun a => (h ⟨a, rfl⟩).choose, funext fun a => (h ⟨a, rfl⟩).choose_spec.symm⟩

theorem CoreArithmeticStruct82 (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n),
      Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, hr⟩ := computable_surj_coeff_exists_lem ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := factor_zeros_in_closed_ball (x := x) (w := w) (hr ▸ subset_union_left)
  obtain ⟨g, hg⟩ := factor_zeros_in_closed_ball (x := y) (w := w) (hr ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem matrix_linear_eq_of_inj_lem_10 {f : ι → κ} (hf : Injective f) (S : M.Sub ι) :
    (S.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R f)).map (IsCoreArithmeticExistsPred526 R f) = S := by
  ext z
  rw [Sub.matrix_linear_iff_lem_948]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ Sub.matrix_linear_iff_lem_450.1 hx,
    fun hz => ⟨extend f z 0, Sub.matrix_linear_iff_lem_450.2 (by rwa [extend_comp hf]), extend_comp hf z 0⟩⟩

private theorem matrix_linear_eq_of_inj_lem_34 {ν : Type} [Fintype ν] (f : ι → κ) {g : μ → ν} (hg : Injective g)
    (T : M.Sub (ι ⊕ μ)) :
    (T.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Sum.map f g))).map (IsCoreArithmeticExistsPred526 R Sum.inl) =
      (T.map (IsCoreArithmeticExistsPred526 R Sum.inl)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R f) := by
  ext y
  simp only [Sub.matrix_linear_iff_lem_948, Sub.matrix_linear_iff_lem_450]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩
  · rintro ⟨x, hx, hxy⟩
    refine ⟨Sum.elim y (extend g (x ∘ Sum.inr) 0), ?_, rfl⟩
    rwa [Sum.elim_comp_map, extend_comp hg, ← hxy, Sum.elim_comp_inl_inr]

theorem matrix_linear_eq_lem_13992 (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Sum.map f id))).map (IsCoreArithmeticExistsPred526 R Sum.inl) =
      (T.map (IsCoreArithmeticExistsPred526 R Sum.inl)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R f) :=
  matrix_linear_eq_of_inj_lem_34 f injective_id T

theorem submodule_eq_lem_352 (c : M.IsAbsEqPred2) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') :
    c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T, inf_comm T]
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) :=
  S.1.comap (LinearMap.funLeft R M.W x)

theorem matrix_linear_mem_lem_850 {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 :=
  Iff.rfl

theorem submodule_eq_lem_244 (z : κ → X) (f : ι → κ) (S : M.Sub ι) :
    pull (z ∘ f) S = pull z (S.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R f)) :=
  Submodule.ext fun ω => (Sub.matrix_linear_iff_lem_450 (x := ω ∘ z)).symm

theorem inj_le_lem_4 (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

private theorem submodule_inj_le_lem {α : Type} [Fintype α] (x : α → X) : pull x (⊤ : M.Sub α) = ⊤ :=
  Submodule.comap_top _

theorem matrix_linear_le_of_inj_lem_4 {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) :
    S ≤ T := by
  rw [Sub.convex_measure_iff_lem]
  intro x hx
  have hm := h (x := extend z x 0) (by rwa [matrix_linear_mem_lem_850, extend_comp hz])
  rwa [matrix_linear_mem_lem_850, extend_comp hz] at hm

def ArtinGaloisNs2186 (M : CoreArithmeticNs170.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem matrix_linear_subset_lem_8 {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : ArtinGaloisNs2186 M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem ArtinGaloisNs2186.mono {s t : Set X} {A} (h : ArtinGaloisNs2186 M s A) (hst : s ⊆ t) : ArtinGaloisNs2186 M t A := by
  obtain ⟨ι', _, x, S, hx, rfl⟩ := h
  exact ⟨ι', inferInstance, x, S, hx.trans hst, rfl⟩

theorem matrix_linear_eq_lem_3086 (s : Set X) : ArtinGaloisNs2186 M s ⊤ := by
  exact ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨i, _⟩ => i.elim, (submodule_inj_le_lem _).symm⟩

theorem ArtinGaloisNs2186.convex_measure_prop_lem_8 {s : Set X} {A B} (hA : ArtinGaloisNs2186 M s A) (hB : ArtinGaloisNs2186 M s B) : ArtinGaloisNs2186 M s (A ⊓ B) := by
  obtain ⟨ι', _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ', _, y, T, hy, rfl⟩ := hB
  refine ⟨ι' ⊕ κ', inferInstance, Sum.elim x y,
    S.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl) ⊓ T.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inr), Sum.elim_range x y ▸ union_subset hx hy,
    by rw [inj_le_lem_4, ← submodule_eq_lem_244, ← submodule_eq_lem_244]; rfl⟩

theorem matrix_linear_prop_of_submodule_lem_44 {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, ArtinGaloisNs2186 M s (A j)) : ArtinGaloisNs2186 M s (G.inf A) := by
  exact Finset.inf_induction (p := ArtinGaloisNs2186 M s) (matrix_linear_eq_lem_3086 s) (fun _ ha _ hb => ha.convex_measure_prop_lem_8 hb) h

def Le (c : M.IsAbsEqPred2) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.IsAbsEqPred2} {A B C : Submodule R (X → M.W)}

theorem matrix_linear_le_lem_2198 (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, inferInstance, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.core_arithmetic_le_lem_80 (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  exact ⟨ι', inferInstance, x, S, T, hAB.trans h1, h2, h3⟩

theorem Le.matrix_linear_eq_lem_150 (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  exact ⟨ι', inferInstance, x, S, T, h1, h2, h3.trans hBC⟩

theorem ArtinGaloisNs2186.matrix_linear_eq_lem_54 {s : Set X} (h : ArtinGaloisNs2186 M s A) : Le c A A := by
  obtain ⟨ι', _, x, S, _, rfl⟩ := h
  exact matrix_linear_le_lem_2198 x (c.of_le le_rfl)

theorem matrix_linear_eq_lem_12196 : Le c A ⊤ :=
  ⟨Empty, inferInstance, Empty.elim, ⊤, ⊤, by rw [submodule_inj_le_lem]; exact le_top, c.of_le le_rfl, le_top⟩

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, core_arithmetic_eq_lem_23628⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := CoreArithmeticStruct82 x y
  rw [submodule_eq_lem_244] at h1 h3 h4 core_arithmetic_eq_lem_23628
  refine ⟨Fin n, inferInstance, w, S.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R f), T'.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R g), h1, ?_, core_arithmetic_eq_lem_23628⟩
  exact c.trans (c.comap _ h2) (c.trans (c.of_le (matrix_linear_le_of_inj_lem_4 hw (h3.trans h4))) (c.comap _ h5))

theorem Le.convex_measure_prop_lem_8 (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι', _, x, S, T, h1, h2, h3⟩ := h
  obtain ⟨κ', _, y, S', T', h4, h5, core_arithmetic_eq_lem_23628⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := CoreArithmeticStruct82 x y
  rw [submodule_eq_lem_244] at h1 h3 h4 core_arithmetic_eq_lem_23628
  refine ⟨Fin n, inferInstance, w, S.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R f) ⊓ S'.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R g),
    T.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R f) ⊓ T'.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R g), ?_, submodule_eq_lem_352 c (c.comap _ h2) (c.comap _ h5), ?_⟩
  · rw [inj_le_lem_4]
    exact le_inf h1 h4
  · rw [inj_le_lem_4]
    exact inf_le_inf h3 core_arithmetic_eq_lem_23628

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) :
    c.le S T := by
  obtain ⟨κ', _, x, S', T', h1, h2, h3⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := CoreArithmeticStruct82 z x
  have hf : Injective f := hz.of_comp
  rw [submodule_eq_lem_244, submodule_eq_lem_244] at h1 h3
  simpa only [matrix_linear_eq_of_inj_lem_10 hf] using c.map (IsCoreArithmeticExistsPred526 R f) <|
    c.trans (c.of_le (matrix_linear_le_of_inj_lem_4 hw h1)) (c.trans (c.comap _ h2) (c.of_le (matrix_linear_le_of_inj_lem_4 hw h3)))

theorem Le.elim {s : Set X} (hC : ArtinGaloisNs2186 M s C) (hA : ArtinGaloisNs2186 M s A) {x : ι → X} (hx : range x ⊆ s)
    {y : μ → X} (hy : Injective y) (core_arithmetic_eq_lem_9086 : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)}
    (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (IsCoreArithmeticExistsPred526 R Sum.inl))) A := by
  obtain ⟨α, _, a, P, ha, rfl⟩ := hC
  obtain ⟨β, _, b, Q, hb, rfl⟩ := hA
  obtain ⟨κ', _, u, S', T', h1, h2, h3⟩ := h
  have tfin := (((((finite_range a).union (finite_range b)).union (finite_range x)).union
    (finite_range u)).union (finite_range y))
  obtain ⟨k, d, hd, hdr⟩ := computable_surj_coeff_exists_lem (tfin.inter_of_left s)
  obtain ⟨m, e, he, matrix_linear_eq_lem_4016⟩ := computable_surj_coeff_exists_lem (tfin.sdiff (t := s))
  have hz : Injective (Sum.elim d e) :=
    hd.sumElim he fun i j hij => (matrix_linear_eq_lem_4016.le ⟨j, rfl⟩).2 (hij ▸ (hdr.le ⟨i, rfl⟩).2)
  obtain ⟨fa, rfl⟩ := factor_zeros_in_closed_ball (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) ha)
  obtain ⟨fb, rfl⟩ := factor_zeros_in_closed_ball (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) hb)
  obtain ⟨fx, rfl⟩ := factor_zeros_in_closed_ball (w := d) (hdr ▸ subset_inter (fun _ h => by simp_all) hx)
  obtain ⟨gy, rfl⟩ := factor_zeros_in_closed_ball (x := y) (w := e) (by
    rw [matrix_linear_eq_lem_4016]
    rintro _ ⟨j, rfl⟩
    exact ⟨subset_union_right ⟨j, rfl⟩, core_arithmetic_eq_lem_9086 j⟩)
  obtain ⟨hu, rfl⟩ := factor_zeros_in_closed_ball (x := u) (w := Sum.elim d e) (by
    rw [Sum.elim_range, hdr, matrix_linear_eq_lem_4016, inter_union_sdiff]
    exact subset_union_right.trans subset_union_left)
  have hg : Injective gy := hy.of_comp
  rw [← Sum.elim_comp_map] at h1
  have h_eq_hyp_8490 : pull (Sum.elim d e ∘ (Sum.inl ∘ fa)) P ⊓ pull (Sum.elim d e ∘ Sum.map fx gy) T ≤
      pull (Sum.elim d e ∘ hu) S' := h1
  have h_eq_hyp_9622 : pull (Sum.elim d e ∘ hu) T' ≤ pull (Sum.elim d e ∘ (Sum.inl ∘ fb)) Q := h3
  rw [submodule_eq_lem_244, submodule_eq_lem_244, submodule_eq_lem_244, ← inj_le_lem_4] at h_eq_hyp_8490
  rw [submodule_eq_lem_244, submodule_eq_lem_244] at h_eq_hyp_9622
  rw [← matrix_eq_lem_2946, ← Sub.submodule_matrix_abs_lt_lem] at h_eq_hyp_8490 h_eq_hyp_9622
  have key := c.map (IsCoreArithmeticExistsPred526 R Sum.inl) (c.trans (c.of_le (matrix_linear_le_of_inj_lem_4 hz h_eq_hyp_8490))
    (c.trans (c.comap (IsCoreArithmeticExistsPred526 R hu) h2) (c.of_le (matrix_linear_le_of_inj_lem_4 hz h_eq_hyp_9622))))
  rw [matrix_linear_eq_of_inj_lem_10 Sum.inl_injective, inf_comm, Sub.submodule_matrix_eq_lem_14,
    matrix_linear_eq_of_inj_lem_34 fx hg] at key
  refine ⟨Fin k, inferInstance, d, (T.map (IsCoreArithmeticExistsPred526 R Sum.inl)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fx) ⊓ P.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fa),
    Q.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R fb), ?_, key, ?_⟩
  · rw [inj_le_lem_4, ← submodule_eq_lem_244, ← submodule_eq_lem_244, inf_comm]
  · rw [← submodule_eq_lem_244]

def ev (M : CoreArithmeticNs170.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := funext fun i => by simp [Finsupp.linearCombination_apply, Finsupp.sum_add]
  map_smul' r ω := funext fun i => by
    simp [Finsupp.linearCombination_apply, Finsupp.smul_sum, smul_smul, mul_comm]

theorem witt_subspace_eq_lem_2214 {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def core_arithmetic_prop_of_inj_lem_2 (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R :=
  fun i => Finsupp.single (x i) 1

theorem matrix_eq_lem_1180 {α : Type} (x : α → X) (ω : X → M.W) : ev M (core_arithmetic_prop_of_inj_lem_2 R x) ω = ω ∘ x :=
  funext fun i => by simp [witt_subspace_eq_lem_2214, core_arithmetic_prop_of_inj_lem_2]

theorem matrix_linear_eq_of_matrix_lem_382 (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (arithmeticAction (X →₀ R) t v) ω = arithmeticAction M.W t (ev M v ω) :=
  funext fun k => by simp [witt_subspace_eq_lem_2214, matrix_sum_iff_lem_12, map_sum, map_smul]

theorem matrix_linear_eq_lem_3936 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v + v') ω = ev M v ω + ev M v' ω :=
  funext fun i => by simp [witt_subspace_eq_lem_2214]

theorem core_arithmetic_eq_lem_15990 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) :
    ev M (v - v') ω = ev M v ω - ev M v' ω :=
  funext fun i => by simp [witt_subspace_eq_lem_2214]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_856 {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) :
    ev M (r • v) ω = r • ev M v ω :=
  funext fun i => by simp [witt_subspace_eq_lem_2214]

theorem polynomial_rings_iff_lem_318 {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 :=
  funext fun i => by simp [witt_subspace_eq_lem_2214]

theorem matrix_exists_lem_84 (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = arithmeticAction (X →₀ R) V (core_arithmetic_prop_of_inj_lem_2 R x) := by
  classical
  obtain ⟨n, w, hw, hr⟩ := computable_surj_coeff_exists_lem (t := ⋃ i, ((v i).support : Set X))
    (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, w, Matrix.of fun i j => v i (w j), funext fun i => ?_⟩
  conv_lhs => rw [← (v i).sum_single]
  rw [matrix_sum_iff_lem_12, Finsupp.sum_of_support_subset (v i) (s := Finset.univ.map ⟨w, hw⟩) ?_ _ (by simp),
    Finset.sum_map]
  · simp [core_arithmetic_prop_of_inj_lem_2]
  · intro a ha
    have : a ∈ range w := hr ▸ mem_iUnion.2 ⟨i, ha⟩
    simpa using this

def core_arithmetic_prop_lem_12 {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem convex_measure_iff_lem_6 {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} :
    ω ∈ core_arithmetic_prop_lem_12 v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem submodule_matrix_eq_lem_6 {α : Type} (x : α → X) (S : M.Sub α) : core_arithmetic_prop_lem_12 (core_arithmetic_prop_of_inj_lem_2 R x) S = pull x S :=
  Submodule.ext fun ω => by rw [convex_measure_iff_lem_6, matrix_linear_mem_lem_850, matrix_eq_lem_1180]

theorem matrix_linear_eq_of_matrix_lem_524 (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    core_arithmetic_prop_lem_12 (arithmeticAction (X →₀ R) t v) S = core_arithmetic_prop_lem_12 v (S.tensorLiouvilleDef_10 t) :=
  Submodule.ext fun ω => by rw [convex_measure_iff_lem_6, convex_measure_iff_lem_6, matrix_linear_eq_of_matrix_lem_382, Sub.matrix_linear_iff_of_matrix_lem]

theorem matrix_linear_eq_lem_142 (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (core_arithmetic_prop_lem_12 v S) (core_arithmetic_prop_lem_12 v T) := by
  obtain ⟨n, x, V, rfl⟩ := matrix_exists_lem_84 v
  rw [matrix_linear_eq_of_matrix_lem_524, matrix_linear_eq_of_matrix_lem_524, submodule_matrix_eq_lem_6, submodule_matrix_eq_lem_6]
  exact matrix_linear_le_lem_2198 x (c.comap V h)

end PlacedTensorLiouville.MatrixLinearNs138
