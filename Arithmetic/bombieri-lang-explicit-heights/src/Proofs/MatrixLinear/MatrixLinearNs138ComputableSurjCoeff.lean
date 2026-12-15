module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleExt

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs138
open CoreArithmeticNs170 Function Set
universe u v
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {X : Type v} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem computable_surj_coeff_exists_lem {t : Set X} (ht : t.Finite) : ∃ (n : ℕ) (w : Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, w, hw⟩ := ht.fin_embedding
  exact ⟨n, w, w.injective, hw⟩

theorem factor_zeros_in_closed_ball {α β : Type} {x : α → X} {w : β → X} (h : range x ⊆ range w) : ∃ f : α → β, x = w ∘ f := by
  choose f hf using fun i => h (mem_range_self i)
  exact ⟨f, funext fun i => (hf i).symm⟩

theorem CoreArithmeticStruct82 (x : ι → X) (y : κ → X) :
    ∃ (n : ℕ) (w : Fin n → X) (f : ι → Fin n) (g : κ → Fin n), Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, e⟩ := computable_surj_coeff_exists_lem ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := factor_zeros_in_closed_ball (x := x) (w := w) (e ▸ subset_union_left)
  obtain ⟨g, hg⟩ := factor_zeros_in_closed_ball (x := y) (w := w) (e ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩

theorem matrix_linear_eq_of_inj_lem_10 {f : ι → κ} (hf : Injective f) (S : M.Sub ι) : (S.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R f)).map (IsCoreArithmeticExistsPred526 R f) = S := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.matrix_linear_iff_lem_948.1 h
    exact Sub.matrix_linear_iff_lem_450.1 hx
  · have e : extend f y 0 ∘ f = y := extend_comp hf y 0
    exact Sub.matrix_linear_iff_lem_948.2 ⟨_, Sub.matrix_linear_iff_lem_450.2 (e.symm ▸ h), e⟩

theorem matrix_linear_eq_lem_13992 (f : ι → κ) (T : M.Sub (ι ⊕ μ)) :
    (T.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R (Sum.map f id))).map (IsCoreArithmeticExistsPred526 R Sum.inl) = (T.map (IsCoreArithmeticExistsPred526 R Sum.inl)).tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R f) := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.matrix_linear_iff_lem_948.1 h
    exact Sub.matrix_linear_iff_lem_450.2 (Sub.matrix_linear_iff_lem_948.2 ⟨_, Sub.matrix_linear_iff_lem_450.1 hx, rfl⟩)
  · obtain ⟨x, hx, e⟩ := Sub.matrix_linear_iff_lem_948.1 (Sub.matrix_linear_iff_lem_450.1 h)
    refine Sub.matrix_linear_iff_lem_948.2 ⟨Sum.elim y (x ∘ Sum.inr), Sub.matrix_linear_iff_lem_450.2 ?_, rfl⟩
    convert hx using 1
    funext k
    cases k with
    | inl i => exact (congrFun e i).symm
    | inr j => rfl

theorem submodule_eq_lem_352 (c : M.IsAbsEqPred2) {S T S' T' : M.Sub ι} (h : c.le S T) (h' : c.le S' T') : c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T S', inf_comm T T']
  exact c.inf T h'

def pull {α : Type} (x : α → X) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (LinearMap.funLeft R M.W x)

theorem matrix_linear_mem_lem_850 {α : Type} {x : α → X} {S : M.Sub α} {ω : X → M.W} : ω ∈ pull x S ↔ ω ∘ x ∈ S.1 := Iff.rfl

theorem submodule_eq_lem_244 (z : κ → X) (f : ι → κ) (S : M.Sub ι) : pull (z ∘ f) S = pull z (S.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R f)) :=
  Submodule.ext fun _ => by rw [matrix_linear_mem_lem_850, matrix_linear_mem_lem_850, Sub.matrix_linear_iff_lem_450]; rfl

theorem inj_le_lem_4 (x : ι → X) (S T : M.Sub ι) : pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl

theorem matrix_linear_le_of_inj_lem_4 {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : pull z S ≤ pull z T) : S ≤ T := by
  intro y hy
  have e : extend z y 0 ∘ z = y := extend_comp hz y 0
  have := matrix_linear_mem_lem_850.1 (h (matrix_linear_mem_lem_850.2 (e.symm ▸ hy)))
  rwa [e] at this

def ArtinGaloisNs2186 (M : CoreArithmeticNs170.{u} R) (s : Set X) (A : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S : M.Sub ι), range x ⊆ s ∧ A = pull x S

theorem matrix_linear_subset_lem_8 {s : Set X} {x : ι → X} (h : range x ⊆ s) (S : M.Sub ι) : ArtinGaloisNs2186 M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩

theorem ArtinGaloisNs2186.mono {s t : Set X} {A} (h : ArtinGaloisNs2186 M s A) (hst : s ⊆ t) : ArtinGaloisNs2186 M t A := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := h
  exact matrix_linear_subset_lem_8 (hx.trans hst) S

theorem matrix_linear_eq_lem_3086 (s : Set X) : ArtinGaloisNs2186 M s ⊤ := ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨e, _⟩ => e.elim, rfl⟩

theorem ArtinGaloisNs2186.convex_measure_prop_lem_8 {s : Set X} {A B} (hA : ArtinGaloisNs2186 M s A) (hB : ArtinGaloisNs2186 M s B) : ArtinGaloisNs2186 M s (A ⊓ B) := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ, _, y, T, hy, rfl⟩ := hB
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim x y, S.convex_measure_eq_lem_4092 T, by simp [hx, hy], rfl⟩

theorem matrix_linear_prop_of_submodule_lem_44 {J : Type*} {s : Set X} (G : Finset J) {A : J → Submodule R (X → M.W)}
    (h : ∀ j ∈ G, ArtinGaloisNs2186 M s (A j)) : ArtinGaloisNs2186 M s (G.inf A) :=
  Finset.inf_induction (matrix_linear_eq_lem_3086 s) (fun _ a _ b => a.convex_measure_prop_lem_8 b) h

def Le (c : M.IsAbsEqPred2) (A B : Submodule R (X → M.W)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : ι → X) (S T : M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B

variable {c : M.IsAbsEqPred2} {A B C : Submodule R (X → M.W)}

theorem matrix_linear_le_lem_2198 (x : ι → X) {S T : M.Sub ι} (h : c.le S T) : Le c (pull x S) (pull x T) :=
  ⟨ι, _, x, S, T, le_rfl, h, le_rfl⟩

theorem Le.core_arithmetic_le_lem_80 (h : Le c B C) (hAB : A ≤ B) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, hAB.trans h₁, h₂, h₃⟩

theorem Le.matrix_linear_eq_lem_150 (h : Le c A B) (hBC : B ≤ C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, h₁, h₂, h₃.trans hBC⟩

theorem ArtinGaloisNs2186.matrix_linear_eq_lem_54 {s : Set X} (h : ArtinGaloisNs2186 M s A) : Le c A A := by
  obtain ⟨ι, _, x, S, -, rfl⟩ := h
  exact matrix_linear_le_lem_2198 x (c.of_le le_rfl)

theorem matrix_linear_eq_lem_12196 : Le c A ⊤ := (matrix_linear_eq_lem_3086 univ).matrix_linear_eq_lem_54.core_arithmetic_le_lem_80 le_top

theorem Le.trans (h : Le c A B) (h' : Le c B C) : Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := CoreArithmeticStruct82 x y
  simp only [submodule_eq_lem_244] at h₁ h₃ h₁' h₃'
  have mid := c.of_le (matrix_linear_le_of_inj_lem_4 hw (h₃.trans h₁'))
  exact ⟨_, _, w, _, _, h₁, c.trans (c.comap _ h₂) (c.trans mid (c.comap _ h₂')), h₃'⟩

theorem Le.convex_measure_prop_lem_8 (h : Le c A B) (h' : Le c A C) : Le c A (B ⊓ C) := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, -, rfl, rfl⟩ := CoreArithmeticStruct82 x y
  simp only [submodule_eq_lem_244] at h₁ h₃ h₁' h₃'
  exact ((matrix_linear_le_lem_2198 w (submodule_eq_lem_352 c (c.comap _ h₂) (c.comap _ h₂'))).core_arithmetic_le_lem_80 (le_inf h₁ h₁')).matrix_linear_eq_lem_150
    (inf_le_inf h₃ h₃')

theorem Le.congr {z : ι → X} (hz : Injective z) {S T : M.Sub ι} (h : Le c (pull z S) (pull z T)) : c.le S T := by
  obtain ⟨κ, _, y, S', T', h₁, h₂, h₃⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := CoreArithmeticStruct82 z y
  simp only [submodule_eq_lem_244] at h₁ h₃
  have h := c.trans (c.of_le (matrix_linear_le_of_inj_lem_4 hw h₁)) (c.trans (c.comap _ h₂) (c.of_le (matrix_linear_le_of_inj_lem_4 hw h₃)))
  simpa only [matrix_linear_eq_of_inj_lem_10 hz.of_comp] using c.map (IsCoreArithmeticExistsPred526 R f) h

theorem Le.elim {s : Set X} (hC : ArtinGaloisNs2186 M s C) (hA : ArtinGaloisNs2186 M s A) {x : ι → X} (hx : range x ⊆ s) {y : μ → X}
    (hy : Injective y) (core_arithmetic_eq_lem_9086 : ∀ j, y j ∉ s) {T : M.Sub (ι ⊕ μ)} (h : Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (IsCoreArithmeticExistsPred526 R Sum.inl))) A := by
  obtain ⟨α, _, a, C', ha, rfl⟩ := hC
  obtain ⟨β, _, b, A', hb, rfl⟩ := hA
  obtain ⟨n, w, hw, e⟩ := computable_surj_coeff_exists_lem (((finite_range a).union (finite_range b)).union (finite_range x))
  have hws : range w ⊆ s := e ▸ union_subset (union_subset ha hb) hx
  obtain ⟨fa, rfl⟩ := factor_zeros_in_closed_ball (x := a) (w := w) (e ▸ subset_union_left.trans subset_union_left)
  obtain ⟨fb, rfl⟩ := factor_zeros_in_closed_ball (x := b) (w := w) (e ▸ subset_union_right.trans subset_union_left)
  obtain ⟨f, rfl⟩ := factor_zeros_in_closed_ball (x := x) (w := w) (e ▸ subset_union_right)
  have hwy : Injective (Sum.elim w y) := hw.sumElim hy fun i j h => core_arithmetic_eq_lem_9086 j (hws ⟨i, h⟩)
  have e₁ : ∀ S : M.Sub (Fin n), pull w S = pull (Sum.elim w y) (S.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl)) := fun S =>
    submodule_eq_lem_244 (Sum.elim w y) Sum.inl S
  have e₂ : Sum.elim (w ∘ f) y = Sum.elim w y ∘ Sum.map f id := by rw [Sum.elim_comp_map]; rfl
  rw [e₂] at h
  simp only [submodule_eq_lem_244] at h ⊢
  rw [e₁, e₁, ← inj_le_lem_4] at h
  have h' := c.map (IsCoreArithmeticExistsPred526 R Sum.inl) (h.congr hwy)
  rw [matrix_linear_eq_of_inj_lem_10 Sum.inl_injective, inf_comm, Sub.submodule_matrix_eq_lem_14, matrix_linear_eq_lem_13992, inf_comm] at h'
  exact matrix_linear_le_lem_2198 w h'

def ev (M : CoreArithmeticNs170.{u} R) {α : Type} (v : α → X →₀ R) : (X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' r ω := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm r]

theorem witt_subspace_eq_lem_2214 {α : Type} (v : α → X →₀ R) (ω : X → M.W) (i : α) :
    ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl

def core_arithmetic_prop_of_inj_lem_2 (R : Type) [CommRing R] {α : Type} (x : α → X) : α → X →₀ R := fun i => Finsupp.single (x i) 1

theorem matrix_eq_lem_1180 {α : Type} (x : α → X) (ω : X → M.W) : ev M (core_arithmetic_prop_of_inj_lem_2 R x) ω = ω ∘ x := by
  funext i; simp [witt_subspace_eq_lem_2214, core_arithmetic_prop_of_inj_lem_2]

theorem matrix_linear_eq_of_matrix_lem_382 (t : Matrix κ ι R) (v : ι → X →₀ R) (ω : X → M.W) :
    ev M (arithmeticAction (X →₀ R) t v) ω = arithmeticAction M.W t (ev M v ω) := by
  funext k; simp [witt_subspace_eq_lem_2214, matrix_sum_iff_lem_12]

theorem matrix_linear_eq_lem_3936 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v + v') ω = ev M v ω + ev M v' ω := by
  funext i; simp [witt_subspace_eq_lem_2214]

theorem core_arithmetic_eq_lem_15990 {α : Type} (v v' : α → X →₀ R) (ω : X → M.W) : ev M (v - v') ω = ev M v ω - ev M v' ω := by
  funext i; simp [witt_subspace_eq_lem_2214]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_856 {α : Type} (r : R) (v : α → X →₀ R) (ω : X → M.W) : ev M (r • v) ω = r • ev M v ω := by
  funext i; simp [witt_subspace_eq_lem_2214]

theorem polynomial_rings_iff_lem_318 {α : Type} (ω : X → M.W) : ev M (0 : α → X →₀ R) ω = 0 := by
  funext i; simp [witt_subspace_eq_lem_2214]

theorem matrix_exists_lem_84 (v : ι → X →₀ R) :
    ∃ (n : ℕ) (x : Fin n → X) (V : Matrix ι (Fin n) R), v = arithmeticAction (X →₀ R) V (core_arithmetic_prop_of_inj_lem_2 R x) := by
  classical
  obtain ⟨n, x, hx, e⟩ := computable_surj_coeff_exists_lem (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, x, Matrix.of fun i k => v i (x k), funext fun i => Finsupp.ext fun a => ?_⟩
  simp only [matrix_sum_iff_lem_12, core_arithmetic_prop_of_inj_lem_2, Matrix.of_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases ha : a ∈ range x
  · obtain ⟨k, rfl⟩ := ha
    simp [hx.eq_iff]
  · have h0 : v i a = 0 := by
      by_contra h
      exact ha (e ▸ mem_iUnion.2 ⟨i, Finsupp.mem_support_iff.2 h⟩)
    have : ∀ k, x k ≠ a := fun k h => ha ⟨k, h⟩
    simp [h0, this]

def core_arithmetic_prop_lem_12 {α : Type} (v : α → X →₀ R) (S : M.Sub α) : Submodule R (X → M.W) := S.1.comap (ev M v)

theorem convex_measure_iff_lem_6 {α : Type} {v : α → X →₀ R} {S : M.Sub α} {ω : X → M.W} : ω ∈ core_arithmetic_prop_lem_12 v S ↔ ev M v ω ∈ S.1 := Iff.rfl

theorem submodule_matrix_eq_lem_6 {α : Type} (x : α → X) (S : M.Sub α) : core_arithmetic_prop_lem_12 (core_arithmetic_prop_of_inj_lem_2 R x) S = pull x S :=
  Submodule.ext fun ω => by rw [convex_measure_iff_lem_6, matrix_eq_lem_1180, matrix_linear_mem_lem_850]

theorem matrix_linear_eq_of_matrix_lem_524 (t : Matrix κ ι R) (v : ι → X →₀ R) (S : M.Sub κ) :
    core_arithmetic_prop_lem_12 (arithmeticAction (X →₀ R) t v) S = core_arithmetic_prop_lem_12 v (S.tensorLiouvilleDef_10 t) :=
  Submodule.ext fun ω => by rw [convex_measure_iff_lem_6, matrix_linear_eq_of_matrix_lem_382, convex_measure_iff_lem_6, Sub.matrix_linear_iff_of_matrix_lem]

theorem matrix_linear_eq_lem_142 (v : ι → X →₀ R) {S T : M.Sub ι} (h : c.le S T) : Le c (core_arithmetic_prop_lem_12 v S) (core_arithmetic_prop_lem_12 v T) := by
  obtain ⟨n, x, V, rfl⟩ := matrix_exists_lem_84 v
  rw [matrix_linear_eq_of_matrix_lem_524, matrix_linear_eq_of_matrix_lem_524, submodule_matrix_eq_lem_6, submodule_matrix_eq_lem_6]
  exact matrix_linear_le_lem_2198 x (c.comap V h)

end PlacedTensorLiouville.MatrixLinearNs138
