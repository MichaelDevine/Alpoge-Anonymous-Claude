import Proofs.NumberField.NumberFieldMvpolyMatrix118
import Proofs.Matrix.MatrixSubmonoidPrimeEq
import Proofs.Matrix.MatrixSubmoduleLinearMapMem
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section span
variable {K : Type} [Field K] [CharZero K] [Algebra ℚ K] {m n k : Type}
abbrev aux_sym_3549 (K : Type) [Field K] (A : Matrix m n ℚ) : Matrix m n K := A.map (Rat.cast : ℚ → K)
omit [CharZero K] in
theorem aux_lem_127 (l : K →ₗ[ℚ] ℚ) (q : ℚ) (y : K) : l ((q : K) * y) = q * l y := by
  rw [← eq_ratCast (algebraMap ℚ K) q, ← Algebra.smul_def, map_smul, smul_eq_mul]
omit [CharZero K] in
theorem eq_of_linear_map_lem_84 [Fintype n] (l : K →ₗ[ℚ] ℚ) (A : Matrix m n ℚ) (Y : Matrix n k K) : (aux_sym_3549 K A * Y).map l = A * Y.map l := by
  ext i j; simp only [map_apply, Matrix.mul_apply, map_sum, aux_lem_127]
omit [CharZero K] in
theorem eq_of_linear_map_lem_82 [Fintype n] (l : K →ₗ[ℚ] ℚ) (Y : Matrix m n K) (A : Matrix n k ℚ) : (Y * aux_sym_3549 K A).map l = Y.map l * A := by
  ext i j; simp only [map_apply, Matrix.mul_apply, map_sum, mul_comm (Y _ _), aux_lem_127, mul_comm (A _ _)]
omit [CharZero K] in
theorem eq_of_matrix_linear_map_lem_15 (l : K →ₗ[ℚ] ℚ) (Y Z : Matrix m n K) : (Y - Z).map l = Y.map l - Z.map l := by ext; simp
omit [CharZero K] in
theorem aux_sym_4899 (l : K →ₗ[ℚ] ℚ) (Y Z : Matrix m n K) : (Y + Z).map l = Y.map l + Z.map l := by ext; simp
omit [CharZero K] in
theorem eq_of_matrix_linear_map_lem_4 (l : K →ₗ[ℚ] ℚ) (c : K) (A : Matrix m n ℚ) : (c • aux_sym_3549 K A).map l = l c • A := by
  ext i j; simp only [map_apply, Matrix.smul_apply, smul_eq_mul, mul_comm c, aux_lem_127, mul_comm (l c)]
omit [Algebra ℚ K] in
theorem aux_sym_9370 [Fintype n] (A : Matrix m n ℚ) (B : Matrix n k ℚ) : aux_sym_3549 K (A * B) = aux_sym_3549 K A * aux_sym_3549 K B :=
  Matrix.map_mul (f := Rat.castHom K)
omit [Algebra ℚ K] in
theorem eq_of_matrix_lem_234 (A B : Matrix m n ℚ) : aux_sym_3549 K (A - B) = aux_sym_3549 K A - aux_sym_3549 K B := by ext; simp
omit [Algebra ℚ K] in
theorem eq_of_matrix_lem_646 (A B : Matrix m n ℚ) : aux_sym_3549 K (A + B) = aux_sym_3549 K A + aux_sym_3549 K B := by ext; simp
omit [Algebra ℚ K] in
theorem eq_of_matrix_lem_400 (c : ℚ) (A : Matrix m n ℚ) : aux_sym_3549 K (c • A) = (c : K) • aux_sym_3549 K A := by ext; simp
omit [Algebra ℚ K] in
theorem aux_lem_11776 {A B : Matrix m n ℚ} (h : aux_sym_3549 K A = aux_sym_3549 K B) : A = B := by
  ext i j; exact Rat.cast_injective (α := K) (congrFun (congrFun h i) j)
omit [CharZero K] [Algebra ℚ K] in
theorem matrix_eq_zero_lem_22 : aux_sym_3549 K (0 : Matrix m n ℚ) = 0 := by ext; simp
omit [CharZero K] [Algebra ℚ K] in
theorem matrix_eq_lem_314 [DecidableEq n] : aux_sym_3549 K (1 : Matrix n n ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
omit [CharZero K] [Algebra ℚ K] in
theorem aux_eq_lem_13394 (G : ℕ) : aux_sym_3549 K (J (Fin G) ℚ) = J (Fin G) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite (Rat.cast : ℚ → K)]
omit [CharZero K] [Algebra ℚ K] in
theorem aux_eq_lem_8148 {G : ℕ} (γ : aux_sym_5458 G) : aux_sym_3549 K (aux_sym_2041 ℚ γ) = aux_sym_2041 K γ := by ext; simp [aux_sym_2041]
omit [CharZero K] [Algebra ℚ K] in
theorem aux_sym_8489 {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : A ∈ U) : aux_sym_3549 K A ∈ aux_sym_9204 K U :=
  Submodule.subset_span ⟨A, h, rfl⟩
omit [CharZero K] [Algebra ℚ K] in
theorem mem_of_matrix_submodule_lem_21 {W : Type} [AddCommGroup W] [Module K W] {U : Submodule ℚ (Matrix m n ℚ)} (f : Matrix m n K →ₗ[K] W)
    (V : Submodule K W) (h : ∀ A ∈ U, f (aux_sym_3549 K A) ∈ V) : ∀ Y ∈ aux_sym_9204 K U, f Y ∈ V := fun _ hy =>
  (Submodule.span_le (p := V.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
omit [CharZero K] in
theorem linear_map_iff_of_matrix_submodule_lem [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n K} :
    Y ∈ aux_sym_9204 K U ↔ ∀ l : K →ₗ[ℚ] ℚ, Y.map l ∈ U := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      intro l
      have := eq_of_matrix_linear_map_lem_4 l 1 A
      rw [one_smul] at this
      exact this ▸ U.smul_mem _ hA
    | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact zero_mem _
    | add x y _ _ hx hy => intro l; rw [aux_sym_4899]; exact add_mem (hx l) (hy l)
    | smul a x _ hx => exact fun l => hx (l ∘ₗ LinearMap.mulLeft ℚ a)
  · let b := Module.Basis.ofVectorSpace ℚ K
    have e : Y = ∑ i ∈ Finset.univ.biUnion fun p : m × n => (b.repr (Y p.1 p.2)).support,
        b i • aux_sym_3549 K (Y.map (b.coord i)) := by
      ext a c
      conv_lhs => rw [← b.linearCombination_repr (Y a c), Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
          (fun p : m × n => (b.repr (Y p.1 p.2)).support) (Finset.mem_univ (a, c))) _ (by simp)]
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, eq_ratCast, mul_comm]; rfl
    rw [e]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (aux_sym_8489 (h _))
theorem linear_map_eq_lem_28 (K : Type) [Field K] [Algebra ℚ K] : ∃ l : K →ₗ[ℚ] ℚ, l 1 = 1 := by
  obtain ⟨l, hl⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  exact ⟨l, by simpa using LinearMap.congr_fun hl 1⟩
omit [CharZero K] in
theorem mem_of_matrix_submodule_lem_8 [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {A : Matrix m n ℚ} (h : aux_sym_3549 K A ∈ aux_sym_9204 K U) :
    A ∈ U := by
  obtain ⟨l, hl⟩ := linear_map_eq_lem_28 K
  have e := eq_of_matrix_linear_map_lem_4 l 1 A
  rw [one_smul, hl, one_smul] at e
  exact e ▸ linear_map_iff_of_matrix_submodule_lem.1 h l
omit [Algebra ℚ K] in
theorem mem_of_matrix_submodule_lem_16 [Fintype n] [DecidableEq n] {U V W : Submodule ℚ (Matrix n n ℚ)}
    (h : ∀ A ∈ U, ∀ B ∈ V, A * B - B * A ∈ W) : ∀ Y ∈ aux_sym_9204 K U, ∀ Z ∈ aux_sym_9204 K V, Y * Z - Z * Y ∈ aux_sym_9204 K W := fun Y hY Z aux_sym_5944 =>
  mem_of_matrix_submodule_lem_21 (LinearMap.mulRight K Z - LinearMap.mulLeft K Z) _ (fun A hA =>
    mem_of_matrix_submodule_lem_21 (LinearMap.mulLeft K (aux_sym_3549 K A) - LinearMap.mulRight K (aux_sym_3549 K A)) _ (fun B hB => by
      have := aux_sym_8489 (K := K) (h A hA B hB)
      rwa [eq_of_matrix_lem_234, aux_sym_9370, aux_sym_9370] at this) Z aux_sym_5944) Y hY
omit [CharZero K] in
theorem eq_of_linear_map_lem_44 {G : ℕ} (l : K →ₗ[ℚ] ℚ) (γ : aux_sym_5458 G) (Y : AuxNs196 G K) : (auxDef_13176 K γ Y).map l = auxDef_13176 ℚ γ (Y.map l) := by
  rw [auxDef_13176, ← aux_eq_lem_8148 (K := K) γ, ← aux_eq_lem_8148 (K := K) γ⁻¹, eq_of_linear_map_lem_82, eq_of_linear_map_lem_84]; rfl
omit [Algebra ℚ K] in
theorem aux_eq_lem_13567 {G : ℕ} (γ : aux_sym_5458 G) (A : AuxNs196 G ℚ) : aux_sym_3549 K (auxDef_13176 ℚ γ A) = auxDef_13176 K γ (aux_sym_3549 K A) := by
  rw [auxDef_13176, aux_sym_9370, aux_sym_9370, aux_eq_lem_8148, aux_eq_lem_8148]; rfl
end span
theorem complex_of_matrix_lem_11 {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℝ} :
    aux_sym_267 Y ∈ aux_sym_9204 ℂ U ↔ Y ∈ aux_sym_9204 ℝ U := by
  simp only [linear_map_iff_of_matrix_submodule_lem]
  exact ⟨fun h l => h (l ∘ₗ reLm.restrictScalars ℚ), fun h l => h (l ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)⟩

def aux_decl_596 {G : ℕ} (P : AuxNs196 G ℚ → Prop) (h0 : P 0) (ha : ∀ a b, P a → P b → P (a + b)) (hs : ∀ (c : ℚ) a, P a → P (c • a))
    (hb : ∀ a b, P a → P b → P (a * b - b * a)) : Lie G where
  carrier := {a | P a}
  zero_mem' := h0
  add_mem' := ha _ _
  smul_mem' := hs
  lie_mem' := hb _ _
theorem aux_sym_10238 {G : ℕ} {𝔩 : Lie G} {a b : AuxNs196 G ℚ} (h : a ∈ 𝔩) (k : b ∈ 𝔩) : a * b - b * a ∈ 𝔩 := 𝔩.lie_mem h k
theorem aux_iff_lem_2036 {G : ℕ} {𝔩 : Lie G} {a : AuxNs196 G ℚ} : a ∈ 𝔩.normalizer ↔ ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔩 :=
  LieSubalgebra.mem_normalizer_iff _ _
def aux_sym_212 {G : ℕ} (A : AuxNs196 G ℚ) (𝔪 : Lie G) : Lie G := aux_decl_596 (fun y => y ∈ 𝔪 ∧ A * y - y * A ∈ 𝔪) (by simp)
  (fun a b h k => ⟨add_mem h.1 k.1, by convert add_mem h.2 k.2 using 1; noncomm_ring⟩)
  (fun c a h => ⟨𝔪.smul_mem c h.1, by convert 𝔪.smul_mem c h.2 using 1; simp [smul_sub]⟩)
  fun a b h k => ⟨aux_sym_10238 h.1 k.1, by convert add_mem (aux_sym_10238 h.2 k.1) (aux_sym_10238 h.1 k.2) using 1; noncomm_ring⟩
theorem aux_lem_4229 {K : Type} [Field K] [Algebra ℚ K] {G : ℕ} {A : AuxNs196 G ℚ} {𝔪 : Lie G} {Y : AuxNs196 G K}
    (h : Y ∈ aux_sym_9204 K 𝔪.toSubmodule) (k : aux_sym_3549 K A * Y - Y * aux_sym_3549 K A ∈ aux_sym_9204 K 𝔪.toSubmodule) : Y ∈ aux_sym_9204 K (aux_sym_212 A 𝔪).toSubmodule :=
  linear_map_iff_of_matrix_submodule_lem.2 fun l => ⟨linear_map_iff_of_matrix_submodule_lem.1 h l, by
    have := linear_map_iff_of_matrix_submodule_lem.1 k l
    rwa [eq_of_matrix_linear_map_lem_15, eq_of_linear_map_lem_84, eq_of_linear_map_lem_82] at this⟩
section
variable {R : Type} [CommRing R] {G : ℕ}
theorem aux_eq_lem_16632 (γ : aux_sym_5458 G) (x y : AuxNs196 G R) : auxDef_13176 R γ (x + y) = auxDef_13176 R γ x + auxDef_13176 R γ y := by
  simp only [auxDef_13176]; noncomm_ring
theorem aux_eq_lem_1680 (γ : aux_sym_5458 G) (c : R) (x : AuxNs196 G R) : auxDef_13176 R γ (c • x) = c • auxDef_13176 R γ x := by simp [auxDef_13176]
theorem aux_eq_zero_lem_2173 (γ : aux_sym_5458 G) : auxDef_13176 R γ (0 : AuxNs196 G R) = 0 := by simp [auxDef_13176]
theorem aux_eq_lem_1212 (γ : aux_sym_5458 G) (x y : AuxNs196 G R) :
    auxDef_13176 R γ (x * y - y * x) = auxDef_13176 R γ x * auxDef_13176 R γ y - auxDef_13176 R γ y * auxDef_13176 R γ x := by rw [aux_eq_lem_9542, aux_eq_lem_8543, aux_eq_lem_8543]
theorem aux_lem_28626 {x y : AuxNs196 G R} (h : aux_sym_2941 x) (k : aux_sym_2941 y) : aux_sym_2941 (x + y) := by
  simp only [aux_sym_2941, transpose_add] at h k ⊢
  linear_combination (norm := noncomm_ring) h + k
theorem aux_lem_27820 (c : R) {x : AuxNs196 G R} (h : aux_sym_2941 x) : aux_sym_2941 (c • x) := by
  simp only [aux_sym_2941, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add] at h ⊢
  rw [h, smul_zero]
theorem aux_lem_26010 : aux_sym_2941 (0 : AuxNs196 G R) := by simp [aux_sym_2941]
end
def auxDef_9545 {G : ℕ} {ι : Type} (σ : ι → aux_sym_5458 G) (𝔩 : Lie G) : Lie G := aux_decl_596 (fun A => ∀ i, auxDef_13176 ℚ (σ i) A ∈ 𝔩)
  (fun i => by rw [aux_eq_zero_lem_2173]; exact zero_mem _) (fun a b h k i => by rw [aux_eq_lem_16632]; exact add_mem (h i) (k i))
  (fun c a h i => by rw [aux_eq_lem_1680]; exact 𝔩.smul_mem c (h i)) fun a b h k i => by rw [aux_eq_lem_1212]; exact aux_sym_10238 (h i) (k i)
theorem aux_lem_8405 {G : ℕ} {α : aux_sym_5458 G} {𝔩 h_step_24355 : Lie G} (h : ∀ A, A ∈ 𝔩 ↔ auxDef_13176 ℚ α A ∈ h_step_24355) : aux_sym_9078.aux_sym_8668 (aux_sym_345 α.1) 𝔩 h_step_24355 := fun A => by
  rw [h A, show (aux_sym_345 α.1)⁻¹ = aux_sym_2041 ℚ α⁻¹ from aux_eq_lem_2959 α]; rfl
theorem aux_exists_lem_379 {G : ℕ} (α : aux_sym_5458 G) (𝔩 : Lie G) : ∃ h_step_24355, aux_sym_9078.aux_sym_8668 (aux_sym_345 α.1) 𝔩 h_step_24355 :=
  ⟨auxDef_9545 (fun _ : Unit => α⁻¹) 𝔩, aux_lem_8405 fun A => ⟨fun h _ => by rwa [aux_eq_lem_3584], fun h => by
    have := h (); rwa [aux_eq_lem_3584] at this⟩⟩
theorem complex_iff_lem_11 {G : ℕ} {α : aux_sym_5458 G} {𝔩 h_step_24355 : Lie G} (h : aux_sym_9078.aux_sym_8668 (aux_sym_345 α.1) 𝔩 h_step_24355) (Y : AuxNs196 G ℂ) :
    Y ∈ aux_sym_2832.aux_sym_13 𝔩 ↔ auxDef_13176 ℂ α Y ∈ aux_sym_2832.aux_sym_13 h_step_24355 :=
  (linear_map_iff_of_matrix_submodule_lem (U := 𝔩.toSubmodule)).trans (.trans (forall_congr' fun l => by rw [eq_of_linear_map_lem_44]; exact aux_iff_lem_2104 h _)
    (linear_map_iff_of_matrix_submodule_lem (U := h_step_24355.toSubmodule)).symm)

section par
variable (g r) (R : Type) [CommRing R]
def aux_sym_4684 (i : Fin (g + r)) : R := Fin.addCases (motive := fun _ => R) (fun _ => 0) (fun _ => 1) i
def aux_sym_154 : AuxNs196 (g + r) R := diagonal (Sum.elim (aux_sym_4684 g r R) 0)
def pp : AuxNs196 (g + r) R := diagonal (Sum.elim 0 (aux_sym_4684 g r R))
theorem aux_eq_lem_9646 (i : Fin (g + r)) : aux_sym_4684 g r R i * aux_sym_4684 g r R i = aux_sym_4684 g r R i := by
  induction i using Fin.addCases <;> simp [aux_sym_4684]
theorem aux_eq_lem_6358 : aux_sym_154 g r R * aux_sym_154 g r R = aux_sym_154 g r R := by
  rw [aux_sym_154, diagonal_mul_diagonal]; congr 1; ext (i | i) <;> simp [aux_eq_lem_9646]
theorem aux_eq_lem_9013 : pp g r R * pp g r R = pp g r R := by
  rw [pp, diagonal_mul_diagonal]; congr 1; ext (i | i) <;> simp [aux_eq_lem_9646]
theorem aux_eq_zero_lem_802 : pp g r R * aux_sym_154 g r R = 0 := by
  rw [pp, aux_sym_154, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext (i | i) <;> simp
theorem aux_eq_zero_lem_595 : aux_sym_154 g r R * pp g r R = 0 := by
  rw [pp, aux_sym_154, diagonal_mul_diagonal, ← diagonal_zero]; congr 1; ext (i | i) <;> simp
theorem aux_eq_lem_10071 : (aux_sym_154 g r R)ᵀ = aux_sym_154 g r R := diagonal_transpose _
theorem aux_eq_lem_1008 : (pp g r R)ᵀ = pp g r R := diagonal_transpose _
theorem aux_eq_lem_1926 : J (Fin (g + r)) R * aux_sym_154 g r R = pp g r R * J (Fin (g + r)) R := by
  ext (i | i) (j | j) <;> simp [aux_sym_154, pp, J, one_apply]
  split_ifs with h <;> simp [h]
theorem aux_eq_lem_6661 : J (Fin (g + r)) R * pp g r R = aux_sym_154 g r R * J (Fin (g + r)) R := by
  ext (i | i) (j | j) <;> simp [aux_sym_154, pp, J, one_apply]
  split_ifs with h <;> simp [h]
variable {g r R}
theorem aux_sym_3911 {A : AuxNs196 (g + r) R} {c : R} :
    (∀ j, A *ᵥ low R g j = c • low R g j) ↔ A * aux_sym_154 g r R = c • aux_sym_154 g r R := by
  refine ⟨fun h => ?_, fun h j => ?_⟩
  · ext a (b | b)
    · induction b using Fin.addCases with
      | left b => by_cases e : a = .inl (Fin.castAdd r b) <;> simp [aux_sym_154, aux_sym_4684, diagonal_apply, e]
      | right b =>
        have := congrFun (h b) a
        by_cases e : a = .inl (Fin.natAdd g b) <;> simpa [aux_sym_154, aux_sym_4684, low, diagonal_apply, e] using this
    · by_cases e : a = .inr b <;> simp [aux_sym_154, diagonal_apply, e]
  · ext a
    have := congrFun (congrFun h a) (.inl (Fin.natAdd g j))
    by_cases e : a = .inl (Fin.natAdd g j) <;> simpa [aux_sym_154, aux_sym_4684, low, diagonal_apply, e] using this
def aux_sym_7290 (c : R) (A : AuxNs196 (g + r) R) : Prop := aux_sym_2941 A ∧ A * aux_sym_154 g r R = c • aux_sym_154 g r R
theorem aux_sym_7290.p {c : R} {A : AuxNs196 (g + r) R} (h : aux_sym_7290 c A) : pp g r R * A = -(c • pp g r R) := by
  have h1 := h.1
  have h2 := congrArg transpose h.2
  have h3 := aux_eq_lem_6661 g r R
  have h4 := J_squared (Fin (g + r)) R
  rw [transpose_mul, transpose_smul, aux_eq_lem_10071] at h2
  have h5 : J (Fin (g + r)) R * (c • pp g r R) = (c • aux_sym_154 g r R) * J (Fin (g + r)) R := by
    rw [mul_smul_comm, smul_mul_assoc, h3]
  unfold aux_sym_2941 at h1
  generalize c • pp g r R = P at *
  generalize c • aux_sym_154 g r R = Q at *
  generalize J (Fin (g + r)) R = j at *
  linear_combination (norm := noncomm_ring) h4 * (pp g r R * A + P) - j * h3 * A - j * h5 - j * aux_sym_154 g r R * h1 + j * h2 * j
theorem aux_sym_7290.aux_sym_60 {c d : R} {A B : AuxNs196 (g + r) R} (h : aux_sym_7290 c A) (k : aux_sym_7290 d B) : aux_sym_7290 (c - d) (A - B) :=
  ⟨aux_lem_8923 h.1 k.1, by rw [sub_mul, h.2, k.2, sub_smul]⟩
theorem aux_sym_7290.add {c d : R} {A B : AuxNs196 (g + r) R} (h : aux_sym_7290 c A) (k : aux_sym_7290 d B) : aux_sym_7290 (c + d) (A + B) :=
  ⟨aux_lem_28626 h.1 k.1, by rw [add_mul, h.2, k.2, add_smul]⟩
theorem aux_sym_7290.smul {c : R} {A : AuxNs196 (g + r) R} (h : aux_sym_7290 c A) (d : R) : aux_sym_7290 (d * c) (d • A) :=
  ⟨aux_lem_27820 d h.1, by rw [smul_mul_assoc, h.2, smul_smul]⟩
theorem aux_sym_7290.aux_sym_1028 {c d : R} {A B : AuxNs196 (g + r) R} (h : aux_sym_7290 c A) (k : aux_sym_7290 d B) : aux_sym_7290 0 (A * B - B * A) :=
  ⟨aux_lem_4959 h.1 k.1, by
    rw [sub_mul, mul_assoc, mul_assoc, h.2, k.2, mul_smul_comm, mul_smul_comm, h.2, k.2, smul_comm, sub_self, zero_smul]⟩
theorem aux_lem_15934 : aux_sym_7290 (0 : R) (0 : AuxNs196 (g + r) R) := ⟨aux_lem_26010, by simp⟩
theorem eq_of_ring_hom_lem_286 {S : Type} [CommRing S] (f : R →+* S) : (aux_sym_154 g r R).map f = aux_sym_154 g r S := by
  rw [aux_sym_154, diagonal_map (map_zero f)]; congr 1
  ext (i | i)
  · induction i using Fin.addCases <;> simp [aux_sym_4684]
  · simp
theorem of_ring_hom_lem_25 {S : Type} [CommRing S] (f : R →+* S) : (pp g r R).map f = pp g r S := by
  rw [pp, diagonal_map (map_zero f)]; congr 1
  ext (i | i)
  · simp
  · induction i using Fin.addCases <;> simp [aux_sym_4684]
theorem aux_iff_lem_610 {γ : aux_sym_5458 (g + r)} : AuxNs3229 γ ↔ γ.1 * aux_sym_154 g r ℤ = aux_sym_154 g r ℤ := by
  have := aux_sym_3911 (A := γ.1) (c := 1)
  simp only [one_smul] at this
  exact this
theorem aux_eq_lem_14449 {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) : aux_sym_2041 R γ * aux_sym_154 g r R = aux_sym_154 g r R := by
  have := congrArg (fun M : AuxNs196 (g + r) ℤ => M.map (Int.castRingHom R)) (aux_iff_lem_610.1 h)
  simp only [Matrix.map_mul, eq_of_ring_hom_lem_286] at this
  exact this
theorem aux_sym_7901 {γ δ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) (k : AuxNs3229 δ) : AuxNs3229 (γ * δ) :=
  aux_iff_lem_610.2 (by rw [Submonoid.coe_mul, mul_assoc, aux_iff_lem_610.1 k, aux_iff_lem_610.1 h])
theorem aux_lem_7420 {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) : AuxNs3229 γ⁻¹ :=
  aux_iff_lem_610.2 (by linear_combination (norm := noncomm_ring) aux_eq_lem_10173 γ * aux_sym_154 g r ℤ - (γ⁻¹).1 * aux_iff_lem_610.1 h)
theorem aux_sym_9937 : AuxNs3229 (1 : aux_sym_5458 (g + r)) := aux_iff_lem_610.2 (one_mul _)
theorem aux_eq_lem_10170 {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) : pp g r R * aux_sym_2041 R γ = pp g r R := by
  have h1 := aux_eq_lem_7439 (R := R) γ
  have h2 := congrArg transpose (aux_eq_lem_14449 (R := R) h)
  have h3 := aux_eq_lem_6661 g r R
  have h4 := J_squared (Fin (g + r)) R
  rw [transpose_mul, aux_eq_lem_10071] at h2
  generalize J (Fin (g + r)) R = j at *
  generalize aux_sym_2041 R γ = a at *
  linear_combination (norm := noncomm_ring) h4 * (pp g r R * a - pp g r R) - j * h3 * (a - 1) - j * aux_sym_154 g r R * h1
    + j * h2 * j * a
theorem aux_sym_7290.aux_sym_7833 {c : R} {A : AuxNs196 (g + r) R} (h : aux_sym_7290 c A) {γ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) : aux_sym_7290 c (auxDef_13176 R γ A) :=
  ⟨aux_lem_31153 _ _ h.1, by rw [auxDef_13176, mul_assoc, aux_eq_lem_14449 (aux_lem_7420 k), mul_assoc, h.2, mul_smul_comm, aux_eq_lem_14449 k]⟩
theorem aux_eq_lem_6739 (A B : AuxNs196 (g + r) R) : aux_sym_8626 (A - B) = aux_sym_8626 A - aux_sym_8626 B := rfl
theorem aux_eq_lem_9509 (A B : AuxNs196 (g + r) R) : aux_sym_8626 (A + B) = aux_sym_8626 A + aux_sym_8626 B := rfl
theorem aux_eq_lem_4232 (c : R) (A : AuxNs196 (g + r) R) : aux_sym_8626 (c • A) = c • aux_sym_8626 A := rfl
theorem aux_eq_lem_10130 : aux_sym_8626 (1 : AuxNs196 (g + r) R) = 1 :=
  submatrix_one _ (Function.Injective.sumMap (Fin.castAdd_injective _ _) (Fin.castAdd_injective _ _))
theorem aux_eq_lem_6043 {A B X Y : AuxNs196 (g + r) R} (h : A * aux_sym_154 g r R = aux_sym_154 g r R * X) (k : pp g r R * B = Y * pp g r R) :
    aux_sym_8626 (A * B) = aux_sym_8626 A * aux_sym_8626 B := by
  ext a b
  have h1 : ∀ j, A (Sum.map (Fin.castAdd r) (Fin.castAdd r) a) (.inl (Fin.natAdd g j)) = 0 := fun j => by
    have := congrFun (congrFun h (Sum.map (Fin.castAdd r) (Fin.castAdd r) a)) (.inl (Fin.natAdd g j))
    rcases a with a | a <;> simpa [aux_sym_154, aux_sym_4684] using this
  have h2 : ∀ j, B (.inr (Fin.natAdd g j)) (Sum.map (Fin.castAdd r) (Fin.castAdd r) b) = 0 := fun j => by
    have := congrFun (congrFun k (.inr (Fin.natAdd g j))) (Sum.map (Fin.castAdd r) (Fin.castAdd r) b)
    rcases b with b | b <;> simpa [pp, aux_sym_4684] using this
  simp [aux_sym_8626, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_add, h1, h2]
theorem aux_eq_lem_16476 {c d : R} {A B : AuxNs196 (g + r) R} (h : aux_sym_7290 c A) (k : aux_sym_7290 d B) : aux_sym_8626 (A * B) = aux_sym_8626 A * aux_sym_8626 B :=
  aux_eq_lem_6043 (X := c • 1) (Y := -(d • 1)) (by simp [h.2]) (by simp [k.p])
theorem aux_eq_lem_1906 {c : R} {A : AuxNs196 (g + r) R} (h : aux_sym_7290 c A) (k : aux_sym_8626 A = 0) :
    A = A * pp g r R + aux_sym_154 g r R * A - aux_sym_154 g r R * A * pp g r R := by
  have e : (1 - pp g r R - aux_sym_154 g r R) * A * (1 - pp g r R - aux_sym_154 g r R) = 0 := by
    rw [pp, aux_sym_154, ← diagonal_one, diagonal_sub, diagonal_sub]
    ext (a | a) (b | b) <;> induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [aux_sym_4684]
    exacts [congrFun (congrFun k (.inl _)) (.inl _), congrFun (congrFun k (.inl _)) (.inr _),
      congrFun (congrFun k (.inr _)) (.inl _), congrFun (congrFun k (.inr _)) (.inr _)]
  have a1 : aux_sym_154 g r R * (A * aux_sym_154 g r R) = A * aux_sym_154 g r R := by rw [h.2, mul_smul_comm, aux_eq_lem_6358]
  have a2 : pp g r R * (A * aux_sym_154 g r R) = 0 := by rw [h.2, mul_smul_comm, aux_eq_zero_lem_802, smul_zero]
  have a3 : pp g r R * A * pp g r R = pp g r R * A := by rw [h.p, neg_mul, smul_mul_assoc, aux_eq_lem_9013]
  linear_combination (norm := noncomm_ring) e - a1 - a2 - a3
theorem aux_eq_lem_3118 {c : R} {A : AuxNs196 (g + r) R} (h : aux_sym_7290 c A) {γ : aux_sym_5458 (g + r)} (k : AuxNs3229 γ) {γ₀ : aux_sym_5458 g} (e : γ₀.1 = aux_sym_8626 γ.1) :
    aux_sym_8626 (auxDef_13176 R γ A) = auxDef_13176 R γ₀ (aux_sym_8626 A) := by
  have e1 : aux_sym_2041 R γ₀ = aux_sym_8626 (aux_sym_2041 R γ) := by rw [aux_sym_2041, e]; rfl
  have h1 : aux_sym_8626 (auxDef_13176 R γ A * aux_sym_2041 R γ) = aux_sym_8626 (auxDef_13176 R γ A) * aux_sym_2041 R γ₀ :=
    e1 ▸ aux_eq_lem_6043 (X := c • 1) (Y := 1) (by simp [(h.aux_sym_7833 k).2]) (by simp [aux_eq_lem_10170 k])
  have h2 : aux_sym_8626 (aux_sym_2041 R γ * A) = aux_sym_2041 R γ₀ * aux_sym_8626 A :=
    e1 ▸ aux_eq_lem_6043 (X := 1) (Y := -(c • 1)) (by simp [aux_eq_lem_14449 k]) (by simp [h.p])
  have h3 : auxDef_13176 R γ A * aux_sym_2041 R γ = aux_sym_2041 R γ * A := by rw [auxDef_13176, mul_assoc, aux_eq_lem_7315, mul_one]
  rw [h3, h2] at h1
  generalize aux_sym_8626 (auxDef_13176 R γ A) = X at *
  rw [auxDef_13176, h1, mul_assoc, aux_eq_lem_14832, mul_one]
end par
theorem aux_iff_lem_698 {A : AuxNs196 (g + r) ℚ} : auxDef_2505 A ↔ ∃ c, aux_sym_7290 c A := by simp only [auxDef_2505, aux_sym_7290, aux_sym_3911, exists_and_left]

end aux_sym_2832.aux_sym_7288.G
