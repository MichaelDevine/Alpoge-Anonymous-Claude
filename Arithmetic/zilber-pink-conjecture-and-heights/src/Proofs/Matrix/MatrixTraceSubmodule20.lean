import Proofs.Matrix.MatrixDetTrace47
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_6390
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open scoped Kronecker
variable {k m n : Type}

abbrev aux_sym_10749 (K : Type) [Ring K] (B : Matrix m n ℤ) : Matrix m n K := B.map (Int.cast : ℤ → K)
def aux_sym_4484 (X : ℕ) (A : Matrix m n ℚ) : Prop := ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ X) ∧ B.map (Int.cast : ℤ → ℚ) = A
theorem eq_of_matrix_lem_329 (K : Type) [Ring K] [Fintype m] (A : Matrix k m ℤ) (B : Matrix m n ℤ) :
    aux_sym_10749 K (A * B) = aux_sym_10749 K A * aux_sym_10749 K B := Matrix.map_mul (f := Int.castRingHom K)
def matrixLinearMapDef_9 (K : Type) [Ring K] : Matrix m n ℤ →ₗ[ℤ] Matrix m n K := (Int.castAddHom K).toIntLinearMap.mapMatrix
theorem eq_of_matrix_lem_758 (K : Type) [Field K] (B : Matrix m n ℤ) : (aux_sym_10749 ℚ B).map (Rat.cast : ℚ → K) = aux_sym_10749 K B := by
  ext i j
  exact Rat.cast_intCast _
theorem iff_of_matrix_lem_27 {X : ℕ} {A : Matrix m n ℚ} : aux_sym_4484 X A ↔ ∀ i j, ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = A i j := by
  refine ⟨fun ⟨B, h1, h2⟩ i j => ⟨B i j, h1 i j, congrFun (congrFun h2 i) j⟩, fun h => ?_⟩
  choose z h1 h2 using h
  exact ⟨of z, h1, Matrix.ext h2⟩
section
variable {X Y : ℕ} {A B : Matrix m n ℚ}
theorem aux_sym_4484.mono (h : aux_sym_4484 X A) (hX : X ≤ Y) : aux_sym_4484 Y A :=
  h.imp fun _ h => ⟨fun i j => (h.1 i j).trans (by exact_mod_cast hX), h.2⟩
theorem aux_sym_4484.add : aux_sym_4484 X A → aux_sym_4484 Y B → aux_sym_4484 (X + Y) (A + B) := by
  rintro ⟨A, h, rfl⟩ ⟨B, h', rfl⟩
  exact ⟨A + B, fun i j => (abs_add_le _ _).trans (by push_cast; exact add_le_add (h i j) (h' i j)), (matrixLinearMapDef_9 ℚ).map_add _ _⟩
theorem aux_sym_4484.aux_sym_191 : aux_sym_4484 X A → aux_sym_4484 X (-A) := by
  rintro ⟨A, h, rfl⟩
  exact ⟨-A, fun i j => (abs_neg _).trans_le (h i j), (matrixLinearMapDef_9 ℚ).map_neg _⟩
theorem aux_sym_4484.aux_sym_60 (h : aux_sym_4484 X A) (h' : aux_sym_4484 Y B) : aux_sym_4484 (X + Y) (A - B) := sub_eq_add_neg A B ▸ h.add h'.aux_sym_191
theorem aux_sym_4484.aux_sym_79 : aux_sym_4484 X A → aux_sym_4484 X Aᵀ := by
  rintro ⟨A, h, rfl⟩
  exact ⟨Aᵀ, fun i j => h j i, rfl⟩
theorem aux_sym_4484.sub' {m' n' : Type} (e : m' → m) (f : n' → n) : aux_sym_4484 X A → aux_sym_4484 X (A.submatrix e f) := by
  rintro ⟨A, h, rfl⟩
  exact ⟨A.submatrix e f, fun i j => h _ _, rfl⟩
theorem aux_sym_4484.mul [Fintype m] {A : Matrix k m ℚ} : aux_sym_4484 X A → aux_sym_4484 Y B → aux_sym_4484 (Fintype.card m * (X * Y)) (A * B) := by
  rintro ⟨A, h, rfl⟩ ⟨B, h', rfl⟩
  exact ⟨A * B, fun i j => aux_le_lem_5930 (h i) fun l => h' l j, eq_of_matrix_lem_329 ℚ A B⟩
theorem aux_sym_4484.smul (q : ℕ) : aux_sym_4484 X A → aux_sym_4484 (q * X) ((q : ℚ) • A) := by
  rintro ⟨A, h, rfl⟩
  refine ⟨(q : ℤ) • A, fun i j => ?_, by ext; simp⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (Nat.cast_nonneg _)
theorem matrix_lem_54 : aux_sym_4484 X (0 : Matrix m n ℚ) := iff_of_matrix_lem_27.2 fun _ _ => ⟨0, by simp, by simp⟩
theorem matrix_lem_126 [DecidableEq n] : aux_sym_4484 1 (1 : Matrix n n ℚ) := iff_of_matrix_lem_27.2 fun i j =>
  ⟨if i = j then 1 else 0, by split_ifs <;> simp, by simp [one_apply]⟩
theorem aux_lem_32845 [DecidableEq m] [DecidableEq n] (a : m) (b : n) : aux_sym_4484 1 (single a b (1 : ℚ)) := iff_of_matrix_lem_27.2 fun i j =>
  ⟨if a = i ∧ b = j then 1 else 0, by split_ifs <;> simp, by simp [single]⟩
theorem of_matrix_lem_315 {U : Submodule ℚ (Matrix m n ℚ)} (h : AuxNs4273 U X) (hX : X ≤ Y) : AuxNs4273 U Y :=
  h.trans (Submodule.span_mono fun _ hA => ⟨hA.1, aux_sym_4484.mono hA.2 hX⟩)
end
theorem of_matrix_submodule_lem_10 (U : Submodule ℚ (Matrix m n ℚ)) : aux_sym_9204 ℚ U = U := by
  rw [aux_sym_9204, show (fun A : Matrix m n ℚ => A.map (Rat.cast : ℚ → ℚ)) = id from rfl, Set.image_id, Submodule.span_eq]
theorem of_matrix_lem_314 (K : Type) [Field K] [CharZero K] {U : Submodule ℚ (Matrix m n ℚ)} {s : Set (Matrix m n ℚ)}
    (h : U ≤ Submodule.span ℚ s) (N : Submodule K (Matrix m n K)) (hs : ∀ x ∈ s, x.map (Rat.cast : ℚ → K) ∈ N) :
    aux_sym_9204 K U ≤ N := Submodule.span_le.2 (Set.image_subset_iff.2 fun _ hx =>
  Submodule.span_le (p := (N.restrictScalars ℚ).comap (Algebra.linearMap ℚ K).mapMatrix) |>.2 hs (h hx))
def matrixLinearMapDef_14 (K : Type) [CommRing K] : Matrix m n K ≃ₗ[K] (m × n → K) where
  toFun x i := x i.1 i.2
  invFun y := of fun i j => y (i, j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem mem_of_matrix_submodule_lem_20 {U : Submodule ℚ (Matrix m n ℚ)} {ι : Type} {A : ι → Matrix m n ℤ} (h : ∀ i, aux_sym_10749 ℚ (A i) ∈ U)
    {z : m × n → ℤ} (hz : z ∈ Submodule.span ℤ (Set.range fun i => matrixLinearMapDef_14 ℤ (A i))) : aux_sym_10749 ℚ ((matrixLinearMapDef_14 ℤ).symm z) ∈ U :=
  Submodule.span_le (p := (U.restrictScalars ℤ).comap (matrixLinearMapDef_9 ℚ ∘ₗ (matrixLinearMapDef_14 ℤ).symm.toLinearMap)) |>.2
    (Set.range_subset_iff.2 h) hz

variable [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {U W : Submodule ℚ (Matrix m n ℚ)} {N X : ℕ}
theorem aux_decl_343 (hU : AuxNs4273 U N) : ∃ (h l : m × n → Matrix m n ℤ) (D : ℤ), D ≠ 0 ∧
    (∀ k i j, |h k i j| ≤ aux_sym_1352 (m × n) N ∧ |l k i j| ≤ aux_sym_1352 (m × n) N) ∧ (∀ k, aux_sym_10749 ℚ (h k) ∈ U) ∧
    ∀ (K : Type) [Field K] [CharZero K] (Y : Matrix m n K), (Y ∈ aux_sym_9204 K U → ∀ k, matrixLinearMapDef_14 K (aux_sym_10749 K (l k)) ⬝ᵥ matrixLinearMapDef_14 K Y = 0) ∧
      ((∀ k, matrixLinearMapDef_14 K (aux_sym_10749 K (l k)) ⬝ᵥ matrixLinearMapDef_14 K Y = 0) → (D : K) • Y = ∑ k, Y k.1 k.2 • aux_sym_10749 K (h k)) := by
  obtain ⟨H, D, h1, h2, h3, h4, h5⟩ := aux_decl_255 (fun i : {B : Matrix m n ℤ // (∀ i j, |B i j| ≤ N) ∧ aux_sym_10749 ℚ B ∈ U} =>
    matrixLinearMapDef_14 ℤ i.1) N fun i k => i.2.1 _ _
  refine ⟨fun k => (matrixLinearMapDef_14 ℤ).symm (H k), fun k => (matrixLinearMapDef_14 ℤ).symm ((D • 1 - H : Matrix (m × n) (m × n) ℤ) k), D, h1,
    fun k i j => h2 k (i, j), fun k => mem_of_matrix_submodule_lem_20 (fun i => i.2.2) (h5 k), fun K _ _ Y => ⟨fun hY => ?_, fun hY => ?_⟩⟩
  · refine fun k => congrFun (LinearMap.mem_ker.1
      (of_matrix_lem_314 K hU (LinearMap.ker ((aux_sym_10749 K (D • 1 - H : Matrix (m × n) (m × n) ℤ)).mulVecLin ∘ₗ (matrixLinearMapDef_14 K).toLinearMap)) ?_ hY)) k
    rintro _ ⟨hx, B, hB, rfl⟩
    rw [eq_of_matrix_lem_758]
    refine (eq_of_matrix_lem_519 K _ (matrixLinearMapDef_14 ℤ B)).symm.trans ?_
    rw [sub_mulVec, smul_mulVec, one_mulVec, h4 ⟨B, hB, hx⟩, sub_self]
    exact funext fun _ => Int.cast_zero
  · ext i j
    have aux_sym_10106 : ∑ k, (((D • 1 - H : Matrix (m × n) (m × n) ℤ) (i, j) k : ℤ) : K) * Y k.1 k.2 = 0 := hY (i, j)
    have h7 : ∀ k, H k (i, j) = H (i, j) k := fun k => congrFun (congrFun h3 (i, j)) k
    rw [Matrix.sum_apply]
    show (D : K) * Y i j = ∑ k, Y k.1 k.2 * ((H k (i, j) : ℤ) : K)
    simpa [Matrix.intCast_apply, sub_mul, sub_eq_zero, h7, mul_comm (Y _ _)] using aux_sym_10106

theorem aux_decl_82 (hU : AuxNs4273 U N) {y : Matrix m n ℝ} (hy : y ∈ aux_sym_9204 ℝ U) : ∃ z : Matrix m n ℤ, aux_sym_10749 ℚ z ∈ U ∧
    ∀ i j, |y i j - z i j| ≤ (Fintype.card (m × n) * aux_sym_1352 (m × n) N : ℕ) := by
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := aux_decl_343 hU
  have h5 := (h4 ℝ y).2 ((h4 ℝ y).1 hy)
  refine ⟨∑ k, ⌊y k.1 k.2 / D⌋ • h k, ?_, fun i j => ?_⟩
  · show matrixLinearMapDef_9 ℚ _ ∈ U
    rw [map_sum]
    exact U.sum_mem fun k _ => map_smul (matrixLinearMapDef_9 ℚ) _ (h k) ▸ U.smul_of_tower_mem _ (h3 k)
  · have aux_sym_10106 : y i j = ∑ k, y k.1 k.2 / D * h k i j := by
      have := congrFun (congrFun h5 i) j
      rw [Matrix.sum_apply] at this
      simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      rw [eq_div_iff (Int.cast_ne_zero.2 h1), mul_comm]
      exact this
    rw [aux_sym_10106, Matrix.sum_apply, Int.cast_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (aux_sym_1352 (m × n) N : ℝ)
      fun k _ => ?_).trans_eq (by simp))
    rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, ← sub_mul, abs_mul, Int.self_sub_floor,
      abs_of_nonneg (Int.fract_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (by exact_mod_cast (h2 k i j).1)

def aux_sym_4033 (X : ℕ) (l : Matrix m n ℚ →ₗ[ℚ] ℚ) : Prop := aux_sym_4484 X (of fun i j => l (single i j 1))
def AuxNs2290 (U : Submodule ℚ (Matrix m n ℚ)) (X : ℕ) : Prop :=
  ∃ Λ : Set (Matrix m n ℚ →ₗ[ℚ] ℚ), (∀ l ∈ Λ, aux_sym_4033 X l) ∧ ∀ x, x ∈ U ↔ ∀ l ∈ Λ, l x = 0
theorem eq_of_matrix_linear_map_lem_7 {K : Type} [Field K] (l : Matrix m n K →ₗ[K] K) (x : Matrix m n K) :
    l x = matrixLinearMapDef_14 K (of fun i j => l (single i j 1)) ⬝ᵥ matrixLinearMapDef_14 K x := by
  conv_lhs => rw [matrix_eq_sum_single x]
  simp only [map_sum]
  rw [dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  show _ = l (single i j 1) * x i j
  rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
theorem aux_sym_4033.val {l : Matrix m n ℚ →ₗ[ℚ] ℚ} {A : Matrix m n ℚ} : aux_sym_4033 X l → aux_sym_4484 N A →
    ∃ z : ℤ, |z| ≤ (Fintype.card (m × n) * (X * N) : ℕ) ∧ (z : ℚ) = l A := by
  rintro ⟨B, h, e⟩ ⟨A, h', rfl⟩
  refine ⟨matrixLinearMapDef_14 ℤ B ⬝ᵥ matrixLinearMapDef_14 ℤ A, aux_le_lem_5930 (fun k => h _ _) fun k => h' _ _, ?_⟩
  rw [eq_of_matrix_linear_map_lem_7, ← e]
  exact RingHom.map_dotProduct (Int.castRingHom ℚ) _ _
theorem aux_lem_18467 (hU : AuxNs4273 U N) : AuxNs2290 U (aux_sym_1352 (m × n) N) := by
  obtain ⟨h, l, D, h1, h2, h3, h4⟩ := aux_decl_343 hU
  refine ⟨Set.range fun k => dotProductBilin ℚ ℚ (matrixLinearMapDef_14 ℚ (aux_sym_10749 ℚ (l k))) ∘ₗ (matrixLinearMapDef_14 ℚ).toLinearMap, ?_, fun x => ?_⟩
  · rintro _ ⟨k, rfl⟩
    refine ⟨l k, fun i j => (h2 k i j).2, Matrix.ext fun i j => ?_⟩
    have : matrixLinearMapDef_14 ℚ (single i j 1) = Pi.single (i, j) 1 := funext fun p => by
      show single i j (1 : ℚ) p.1 p.2 = _
      simp [single, Pi.single_apply, Prod.ext_iff, eq_comm]
    show _ = _ ⬝ᵥ matrixLinearMapDef_14 ℚ (single i j 1)
    rw [this, dotProduct_single, mul_one]
    rfl
  · rw [Set.forall_mem_range]
    refine ⟨fun hx => (h4 ℚ x).1 ((of_matrix_submodule_lem_10 U).symm ▸ hx), fun hx => ?_⟩
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), (h4 ℚ x).2 hx]
    exact U.sum_mem fun k _ => U.smul_mem _ (h3 k)
theorem aux_lem_6833 : AuxNs2290 U X → AuxNs4273 U (aux_sym_1352 (m × n) X) := by
  rintro ⟨Λ, h1, h2⟩ x hx
  choose B hB hB' using fun l : Λ => h1 l.1 l.2
  obtain ⟨P, D, p1, p2, aux_sym_838, aux_sym_2364⟩ := aux_sym_3958 (fun l => matrixLinearMapDef_14 ℤ (B l)) X fun l k => hB l _ _
  have e : ∀ (l : Λ) y, l.1 y = aux_decl_329 ℚ (matrixLinearMapDef_14 ℤ (B l)) ⬝ᵥ matrixLinearMapDef_14 ℚ y := fun l y => by rw [eq_of_matrix_linear_map_lem_7, ← hB' l]; rfl
  have h3 := congrArg (matrixLinearMapDef_14 ℚ).symm (aux_sym_2364 ℚ (matrixLinearMapDef_14 ℚ x) fun l => (e l x).symm.trans ((h2 x).1 hx l.1 l.2))
  rw [map_smul, LinearEquiv.symm_apply_apply, map_sum] at h3
  rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 p1), h3]
  refine Submodule.sum_mem _ fun k _ => map_smul (matrixLinearMapDef_14 ℚ).symm _ (aux_decl_329 ℚ (P k)) ▸ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(h2 _).2 fun l hl => ?_, (matrixLinearMapDef_14 ℤ).symm (P k), fun i j => p2 _ _, rfl⟩)
  refine (e ⟨l, hl⟩ _).trans ((RingHom.map_dotProduct (Int.castRingHom ℚ) _ (P k)).symm.trans ?_)
  rw [aux_sym_838, map_zero]
omit [Fintype m] [Fintype n] in
theorem AuxNs2290.aux_decl_208 : AuxNs2290 U N → AuxNs2290 W X → AuxNs2290 (U ⊓ W) (N + X) := fun ⟨Λ, h1, h2⟩ ⟨Λ', h_step_48525, h2'⟩ =>
  ⟨Λ ∪ Λ', fun l hl => hl.elim (fun h => aux_sym_4484.mono (h1 l h) (by omega)) fun h => aux_sym_4484.mono (h_step_48525 l h) (by omega), fun x => by
    rw [Submodule.mem_inf, h2, h2', Set.forall_mem_union]⟩
omit [DecidableEq m] [DecidableEq n] in
theorem exists_of_matrix_submodule_lem_2 (U : Submodule ℚ (Matrix m n ℚ)) : ∃ N, AuxNs4273 U N := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian U
  obtain ⟨⟨q, hq⟩, h1⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : s × m × n => p.1.1 p.2.1 p.2.2
  choose z hz using h1
  obtain ⟨N, hN⟩ := (Set.finite_range fun p => (z p).natAbs).bddAbove
  refine ⟨N, hs.ge.trans (Submodule.span_le.2 fun x hx => ?_)⟩
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 (nonZeroDivisors.ne_zero hq))]
  refine Submodule.subset_span ⟨U.smul_mem _ (hs ▸ Submodule.subset_span hx), iff_of_matrix_lem_27.2 fun i j =>
    ⟨z (⟨x, hx⟩, i, j), ?_, by simpa using hz (⟨x, hx⟩, i, j)⟩⟩
  rw [← Int.natCast_natAbs]
  exact_mod_cast hN ⟨_, rfl⟩
theorem exists_of_matrix_submodule_lem (W : Submodule ℚ (Matrix m n ℚ)) : ∃ f, Poly f ∧ ∀ U N, AuxNs2290 U N → AuxNs4273 (U ⊓ W) (f N) :=
  let ⟨_, h⟩ := exists_of_matrix_submodule_lem_2 W
  ⟨_, (aux_lem_31769 _).comp (Poly.aux_decl_6.add (.const _)), fun _ _ hU => aux_lem_6833 (hU.aux_decl_208 (aux_lem_18467 h))⟩
theorem matrix_exists_lem (n : Type) [Fintype n] [DecidableEq n] : ∃ f, Poly f ∧ ∀ (𝔪 : LieSubalgebra ℚ (Matrix n n ℚ)) N,
    AuxNs4273 𝔪.toSubmodule N → AuxNs2290 𝔪.normalizer.toSubmodule (f N) := by
  refine ⟨_, (Poly.const (Fintype.card (n × n))).mul ((aux_lem_31769 (n × n)).mul
    (((Poly.const (Fintype.card n)).mul ((Poly.const 1).mul .aux_decl_6)).add
      ((Poly.const (Fintype.card n)).mul (Poly.aux_decl_6.mul (.const 1))))), fun 𝔪 N h => ?_⟩
  obtain ⟨Λ, h1, h2⟩ := aux_lem_18467 h
  refine ⟨{l' | ∃ l ∈ Λ, ∃ y ∈ 𝔪, aux_sym_4484 N y ∧ l' = l ∘ₗ (LinearMap.mulRight ℚ y - LinearMap.mulLeft ℚ y)}, ?_, fun x => ?_⟩
  · rintro _ ⟨l, hl, y, -, hy, rfl⟩
    exact iff_of_matrix_lem_27.2 fun i j => (h1 l hl).val (((aux_lem_32845 i j).mul hy).aux_sym_60 (hy.mul (aux_lem_32845 i j)))
  · refine (𝔪.mem_normalizer_iff x).trans ⟨?_, fun hx y hy => ?_⟩
    · rintro hx _ ⟨l, hl, y, hy, -, rfl⟩
      exact (h2 _).1 (hx y hy) l hl
    · exact Submodule.span_le (p := 𝔪.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x)) |>.2
        (fun z hz => (h2 _).2 fun l hl => hx _ ⟨l, hl, z, hz.1, hz.2, rfl⟩) (h hy)

omit [DecidableEq m] [DecidableEq n] in
theorem eq_of_matrix_lem_117 {K : Type} [CommRing K] (A : Matrix m m K) (B : Matrix n n K) (x : Matrix m n K) :
    (A ⊗ₖ Bᵀ) *ᵥ matrixLinearMapDef_14 K x = matrixLinearMapDef_14 K (A * x * B) := by
  funext p
  show ∑ q : m × n, A p.1 q.1 * B q.2 p.2 * x q.1 q.2 = ∑ j, (∑ i, A p.1 i * x i j) * B j p.2
  rw [Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
omit [DecidableEq m] [DecidableEq n] in
theorem aux_eq_lem_5330 {K : Type} [CommRing K] (x y : Matrix m n K) : matrixLinearMapDef_14 K x ⬝ᵥ matrixLinearMapDef_14 K y = (xᵀ * y).trace :=
  Fintype.sum_prod_type_right _

theorem aux_sym_27 (s1 : AuxNs238) (aux_sym_7098 : aux_sym_9301) (aux_sym_4813 : aux_sym_7618) (m n : Type) [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] {c : ℝ}
    (hc : 0 < c) : ∃ f, Poly f ∧ ∀ (Q : Matrix m m ℝ) χ (Q' : Matrix n n ℝ) χ' (E : Matrix m m ℤ) (E' : Matrix n n ℤ)
      (U : Submodule ℚ (Matrix m n ℚ)) (𝒢 : Set (Matrix m n ℤ)) (X : ℕ), aux_sym_7418 c Q χ → aux_sym_7418 c Q' χ' →
      (∀ x ∈ 𝒢, aux_sym_10749 ℚ x ∈ U) → U ≤ Submodule.span ℚ (aux_sym_10749 ℚ '' 𝒢) → (∀ x ∈ 𝒢, ∀ y ∈ 𝒢, |((E * x * E')ᵀ * y).trace| ≤ X) →
      (∀ x ∈ U, ∃ z ∈ aux_sym_9204 ℝ U, Q * aux_sym_4062 x * Q' = aux_sym_10749 ℝ E * z * aux_sym_10749 ℝ E') → AuxNs4273 U (f X) := by
  obtain ⟨C, hC⟩ := aux_sym_4813 (m × n) (c ^ 2) (by positivity)
  obtain ⟨c', -, hc'⟩ := s1 (m × n) (c ^ 2) (by positivity)
  refine ⟨_, (Poly.const ⌈C⌉₊).mul ((((aux_lem_24181 (m × n)).pow 2).mul (.const (Fintype.card (m × n)))).add (.const 1)),
    fun Q χ Q' χ' E E' U 𝒢 X w w' g1 g2 aux_sym_8244 aux_sym_10718 => ?_⟩
  have hw := ((aux_sym_7098 m n c Q χ hc w).2 Q' χ' w').1
  have hp := (hc' _ _ hw).1
  have hu := hp.det_pos.ne'.isUnit
  obtain ⟨H, D, h1, h2, h3, h4, h5, -, h7⟩ := proj (fun x : 𝒢 => matrixLinearMapDef_14 ℤ x.1) _ (E ⊗ₖ E'ᵀ) X hp (fun x => by
      obtain ⟨z, hz, e⟩ := aux_sym_10718 _ (g1 x.1 x.2)
      refine ⟨matrixLinearMapDef_14 ℝ z, of_matrix_lem_314 ℝ g2 ((Submodule.span ℝ _).comap (matrixLinearMapDef_14 ℝ).toLinearMap) ?_ hz, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        rw [eq_of_matrix_lem_758]
        exact Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
      · rw [aux_sym_4062, eq_of_matrix_lem_758] at e
        rw [← w'.1.eq, show matrixDef_73 (E ⊗ₖ E'ᵀ) = aux_sym_10749 ℝ E ⊗ₖ (aux_sym_10749 ℝ E')ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _,
          eq_of_matrix_lem_117, ← e]
        exact eq_of_matrix_lem_117 Q Q' (aux_sym_10749 ℝ x.1))
    fun x y => by rw [eq_of_matrix_lem_117, aux_eq_lem_5330]; exact aux_sym_8244 _ x.2 _ y.2
  have h_step_21241 := hC _ _ ((aux_sym_2926 (m × n) X ^ 2 * Fintype.card (m × n) + 1 : ℕ) : ℝ) {H} hw (by positivity) (by
      rintro _ rfl
      rw [h5, trace_mul_comm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, matrixDef_73, ← eq_of_matrix_lem_329]
      refine (AddMonoidHom.map_trace (Int.castAddHom ℝ) _).symm.trans_le ?_
      have := mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2)
        (Nat.cast_nonneg (α := ℤ) (Fintype.card (m × n)))
      rw [Int.coe_castAddHom]
      beta_reduce
      exact_mod_cast (h7.trans this).trans (le_add_of_nonneg_right zero_le_one)) H rfl (by
      rw [Matrix.mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ hu]
      exact Submodule.subset_span ⟨H, rfl, rfl⟩)
  refine g2.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨x, hx, rfl⟩
  have h_step_256 : (D : ℚ) • aux_sym_10749 ℚ x = ∑ k, (x k.1 k.2 : ℚ) • aux_sym_10749 ℚ ((matrixLinearMapDef_14 ℤ).symm (Hᵀ k)) := by
    ext i j
    have : ∑ k, H (i, j) k * x k.1 k.2 = D * x i j := congrFun (h3 ⟨x, hx⟩) (i, j)
    rw [Matrix.sum_apply]
    show (D : ℚ) * (x i j : ℤ) = ∑ k, (x k.1 k.2 : ℚ) * (H (i, j) k : ℤ)
    simp only [mul_comm (H _ _)] at this
    exact_mod_cast this.symm
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 h1), h_step_256]
  refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨mem_of_matrix_submodule_lem_20 (fun y : 𝒢 => g1 y.1 y.2) (h4 k), _, fun i j => ?_, rfl⟩)
  have := (h_step_21241 (i, j) k).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (Nat.cast_nonneg _))
  show |H (i, j) k| ≤ _
  exact_mod_cast this

end aux_sym_2832.aux_sym_6390
