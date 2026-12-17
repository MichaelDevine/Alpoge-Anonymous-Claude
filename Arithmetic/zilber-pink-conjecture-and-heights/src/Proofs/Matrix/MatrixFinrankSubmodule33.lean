import Proofs.Matrix.MatrixComplexExp16
import Proofs.Matrix.MatrixFinrankSubmodule24

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.aux_sym_2962
open Matrix Complex aux_sym_9078 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {G : ℕ}
def aux_sym_7635 (G : ℕ) : Matrix (aux_sym_6975 G) (Fin G) ℂ := fromRows 1 0
def aux_sym_4350 (G : ℕ) : Matrix (Fin G) (aux_sym_6975 G) ℂ := fromCols 0 1
def aux_sym_6 (Δ : aux_sym_3628 G) : AuxNs196 G ℂ := fromBlocks 0 Δ 0 0

theorem aux_sym_3609 (T : aux_sym_3628 G) : aux_sym_7635 G * aux_sym_9036 T + aux_sym_1179 T * aux_sym_4350 G = 1 := by
  rw [aux_sym_7635, aux_sym_4350, aux_sym_9036, aux_sym_1179, fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add, ← fromBlocks_one]
  simp
theorem aux_eq_zero_lem_1882 (T : aux_sym_3628 G) : aux_sym_9036 T * aux_sym_1179 T = 0 := by simp [aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows]
theorem aux_lem_17823 (Δ : aux_sym_3628 G) : aux_sym_6 Δ * aux_sym_6 Δ = 0 := by simp [aux_sym_6, fromBlocks_multiply]
theorem aux_eq_lem_9090 (Δ : aux_sym_3628 G) : aux_sym_6 (-Δ) = -aux_sym_6 Δ := by simp [aux_sym_6, fromBlocks_neg]
theorem aux_eq_lem_1185 (T Δ : aux_sym_3628 G) : aux_sym_9036 (T + Δ) = aux_sym_9036 T * (1 - aux_sym_6 Δ) := by
  rw [Matrix.mul_sub, Matrix.mul_one, aux_sym_9036, aux_sym_9036, aux_sym_6, fromCols_mul_fromBlocks]
  ext i (j | j) <;> simp
  ring
theorem aux_eq_lem_11737 (T Δ : aux_sym_3628 G) : aux_sym_1179 (T + Δ) = (1 + aux_sym_6 Δ) * aux_sym_1179 T := by
  rw [Matrix.add_mul, Matrix.one_mul, aux_sym_1179, aux_sym_1179, aux_sym_6, fromBlocks_mul_fromRows]
  ext (i | i) j <;> simp

def aux_sym_1305 (T : aux_sym_3628 G) : AuxNs196 G ℂ →ₗ[ℂ] aux_sym_3628 G where
  toFun A := aux_sym_9036 T * A * aux_sym_1179 T
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t A := by simp
def aux_decl_182 (T : aux_sym_3628 G) : AuxNs196 G ℂ →ₗ[ℂ] Matrix (Fin G) (aux_sym_6975 G) ℂ × Matrix (aux_sym_6975 G) (Fin G) ℂ where
  toFun A := (aux_sym_9036 T * A, A * aux_sym_1179 T)
  map_add' A B := by rw [Matrix.mul_add, Matrix.add_mul]; rfl
  map_smul' t A := by simp

theorem finrank_complex_eq_of_submodule_lem_3 (U : Submodule ℂ (AuxNs196 G ℂ)) (T : aux_sym_3628 G) : aux_sym_5170 U T = finrank ℂ (U.map (aux_sym_1305 T)) :=
  congrArg (fun V : Submodule ℂ _ => finrank ℂ V) (Submodule.span_eq (U.map (aux_sym_1305 T)))
theorem finrank_complex_eq_of_submodule_lem (U : Submodule ℂ (AuxNs196 G ℂ)) (T : aux_sym_3628 G) : aux_sym_10299 U T = finrank ℂ (U.map (aux_decl_182 T)) :=
  congrArg (fun V : Submodule ℂ _ => finrank ℂ V) (Submodule.span_eq (U.map (aux_decl_182 T)))
theorem aux_eq_lem_13396 (𝔩 : Lie G) (T : aux_sym_3628 G) : aux_sym_2832.aux_sym_5355 𝔩 T = aux_sym_5170 (aux_sym_2832.aux_sym_13 𝔩) T := by
  rw [finrank_complex_eq_of_submodule_lem_3, aux_sym_2832.aux_sym_13, Submodule.map_span, Set.image_image]
  rfl

theorem finrank_linear_map_eq_of_submodule_lem_2 {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (U : Submodule ℂ V) : finrank ℂ (U.map f) + finrank ℂ ↥(U ⊓ LinearMap.ker f) = finrank ℂ U := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f ∘ₗ U.subtype), LinearMap.range_comp, Submodule.range_subtype,
    LinearMap.ker_comp, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]

theorem linear_map_eq_of_complex_lem (T : aux_sym_3628 G) (J : AuxNs196 G ℂ) (h1 : J * aux_sym_1179 T = I • aux_sym_1179 T) (h2 : aux_sym_9036 T * J = -I • aux_sym_9036 T) (h3 : J * J = -1) :
    LinearMap.ker (aux_sym_1305 T) = LinearMap.ker (ad J * ad J - (2 * I) • ad J) ∧
    LinearMap.ker (aux_decl_182 T) = LinearMap.ker (ad J - (2 * I) • 1) := by
  have i0 : (2 * I : ℂ) ≠ 0 := by simp
  have hL : ∀ {n : Type} (Z : Matrix (aux_sym_6975 G) n ℂ), aux_sym_9036 T * Z = 0 ↔ J * Z - I • Z = 0 := fun Z => by
    refine ⟨fun h => ?_, fun h => aux_lem_114 i0 ?_⟩
    · have : Z = aux_sym_1179 T * (aux_sym_4350 G * Z) := by
        conv_lhs => rw [← Matrix.one_mul Z, ← aux_sym_3609 T, Matrix.add_mul, Matrix.mul_assoc, h, Matrix.mul_zero,
          zero_add, Matrix.mul_assoc]
      rw [this, ← Matrix.mul_assoc J, h1, Matrix.smul_mul, sub_self]
    · have := congrArg (aux_sym_9036 T * ·) h
      simp only [Matrix.mul_sub, ← Matrix.mul_assoc, h2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_zero] at this
      linear_combination (norm := module) -this
  have hR : ∀ Z : AuxNs196 G ℂ, Z * aux_sym_1179 T = 0 ↔ Z * J + I • Z = 0 := fun Z => by
    refine ⟨fun h => ?_, fun h => aux_lem_114 i0 ?_⟩
    · have : Z = Z * aux_sym_7635 G * aux_sym_9036 T := by
        conv_lhs => rw [← Matrix.mul_one Z, ← aux_sym_3609 T, Matrix.mul_add, ← Matrix.mul_assoc Z (aux_sym_1179 T), h,
          Matrix.zero_mul, add_zero, ← Matrix.mul_assoc]
      rw [this, Matrix.mul_assoc _ _ J, h2, Matrix.mul_smul, neg_smul, neg_add_cancel]
    · have := congrArg (· * aux_sym_1179 T) h
      simp only [Matrix.add_mul, Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.mul_smul, Matrix.zero_mul] at this
      linear_combination (norm := module) this
  have l1 : ∀ A, J * (J * A) = -A := fun A => by rw [← mul_assoc, h3, neg_one_mul]
  have aux_sym_1247 : ∀ A, A * J * J = -A := fun A => by rw [mul_assoc, h3, mul_neg_one]
  refine ⟨Submodule.ext fun A => ?_, Submodule.ext fun A => ?_⟩
  · show aux_sym_9036 T * A * aux_sym_1179 T = 0 ↔ ad J (ad J A) - (2 * I) • ad J A = 0
    rw [Matrix.mul_assoc, hL, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← Matrix.sub_mul, hR]
    have : ad J (ad J A) - (2 * I) • ad J A = (-2 : ℂ) • ((J * A - I • A) * J + I • (J * A - I • A)) := by
      simp only [aux_eq_lem_170, mul_sub, sub_mul, l1, aux_sym_1247, smul_mul_assoc, mul_assoc J A J]
      linear_combination (norm := module) -((2 * I_mul_I) • A)
    rw [this, smul_eq_zero, or_iff_right (by norm_num)]
  · show (aux_sym_9036 T * A, A * aux_sym_1179 T) = 0 ↔ J * A - A * J - (2 * I) • A = 0
    rw [Prod.mk_eq_zero, hL, hR]
    refine ⟨fun h => by linear_combination (norm := module) h.1 - h.2, fun h => ?_⟩
    have a := congrArg (J * ·) h
    have b := congrArg (· * J) h
    simp only [mul_sub, sub_mul, l1, aux_sym_1247, smul_mul_assoc, mul_smul_comm, mul_zero, zero_mul, mul_assoc J A J] at a b
    have c : J * A + A * J = 0 := aux_lem_114 i0 (by linear_combination (norm := module) -a - b)
    exact ⟨aux_lem_114 two_ne_zero (by linear_combination (norm := module) c + h),
      aux_lem_114 two_ne_zero (by linear_combination (norm := module) c - h)⟩

theorem shift (U : Submodule ℂ (AuxNs196 G ℂ)) (hb : ∀ A ∈ U, ∀ B ∈ U, ad A B ∈ U) (T Δ : aux_sym_3628 G) (h : aux_sym_6 Δ ∈ U) :
    aux_sym_5170 U (T + Δ) ≤ aux_sym_5170 U T ∧ aux_sym_10299 U (T + Δ) ≤ aux_sym_10299 U T := by
  have e := aux_lem_17823 Δ
  have st : ∀ A ∈ U, (1 - aux_sym_6 Δ) * A * (1 + aux_sym_6 Δ) ∈ U := fun A a => by
    convert add_mem (sub_mem a (hb _ h _ a)) (U.smul_mem (2 : ℂ)⁻¹ (hb _ h _ (hb _ h _ a))) using 1
    have : ad (aux_sym_6 Δ) (ad (aux_sym_6 Δ) A) = (2 : ℂ) • -(aux_sym_6 Δ * A * aux_sym_6 Δ) := by
      rw [two_smul]
      simp only [aux_eq_lem_170]
      linear_combination (norm := noncomm_ring) e * A + A * e
    rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, aux_eq_lem_170]
    noncomm_ring
  have e1 : (1 + aux_sym_6 Δ) * (1 - aux_sym_6 Δ) = 1 := by linear_combination (norm := noncomm_ring) -e
  simp only [finrank_complex_eq_of_submodule_lem_3, finrank_complex_eq_of_submodule_lem]
  constructor
  · refine Submodule.finrank_mono ?_
    rintro _ ⟨A, a, rfl⟩
    refine ⟨_, st A a, ?_⟩
    show aux_sym_9036 T * ((1 - aux_sym_6 Δ) * A * (1 + aux_sym_6 Δ)) * aux_sym_1179 T = aux_sym_9036 (T + Δ) * A * aux_sym_1179 (T + Δ)
    simp only [aux_eq_lem_1185, aux_eq_lem_11737, Matrix.mul_assoc]
  · let Ψ : Matrix (Fin G) (aux_sym_6975 G) ℂ × Matrix (aux_sym_6975 G) (Fin G) ℂ →ₗ[ℂ]
        Matrix (Fin G) (aux_sym_6975 G) ℂ × Matrix (aux_sym_6975 G) (Fin G) ℂ :=
      { toFun := fun p => (p.1 * (1 - aux_sym_6 Δ), (1 + aux_sym_6 Δ) * p.2)
        map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul p.1,
          Matrix.mul_add _ p.2, Prod.mk_add_mk]
        map_smul' := fun t p => by simp }
    refine le_trans (Submodule.finrank_mono ?_) (Submodule.finrank_map_le Ψ _)
    rintro _ ⟨A, a, rfl⟩
    refine ⟨_, ⟨_, st A a, rfl⟩, Prod.ext ?_ ?_⟩
    · show aux_sym_9036 T * ((1 - aux_sym_6 Δ) * A * (1 + aux_sym_6 Δ)) * (1 - aux_sym_6 Δ) = aux_sym_9036 (T + Δ) * A
      simp only [aux_eq_lem_1185, Matrix.mul_assoc, e1, Matrix.mul_one]
    · show (1 + aux_sym_6 Δ) * ((1 - aux_sym_6 Δ) * A * (1 + aux_sym_6 Δ) * aux_sym_1179 T) = A * aux_sym_1179 (T + Δ)
      simp only [aux_eq_lem_11737, ← Matrix.mul_assoc, e1, Matrix.one_mul]

theorem aux_sym_1751 (A B : AuxNs196 G ℚ) : aux_sym_2832.toC (A * B) = aux_sym_2832.toC A * aux_sym_2832.toC B := Matrix.map_mul (f := Rat.castHom ℂ)
theorem aux_sym_10480 (A B : AuxNs196 G ℚ) : aux_sym_2832.toC (A - B) = aux_sym_2832.toC A - aux_sym_2832.toC B := by ext; simp [aux_sym_2832.toC]

theorem aux_lem_9387 (𝔩 : Lie G) : ∀ A ∈ aux_sym_2832.aux_sym_13 𝔩, ∀ B ∈ aux_sym_2832.aux_sym_13 𝔩, ad A B ∈ aux_sym_2832.aux_sym_13 𝔩 := by
  have k : ∀ A : AuxNs196 G ℂ, (∀ B ∈ 𝔩, ad A (aux_sym_2832.toC B) ∈ aux_sym_2832.aux_sym_13 𝔩) → ∀ B ∈ aux_sym_2832.aux_sym_13 𝔩, ad A B ∈ aux_sym_2832.aux_sym_13 𝔩 := fun A h =>
    show aux_sym_2832.aux_sym_13 𝔩 ≤ (aux_sym_2832.aux_sym_13 𝔩).comap (ad A) from Submodule.span_le.2 (by rintro _ ⟨B, b, rfl⟩; exact h B b)
  refine fun A a => k A fun B b => ?_
  have := neg_mem (k (aux_sym_2832.toC B) (fun C c => Submodule.subset_span ⟨_, 𝔩.lie_mem b c, by
    rw [Ring.lie_def, aux_sym_10480, aux_sym_1751, aux_sym_1751, aux_eq_lem_170]⟩) A a)
  rwa [aux_eq_lem_170, neg_sub] at this

theorem aux_le_lem_10356 (𝔩 : Lie G) : aux_sym_2832.aux_sym_13 𝔩 ≤ aux_sym_2528 (aux_sym_2832.aux_sym_13 𝔩) := Submodule.span_le.2 (by
  rintro _ ⟨B, b, rfl⟩
  refine Submodule.subset_span ⟨B, b, ?_⟩
  ext
  simp [aux_sym_4629, aux_sym_2832.toC])

theorem aux_sym_6333 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin G) R).map f = J (Fin G) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem aux_lem_22712 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a : AuxNs196 G R} (h : aux_sym_2941 a) : aux_sym_2941 (a.map f) := by
  have := congrArg (fun A : AuxNs196 G R => A.map f) h
  simpa only [aux_sym_2941, Matrix.map_add _ (map_add f), Matrix.map_mul, aux_sym_6333, transpose_map,
    Matrix.map_zero _ (map_zero f)] using this

def aux_sym_9520 (G : ℕ) : Submodule ℂ (AuxNs196 G ℂ) where
  carrier := {a | aux_sym_2941 a}
  add_mem' a b := by
    simp only [Set.mem_setOf_eq, aux_sym_2941, transpose_add] at a b ⊢
    linear_combination (norm := noncomm_ring) a + b
  zero_mem' := by simp [aux_sym_2941]
  smul_mem' t A a := by
    simp only [Set.mem_setOf_eq, aux_sym_2941, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add] at a ⊢
    rw [a, smul_zero]
end

variable {g r : ℕ}

theorem aux_eq_lem_2315 {R : Type} {A B : AuxNs196 (g + r) R} (h : ∀ x y, A (aux_sym_7858 g r x) (aux_sym_7858 g r y) = B (aux_sym_7858 g r x) (aux_sym_7858 g r y)) :
    A = B := by
  ext i j
  obtain ⟨i, rfl⟩ := (aux_sym_7858 g r).surjective i
  obtain ⟨j, rfl⟩ := (aux_sym_7858 g r).surjective j
  exact h i j

theorem aux_eq_lem_5852 {R : Type} [Field R] (c : R) (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (S : aux_sym_2832.AuxNs4330 r R) (x y) :
    aux_sym_241 c a v S (aux_sym_7858 g r x) (aux_sym_7858 g r y) = fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) R)) 0)
      (fromBlocks (-c • 1) S 0 (c • 1)) x y := by
  simp only [aux_sym_241, aux_sym_7739, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]

theorem aux_eq_lem_12282 {R S : Type} [Field R] [Field S] (f : R →+* S) (c : R) (a : AuxNs196 g R) (v : aux_sym_8656 g r R) (s : aux_sym_2832.AuxNs4330 r R) :
    (aux_sym_241 c a v s).map f = aux_sym_241 (f c) (a.map f) (v.map f) (s.map f) := by
  refine aux_eq_lem_2315 fun x y => ?_
  rw [Matrix.map_apply, aux_eq_lem_5852, aux_eq_lem_5852, ← aux_sym_6333 f, ← transpose_map, ← Matrix.map_mul]
  generalize vᵀ * J (Fin g) R = w
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite f]

def linearMapDef_123 (g r : ℕ) (R : Type) [Field R] : (R × AuxNs196 g R × aux_sym_8656 g r R × aux_sym_2832.AuxNs4330 r R) →ₗ[R] AuxNs196 (g + r) R where
  toFun p := aux_sym_241 p.1 p.2.1 p.2.2.1 p.2.2.2
  map_add' p q := aux_eq_lem_2315 fun x y => by
    simp only [Matrix.add_apply, aux_eq_lem_5852]
    rcases x with x | x | x <;> rcases y with y | y | y <;> simp [Matrix.add_mul, add_mul, add_comm]
  map_smul' t p := aux_eq_lem_2315 fun x y => by
    simp only [Matrix.smul_apply, aux_eq_lem_5852]
    rcases x with x | x | x <;> rcases y with y | y | y <;> simp [mul_assoc]

def matrixLinearMapDef_5 (g r : ℕ) (R : Type) [Field R] : aux_sym_8656 g r R →ₗ[R] aux_sym_8656 g r R →ₗ[R] aux_sym_2832.AuxNs4330 r R := LinearMap.mk₂ R aux_sym_6869
  (fun p p' q => by simp only [aux_sym_6869, transpose_add, Matrix.mul_add, Matrix.add_mul]; abel)
  (fun t p q => by simp [aux_sym_6869, smul_sub])
  (fun p q q' => by simp only [aux_sym_6869, transpose_add, Matrix.mul_add, Matrix.add_mul]; abel)
  (fun t p q => by simp [aux_sym_6869, smul_sub])

theorem aux_lem_8514 (m1 : auxDef_11792) {A : AuxNs196 (g + r) ℚ} (h : auxDef_2505 A) : ∃ c a v S, aux_sym_2941 a ∧ A = aux_sym_241 c a v S := by
  obtain ⟨h1, c, h2⟩ := h
  obtain ⟨a, v, S, aux_sym_5336, -, aux_sym_5555⟩ := ((m1 g r).2.1 ℚ A (-c)).1 ⟨h1, by simpa using h2⟩
  exact ⟨_, a, v, S, aux_sym_5336, aux_sym_5555⟩

def aux_decl_285 (m1 : auxDef_11792) (𝔥 : Lie (g + r)) (hp : ∀ A ∈ 𝔥, auxDef_2505 A) : aux_sym_190 (aux_sym_6975 (g + r)) (aux_sym_6975 g) (Fin r) where
  el := linearMapDef_123 g r ℂ
  aux_sym_6869 := matrixLinearMapDef_5 g r ℂ
  sp := aux_sym_9520 g
  h := aux_sym_2832.aux_sym_13 𝔥
  alt p := sub_self _
  inj c a b S h := (((m1 g r).1 ℂ c 0 0 a 0 b 0 S 0).2.1.1 (h.trans (map_zero (linearMapDef_123 g r ℂ)).symm)).2
  aux_sym_1028 c a b S c' a' b' S' h h' := ((m1 g r).1 ℂ c c' 0 a a' b b' S S').2.2.2.2 h h'
  conj c a b S := aux_eq_lem_12282 (starRingEnd ℂ) c a b S
  fld_1476 a h a' h' := by
    have k : aux_sym_2941 a := h
    have k' : aux_sym_2941 a' := h'
    show aux_sym_2941 (a * a' - a' * a)
    simp only [aux_sym_2941, transpose_sub, transpose_mul] at k k' ⊢
    linear_combination (norm := noncomm_ring) a'ᵀ * k - aᵀ * k' - k' * a + k * a'
  par A h := by
    have : aux_sym_2832.aux_sym_13 𝔥 ≤ ((aux_sym_9520 g).comap (LinearMap.fst ℂ _ _ ∘ₗ LinearMap.snd ℂ _ _)).map (linearMapDef_123 g r ℂ) :=
      Submodule.span_le.2 (by
        rintro _ ⟨B, b, rfl⟩
        obtain ⟨c, a, v, S, k, rfl⟩ := aux_lem_8514 m1 (hp B b)
        exact ⟨(_, _, _, _), aux_lem_22712 (Rat.castHom ℂ) k, (aux_eq_lem_12282 (Rat.castHom ℂ) c a v S).symm⟩)
    obtain ⟨p, k, rfl⟩ := this h
    exact ⟨_, _, _, _, k, rfl⟩
  hb := aux_lem_9387 𝔥
  hc := aux_le_lem_10356 𝔥

theorem aux_lem_7235 {l m n : Type} [Fintype m] (A : Matrix l m ℝ) (B : Matrix m n ℝ) : aux_sym_267 (A * B) = aux_sym_267 A * aux_sym_267 B :=
  Matrix.map_mul (f := ofRealHom)

theorem aux_eq_lem_8423 (aux_sym_3185 : auxDef_11251) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) :
    aux_sym_8744 T * aux_sym_1179 T = I • aux_sym_1179 T ∧ aux_sym_9036 T * aux_sym_8744 T = -I • aux_sym_9036 T ∧ aux_sym_8744 T * aux_sym_8744 T = -1 := by
  obtain ⟨d, k, -⟩ := aux_sym_3185 g r T h
  have u := mul_nonsing_inv _ d.isUnit
  have u' := nonsing_inv_mul _ d.isUnit
  refine ⟨((k _).2 rfl).1, ?_, ?_⟩
  · have z : ∀ Z : aux_sym_3628 (g + r), fromCols (0 : aux_sym_3628 (g + r)) Z * (fromBlocks (I • 1) 0 0 (-I • 1) : AuxNs196 (g + r) ℂ) =
        -I • fromCols (0 : aux_sym_3628 (g + r)) Z := fun Z => by
      rw [fromCols_mul_fromBlocks]
      ext i (j | j) <;> simp
    have : aux_sym_9036 T * aux_sym_7649 T * (fromBlocks (I • 1) 0 0 (-I • 1) : AuxNs196 (g + r) ℂ) = -I • (aux_sym_9036 T * aux_sym_7649 T) := by
      rw [aux_sym_7649, mul_fromCols, aux_eq_zero_lem_1882]
      exact z _
    rw [aux_sym_8744, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.smul_mul, Matrix.mul_assoc, u, Matrix.mul_one]
  · have : (fromBlocks (I • 1) 0 0 (-I • 1) : AuxNs196 (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = -1 := by
      rw [← fromBlocks_one, fromBlocks_neg]
      simp [fromBlocks_multiply, smul_smul]
    rw [aux_sym_8744]
    generalize (fromBlocks (I • 1) 0 0 (-I • 1) : AuxNs196 (g + r) ℂ) = D at this
    linear_combination (norm := noncomm_ring) (aux_sym_7649 T * D) * u' * (D * (aux_sym_7649 T)⁻¹) + aux_sym_7649 T * this * (aux_sym_7649 T)⁻¹ - u

theorem aux_sym_7325 (l1 : AuxNs382) (m1 : auxDef_11792) (aux_sym_3185 : auxDef_11251) (𝔥 : Lie (g + r)) (hp : ∀ A ∈ 𝔥, auxDef_2505 A) {T : aux_sym_3628 (g + r)}
    (h : T ∈ aux_sym_10858 g r) : ∃ x y, (aux_decl_285 m1 𝔥 hp).AuxNs5672 (aux_sym_8744 T) (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) x y := by
  obtain ⟨aux_sym_5336, aux_sym_5555, -⟩ := (l1 g).1 (aux_sym_358 T) h.2
  have sq : aux_sym_267 (aux_sym_822 (aux_sym_358 T)) * aux_sym_267 (aux_sym_822 (aux_sym_358 T)) = -1 := by
    rw [← aux_lem_7235, aux_sym_5336]
    ext i j
    simp [aux_sym_267, one_apply, apply_ite]
  refine ⟨_, _, (aux_sym_3185 g r T h).2.2.1, (aux_eq_lem_8423 aux_sym_3185 h).2.2, sq, by ext; simp [aux_sym_4629, aux_sym_267], aux_lem_22712 ofRealHom aux_sym_5555, ?_⟩
  rw [aux_lem_7235, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc, sq, Matrix.neg_mul, Matrix.one_mul]
  linear_combination (norm := module) I_mul_I • aux_sym_267 (aux_sym_4028 T)

def linearMapDef_41 (g r : ℕ) (R : Type) [Field R] : AuxNs196 (g + r) R →ₗ[R] AuxNs196 g R where
  toFun := aux_sym_8626
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem aux_iff_lem_1018 (l1 : AuxNs382) (aux_sym_2187 : aux_sym_6390) (aux_sym_9088 : AuxNs5361) (m1 : auxDef_11792) (aux_sym_3185 : auxDef_11251) (aux_sym_5558 : auxDef_2417) (𝔥 : Lie (g + r)) (T₀ : aux_sym_3628 (g + r))
    (h₀ : aux_sym_2832.aux_sym_7570 𝔥 T₀) (T : aux_sym_3628 (g + r)) (hT : T ∈ aux_sym_10858 g r) :
    aux_sym_2832.aux_sym_7570 𝔥 T ↔ aux_sym_5170 (aux_sym_2832.aux_sym_13 𝔥) T ≤ aux_sym_5170 (aux_sym_2832.aux_sym_13 𝔥) T₀ ∧ aux_sym_10299 (aux_sym_2832.aux_sym_13 𝔥) T ≤ aux_sym_10299 (aux_sym_2832.aux_sym_13 𝔥) T₀ := by
  obtain ⟨a1, hp, a3⟩ := h₀
  obtain ⟨x₀, y₀, P₀⟩ := aux_sym_7325 l1 m1 aux_sym_3185 𝔥 hp a1
  obtain ⟨x, y, P⟩ := aux_sym_7325 l1 m1 aux_sym_3185 𝔥 hp hT
  have aux_sym_1009 : ∀ T ∈ aux_sym_10858 g r, aux_sym_5170 (aux_sym_2832.aux_sym_13 𝔥) T + finrank ℂ ((aux_decl_285 m1 𝔥 hp).AuxNs187 (aux_sym_8744 T)) = finrank ℂ (aux_sym_2832.aux_sym_13 𝔥) ∧
      aux_sym_10299 (aux_sym_2832.aux_sym_13 𝔥) T + finrank ℂ ((aux_decl_285 m1 𝔥 hp).AuxNs249 (aux_sym_8744 T)) = finrank ℂ (aux_sym_2832.aux_sym_13 𝔥) := fun T h => by
    obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_eq_lem_8423 aux_sym_3185 h
    obtain ⟨c1, c2⟩ := linear_map_eq_of_complex_lem T _ aux_sym_8407 aux_sym_6691 aux_sym_5404
    rw [finrank_complex_eq_of_submodule_lem_3, finrank_complex_eq_of_submodule_lem, aux_sym_190.AuxNs187, aux_sym_190.AuxNs249, ← c1, ← c2]
    exact ⟨finrank_linear_map_eq_of_submodule_lem_2 _ _, finrank_linear_map_eq_of_submodule_lem_2 _ _⟩
  obtain ⟨r1, r2⟩ := aux_sym_1009 T hT
  obtain ⟨aux_sym_1252, aux_sym_8663⟩ := aux_sym_1009 T₀ a1
  refine ⟨fun h => ?_, fun h => ⟨hT, hp, ?_⟩⟩
  · have e := ((aux_sym_5558 g r 𝔥 T₀ ⟨a1, hp, fun A a => aux_lem_9387 𝔥 _ a3 _ (Submodule.subset_span ⟨A, a, rfl⟩)⟩).2.1 T
      ⟨hT, sub_mem h.2.2 a3⟩).2.2
    rw [aux_eq_lem_13396, aux_eq_lem_13396] at e
    have := (P₀.aux_sym_158 P h.2.2).1
    omega
  have hf := (P.aux_sym_158 P₀ a3).2 (by omega)
  have aux_sym_9551 : ∀ (R : Type) [Field R] (c : R) (a : AuxNs196 g R) (v : aux_sym_8656 g r R) S, aux_sym_8626 (aux_sym_241 c a v S) = a :=
    fun R _ c a v S => ((m1 g r).1 R c 0 0 a 0 v 0 S 0).2.2.1
  let 𝔨 : Lie g :=
    { 𝔥.toSubmodule.map (linearMapDef_41 g r ℚ) with
      lie_mem' := by
        rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
        refine ⟨_, 𝔥.lie_mem a b, ?_⟩
        obtain ⟨c, a', v, S, k, rfl⟩ := aux_lem_8514 m1 (hp A a)
        obtain ⟨c', b', v', S', k', rfl⟩ := aux_lem_8514 m1 (hp B b)
        show aux_sym_8626 (_ * _ - _ * _) = aux_sym_8626 _ * aux_sym_8626 _ - aux_sym_8626 _ * aux_sym_8626 _
        rw [((m1 g r).1 ℚ c c' 0 a' b' v v' S S').2.2.2.2 k k', aux_sym_9551, aux_sym_9551, aux_sym_9551] }
  have aux_sym_3549 : aux_sym_9078.aux_sym_13 𝔨 = (aux_sym_2832.aux_sym_13 𝔥).map (linearMapDef_41 g r ℂ) := by
    rw [aux_sym_2832.aux_sym_13, Submodule.map_span, Set.image_image]
    show Submodule.span ℂ (_ '' (linearMapDef_41 g r ℚ '' _)) = _
    rw [Set.image_image]
    rfl
  have rk : ∀ Y, Y ∈ aux_sym_4713 𝔨 ↔ aux_sym_267 Y ∈ (aux_sym_2832.aux_sym_13 𝔥).map (linearMapDef_41 g r ℂ) := fun Y => by
    have := ((aux_sym_2187 g).2.2 𝔨).1 Y 0
    rw [show aux_sym_9078.toC (0 : AuxNs196 g ℝ) = 0 by ext; simp [aux_sym_9078.toC], smul_zero, add_zero, aux_sym_3549] at this
    exact ⟨fun k => this.2 ⟨k, zero_mem _⟩, fun k => (this.1 k).1⟩
  have aux_sym_1211 : auxDef_7669 𝔨 := by
    rintro _ ⟨A, a, rfl⟩
    obtain ⟨c, a', v, S, k, rfl⟩ := aux_lem_8514 m1 (hp A a)
    show aux_sym_2941 (aux_sym_8626 (aux_sym_241 c a' v S))
    rw [aux_sym_9551]
    exact k
  have aux_sym_2498 : aux_sym_9078.aux_sym_7570 𝔨 (aux_sym_358 T₀) := ⟨a1.2, aux_sym_1211, (rk _).2 ⟨_, a3, by rw [P₀.eq]; exact aux_sym_9551 ℂ _ _ _ _⟩⟩
  obtain ⟨-, -, n1, aux_sym_6544, -⟩ := (aux_sym_9088 g _).2.1 𝔨 aux_sym_2498
  have h_step_6638 := (aux_sym_6544 _).1 ((n1 (aux_sym_358 T)).2 ⟨hT.2, aux_sym_1211, fun A a => by
    obtain ⟨B, b, e⟩ := (rk (toR A)).1 (Submodule.subset_span ⟨A, a, rfl⟩)
    obtain ⟨c, a', v, S, -, rfl⟩ := (aux_decl_285 m1 𝔥 hp).par B b
    obtain ⟨v', S', k⟩ := P.norm hf b
    have e' : a' = aux_sym_267 (toR A) := (aux_sym_9551 ℂ c a' v S).symm.trans e
    refine (rk _).2 ⟨_, k, (aux_sym_9551 ℂ _ _ _ _).trans ?_⟩
    rw [e', aux_eq_lem_170, ← aux_lem_7235, ← aux_lem_7235]
    ext
    simp [aux_sym_267]⟩)
  obtain ⟨B, b, e⟩ := (rk _).1 h_step_6638.2.2
  obtain ⟨c, a', v, S, -, rfl⟩ := (aux_decl_285 m1 𝔥 hp).par B b
  have e' : a' = aux_sym_267 (aux_sym_822 (aux_sym_358 T)) := (aux_sym_9551 ℂ c a' v S).symm.trans e
  have w := add_mem b ((aux_decl_285 m1 𝔥 hp).h.smul_mem ((1 + c * I) / 2) (sub_mem a3 ((aux_decl_285 m1 𝔥 hp).hc _ a3)))
  rw [P₀.eq, aux_sym_190.conj, P₀.re, ← map_sub, ← map_smul, ← map_add, e'] at w
  refine P.aux_sym_208 hf (b := v + ((1 + c * I) / 2) • (x₀ - aux_sym_4629 x₀)) (S := S + ((1 + c * I) / 2) • (y₀ - aux_sym_4629 y₀)) ?_
  refine Eq.mp (congrArg (fun p => (aux_decl_285 m1 𝔥 hp).el p ∈ (aux_decl_285 m1 𝔥 hp).h) ?_) w
  refine Prod.ext ?_ (Prod.ext (by simp) rfl)
  simp only [Prod.mk_sub_mk, Prod.smul_mk, Prod.mk_add_mk, conj_I, smul_eq_mul]
  linear_combination c * I_mul_I

end aux_sym_2832.aux_sym_2962
