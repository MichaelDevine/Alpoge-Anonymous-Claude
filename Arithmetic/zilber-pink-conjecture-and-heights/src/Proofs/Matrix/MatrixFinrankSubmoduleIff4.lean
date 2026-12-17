import Proofs.Matrix.MatrixComplexFilterDefs3
import Proofs.Matrix.MatrixDetFinrank19

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_3740
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem linear_map_iff_of_matrix_submodule_lem {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℂ} :
    Y ∈ aux_sym_9204 ℂ U ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ U := aux_sym_1764.aux_sym_1381
theorem complex_iff_lem_91 {G : ℕ} {𝔩 : Lie G} {Y : AuxNs196 G ℂ} : Y ∈ aux_sym_2832.aux_sym_13 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 :=
  linear_map_iff_of_matrix_submodule_lem (U := 𝔩.toSubmodule)
theorem eq_of_linear_map_lem_84 {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : AuxNs196 G ℚ) (Y : AuxNs196 G ℂ) : (aux_sym_2832.toC A * Y).map l = A * Y.map l :=
  aux_sym_1764.eq_of_matrix_linear_map_lem_14 l A Y
theorem eq_of_linear_map_lem_82 {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : AuxNs196 G ℚ) (Y : AuxNs196 G ℂ) : (Y * aux_sym_2832.toC A).map l = Y.map l * A :=
  aux_sym_1764.eq_of_matrix_linear_map_lem_11 l Y A
theorem eq_of_linear_map_complex_lem_10 {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : AuxNs196 G ℚ) (Y : AuxNs196 G ℂ) :
    (Y * aux_sym_2832.toC A - aux_sym_2832.toC A * Y).map l = ⁅Y.map l, A⁆ := by
  rw [Ring.lie_def, ← eq_of_linear_map_lem_84, ← eq_of_linear_map_lem_82]
  ext; simp
theorem aux_sym_6333 {G : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin G) R).map f = J (Fin G) S := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite f]
theorem aux_lem_22712 {G : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {A : AuxNs196 G R} (h : aux_sym_2941 A) :
    aux_sym_2941 (A.map f) := by
  have := congrArg (fun B : AuxNs196 G R => B.map f) h
  simp only [Matrix.map_add f (map_add f), Matrix.map_mul, aux_sym_6333, Matrix.map_zero f (map_zero f), transpose_map] at this
  exact this
theorem of_linear_map_lem_22 {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) {Y : AuxNs196 G ℂ} (h : aux_sym_2941 Y) : aux_sym_2941 (Y.map l) := by
  have e : J (Fin G) ℂ = aux_sym_2832.toC (J (Fin G) ℚ) := (aux_sym_6333 (Rat.castHom ℂ)).symm
  have := congrArg (fun B : AuxNs196 G ℂ => B.map l) h
  simp only [Matrix.map_add l (map_add l), e, eq_of_linear_map_lem_84, eq_of_linear_map_lem_82, Matrix.map_zero l (map_zero l), transpose_map] at this
  exact this

def aux_sym_187 (g r : ℕ) : Lie (g + r) where
  carrier := {A | auxDef_2505 A}
  zero_mem' := ⟨by simp [aux_sym_2941], 0, by simp⟩
  add_mem' := by
    rintro A B ⟨a, c, hc⟩ ⟨b, d, hd⟩
    refine ⟨?_, c + d, fun j => by rw [add_mulVec, hc, hd, add_smul]⟩
    unfold aux_sym_2941 at *
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, a, b, add_zero]
  smul_mem' := by
    rintro t A ⟨a, c, hc⟩
    refine ⟨?_, t * c, fun j => by rw [smul_mulVec, hc, smul_smul]⟩
    unfold aux_sym_2941 at *
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, a, smul_zero]
  lie_mem' := by
    rintro A B ⟨a, c, hc⟩ ⟨b, d, hd⟩
    refine ⟨?_, 0, fun j => ?_⟩
    · unfold aux_sym_2941 at *
      have a' := eq_neg_of_add_eq_zero_left a
      have b' := eq_neg_of_add_eq_zero_left b
      rw [Ring.lie_def, transpose_sub, transpose_mul, transpose_mul, sub_mul, mul_assoc, mul_assoc, a', b', mul_neg,
        mul_neg, ← mul_assoc, ← mul_assoc, a', b']
      noncomm_ring
    · rw [Ring.lie_def, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hc, hd, mulVec_smul, mulVec_smul, hc, hd,
        smul_comm, sub_self, zero_smul]

theorem aux_lem_4348 {R : Type} [Field R] (S : AuxNs4330 r R) : aux_sym_241 (0 : R) 0 (0 : aux_sym_8656 g r R) S =
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 := by
  ext i j
  obtain ⟨x, rfl⟩ := (aux_sym_7858 g r).surjective i
  obtain ⟨y, rfl⟩ := (aux_sym_7858 g r).surjective j
  simp only [aux_sym_241, aux_sym_7739, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;> simp [aux_sym_7858]
theorem aux_eq_lem_12282 {R R' : Type} [Field R] [Field R'] (f : R → R') (h : f 0 = 0) (S : AuxNs4330 r R) :
    (aux_sym_241 (0 : R) 0 (0 : aux_sym_8656 g r R) S).map f = aux_sym_241 (0 : R') 0 (0 : aux_sym_8656 g r R') (S.map f) := by
  rw [aux_lem_4348, aux_lem_4348]
  simp only [fromBlocks_map, reindex_apply, ← submatrix_map, Matrix.map_zero f h]

theorem aux_eq_lem_1156 {G : ℕ} (T S : aux_sym_3628 G) : aux_sym_9036 T * (fromBlocks 0 S 0 0 : AuxNs196 G ℂ) * aux_sym_1179 T = S := by
  simp [aux_sym_9036, aux_sym_1179, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
theorem aux_lem_26420 {G : ℕ} {T : aux_sym_3628 G} (hT : T.IsSymm) {A : AuxNs196 G ℂ} (h : aux_sym_2941 A) : (aux_sym_9036 T * A * aux_sym_1179 T).IsSymm := by
  have e : aux_sym_9036 T = (aux_sym_1179 T)ᵀ * J (Fin G) ℂ := by
    simp [aux_sym_9036, aux_sym_1179, J, transpose_fromRows, fromCols_mul_fromBlocks, hT.eq]
  have a' : Aᵀ * J (Fin G) ℂ = -(J (Fin G) ℂ * A) := eq_neg_of_add_eq_zero_left h
  unfold Matrix.IsSymm
  rw [e, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, ← Matrix.mul_assoc Aᵀ,
    Matrix.mul_neg, a', neg_neg]
  simp only [Matrix.mul_assoc]
def matrixSubmoduleDef_4 (G : ℕ) : Submodule ℚ (Matrix (Fin G) (Fin G) ℚ) where
  carrier := {S | S.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' a b := a.add b
  smul_mem' c _ a := a.smul c
def linearMapComplexDef_49 (g r : ℕ) : aux_sym_3628 r →ₗ[ℂ] aux_sym_3628 (g + r) where
  toFun := aux_sym_161 g
  map_add' A B := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [aux_sym_161]
  map_smul' c A := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [aux_sym_161]

theorem aux_eq_lem_14854 {T : aux_sym_3628 (g + r)} (hT : T.IsSymm) : aux_sym_5355 (aux_sym_187 g r) T = (g + r) * (g + r + 1) / 2 := by
  refine aux_sym_1764.finrank_complex_eq_of_matrix_lem_2 _ _ fun x => ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨A, hA, rfl⟩ := hy
      exact aux_lem_26420 hT (aux_lem_22712 (Rat.castHom ℂ) hA.1)
    | zero => exact isSymm_zero
    | add a b _ _ ha hb => exact ha.add hb
    | smul c a _ ha => exact ha.smul c
  · have h' : x ∈ aux_sym_9204 ℂ (matrixSubmoduleDef_4 (g + r)) := linear_map_iff_of_matrix_submodule_lem.2 fun l => h.map l
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨fromBlocks 0 S 0 0, ⟨?_, 0, fun j => ?_⟩, ?_⟩
    · have hS' : Sᵀ = S := hS
      simp [aux_sym_2941, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, hS']
    · ext i
      rcases i with i | i <;> simp [low]
    · simp only [aux_sym_2832.toC, fromBlocks_map, Matrix.map_zero _ (Rat.cast_zero (α := ℂ)), aux_eq_lem_1156]

theorem aux_eq_lem_9041 (m1 : auxDef_11792) (𝔲 : Sub r) (T : aux_sym_3628 (g + r)) : aux_sym_5355 (aux_decl_215 g 𝔲) T = Module.finrank ℚ 𝔲 := by
  have ev : ∀ S : AuxNs4330 r ℚ, (aux_sym_9036 T * (aux_sym_2832.toC (aux_sym_241 0 0 (0 : aux_sym_8656 g r ℚ) S) : AuxNs196 (g + r) ℂ) : Matrix (Fin (g + r)) (aux_sym_6975 (g + r)) ℂ) * aux_sym_1179 T =
      linearMapComplexDef_49 g r (S.map Rat.cast) := fun S => by
    rw [aux_sym_2832.toC, aux_eq_lem_12282 _ Rat.cast_zero, aux_lem_4348, aux_eq_lem_1156]; rfl
  have e : (fun A : AuxNs196 (g + r) ℚ => (aux_sym_9036 T * aux_sym_2832.toC A : Matrix (Fin (g + r)) (aux_sym_6975 (g + r)) ℂ) * aux_sym_1179 T) '' (aux_decl_215 g 𝔲 : Set (AuxNs196 (g + r) ℚ)) =
      linearMapComplexDef_49 g r '' ((fun A : AuxNs4330 r ℚ => A.map (Rat.cast : ℚ → ℂ)) '' (𝔲 : Set (AuxNs4330 r ℚ))) := by
    ext Y
    constructor
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
      exact ⟨_, ⟨S, hS, rfl⟩, (ev S).symm⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨_, ((m1 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩, ev S⟩
  have hi : Function.Injective (linearMapComplexDef_49 g r) := fun S S' h => by
    ext i j
    simpa [linearMapComplexDef_49, aux_sym_161] using congrFun (congrFun h (Fin.natAdd g i)) (Fin.natAdd g j)
  rw [aux_sym_5355, e, Submodule.span_image, ← (Submodule.equivMapOfInjective _ hi _).finrank_eq]
  exact aux_sym_1764.finrank_eq_lem_46 𝔲
theorem complex_iff_lem_92 (m1 : auxDef_11792) (𝔲 : Sub r) (Y : AuxNs196 (g + r) ℂ) :
    Y ∈ aux_sym_2832.aux_sym_13 (aux_decl_215 g 𝔲) ↔ ∃ S ∈ aux_sym_9204 ℂ 𝔲, Y = aux_sym_241 0 0 0 S := by
  have lin : ∀ (t : ℂ) (S S' : AuxNs4330 r ℂ), aux_sym_241 0 0 (0 : aux_sym_8656 g r ℂ) S + t • aux_sym_241 0 0 0 S' = aux_sym_241 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using ((m1 g r).1 ℂ 0 0 t 0 0 0 0 S S').1
  have z : aux_sym_241 (0 : ℂ) 0 (0 : aux_sym_8656 g r ℂ) 0 = 0 := by rw [aux_lem_4348]; simp
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
      exact ⟨_, Submodule.subset_span ⟨S, hS, rfl⟩, aux_eq_lem_12282 _ Rat.cast_zero S⟩
    | zero => exact ⟨0, zero_mem _, z.symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨S, hS, rfl⟩ := ha
      obtain ⟨S', hS', rfl⟩ := hb
      exact ⟨S + S', add_mem hS hS', by simpa using lin 1 S S'⟩
    | smul c a _ ha =>
      obtain ⟨S, hS, rfl⟩ := ha
      exact ⟨c • S, Submodule.smul_mem _ _ hS, by simpa [z] using lin c 0 S⟩
  · rintro ⟨S, hS, rfl⟩
    exact complex_iff_lem_91.2 fun l => ((m1 g r).2.2.1 𝔲 _).2 ⟨_, linear_map_iff_of_matrix_submodule_lem.1 hS l, aux_eq_lem_12282 _ (map_zero l) S⟩

theorem aux_iff_lem_477 {G : ℕ} {𝒮 : Set (Lie G)} {A : AuxNs196 G ℚ} : A ∈ sInf 𝒮 ↔ ∀ 𝔥 ∈ 𝒮, A ∈ 𝔥 :=
  ⟨fun h _ h' => (sInf_le h' :) h, fun h => (le_sInf fun 𝔥 h' => LieSubalgebra.lieSpan_le.2
    (Set.singleton_subset_iff.2 (h 𝔥 h')) : LieSubalgebra.lieSpan ℚ _ {A} ≤ sInf 𝒮) (LieSubalgebra.subset_lieSpan rfl)⟩

theorem aux_lem_26776 (l1 : AuxNs382) (m1 : auxDef_11792) (aux_sym_9946 : auxDef_13014) (aux_sym_3185 : auxDef_11251) : finrankComplexIInfDef := by
  intro g r
  have aux_sym_8210 : ∀ T ∈ aux_sym_10858 g r, aux_sym_2941 (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) := fun T hT => aux_lem_22712 ofRealHom ((l1 g).1 _ hT.2).2.1
  have gp : ∀ T ∈ aux_sym_10858 g r, aux_sym_8744 T ∈ aux_sym_2832.aux_sym_13 (aux_sym_187 g r) := fun T hT => by
    obtain ⟨h1, h2⟩ := ((m1 g r).2.1 ℂ (aux_sym_8744 T) I).2 ⟨_, _, _, aux_sym_8210 T hT,
      ((((aux_sym_9946 g r).1 T hT).2.1.smul _).sub ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.map _).smul _)), (aux_sym_3185 g r T hT).2.2.1⟩
    refine complex_iff_lem_91.2 fun l => ⟨of_linear_map_lem_22 l h1, l (-I), fun j => funext fun a => ?_⟩
    have := congrFun (h2 j) a
    simp only [low, mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [Matrix.map_apply, this]
    by_cases e : a = .inl (Fin.natAdd g j)
    · subst e; simp
    · simp [e]
  have md' : ∀ 𝔥 : Lie (g + r), ∀ T, T ∈ submoduleComplexDef_7 𝔥 ↔ T ∈ aux_sym_10858 g r ∧ aux_sym_8744 T ∈ aux_sym_2832.aux_sym_13 𝔥 := fun 𝔥 T =>
    and_congr_right fun hT => ⟨fun ⟨A, h, h'⟩ => ((aux_sym_3185 g r T hT).2.1 A).1 h' ▸ h,
      fun h => ⟨_, h, ((aux_sym_3185 g r T hT).2.1 _).2 rfl⟩⟩
  have mono : ∀ {𝔩 𝔨 : Lie (g + r)}, 𝔩 ≤ 𝔨 → ∀ {Y}, Y ∈ aux_sym_2832.aux_sym_13 𝔩 → Y ∈ aux_sym_2832.aux_sym_13 𝔨 := fun h _ y =>
    complex_iff_lem_91.2 fun l => h (complex_iff_lem_91.1 y l)
  refine ⟨fun 𝒮 => ?_, ⟨aux_sym_187 g r, fun _ => Iff.rfl, fun T hT => ⟨⟨hT, fun _ h => h, gp T hT⟩, ?_, aux_eq_lem_14854 hT.1⟩⟩,
    fun T hT => ?_⟩
  · ext Y
    simp only [Submodule.mem_iInf, complex_iff_lem_91, aux_iff_lem_477]
    exact ⟨fun h 𝔥 h' l => h l 𝔥 h', fun h l 𝔥 h' => h 𝔥 h' l⟩
  · exact Set.ext fun T' => ⟨fun h => h.1, fun h => ⟨h, sub_mem (gp T' h) (gp T hT)⟩⟩
  have le : ∀ 𝔥, aux_sym_8744 T ∈ aux_sym_2832.aux_sym_13 𝔥 → aux_sym_2832.aux_decl_364 T ≤ 𝔥 := fun 𝔥 h => sInf_le h
  have aux_sym_7426 : aux_sym_8744 T ∈ aux_sym_2832.aux_sym_13 (aux_sym_2832.aux_decl_364 T) := complex_iff_lem_91.2 fun l => aux_iff_lem_477.2 fun 𝔥 h => complex_iff_lem_91.1 h l
  refine ⟨⟨hT, fun A h => le _ (gp T hT) h, aux_sym_7426⟩, le, fun 𝔥 h => ⟨⟨hT, h.2.1, fun A hA => complex_iff_lem_91.2 fun l => ?_⟩, ?_⟩,
    fun 𝔩 h => ⟨fun n => le _ (complex_iff_lem_91.2 fun l => ?_), fun n => ⟨hT, h, fun A hA => complex_iff_lem_91.2 fun l => ?_⟩⟩,
    fun 𝔥 h => ⟨𝔥 ⊓ aux_sym_187 g r, ⟨hT, fun _ a => a.2, ?_⟩, ?_⟩, fun 𝔲 hu => ?_⟩
  · rw [eq_of_linear_map_complex_lem_10]; exact 𝔥.lie_mem (complex_iff_lem_91.1 h.2.2 l) hA
  · ext T'
    rw [md']
    exact and_congr_right fun _ => ⟨fun a => by simpa using add_mem a h.2.2, fun a => sub_mem a h.2.2⟩
  · exact (𝔩.mem_normalizer_iff _).2 fun A hA => eq_of_linear_map_complex_lem_10 l A _ ▸ complex_iff_lem_91.1 (n.2.2 A hA) l
  · rw [eq_of_linear_map_complex_lem_10]; exact (𝔩.mem_normalizer_iff _).1 (n (complex_iff_lem_91.1 aux_sym_7426 l)) A hA
  · exact complex_iff_lem_91.2 fun l => ⟨complex_iff_lem_91.1 ((md' _ _).1 h).2 l, complex_iff_lem_91.1 (gp T hT) l⟩
  · ext T'
    rw [md', md']
    exact and_congr_right fun h' => ⟨mono inf_le_left, fun a => complex_iff_lem_91.2 fun l => ⟨complex_iff_lem_91.1 a l, complex_iff_lem_91.1 (gp T' h') l⟩⟩
  have up : aux_decl_215 g 𝔲 ≤ aux_sym_187 g r := fun A hA => by
    obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨h1, h2⟩ := ((m1 g r).2.1 ℚ _ 0).2 ⟨0, 0, S, by simp [aux_sym_2941], hu S hS, rfl⟩
    exact ⟨h1, _, h2⟩
  have sub : ∀ (a a' : AuxNs196 g ℂ) (v v' : aux_sym_8656 g r ℂ) (S S' : AuxNs4330 r ℂ),
      aux_sym_241 I a v S - aux_sym_241 I a' v' S' = aux_sym_241 0 (a - a') (v - v') (S - S') := fun a a' v v' S S' => by
    simpa [sub_eq_add_neg] using ((m1 g r).1 ℂ I I (-1) a a' v v' S S').1
  obtain ⟨p1, p2, -, aux_sym_2364⟩ := (aux_sym_9946 g r).1 T hT
  refine ⟨⟨hT, fun A h => sup_le (le _ (gp T hT)) up h, mono le_sup_left aux_sym_7426⟩, ⟨hT, up, fun A hA => ?_⟩,
    aux_eq_lem_9041 m1 𝔲 T, Set.ext fun T' => ⟨fun ⟨hT', h⟩ => ?_, ?_⟩⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    rw [aux_sym_2832.toC, aux_eq_lem_12282 _ Rat.cast_zero, (aux_sym_3185 g r T hT).2.2.1,
      ((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (aux_sym_8210 T hT) (by simp [aux_sym_2941])]
    exact (complex_iff_lem_92 m1 𝔲 _).2 ⟨-((2 * I) • S.map Rat.cast),
      neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, hS, rfl⟩)), by simp [aux_sym_6869]⟩
  · obtain ⟨S, hS, e⟩ := (complex_iff_lem_92 m1 𝔲 _).1 h
    rw [(aux_sym_3185 g r T hT).2.2.1, (aux_sym_3185 g r T' hT').2.2.1, sub, ((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
    obtain ⟨-, e1, e2, aux_sym_7858⟩ := e
    have t1 : aux_sym_358 T' = aux_sym_358 T := (l1 g).2.1 hT'.2 hT.2 (by
      ext i j
      exact ofReal_injective (congrFun (congrFun (sub_eq_zero.1 e1) i) j))
    have t2 : aux_sym_4028 T' = aux_sym_4028 T := by
      ext i j
      simpa [aux_sym_267] using congrArg im (congrFun (congrFun (sub_eq_zero.1 e2) i) j)
    rw [t1, t2, sub_sub_sub_cancel_right, ← smul_sub] at aux_sym_7858
    refine ⟨(2 * I)⁻¹ • S, Submodule.smul_mem _ _ hS, ?_⟩
    rw [aux_sym_2364, ← aux_sym_7858, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_smul, add_sub_cancel, ← t1, ← t2]
    exact ((aux_sym_9946 g r).1 T' hT').1.symm
  · rintro ⟨S, hS, rfl⟩
    have hs : S.IsSymm := by
      ext i j
      refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => ?_)
      rw [map_sub]
      exact sub_eq_zero.2 ((hu _ (linear_map_iff_of_matrix_submodule_lem.1 hS l)).apply i j)
    obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, -⟩ := (aux_sym_9946 g r).2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T) _ (p2.add hs)
    rw [← aux_sym_2364] at aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620
    refine ⟨aux_sym_1323, (complex_iff_lem_92 m1 𝔲 _).2 ⟨(2 * I) • S, Submodule.smul_mem _ _ hS, ?_⟩⟩
    rw [(aux_sym_3185 g r T hT).2.2.1, (aux_sym_3185 g r _ aux_sym_1323).2.2.1, sub, aux_sym_1492, aux_sym_4257, aux_sym_9620, sub_self, sub_self, sub_sub_sub_cancel_right,
      ← smul_sub, add_sub_cancel_left]

theorem aux_sym_10889 : AuxStruct184 → aux_sym_2832.auxDef_11792 → aux_sym_2832.auxDef_12460 → aux_sym_2832.auxDef_13014 → aux_sym_2832.auxDef_11251 → aux_sym_2832.finrankComplexIInfDef :=
  fun G m1 _ aux_sym_9946 aux_sym_3185 => aux_lem_26776 G.f.fld_267 m1 aux_sym_9946 aux_sym_3185

end aux_sym_2832.aux_sym_3740
