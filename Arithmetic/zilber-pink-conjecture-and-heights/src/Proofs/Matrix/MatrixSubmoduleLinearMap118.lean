import Proofs.Matrix.MatrixDetFinrankIff3

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_10200
open Matrix Complex aux_sym_9078 aux_sym_2832.aux_sym_6390 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (aux_sym_8656 g r ℚ)} {L : Sub r} {T T' : aux_sym_3628 (g + r)}

def AuxStruct77 (𝔩 : Lie (g + r)) (𝔥 : Lie g) (B : Submodule ℚ (aux_sym_8656 g r ℚ)) (L : Sub r) : Prop :=
  ∀ a v S, aux_sym_241 0 a v S ∈ 𝔩 ↔ a ∈ 𝔥 ∧ v ∈ B ∧ S ∈ L
def aux_sym_3759 (𝔥 : Lie g) (B : Submodule ℚ (aux_sym_8656 g r ℚ)) (L : Sub r) (T : aux_sym_3628 (g + r)) : Prop :=
  aux_sym_9078.aux_sym_5787 𝔥 (aux_sym_358 T) ∧ (∀ b ∈ B, aux_sym_822 (aux_sym_358 T) * aux_sym_4062 b ∈ aux_sym_9204 ℝ B ∧ aux_sym_6869 (aux_sym_4028 T) (aux_sym_4062 b) ∈ aux_sym_9204 ℝ L) ∧ ∀ a ∈ 𝔥, toR a * aux_sym_4028 T ∈ aux_sym_9204 ℝ B

theorem AuxStruct77.aux_sym_135 (h : AuxStruct77 𝔩 𝔥 B L) {a : AuxNs196 g ℝ} {v : aux_sym_8656 g r ℂ} {S : AuxNs4330 r ℂ} :
    aux_sym_241 0 (aux_sym_267 a) v S ∈ aux_sym_2832.aux_sym_13 𝔩 ↔ a ∈ aux_sym_4713 𝔥 ∧ v ∈ aux_sym_9204 ℂ B ∧ S ∈ aux_sym_9204 ℂ L := by
  refine Iff.trans ?_ (and_congr_left' (aux_iff_lem_953 (U := 𝔥.toSubmodule)))
  refine (linear_map_iff_of_matrix_lem (U := 𝔩.toSubmodule)).trans ?_
  simp only [linear_map_iff_of_matrix_lem, ← forall_and]
  refine forall_congr' fun φ => ?_
  rw [show (aux_sym_241 0 (aux_sym_267 a) v S).map φ = _ from aux_eq_lem_12282 φ.toAddMonoidHom _ _ _ _, map_zero]
  exact h _ _ _

theorem complex_eq_lem_538 (c : ℚ) (a : AuxNs196 g ℚ) (v : aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ) :
    toC (aux_sym_241 c a v S) = aux_sym_241 (c : ℂ) (aux_sym_267 (toR a)) (aux_sym_267 (aux_sym_4062 v)) (aux_sym_267 (aux_sym_4062 S)) :=
  (aux_eq_lem_12282 (Rat.castHom ℂ).toAddMonoidHom c a v S).trans (by congr 1 <;> ext <;> simp [rc, aux_sym_4062, toR])

theorem aux_lem_7235 {l m n : Type} [Fintype m] (x : Matrix l m ℝ) (y : Matrix m n ℝ) : aux_sym_267 (x * y) = aux_sym_267 x * aux_sym_267 y :=
  Matrix.map_mul (f := ofRealHom)
theorem eq_of_matrix_lem_208 {m n : Type} (x y : Matrix m n ℝ) : aux_sym_267 (x - y) = aux_sym_267 x - aux_sym_267 y := by ext; simp [aux_sym_267]
theorem matrix_eq_zero_lem_5 {m n : Type} : aux_sym_267 (0 : Matrix m n ℝ) = 0 := by ext; simp [aux_sym_267]
theorem matrix_eq_zero_lem_8 {m n : Type} : aux_sym_4062 (0 : Matrix m n ℚ) = 0 := by ext; simp [aux_sym_4062]
theorem aux_eq_lem_8070 (v w : aux_sym_8656 g r ℝ) : aux_sym_267 (aux_sym_6869 v w) = aux_sym_6869 (aux_sym_267 v) (aux_sym_267 w) := aux_eq_lem_7659 ofRealHom v w
theorem mem_of_matrix_lem_39 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {A} (h : A ∈ U) : aux_sym_4062 A ∈ aux_sym_9204 ℝ U :=
  Submodule.subset_span (Set.mem_image_of_mem _ h)

theorem aux_mem_lem_749 (h : AuxNs2322 𝔥 B L) {a : AuxNs196 g ℝ} {v : aux_sym_8656 g r ℝ} (ha : a ∈ aux_sym_4713 𝔥) (aux_sym_6589 : v ∈ aux_sym_9204 ℝ B) : a * v ∈ aux_sym_9204 ℝ B := by
  refine mem_of_matrix_submodule_lem_15 (U := 𝔥.toSubmodule) (V := aux_sym_9204 ℝ B) (mulRightLinearMap _ ℝ v) (fun A hA => ?_) ha
  refine mem_of_matrix_submodule_lem_15 (V := aux_sym_9204 ℝ B) (mulLeftLinearMap _ ℝ (A.map Rat.cast)) (fun b hb => ?_) aux_sym_6589
  exact (congrArg (· ∈ aux_sym_9204 ℝ B) (Matrix.map_mul (f := Rat.castHom ℝ))).mp (mem_of_matrix_lem_39 (h.2.2.1 A hA b hb))
theorem aux_mem_lem_1872 (h : AuxNs2322 𝔥 B L) {v w : aux_sym_8656 g r ℝ} (aux_sym_6589 : v ∈ aux_sym_9204 ℝ B) (hw : w ∈ aux_sym_9204 ℝ B) : aux_sym_6869 v w ∈ aux_sym_9204 ℝ L := by
  refine mem_of_matrix_submodule_lem_15 (V := aux_sym_9204 ℝ L) ((matrixLinearMapDef_5 ℝ).flip w) (fun A hA => ?_) aux_sym_6589
  refine mem_of_matrix_submodule_lem_15 (V := aux_sym_9204 ℝ L) (matrixLinearMapDef_5 ℝ (A.map Rat.cast)) (fun b hb => ?_) hw
  exact (congrArg (· ∈ aux_sym_9204 ℝ L) (aux_eq_lem_7659 (Rat.castHom ℝ) A b)).mp (mem_of_matrix_lem_39 (h.2.2.2 A hA b hb))
theorem aux_sym_3759.aux_decl_404 (h : aux_sym_3759 𝔥 B L T) {b : aux_sym_8656 g r ℝ} (hb : b ∈ aux_sym_9204 ℝ B) : aux_sym_822 (aux_sym_358 T) * b ∈ aux_sym_9204 ℝ B :=
  mem_of_matrix_submodule_lem_15 (V := aux_sym_9204 ℝ B) (mulLeftLinearMap _ ℝ (aux_sym_822 (aux_sym_358 T))) (fun b hb => (h.2.1 b hb).1) hb
theorem aux_sym_3759.aux_decl_460 (h : aux_sym_3759 𝔥 B L T) {b : aux_sym_8656 g r ℝ} (hb : b ∈ aux_sym_9204 ℝ B) : aux_sym_6869 (aux_sym_4028 T) b ∈ aux_sym_9204 ℝ L :=
  mem_of_matrix_submodule_lem_15 (V := aux_sym_9204 ℝ L) (matrixLinearMapDef_5 ℝ (aux_sym_4028 T)) (fun b hb => (h.2.1 b hb).2) hb
theorem aux_sym_3759.v (h : aux_sym_3759 𝔥 B L T) {a : AuxNs196 g ℝ} (ha : a ∈ aux_sym_4713 𝔥) : a * aux_sym_4028 T ∈ aux_sym_9204 ℝ B :=
  mem_of_matrix_submodule_lem_15 (U := 𝔥.toSubmodule) (V := aux_sym_9204 ℝ B) (mulRightLinearMap _ ℝ (aux_sym_4028 T)) h.2.2 ha
theorem aux_lem_4959 {a b : AuxNs196 g ℝ} (ha : aux_sym_2941 a) (hb : aux_sym_2941 b) : aux_sym_2941 (a * b - b * a) := by
  have e1 := eq_neg_of_add_eq_zero_left ha
  have e2 := eq_neg_of_add_eq_zero_left hb
  simp only [aux_sym_2941, transpose_sub, transpose_mul, sub_mul, mul_assoc, e1, e2, mul_neg]
  simp only [← mul_assoc, e1, e2]
  noncomm_ring
theorem aux_lem_26271 (h : auxDef_7669 𝔥) {a : AuxNs196 g ℝ} (ha : a ∈ aux_sym_4713 𝔥) : aux_sym_2941 a := by
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact aux_lem_22712 (Rat.castHom ℝ) (h A hA)
  | zero => exact aux_lem_26010
  | add x y _ _ a b => rw [aux_sym_2941, transpose_add, add_mul, mul_add, add_add_add_comm, a, b, add_zero]
  | smul t x _ a => rw [aux_sym_2941, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, a, smul_zero]

variable (l1 : AuxNs382) (m1 : auxDef_11792) (aux_sym_3185 : auxDef_11251) (hT : T ∈ aux_sym_10858 g r)
include m1 in
theorem aux_mem_lem_1828 (ε : Bool) (h : AuxNs2322 𝔥 B L) : AuxStruct77 (mk ε 𝔥 B L) 𝔥 B L ∧ ∀ A ∈ mk ε 𝔥 B L, auxDef_2505 A := by
  have k := ((m1 g r).2.2.2 ε 𝔥 B L h).1
  refine ⟨fun a v S => (k _).trans ⟨?_, fun e => ⟨0, fun _ => rfl, a, e.1, v, e.2.1, S, e.2.2, rfl⟩⟩, fun A hA => ?_⟩
  · rintro ⟨c, -, a', ha, v', aux_sym_6589, S', hS, e⟩
    obtain ⟨-, rfl, rfl, rfl⟩ := (aux_lem_4175 _ _ _ _ _ _ _ _ m1).1 e
    exact ⟨ha, aux_sym_6589, hS⟩
  · obtain ⟨c, -, a, ha, v, -, S, hS, e⟩ := (k A).1 hA
    exact (aux_iff_lem_698 m1).2 ⟨c, a, v, S, h.1 a ha, h.2.1 S hS, e⟩

include l1 m1 aux_sym_3185 hT
theorem eq_of_complex_lem_900 (c : ℂ) {a : AuxNs196 g ℝ} (ha : aux_sym_2941 a) (b : aux_sym_8656 g r ℂ) (S : AuxNs4330 r ℂ) :
    ∃ X Y, ⁅aux_sym_8744 T, aux_sym_241 c (aux_sym_267 a) b S⁆ = aux_sym_241 0 (aux_sym_267 (aux_sym_822 (aux_sym_358 T) * a - a * aux_sym_822 (aux_sym_358 T))) X Y := by
  rw [eq_of_matrix_lem_208, aux_lem_7235, aux_lem_7235, (aux_sym_3185 g r T hT).2.2.1]
  exact ⟨_, _, aux_lem_16282 _ _ _ _ _ _ m1 (aux_lem_22712 ofRealHom ((l1 g).1 (aux_sym_358 T) hT.2).2.1) (aux_lem_22712 ofRealHom ha)⟩

theorem aux_sym_4242 {a : AuxNs196 g ℝ} (ha : aux_sym_2941 a) (b : aux_sym_8656 g r ℝ) (S : AuxNs4330 r ℂ) : ⁅aux_sym_8744 T, aux_sym_241 0 (aux_sym_267 a) (aux_sym_267 b) S⁆ =
    aux_sym_241 0 (aux_sym_267 (aux_sym_822 (aux_sym_358 T) * a - a * aux_sym_822 (aux_sym_358 T)))
      (-(I • aux_sym_267 (a * aux_sym_4028 T) - aux_sym_267 (a * (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T))) - (I • aux_sym_267 b - aux_sym_267 (aux_sym_822 (aux_sym_358 T) * b)))
      (I • aux_sym_267 (aux_sym_6869 (aux_sym_4028 T) b) - aux_sym_267 (aux_sym_6869 (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T) b) - (2 * I) • S) := by
  rw [(aux_sym_3185 g r T hT).2.2.1, aux_lem_16282 _ _ _ _ _ _ m1 (a := aux_sym_267 _) (a' := aux_sym_267 a)
    (aux_lem_22712 ofRealHom ((l1 g).1 (aux_sym_358 T) hT.2).2.1) (aux_lem_22712 ofRealHom ha)]
  congr 1
  · rw [eq_of_matrix_lem_208, aux_lem_7235, aux_lem_7235]
  · simp only [aux_lem_7235, Matrix.mul_sub, Matrix.mul_smul, zero_smul]; abel
  · simp only [aux_eq_lem_8070]
    simp [aux_eq_lem_16168]

theorem aux_lem_32937 (hd : AuxStruct77 𝔩 𝔥 B L) (h : aux_sym_5787 𝔩 T) : aux_sym_3759 𝔥 B L T := by
  have sp : auxDef_7669 𝔥 := fun a ha => (aux_lem_8514 m1 (h.2.1 _ ((hd a 0 0).2 ⟨ha, zero_mem _, zero_mem _⟩))).1
  have k := fun a (ha : a ∈ 𝔥) b (hb : b ∈ B) => hd.aux_sym_135.1 ((congrArg (· ∈ aux_sym_2832.aux_sym_13 𝔩)
    (aux_sym_4242 l1 m1 aux_sym_3185 hT (a := toR a) (aux_lem_22712 (Rat.castHom ℝ) (sp a ha)) (aux_sym_4062 b) 0)).mp (by
      simpa only [complex_eq_lem_538, Rat.cast_zero, matrix_eq_zero_lem_8, matrix_eq_zero_lem_5, Ring.lie_def] using h.2.2 _ ((hd a b 0).2 ⟨ha, hb, zero_mem _⟩)))
  refine ⟨⟨hT.2, sp, fun a ha => (k a ha 0 (zero_mem _)).1⟩, fun b hb => ?_, fun a ha => ?_⟩
  · obtain ⟨-, aux_sym_5336, aux_sym_5555⟩ := k 0 (zero_mem _) b hb
    simp only [show toR (0 : AuxNs196 g ℚ) = 0 from matrix_eq_zero_lem_8, Matrix.zero_mul, matrix_eq_zero_lem_5, smul_zero, sub_zero, neg_zero,
      zero_sub, neg_mem_iff, aux_lem_25085] at aux_sym_5336 aux_sym_5555
    exact ⟨aux_sym_5336.2, aux_sym_5555.1⟩
  · have aux_sym_5336 := (k a ha 0 (zero_mem _)).2.1
    simp only [matrix_eq_zero_lem_8, Matrix.mul_zero, matrix_eq_zero_lem_5, smul_zero, sub_zero, neg_mem_iff, aux_lem_25085] at aux_sym_5336
    exact aux_sym_5336.1

omit m1 aux_sym_3185 in
theorem aux_sym_3759.aux_sym_8152 (h : aux_sym_3759 𝔥 B L T) {b : aux_sym_8656 g r ℝ} (hb : b ∈ aux_sym_9204 ℝ B) : aux_sym_2832.aux_sym_6869 (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T) b ∈ aux_sym_9204 ℝ L := by
  rw [aux_eq_lem_4350 ((l1 g).1 (aux_sym_358 T) hT.2).2.1]
  exact neg_mem (h.aux_decl_460 (h.aux_decl_404 hb))

theorem aux_lem_15024 (ht : AuxNs2322 𝔥 B L) (h : aux_sym_3759 𝔥 B L T) : aux_sym_5787 (mk false 𝔥 B L) T := by
  refine ⟨hT, (aux_mem_lem_1828 m1 _ ht).2, fun A hA => ?_⟩
  obtain ⟨c, hc, a, ha, b, hb, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ 𝔥 B L ht).1 A).1 hA
  rw [hc rfl, complex_eq_lem_538, Rat.cast_zero, ← Ring.lie_def, aux_sym_4242 l1 m1 aux_sym_3185 hT (a := toR a) (aux_lem_22712 (Rat.castHom ℝ) (ht.1 a ha)),
    (aux_mem_lem_1828 m1 _ ht).1.aux_sym_135]
  refine ⟨h.1.2.2 a ha, sub_mem (neg_mem (aux_lem_25085.2 ⟨h.2.2 a ha, ?_⟩)) (aux_lem_25085.2 ⟨mem_of_matrix_lem_39 hb, (h.2.1 b hb).1⟩),
    sub_mem (aux_lem_25085.2 ⟨(h.2.1 b hb).2, h.aux_sym_8152 l1 hT (mem_of_matrix_lem_39 hb)⟩) (Submodule.smul_mem _ _ (complex_of_matrix_lem_11 (mem_of_matrix_lem_39 hS)))⟩
  simpa only [Matrix.sub_mul, Matrix.mul_assoc, sub_sub_cancel] using sub_mem (h.aux_decl_404 (h.2.2 a ha)) (h.v (h.1.2.2 a ha))

omit l1 in
theorem complex_lem_94 (ht : AuxNs2322 𝔥 B L) : aux_sym_7570 (mk true 𝔥 B L) T ↔ aux_sym_9078.aux_sym_7570 𝔥 (aux_sym_358 T) ∧ aux_sym_4028 T ∈ aux_sym_9204 ℝ B ∧ aux_sym_9323 T ∈ aux_sym_9204 ℂ L := by
  have w : I • toC (aux_sym_241 1 0 (0 : aux_sym_8656 g r ℚ) 0) ∈ aux_sym_13 (mk true 𝔥 B L) := Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨_, (((m1 g r).2.2.2 _ 𝔥 B L ht).1 _).2 ⟨1, nofun, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩, rfl⟩)
  have aux_sym_4725 : 2 * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [aux_sym_7570, ← Submodule.sub_mem_iff_left _ w, (aux_sym_3185 g r T hT).2.2.1, complex_eq_lem_538, aux_sym_7385 _ _ _ _ _ m1, aux_lem_32800 _ _ _ _ _ _ _ _ m1]
  simp only [show toR (0 : AuxNs196 g ℚ) = 0 from matrix_eq_zero_lem_8, matrix_eq_zero_lem_8, matrix_eq_zero_lem_5, smul_zero, sub_zero, Rat.cast_one, mul_one,
    sub_self, (aux_mem_lem_1828 m1 _ ht).1.aux_sym_135, aux_lem_25085]
  refine ⟨fun ⟨_, _, a, ⟨b, c⟩, d⟩ => ⟨⟨hT.2, ht.1, a⟩, b, (Submodule.smul_mem_iff _ aux_sym_4725).1
    ((Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (complex_of_matrix_lem_11 (aux_mem_lem_1872 ht b c)))).1 d)⟩, fun ⟨a, b, d⟩ => ?_⟩
  have c := aux_mem_lem_749 ht a.2.2 b
  exact ⟨hT, (aux_mem_lem_1828 m1 _ ht).2, a.2.2, ⟨b, c⟩,
    sub_mem (Submodule.smul_mem _ _ d) (Submodule.smul_mem _ _ (complex_of_matrix_lem_11 (aux_mem_lem_1872 ht b c)))⟩

theorem complex_iff_lem_58 (hd : AuxStruct77 𝔩 𝔥 B L) (ht : AuxNs2322 𝔥 B L) (h : aux_sym_3759 𝔥 B L T) (hT' : T' ∈ aux_sym_10858 g r) : aux_sym_8744 T' - aux_sym_8744 T ∈ aux_sym_13 𝔩 ↔
    aux_sym_358 T' ∈ aux_sym_9078.aux_sym_179 𝔥 (aux_sym_358 T) ∧ aux_sym_4028 T' - aux_sym_4028 T ∈ aux_sym_9204 ℝ B ∧ aux_sym_9323 T' - aux_sym_9323 T ∈ aux_sym_9204 ℂ L := by
  rw [(aux_sym_3185 g r T hT).2.2.1, (aux_sym_3185 g r T' hT').2.2.1, aux_lem_32800 _ _ _ _ _ _ _ _ m1, sub_self, ← eq_of_matrix_lem_208, hd.aux_sym_135,
    sub_sub_sub_comm, ← smul_sub, ← eq_of_matrix_lem_208, ← eq_of_matrix_lem_208, aux_lem_25085, sub_sub_sub_comm, ← smul_sub, ← smul_sub, ← eq_of_matrix_lem_208,
    show aux_sym_358 T' ∈ aux_sym_9078.aux_sym_179 𝔥 (aux_sym_358 T) ↔ _ from and_iff_right hT'.2, and_assoc]
  refine and_congr_right fun a => and_congr_right fun b => ?_
  have c : aux_sym_822 (aux_sym_358 T') * aux_sym_4028 T' - aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T ∈ aux_sym_9204 ℝ B := by
    convert add_mem (add_mem (h.v a) (h.aux_decl_404 b)) (aux_mem_lem_749 ht a b) using 1
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  have d : aux_sym_6869 (aux_sym_4028 T') (aux_sym_822 (aux_sym_358 T') * aux_sym_4028 T') - aux_sym_6869 (aux_sym_4028 T) (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T) ∈ aux_sym_9204 ℝ L := by
    convert add_mem (sub_mem (h.aux_decl_460 c) (h.aux_sym_8152 l1 hT b)) (aux_mem_lem_1872 ht b c) using 1
    rw [aux_eq_lem_1383 (aux_sym_822 (aux_sym_358 T) * aux_sym_4028 T)]
    simp only [aux_eq_lem_16168, map_sub, LinearMap.sub_apply]; abel
  rw [and_iff_right c, Submodule.sub_mem_iff_left _ (Submodule.smul_mem _ _ (complex_of_matrix_lem_11 d)),
    Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)]

end aux_sym_2832.aux_sym_10200
