import Proofs.NumberField.NumberFieldMatrixTrace7
import Proofs.General.AuxLemmas34

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_2594
open Matrix Complex NumberField aux_sym_9078 aux_sym_9078.aux_sym_7320
open aux_sym_2859 (aux_sym_165 aux_sym_1914 aux_sym_529 aux_sym_7951 Std aux_decl_845)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
omit [DecidableEq ι] in
theorem eq_of_matrix_lem_247 {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × κ → R) (j : κ) :
    (fun i => (aux_sym_2926 κ A *ᵥ x) (i, j)) = A *ᵥ fun i => x (i, j) := by
  ext i
  simp [aux_sym_2926, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
omit [DecidableEq ι] in
theorem sum_eq_lem_702 (E : Matrix ι ι ℤ) (x y : ι × κ → ℝ) :
    aux_sym_165 (aux_sym_2926 κ E) x y = ∑ j, aux_sym_165 E (fun i => x (i, j)) fun i => y (i, j) := by
  have : (aux_sym_2926 κ E).map (Int.cast : ℤ → ℝ) = aux_sym_2926 κ (E.map Int.cast) := blockDiagonal_map _ _ Int.cast_zero
  simp only [aux_sym_165, this, ← eq_of_matrix_lem_247, dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_comm
theorem eq_of_matrix_lem_139 {R : Type} [CommRing R] {A : Matrix ι ι R} (h : A * A = -1) : aux_sym_2926 κ A * aux_sym_2926 κ A = -1 := by
  rw [aux_sym_2926, ← blockDiagonal_mul, ← blockDiagonal_one, ← blockDiagonal_neg]
  exact congrArg _ (funext fun _ => h)
theorem aux_lem_15216 {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} (h : aux_sym_7951 E J) : aux_sym_7951 (aux_sym_2926 κ E) (aux_sym_2926 κ J) where
  aux_sym_3752 := by
    rw [aux_sym_2926, blockDiagonal_transpose, ← blockDiagonal_neg]
    exact congrArg _ (funext fun _ => h.aux_sym_3752)
  aux_sym_3790 := by
    rw [aux_sym_2926, det_blockDiagonal, Finset.prod_const]
    exact h.aux_sym_3790.pow _
  sq := eq_of_matrix_lem_139 h.sq
  sym x y := by simp only [sum_eq_lem_702, eq_of_matrix_lem_247, h.sym fun i => x (i, _)]
  pos x hx := by
    obtain ⟨⟨i, j⟩, hp⟩ := Function.ne_iff.1 hx
    simp only [aux_sym_1914, sum_eq_lem_702, eq_of_matrix_lem_247]
    refine Finset.sum_pos' (fun l _ => ?_) ⟨j, Finset.mem_univ _, h.pos _ fun h => hp (congrFun h i)⟩
    obtain e | e := eq_or_ne (fun i => x (i, l)) 0
    exacts [by simp [e, aux_sym_165], (h.pos _ e).le]
theorem of_matrix_lem_58 {E : Matrix ι ι ℤ} (h : Std E) : Std (aux_sym_2926 κ E) := ⟨eq_of_matrix_lem_139 h.1, fun p q => by
  rw [aux_sym_2926, blockDiagonal_apply]
  split_ifs
  exacts [h.2 _ _, by simp]⟩
end

theorem of_matrix_submodule_lem_10 {K m n : Type} [Field K] [CharZero K] {U : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ}
    (h : x.map (Rat.cast : ℚ → K) ∈ aux_sym_9204 K U) : x ∈ U := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := K))
  have e : ∀ (f : K →ₗ[ℚ] ℚ) (x : Matrix m n ℚ), (x.map (Rat.cast : ℚ → K)).map f = f 1 • x := fun f x =>
    Matrix.ext fun i j => by rw [map_apply, map_apply, ← Rat.smul_one_eq_cast, map_smul]; exact mul_comm _ _
  have : ∀ y ∈ aux_sym_9204 K U, ∀ f : K →ₗ[ℚ] ℚ, y.map f ∈ U := fun y hy => by
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      exact fun f => e f x ▸ U.smul_mem _ hx
    | zero => exact fun f => Matrix.map_zero f (map_zero f) ▸ U.zero_mem
    | add a b _ _ p q => exact fun f => Matrix.map_add f (map_add f) a b ▸ U.add_mem (p f) (q f)
    | smul c a _ p => exact fun f => p (f ∘ₗ LinearMap.mulLeft ℚ c)
  simpa only [e, hf, one_smul] using this _ h f

theorem aux_sym_8489 (K : Type) {m n : Type} [Field K] {U : Submodule ℚ (Matrix m n ℚ)} {x} (h : x ∈ U) :
    x.map (Rat.cast : ℚ → K) ∈ aux_sym_9204 K U := Submodule.subset_span ⟨x, h, rfl⟩

variable {g r : ℕ}
theorem aux_eq_lem_15563 {l m n : Type} [Fintype m] (x : Matrix l m ℚ) (y : Matrix m n ℚ) : aux_sym_4062 (x * y) = aux_sym_4062 x * aux_sym_4062 y :=
  Matrix.map_mul (f := Rat.castHom ℝ)

theorem aux_lem_5212 (aux_sym_3490 : aux_sym_1764) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {U : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)}
    (st : ∀ a ∈ aux_sym_9078.aux_decl_364 τ, ∀ w ∈ U, a * w ∈ U) : ∀ w ∈ U, aux_sym_822 τ * aux_sym_4062 w ∈ aux_sym_9204 ℝ U := fun w hw =>
  (Submodule.span_le (p := (aux_sym_9204 ℝ U).comap (mulRightLinearMap _ ℝ (aux_sym_4062 w)))).2 (by
    rintro _ ⟨a, ha, rfl⟩
    change aux_sym_4062 a * aux_sym_4062 w ∈ aux_sym_9204 ℝ U
    rw [← aux_eq_lem_15563]
    exact aux_sym_8489 ℝ (st a ha w hw)) ((aux_sym_3490 g).2.2.2.2 τ h).1.2.2

theorem le_of_submodule_lem_52 (f : Frame) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {v} {v₀ v₁ : aux_sym_2832.aux_sym_8656 g r ℚ} {U U₁ : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)} (m : submoduleSumDef_5 τ v v₀ U)
    (st : ∀ a ∈ aux_sym_9078.aux_decl_364 τ, ∀ w ∈ U₁, a * w ∈ U₁) (aux_sym_6589 : v + aux_sym_4062 v₁ ∈ aux_sym_9204 ℝ U₁) : U ≤ U₁ := by
  have d := aux_sym_3693 f.aux_sym_9303 f.aux_sym_6730 (aux_decl_247 f.aux_sym_9303) g
  let c : aux_sym_2832.aux_sym_8656 g r ℝ →ₗ[ℝ] aux_sym_6975 g × Fin r → ℝ := ⟨⟨fun x p => x p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨X, hX⟩ := Finite.exists_le fun p : _ × _ => |aux_sym_2926 (Fin r) (-aux_sym_822 τ) p.1 p.2|
  obtain ⟨P, p1, p2, -, aux_sym_2364, -⟩ := (aux_sym_2859.aux_decl_150 _).choose_spec _ _ ((aux_sym_9204 ℝ U₁).map c) X (aux_lem_15216 (d.2 τ h).1.aux_sym_5331) (of_matrix_lem_58 d.1)
    (fun i j => hX (i, j)) (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 (by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨e, z, e0, hz⟩ := aux_sym_2859.aux_lem_18546 (of fun p _ : aux_sym_6975 g × Fin r => y p.1 p.2)
      refine (Submodule.smul_mem_iff _ (show (e : ℝ) ≠ 0 by positivity)).1 (Submodule.subset_span
        ⟨Submodule.mem_map_of_mem (Submodule.smul_mem _ _ (aux_sym_8489 ℝ hy)), fun p => z p p, funext fun p => ?_⟩)
      change (e : ℝ) * (y p.1 p.2 : ℝ) = (z p p : ℝ)
      exact_mod_cast (Matrix.ext_iff.2 hz p p : (e : ℚ) * y p.1 p.2 = z p p)))) (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨-aux_sym_822 τ * x, ?_, funext fun p => (congrFun (eq_of_matrix_lem_247 (-aux_sym_822 τ) (c x) p.2) p.1).symm⟩
      refine (Submodule.span_le (p := (aux_sym_9204 ℝ U₁).comap (mulLeftLinearMap _ ℝ (-aux_sym_822 τ)))).2 ?_ hx
      rintro _ ⟨w, hw, rfl⟩
      change -aux_sym_822 τ * aux_sym_4062 w ∈ aux_sym_9204 ℝ U₁
      rw [Matrix.neg_mul]
      exact neg_mem (aux_lem_5212 f.aux_sym_2854 h st w hw))
  have k : ∀ x, aux_sym_2859.aux_sym_4062 (1 - P) *ᵥ x = x - aux_sym_2859.aux_sym_4062 P *ᵥ x := fun x => by
    rw [show aux_sym_2859.aux_sym_4062 (1 - P) = 1 - aux_sym_2859.aux_sym_4062 P from (map_sub aux_sym_2859.aux_sym_8297 _ _).trans (by rw [map_one]; rfl), sub_mulVec, one_mulVec]
  have cm : (1 - P) ∈ aux_decl_845 (aux_sym_2926 (Fin r) (-aux_sym_822 τ)) := ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, mulVec_sub, mulVec_mulVec, mulVec_mulVec, show _ * aux_sym_2859.aux_sym_4062 P = _ from aux_sym_2364]
  have z := (k _).trans (sub_eq_zero.2 (p2 _ (Submodule.mem_map_of_mem aux_sym_6589)).symm)
  generalize 1 - P = Q at k cm z
  intro w hw
  obtain ⟨y, hy, e⟩ := p1 (c (aux_sym_4062 w))
  suffices H : aux_sym_2859.aux_sym_4062 Q *ᵥ c (aux_sym_4062 w) = 0 by
    obtain rfl : y = aux_sym_4062 w := Matrix.ext fun i j => congrFun (e.trans (sub_eq_zero.1 ((k _).symm.trans H)).symm) (i, j)
    exact of_matrix_submodule_lem_10 (K := ℝ) hy
  clear hy e p1 p2 aux_sym_2364 k hX d f h st aux_sym_6589
  ext ⟨a, b⟩
  have := congrFun (m.2.2 (fun j => of fun i' i => Q (i', b) (i, j)) (fun j => Matrix.ext fun i' i => by
    simpa [aux_sym_2926, mul_apply, blockDiagonal_apply, Fintype.sum_prod_type, aux_sym_2859.aux_sym_4062, -Fintype.sum_sum_type] using
      Matrix.ext_iff.2 cm (i', b) (i, j)) ⟨fun i => -∑ p, Q (i, b) p * v₁ p.1 p.2, funext fun i => by
    have := congrFun z (i, b)
    simp only [mulVec, dotProduct, map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_eq_zero_iff_eq_neg,
      Pi.zero_apply] at this
    rw [Fintype.sum_prod_type_right] at this
    rw [Finset.sum_apply]
    push_cast
    exact this⟩ w hw) a
  rw [Finset.sum_apply] at this
  change ∑ p, (Q (a, b) p : ℝ) * (w p.1 p.2 : ℝ) = 0
  rw [Fintype.sum_prod_type_right]
  exact_mod_cast this

theorem complex_mem_lem_49 {L : Sub r} {x : AuxNs4330 r ℝ} (h : x ∈ aux_sym_9204 ℝ L) : aux_sym_267 x ∈ aux_sym_9204 ℂ L :=
  (Submodule.span_le (p := ((aux_sym_9204 ℂ L).restrictScalars ℝ).comap ofRealCLM.toLinearMap.mapMatrix)).2 (by
    rintro _ ⟨y, hy, rfl⟩
    exact aux_sym_8489 ℂ hy) h

theorem mem_of_submodule_lem_29 {U : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)} {L : Sub r} {v} (h : ∀ w ∈ U, aux_sym_6869 v w ∈ L) {x} (hx : x ∈ aux_sym_9204 ℝ U) :
    aux_sym_6869 (aux_sym_4062 v) x ∈ aux_sym_9204 ℝ L := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, hw, rfl⟩ := hy
    have j : J (Fin g) ℝ = aux_sym_4062 (J (Fin g) ℚ) := by
      ext (i | i) (j | j) <;> simp [aux_sym_4062, J, one_apply] <;> split_ifs <;> simp
    convert aux_sym_8489 ℝ (h w hw)
    rw [aux_sym_6869, aux_sym_6869, Matrix.map_sub _ Rat.cast_sub, j]
    change _ = aux_sym_4062 _ - aux_sym_4062 _
    rw [aux_eq_lem_15563, aux_eq_lem_15563, aux_eq_lem_15563, aux_eq_lem_15563]
    rfl
  | zero => simp [aux_sym_6869]
  | add a b _ _ p q =>
    convert add_mem p q using 1
    simp only [aux_sym_6869, transpose_add, Matrix.add_mul, Matrix.mul_add]
    abel
  | smul c a _ p =>
    convert Submodule.smul_mem _ c p using 1
    simp only [aux_sym_6869, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

theorem le_of_submodule_complex_lem_6 {s : aux_sym_3628 r} {U : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)} {s₀ L} (m : traceSubmoduleComplexDef_3 s U s₀ L) {s₁ : AuxNs4330 r ℚ} {L₁ : Sub r}
    (aux_sym_4960 : ∀ S ∈ L₁, S.IsSymm) (b : ∀ w ∈ U, ∀ w' ∈ U, aux_sym_6869 w w' ∈ L₁) (hs : s + aux_sym_267 (aux_sym_4062 s₁) ∈ aux_sym_9204 ℂ L₁) : L ≤ L₁ := by
  refine fun S hS => (aux_sym_2859.matrix_eq_of_submodule_lem_2 L₁).le fun y hy => ?_
  obtain ⟨e, z, e0, hz⟩ := aux_sym_2859.aux_lem_18546 y
  have t : ∀ Y : AuxNs4330 r ℚ, Y.IsSymm → ((z + zᵀ).map Int.cast * Y).trace = (2 * e) * (y * Y).trace := fun Y h => by
    change (aux_sym_2859.aux_sym_3395 _ * Y).trace = _
    rw [aux_sym_2859.aux_eq_lem_3650, add_mul, trace_add, ← trace_transpose (aux_sym_2859.aux_sym_3395 zᵀ * Y), transpose_mul, h.eq, trace_mul_comm Y,
      show (aux_sym_2859.aux_sym_3395 zᵀ)ᵀ = aux_sym_2859.aux_sym_3395 z from rfl, ← hz, Matrix.smul_mul, trace_smul, smul_eq_mul]
    ring
  have o : ∀ Y ∈ L₁, ((z + zᵀ).map Int.cast * Y).trace = 0 := fun Y h => by rw [t Y (aux_sym_4960 Y h), hy Y h, mul_zero]
  have c : ∀ Y : AuxNs4330 r ℚ, ((z + zᵀ).map (Int.cast : ℤ → ℂ) * aux_sym_267 (aux_sym_4062 Y)).trace = (((z + zᵀ).map Int.cast * Y).trace : ℚ) :=
    fun Y => by simp [Matrix.trace, mul_apply, aux_sym_267, aux_sym_4062]
  have := m.2.2.2.2 (z + zᵀ) ⟨isSymm_add_transpose_self z, fun w hw w' hw' => o _ (b w hw w' hw')⟩ ⟨-_, by
    rw [Rat.cast_neg, ← c s₁, ← add_eq_zero_iff_eq_neg, ← trace_add, ← mul_add]
    refine (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ _))).2 ?_ hs
    rintro _ ⟨Y, hY, rfl⟩
    exact (c Y).trans (by rw [o Y hY, Rat.cast_zero])⟩ S hS
  rw [t S (m.2.1 S hS), trace_mul_comm] at this
  exact (mul_eq_zero.1 this).resolve_left (by positivity)

end aux_sym_2832.aux_sym_2594
