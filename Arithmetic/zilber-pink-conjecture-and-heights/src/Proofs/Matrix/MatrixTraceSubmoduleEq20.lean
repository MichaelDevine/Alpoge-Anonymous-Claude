import Proofs.IntermediateField.IntermediateFieldPolyMatrix26
import Proofs.Matrix.MatrixLinearMapRingHomNonempty
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEq58

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_5183.S
open Matrix Complex aux_sym_6671.L aux_sym_6671.LT.M
open W (aux_sym_816 aux_sym_1372 auxDef_2239 aux_sym_11009)
open aux_sym_10278 (aux_sym_9701 aux_sym_4416 AuxNs4985)
open LT.A (aux_sym_5908 aux_sym_360)
open Top.U (aux_sym_10744 aux_sym_3042)
variable {D : AuxStruct54} {J : aux_sym_3583 D.n ℝ} {E : aux_sym_6424} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : aux_sym_5908 → ι → ℤ}
  {𝔪 : Submodule ℂ (aux_sym_9930 ι)} {ρ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ}
  {z : aux_sym_5046 m ℝ} {n : aux_sym_5908 → ℤ} {K : AuxStruct41 E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : aux_sym_5908 → aux_sym_9930 ι} {c : aux_sym_5046 m ℂ}

section
variable (u v : aux_sym_5046 m ℚ) (u' v' : aux_sym_5046 m ℝ)
theorem aux_eq_lem_11993 : aux_sym_9701 (u * v) = aux_sym_9701 u * aux_sym_9701 v := Matrix.map_mul (f := Rat.castHom ℂ)
theorem aux_eq_lem_9344 : aux_sym_9701 (u + v) = aux_sym_9701 u + aux_sym_9701 v := Matrix.map_add _ Rat.cast_add _ _
theorem aux_eq_lem_8378 : aux_sym_9701 (u - v) = aux_sym_9701 u - aux_sym_9701 v := Matrix.map_sub _ Rat.cast_sub _ _
theorem aux_eq_zero_lem_1476 : aux_sym_9701 (0 : aux_sym_5046 m ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem aux_eq_lem_2924 : aux_sym_9701 uᵀ = (aux_sym_9701 u)ᵀ := rfl
theorem aux_lem_16628 : Function.Injective (aux_sym_9701 : aux_sym_5046 m ℚ → _) := map_injective Rat.cast_injective
def aux_sym_267 : aux_sym_5046 m ℝ →+* aux_sym_5046 m ℂ := ofRealHom.mapMatrix
theorem aux_lem_7522 : Function.Injective (aux_sym_267 : aux_sym_5046 m ℝ → _) := map_injective ofReal_injective
theorem aux_eq_lem_13068 : aux_sym_267 (aux_sym_1372 u) = aux_sym_9701 u := Matrix.ext fun _ _ => ofReal_ratCast _
theorem aux_lem_8939 : aux_sym_267 u'ᵀ = (aux_sym_267 u')ᵀ := rfl
theorem trace_eq_lem_46 : (aux_sym_267 u').trace = u'.trace := (ofReal_sum _ _).symm
end
theorem complex_sum_eq_lem_19 (x : aux_sym_3583 D.n ℚ) : aux_sym_9701 (∑ k, x k • ϱ k) = aux_sym_4416 ϱ (aux_sym_10744 ℂ x) := by ext; simp [aux_sym_9701, aux_sym_4416, aux_sym_10744, Matrix.sum_apply]
theorem sum_lem_71 (x : aux_sym_3583 D.n ℝ) : aux_sym_267 (∑ k, x k • aux_sym_1372 (ϱ k)) = aux_sym_4416 ϱ (aux_sym_135 x) := by ext; simp [aux_sym_267, aux_sym_9701, aux_sym_1372, aux_sym_4416, aux_sym_135, Matrix.sum_apply]
theorem aux_eq_lem_15482 (i) : aux_sym_4416 ϱ (Pi.single i 1) = aux_sym_9701 (ϱ i) := by simp [aux_sym_4416, Pi.single_apply]
theorem complex_eq_lem_153 {k : ℕ} (i : Fin k) : aux_sym_10744 ℂ (Pi.single i 1) = Pi.single i 1 := funext fun j => by simp [aux_sym_10744, Pi.single_apply, apply_ite]
theorem complex_eq_lem_386 {k : ℕ} (σ : aux_sym_5908) (x : aux_sym_3583 k ℚ) : σ ∘ aux_sym_10744 ℂ x = aux_sym_10744 ℂ x := funext fun _ => map_ratCast σ _
theorem eq_of_matrix_lem_363 {k l : ℕ} (σ : aux_sym_5908) (t : Matrix (Fin k) (Fin l) ℚ) (x) : σ ∘ (aux_sym_9701 t *ᵥ x) = aux_sym_9701 t *ᵥ σ ∘ x := Top.U.aux_sym_178 σ x
theorem complex_eq_of_matrix_lem_29 {k l : ℕ} (t : Matrix (Fin k) (Fin l) ℚ) (x) : aux_sym_9701 t *ᵥ aux_sym_10744 ℂ x = aux_sym_10744 ℂ (t *ᵥ x) := Top.U.aux_sym_2247 t x
theorem aux_eq_lem_7715 {k l : ℕ} (t : Matrix (Fin k) (Fin l) ℚ) (x) : aux_sym_135 (aux_sym_816 t x) = aux_sym_9701 t *ᵥ aux_sym_135 x :=
  funext fun i => by simp [aux_sym_135, aux_sym_816, aux_sym_9701, mulVec, dotProduct]
def aux_decl_170 (σ : aux_sym_5908) : aux_sym_9930 ι ≃+* aux_sym_9930 ι := σ.mapMatrix
theorem aux_eq_lem_2437 (σ : aux_sym_5908) (Y : aux_sym_9930 ι) : Y.map σ = aux_decl_170 σ Y := rfl
theorem aux_eq_lem_11609 (σ : aux_sym_5908) (w : ℂ) (Y : aux_sym_9930 ι) : aux_decl_170 σ (w • Y) = σ w • aux_decl_170 σ Y := Matrix.ext fun _ _ => map_mul σ _ _
theorem aux_eq_lem_11897 (σ : aux_sym_5908) (Y : aux_sym_9930 ι) : aux_decl_170 σ (aux_decl_170 σ.symm Y) = Y := (aux_decl_170 σ).apply_symm_apply Y
theorem aux_eq_lem_13765 (σ : aux_sym_5908) (Y : aux_sym_9930 ι) : aux_decl_170 σ.symm (aux_decl_170 σ Y) = Y := (aux_decl_170 σ).symm_apply_apply Y
theorem eq_of_complex_lem_802 (σ : aux_sym_5908) (d : ι → ℂ) : aux_decl_170 σ (diagonal d) = diagonal fun p => σ (d p) := diagonal_map (map_zero σ)
theorem eq_of_finset_lem_373 (σ : aux_sym_5908) (U : Finset ι) : aux_decl_170 σ (aux_decl_188 U) = aux_decl_188 U := by simp [aux_decl_188, eq_of_complex_lem_802, apply_ite σ]
theorem aux_eq_lem_13617 (σ : aux_sym_5908) (d : ι → ℤ) : aux_decl_170 σ (aux_sym_92 d) = aux_sym_92 d := by simp [aux_sym_92, eq_of_complex_lem_802]
theorem trace_eq_lem_85 (σ : aux_sym_5908) (Y : aux_sym_9930 ι) : (aux_decl_170 σ Y).trace = σ Y.trace := (map_sum σ _ _).symm
theorem eq_of_complex_lem_403 (w : ℂ) : (w • (1 : aux_sym_9930 ι)).map star = star w • 1 := Matrix.ext fun p q => by
  rw [map_apply, Matrix.smul_apply, Matrix.smul_apply, star_smul, one_apply, apply_ite star, star_one, star_zero]
theorem eq_of_finset_lem_339 (U : Finset ι) : aux_decl_188 U * aux_decl_188 U = aux_decl_188 U := by
  rw [aux_decl_188, diagonal_mul_diagonal]; congr; funext p; split_ifs <;> simp
theorem aux_eq_lem_12271 (U : Finset ι) : aux_sym_5955 U = 1 - (aux_decl_188 U + aux_decl_188 U) := by
  rw [aux_sym_5955, aux_decl_188, ← diagonal_one, diagonal_add, diagonal_sub]; congr; funext p; split_ifs <;> simp
theorem eq_of_finset_lem_432 (U : Finset ι) : aux_sym_5955 U * aux_sym_5955 U = 1 := by
  rw [aux_sym_5955, diagonal_mul_diagonal, ← diagonal_one]; congr; funext p; split_ifs <;> simp
theorem aux_iff_lem_1863 {U : Finset ι} {Y : aux_sym_9930 ι} : Y * aux_sym_5955 U = aux_sym_5955 U * Y ↔ Y * aux_decl_188 U = aux_decl_188 U * Y := by
  rw [aux_eq_lem_12271, mul_sub, sub_mul, mul_one, one_mul, sub_right_inj, mul_add, add_mul, ← two_smul ℂ, ← two_smul ℂ,
    smul_right_inj two_ne_zero]
theorem of_finset_lem_17 (U : Finset ι) : matrixDef_318 E (aux_decl_188 U) := fun p q => by
  rw [aux_decl_188, diagonal_apply]; split_ifs; exacts [one_mem _, zero_mem _, zero_mem _]
theorem of_finset_lem_180 {U : Finset ι} {e : aux_sym_5046 m ℚ} (r : aux_sym_10910 β (aux_decl_188 U) e) : Q β (fun _ => aux_decl_188 U) (aux_sym_9701 e) := (Q.aux_sym_138 r).congr fun σ => eq_of_finset_lem_373 σ U
variable (ρ) in
def aux_sym_68 (σ : aux_sym_5908) (x : aux_sym_3583 D.n ℂ) : aux_sym_9930 ι := aux_decl_170 σ (ρ (σ.symm ∘ x))
theorem sum_eq_lem_801 (σ : aux_sym_5908) (x) : aux_sym_68 ρ σ x = ∑ k, x k • (ρ (Pi.single k 1)).map σ := by
  simp only [aux_sym_68, ← aux_eq_lem_2437, aux_lem_14912 ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply]
theorem aux_lem_16120 (r : ∀ k, aux_sym_10910 β (ρ (Pi.single k 1)) (ϱ k)) (x) : Q β (fun σ => aux_sym_68 ρ σ x) (aux_sym_4416 ϱ x) :=
  (Q.aux_sym_39 (fun k => Q.aux_sym_138 (r k)) x).congr fun σ => (sum_eq_lem_801 σ x).symm
section
variable (R : aux_sym_3135 D J E h ν 𝔪 ρ)
include R
theorem complex_eq_lem_227 (σ x y) : aux_sym_68 ρ σ (ad D.L ℂ x *ᵥ y) = aux_sym_68 ρ σ x * aux_sym_68 ρ σ y - aux_sym_68 ρ σ y * aux_sym_68 ρ σ x := by
  simp only [aux_sym_68, complex_eq_lem_65, R.lie, map_sub, map_mul]
theorem aux_eq_lem_15423 {x y} (e : ∀ σ, aux_sym_68 ρ σ x = aux_sym_68 ρ σ y) : x = y := sub_eq_zero.1 (R.inj _ fun σ => by
  rw [show σ ∘ (x - y) = σ ∘ x - σ ∘ y from funext fun _ => map_sub σ _ _, map_sub]
  exact sub_eq_zero.2 ((aux_decl_170 σ.symm).injective (e σ.symm)))
theorem eq_of_complex_lem_1086 {x y} (e : ρ (aux_sym_10744 ℂ x) = ρ (aux_sym_10744 ℂ y)) : x = y := funext fun k => Rat.cast_injective (α := ℂ)
  (congrFun (aux_eq_lem_15423 R (x := aux_sym_10744 ℂ x) (y := aux_sym_10744 ℂ y) fun σ => by rw [aux_sym_68, aux_sym_68, complex_eq_lem_386, complex_eq_lem_386, e]) k)
theorem eq_zero_of_complex_lem_80 (δ : ℂ) (σ x) : (aux_sym_68 ρ (aux_sym_2528 σ) x)ᵀ * (diagonal fun p => σ (δ * h p)) + (diagonal fun p => σ (δ * h p)) * aux_sym_68 ρ σ x = 0 := by
  ext p q
  have a := fun k => congrArg σ (congrFun₂ (R.aux_sym_3752 (Pi.single k 1)) p q)
  simp only [Pi.star_single, star_one, Matrix.add_apply, mul_diagonal, diagonal_mul, conjTranspose_apply, map_add, map_mul,
    (R.mem.2.1.2.2 σ _ (R.aux_sym_6188 _ _ _)).2, Matrix.zero_apply, map_zero] at a
  simp only [sum_eq_lem_801, Matrix.add_apply, mul_diagonal, diagonal_mul, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, map_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, map_mul, show ∀ w, aux_sym_2528 σ w = star (σ w) from fun _ => rfl]
  exact Finset.sum_eq_zero fun k _ => by linear_combination x k * σ δ * a k
theorem aux_iff_lem_443 {σ : aux_sym_5908} {C : aux_sym_9930 ι} : aux_sym_1951 𝔪 (aux_decl_170 σ.symm C) ↔ ∀ x, C * aux_sym_68 ρ σ x = aux_sym_68 ρ σ x * C := by
  refine ⟨fun k x => by simpa only [map_mul, aux_eq_lem_11897] using! congrArg (aux_decl_170 σ) (k _ (R.ran _)), fun k Y y => ?_⟩
  obtain ⟨x, rfl, -⟩ := R.lift Y y
  simpa only [aux_sym_68, aux_sym_2848, map_mul, aux_eq_lem_13765] using congrArg (aux_decl_170 σ.symm) (k (σ ∘ x))
theorem aux_nonempty_lem_105 : Nonempty ι := not_isEmpty_iff.1 fun _ => R.mem.2.2.1.ne.elim fun _ k => k.2 fun _ _ => Subsingleton.elim _ _
end

variable (J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) in
structure AuxStruct224 : Prop where
  aux_sym_5355 : aux_sym_6412 J E h ν 𝔪 ρ β ϱ ψ a z n
  f : LT.M.aux_sym_2504 β γ K
  aux_sym_4055 : Q β (fun σ => σ α • 1) (aux_sym_9701 a)
  aux_sym_6886 : aux_sym_9701 ψ = AuxNs4330 β (fun σ => diagonal fun p => σ (δ * h p)) K
  al : α ∈ E ∧ star α = -α
  pr : ∀ σ τ : aux_sym_5908, σ α = τ α → ∀ x ∈ E, σ x = τ x
  sd : ∀ (σ : aux_sym_5908) p, star (σ (δ * h p)) = -σ (δ * h p)
  aux_sym_6275 : ∀ p, δ * h p ∈ E
  sg : ∀ (σ : aux_sym_5908) p, 0 < (I * σ (δ * h p)).re * (-1) ^ (n σ + ν σ p)
theorem aux_decl_203 (M : aux_sym_6412 J E h ν 𝔪 ρ β ϱ ψ a z n) : ∃ (K : AuxStruct41 E), ∃ γ α δ, AuxStruct224 J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ := by
  obtain ⟨K, γ, α, δ, aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029, aux_sym_1136, c1, c2, aux_sym_10146⟩ := M.fr
  have s := M.aux_sym_8374.1.mem.2.1.2.2
  have k := M.aux_sym_8374.1.mem.2.2.2
  refine ⟨K, γ, α, δ, M, ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩, (Q.aux_sym_138 aux_sym_4226).congr fun σ => (aux_eq_lem_11609 σ _ _).trans (by rw [map_one]),
    aux_sym_7089.trans (Finset.sum_congr rfl fun t _ => ?_), ⟨aux_sym_3940, aux_sym_1136⟩, c2, fun σ p => by
      rw [← (s σ _ (mul_mem h_step_40029 (k p).1)).2, star_mul', c1, (k p).2.1, neg_mul, map_neg], fun p => mul_mem h_step_40029 (k p).1, aux_sym_10146⟩
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _),
    show βᴴ.map (K.s t) = (β.map (K.s t))ᴴ from Matrix.ext fun p q => (s _ _ (aux_sym_8407 q p)).2]
  rfl
namespace AuxStruct224
variable (k : AuxStruct224 J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ)
include k
theorem aux_sym_4062 (x) : Q β (fun σ => aux_sym_68 ρ σ x) (aux_sym_4416 ϱ x) := aux_lem_16120 k.aux_sym_5355.aux_sym_7793 x
theorem aux_sym_9685 : Q β (fun σ => I • aux_sym_92 fun p => 2 * n σ + 1 - 2 * ν σ p) (aux_sym_267 (aux_sym_4731 ϱ z J)) := fun σ => (k.aux_sym_5355.aux_sym_9462 σ).2
theorem aux_sym_6386 : ∃ w : aux_sym_5908 → ℝ, Q β (fun σ => (I * w σ) • 1) (aux_sym_267 z) := by
  choose w e using fun σ => (k.aux_sym_5355.aux_sym_9462 σ).1
  exact ⟨w, fun σ => (e σ).trans (by rw [Matrix.smul_mul, Matrix.one_mul])⟩
theorem aux_sym_43 {w : aux_sym_5908 → ℂ} {b : aux_sym_5046 m ℂ} (u : Q β (fun σ => w σ • 1) b) (v : Q β X c) : b * c = c * b :=
  k.f.ext (u.mul v) (v.mul u) fun σ => by simp
theorem aux_decl_271 (σ : aux_sym_5908) (p) : σ (δ * h p) ≠ 0 := fun e => by simpa [e] using k.sg σ p
theorem aux_decl_27 (x y) : aux_sym_4416 ϱ (ad D.L ℂ x *ᵥ y) = aux_sym_4416 ϱ x * aux_sym_4416 ϱ y - aux_sym_4416 ϱ y * aux_sym_4416 ϱ x :=
  k.f.ext (k.aux_sym_4062 _) (((k.aux_sym_4062 x).mul (k.aux_sym_4062 y)).aux_sym_60 ((k.aux_sym_4062 y).mul (k.aux_sym_4062 x))) fun σ => complex_eq_lem_227 k.aux_sym_5355.aux_sym_8374.1 σ x y
theorem aux_sym_3752 (x) : (aux_sym_4416 ϱ x)ᵀ * aux_sym_9701 ψ + aux_sym_9701 ψ * aux_sym_4416 ϱ x = 0 := by
  rw [k.aux_sym_6886]; exact aux_eq_zero_lem_1443 (k.aux_sym_4062 x) fun σ => eq_zero_of_complex_lem_80 k.aux_sym_5355.aux_sym_8374.1 δ σ x
theorem aux_sym_8218 (e : c * aux_sym_9701 a = aux_sym_9701 a * c) : ∃ X, Q β X c := ⟨_, k.f.aux_sym_1126 k.pr k.aux_sym_4055 e⟩
theorem aux_sym_5608 (u : Q β X c) (e : ∀ x, c * aux_sym_4416 ϱ x = aux_sym_4416 ϱ x * c) (σ) : ∃ w : ℂ, X σ = w • 1 := by
  obtain ⟨w, q⟩ := k.aux_sym_5355.aux_sym_8374.2 _ ((aux_iff_lem_443 k.aux_sym_5355.aux_sym_8374.1).2 fun x => k.f.inj (u.mul (k.aux_sym_4062 x)) ((k.aux_sym_4062 x).mul u) (e x) σ)
  exact ⟨σ w, by rw [← aux_eq_lem_11897 σ (X σ), q, aux_eq_lem_11609, map_one]⟩
theorem eq_of_finset_lem_395 {U : Finset ι} {e : aux_sym_5046 m ℚ} (r : aux_sym_10910 β (aux_decl_188 U) e) : e * e = e ∧ eᵀ * ψ = ψ * e ∧ a * e = e * a := by
  have q := of_finset_lem_180 r
  refine ⟨aux_lem_16628 ((aux_eq_lem_11993 _ _).trans (k.f.ext (q.mul q) q fun _ => eq_of_finset_lem_339 U)), aux_lem_16628 ?_, aux_lem_16628 (by
    rw [aux_eq_lem_11993, aux_eq_lem_11993, k.aux_sym_43 k.aux_sym_4055 q])⟩
  rw [aux_eq_lem_11993, aux_eq_lem_11993, aux_eq_lem_2924, k.aux_sym_6886, ← mul_one (_ * AuxNs4330 _ _ _), aux_eq_lem_6940 .aux_sym_62 q, ← one_mul (AuxNs4330 β (fun σ => diagonal _) K),
    ← transpose_one (n := Fin m), aux_eq_lem_6940 q .aux_sym_62]
  simp [aux_decl_188, mul_comm]
end AuxStruct224
end aux_sym_6671.aux_sym_5183.S
