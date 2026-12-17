import Proofs.Matrix.MatrixDetFinrankEq19
import Proofs.MvPolynomial.MvpolyPolyMatrixLe30
import Proofs.Polynomial.PolyMatrixDet77
import Proofs.MvPolynomial.MvpolyMatrixSubgroup25

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_6445.AuxNs1203
open aux_sym_6671 Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_10278.A aux_sym_6671.aux_sym_6529.aux_sym_6270 Function
open W (auxDef_194 aux_sym_8415 aux_decl_190 aux_sym_816)
open aux_sym_10278 (aux_sym_3395 aux_sym_4509 AuxNs5727 aux_sym_8323)
open aux_sym_10665 (aux_sym_364 auxDef_10560)
open aux_sym_10665.P (aux_sym_4150 aux_sym_9938)
variable {D D' : AuxStruct54} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {x y : aux_sym_3583 D.n ℝ} {M N : ℕ} {γ : aux_sym_5527 D.n} {g : aux_sym_5527 D'.n}

theorem aux_iff_lem_443 (hy : y ∈ D.X) : D.aux_sym_3590 y ↔ ∀ φ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ y) *ᵥ (ψ ∘ y) = 0 := by
  refine ⟨fun c φ ψ => (Submodule.mem_bot ℚ).1 (c.2.le (Submodule.subset_span
    ⟨_, aux_lem_33201.1 (aux_lem_32166 hy).2.2 φ, _, aux_lem_33201.1 (aux_lem_32166 hy).2.2 ψ, rfl⟩)), fun e => ?_⟩
  obtain ⟨U, u, k⟩ : ∃ U : aux_sym_5898 D.n, y ∈ aux_sym_4713 U ∧ ∀ a, (∀ φ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ a *ᵥ (φ ∘ y) = 0) → ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 :=
    ⟨Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ y), aux_lem_33201.2 fun φ => Submodule.subset_span ⟨φ, rfl⟩, fun a h _ m =>
      (Submodule.span_le (p := LinearMap.ker (ad D.L ℚ a).mulVecLin)).2 (Set.range_subset_iff.2 h) m⟩
  have z : ∀ a ∈ U, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 := fun a p => k a fun φ => by rw [aux_eq_lem_10312, k _ (e φ) a p, neg_zero]
  have l : D.aux_decl_364 y ≤ U := sInf_le ⟨fun a p b q => by rw [z a p b q]; exact zero_mem _, u⟩
  exact ⟨hy, Submodule.span_eq_bot.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact z a (l p) b (l q))⟩
section
variable (h : D.Hom D' α)
include h
theorem aux_sym_41 (hy : y ∈ D.X) : aux_sym_4062 α *ᵥ y ∈ D'.X := h.2 y hy
theorem aux_eq_lem_124 (x) : ad D'.L ℝ (aux_sym_4062 α *ᵥ x) * aux_sym_4062 α = aux_sym_4062 α * ad D.L ℝ x :=
  (aux_lem_31391 (W := LinearMap.eqLocus ((mulLinearMap ℝ).flip (aux_sym_4062 α) ∘ₗ aux_sym_5248 D'.L ℝ ∘ₗ (aux_sym_4062 α).mulVecLin) (mulLinearMap ℝ (aux_sym_4062 α) ∘ₗ aux_sym_5248 D.L ℝ))).2
    (fun x _ => show ad D'.L ℝ (aux_sym_4062 α *ᵥ _) * aux_sym_4062 α = aux_sym_4062 α * ad D.L ℝ _ by rw [eq_of_matrix_lem_481, aux_eq_lem_11692, aux_eq_lem_11692, ← aux_eq_lem_15563, ← aux_eq_lem_15563, h.1]) aux_lem_29828
theorem aux_sym_10452 (y) : D'.aux_sym_905 (aux_sym_4062 α *ᵥ y) * (aux_sym_4062 α).map ofReal = (aux_sym_4062 α).map ofReal * D.aux_sym_905 y := by
  rw [AuxStruct54.aux_sym_905, AuxStruct54.aux_sym_905, complex_eq_lem_106, complex_eq_lem_106, ← aux_eq_lem_11993, ← aux_eq_lem_11993, aux_eq_lem_124 h]
theorem aux_sym_6094 (y) : D'.pm (aux_sym_4062 α *ᵥ y) * (aux_sym_4062 α).map ofReal = (aux_sym_4062 α).map ofReal * D.pm y :=
  aux_eq_lem_2081 _ (aux_eq_lem_11273 (aux_eq_lem_2081 I (aux_sym_10452 h y)) (aux_eq_lem_6751 (aux_sym_10452 h y)))
theorem aux_sym_7039 (y) : D'.aux_sym_68 (aux_sym_4062 α *ᵥ y) * (aux_sym_4062 α).map ofReal = (aux_sym_4062 α).map ofReal * D.aux_sym_68 y := by
  rw [AuxStruct54.aux_sym_68, AuxStruct54.aux_sym_68, ← neg_smul, ← neg_smul]
  exact aux_eq_lem_2081 _ (aux_eq_lem_3490 (aux_eq_lem_2081 I (aux_sym_10452 h y)) (aux_eq_lem_6751 (aux_sym_10452 h y)))
theorem aux_sym_5187 (Z) : D'.e2 ((aux_sym_4062 α).map ofReal *ᵥ Z) * (aux_sym_4062 α).map ofReal = (aux_sym_4062 α).map ofReal * D.e2 Z := by
  have c : ad D'.L ℂ ((aux_sym_4062 α).map ofReal *ᵥ Z) * (aux_sym_4062 α).map ofReal = (aux_sym_4062 α).map ofReal * ad D.L ℂ Z := by
    obtain ⟨u, v, rfl⟩ := aux_sym_9828 Z
    rw [mulVec_add, mulVec_smul, aux_sym_5935, aux_sym_5935, aux_sym_8511, aux_sym_8511, ← eq_of_matrix_lem_759, ← eq_of_matrix_lem_759]
    exact aux_eq_lem_3490 (aux_sym_10452 h u) (aux_eq_lem_2081 I (aux_sym_10452 h v))
  exact aux_eq_lem_3490 (aux_eq_lem_3490 aux_eq_lem_14783 c) (aux_eq_lem_2081 _ (aux_eq_lem_6751 c))
theorem aux_sym_8282 (hy : y ∈ D.X) (hx : x ∈ D.X) : D'.co (aux_sym_4062 α *ᵥ y) (aux_sym_4062 α *ᵥ x) = (aux_sym_4062 α).map ofReal *ᵥ D.co y x := by
  have k := aux_lem_28311 (aux_eq_lem_3490 (aux_lem_7356 (aux_sym_6094 h x) (aux_sym_6094 h y)) (aux_lem_7356 (aux_eq_lem_11273 aux_eq_lem_14783 (aux_sym_6094 h x)) (aux_eq_lem_11273 aux_eq_lem_14783 (aux_sym_6094 h y))))
    (((aux_lem_6194 D').1 _ (aux_sym_41 h hy)).2 _ (aux_sym_41 h hx)).2.2.1.isUnit (((aux_lem_6194 D).1 _ hy).2 _ hx).2.2.1.isUnit
  rw [AuxStruct54.co, AuxStruct54.co, eq_of_matrix_lem_759, aux_sym_6373 (aux_sym_6094 h x), aux_sym_6373 k, mulVec_smul]
theorem aux_sym_5455 (b : D'.y₀ = aux_sym_4062 α *ᵥ D.y₀) {f : aux_sym_3583 D'.n ℝ → ℂ} (a : f ∈ D'.aux_sym_4913) : (fun y => f (aux_sym_4062 α *ᵥ y)) ∈ D.aux_sym_4913 := by
  obtain ⟨⟨F, p, r⟩, C, c, t⟩ := a
  have e : ∀ x ∈ D.X, D'.co D'.y₀ (aux_sym_4062 α *ᵥ x) = (aux_sym_4062 α).map ofReal *ᵥ D.co D.y₀ x := fun x m => by rw [b]; exact aux_sym_8282 h aux_sym_4150 m
  refine ⟨⟨fun ξ => F ((aux_sym_4062 α).map ofReal *ᵥ ξ), p.comp (LinearMap.toContinuousLinearMap ((aux_sym_4062 α).map ofReal).mulVecLin).differentiableOn
    (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, aux_sym_41 h hx, e x hx⟩), fun x hx => (r _ (aux_sym_41 h hx)).trans (congrArg F (e x hx))⟩,
    |C| * (1 + ‖LinearMap.toContinuousLinearMap (aux_sym_4062 α).mulVecLin‖) ^ c, c, fun y hy => (t _ (aux_sym_41 h hy)).trans ?_⟩
  have t : ‖aux_sym_4062 α *ᵥ y‖ ≤ _ := (LinearMap.toContinuousLinearMap (aux_sym_4062 α).mulVecLin).le_opNorm y
  rw [mul_assoc, ← mul_pow]
  gcongr
  · exact le_abs_self C
  · nlinarith [norm_nonneg y, norm_nonneg (LinearMap.toContinuousLinearMap (aux_sym_4062 α).mulVecLin)]
theorem aux_sym_7610 (c : D.aux_sym_3590 y) : D'.aux_sym_3590 (aux_sym_4062 α *ᵥ y) := (aux_iff_lem_443 (aux_sym_41 h c.1)).2 fun φ ψ => by
  rw [eq_of_matrix_linear_map_lem_13, eq_of_matrix_linear_map_lem_13, aux_sym_6373 (h.1 _).symm, (aux_iff_lem_443 c.1).1 c, mulVec_zero]
end
theorem aux_sym_7081 {n : ℕ} (γ δ : aux_sym_5527 n) : aux_sym_3395 (γ * δ) = aux_sym_3395 γ * aux_sym_3395 δ := aux_eq_lem_4990 γ δ
theorem aux_sym_7014 {n : ℕ} : aux_sym_3395 (1 : aux_sym_5527 n) = 1 := aux_eq_lem_9070
theorem aux_sym_529 {n : ℕ} (γ : aux_sym_5527 n) : aux_sym_3395 γ * aux_sym_3395 γ⁻¹ = 1 ∧ aux_sym_3395 γ⁻¹ * aux_sym_3395 γ = 1 := aux_eq_lem_10532 γ
def aux_sym_6157 {a b : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) : Subgroup (aux_sym_5527 b × aux_sym_5527 a) where
  carrier := {p | aux_sym_3395 p.2 * α = α * aux_sym_3395 p.1}
  mul_mem' {p q} h k := show aux_sym_3395 (p.2 * q.2) * α = α * aux_sym_3395 (p.1 * q.1) by rw [aux_sym_7081, aux_sym_7081]; exact aux_lem_7356 h k
  one_mem' := show aux_sym_3395 1 * α = α * aux_sym_3395 1 by rw [aux_sym_7014, aux_sym_7014, aux_eq_lem_14783]
  inv_mem' {p} h := show aux_sym_3395 p.2⁻¹ * α = α * aux_sym_3395 p.1⁻¹ by
    rw [← Matrix.mul_one (aux_sym_3395 _ * α), ← (aux_sym_529 p.1).1, ← Matrix.mul_assoc, Matrix.mul_assoc _ α, ← show aux_sym_3395 p.2 * α = _ from h,
      ← Matrix.mul_assoc, (aux_sym_529 _).2, Matrix.one_mul]
theorem aux_eq_lem_14826 (h : aux_sym_3395 g * α = α * aux_sym_3395 γ) : aux_sym_7426 ℝ g * aux_sym_4062 α = aux_sym_4062 α * aux_sym_7426 ℝ γ := by rw [← aux_sym_6386, ← aux_sym_6386, ← aux_eq_lem_15563, ← aux_eq_lem_15563, h]
theorem aux_eq_lem_11243 (h : aux_sym_3395 g * α = α * aux_sym_3395 γ) (y) : aux_sym_47 g (aux_sym_4062 α *ᵥ y) = aux_sym_4062 α *ᵥ aux_sym_47 γ y := aux_sym_6373 (aux_eq_lem_14826 h) y
theorem aux_eq_lem_9971 (h : aux_sym_3395 g * α = α * aux_sym_3395 γ) : aux_sym_364 D' g * (aux_sym_4062 α).map ofReal = (aux_sym_4062 α).map ofReal * aux_sym_364 D γ := by
  rw [aux_eq_lem_10805, aux_eq_lem_10805, ← aux_eq_lem_11993, ← aux_eq_lem_11993, aux_eq_lem_14826 h]
theorem la (m : γ ∈ D.aux_sym_5807 M) : auxDef_4889 D.L D.y₀ γ := (((aux_lem_8125 D M).1 γ).1 m).1
theorem aux_sym_8451 (m : γ ∈ D.aux_sym_5807 M) (i j) : ∃ k : ℤ, (aux_sym_3395 γ - 1) i j = M * k := by
  obtain ⟨k, e⟩ := (((aux_lem_8125 D M).1 γ).1 m).2 i j
  exact ⟨k, by rw [show (aux_sym_3395 γ - 1) i j = ((γ.1 - 1) i j : ℤ) by simp [aux_sym_3395, one_apply], e]; push_cast; rfl⟩
theorem aux_sym_10111 (d : M ∣ N) : D.aux_sym_5807 N ≤ D.aux_sym_5807 M :=
  Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem aux_lem_27154 {Γ : Subgroup (aux_sym_5527 D.n)} {Y : ℕ} (l : Γ ≤ D.aux_sym_5807 N) (a : Γ.relIndex (D.aux_sym_5807 N) ≠ 0 ∧ Γ.relIndex (D.aux_sym_5807 N) ≤ Y)
    (p : 0 < N) (d : 3 ∣ N) : AuxNs5727 D Γ (Y * N ^ D.n ^ 2) :=
  have t := aux_sym_6529.AuxNs5161.aux_sym_5190 (D := D) p d
  ⟨l.trans t.1, by
    rw [← Subgroup.relIndex_mul_relIndex Γ _ _ l t.1]
    exact ⟨mul_pos (Nat.pos_of_ne_zero a.1) t.2.1, Nat.mul_le_mul a.2 t.2.2⟩⟩
theorem aux_decl_821 {ψ : Matrix (Fin D.n) (Fin D'.n) ℚ} {d d' : ℕ} (i : ψ * α = 1) (a : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α)
    (hd : ∀ i j, (d : ℚ) * ψ i j ∈ (⊥ : Subring ℚ)) (hd' : ∀ i j, (d' : ℚ) * α i j ∈ (⊥ : Subring ℚ))
    (b : ∀ (g : aux_sym_5527 D'.n) A, auxDef_4889 D'.L D'.y₀ g → aux_sym_3395 g * α = α * A → A * ψ = ψ * aux_sym_3395 g → ∀ x ∈ D.X, aux_sym_4062 A *ᵥ x ∈ D.X)
    (m : g ∈ D'.aux_sym_5807 (N * (d * d'))) (c : aux_sym_3395 g * (α * ψ) = α * ψ * aux_sym_3395 g) :
    ∃ γ ∈ D.aux_sym_5807 N, aux_sym_3395 g * α = α * aux_sym_3395 γ ∧ aux_sym_3395 γ * ψ = ψ * aux_sym_3395 g := by
  have n : ∀ A B : aux_sym_5046 D.n ℚ, α * A = α * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  have k : ∀ g ∈ D'.aux_sym_5807 (N * (d * d')), aux_sym_3395 g * (α * ψ) = α * ψ * aux_sym_3395 g → ∃ A, (aux_sym_3395 g * α = α * A ∧ A * ψ = ψ * aux_sym_3395 g) ∧
      D.Hom D A ∧ ∀ i j, ∃ m : ℤ, (A - 1) i j = N * m := fun g m c => by
    have w : aux_sym_3395 g * α = α * (ψ * (aux_sym_3395 g * α)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← c, Matrix.mul_assoc, Matrix.mul_assoc, i, Matrix.mul_one]
    have w' : ψ * (aux_sym_3395 g * α) * ψ = ψ * aux_sym_3395 g := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, c, Matrix.mul_assoc, ← Matrix.mul_assoc, i, Matrix.one_mul]
    refine ⟨_, ⟨w, w'⟩, ⟨fun x => n _ _ ?_, b g _ (la m) w w'⟩, ?_⟩
    · rw [← aux_lem_7356 w (a x).symm, ← aux_lem_7356 (a _).symm w, ← aux_sym_6373 w]
      exact congrArg (· * α) (aux_eq_lem_13218 (la m) _)
    rw [show ψ * (aux_sym_3395 g * α) - 1 = ψ * ((aux_sym_3395 g - 1) * α) by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, i]]
    exact eq_of_matrix_subring_lem hd hd' (aux_sym_8451 m)
  obtain ⟨A, p1, p2, aux_sym_838⟩ := k g m c
  obtain ⟨A', r1, r2, aux_sym_1252⟩ := k g⁻¹ (inv_mem m) ((aux_sym_6157 (α * ψ)).inv_mem (x := (g, g)) c)
  obtain ⟨γ, u, rfl⟩ := aux_eq_lem_7178 (n _ _ (by rw [← aux_lem_7356 p1.1 r1.1, (aux_sym_529 g).1, aux_eq_lem_14783])) p2 r2 aux_sym_838 aux_sym_1252
  exact ⟨γ, u, p1⟩
theorem aux_sym_3657 {R : Type} [Field R] {π : Matrix (Fin D.n) (Fin D'.n) R} {ι : Matrix (Fin D'.n) (Fin D.n) R}
    (h : ∀ x, ad D'.L R x * ι = ι * ad D.L R (π *ᵥ x)) (v) : ad D'.L R (ι *ᵥ v) = ι * (ad D.L R v * π) :=
  mulVec_injective (funext fun x => by
    rw [aux_eq_lem_10312, aux_sym_6373 (h x), aux_eq_lem_10312, mulVec_neg, neg_neg, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc])
variable (D) in
def AuxNs1597 (Γ : Subgroup (aux_sym_5527 D.n)) (k : ℕ) : Submodule ℂ (aux_sym_3583 D.n ℝ → ℂ) where
  carrier := {f | f ∈ D.aux_sym_4913 ∧ ∀ γ ∈ Γ, ∀ y ∈ D.X, f (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * f y}
  add_mem' a b := ⟨(aux_sym_10665.P.aux_sym_10006 D).add_mem a.1 b.1, fun γ m y t => by rw [Pi.add_apply, Pi.add_apply, a.2 γ m y t, b.2 γ m y t, mul_add]⟩
  zero_mem' := ⟨(aux_sym_10665.P.aux_sym_10006 D).zero_mem, fun _ _ _ _ => (mul_zero _).symm⟩
  smul_mem' c _ a := ⟨(aux_sym_10665.P.aux_sym_10006 D).smul_mem a.1 c, fun γ m y t => by rw [Pi.smul_apply, Pi.smul_apply, a.2 γ m y t, mul_smul_comm]⟩
theorem aux_sym_2220 {Γ k f} : aux_sym_4509 D Γ 1 k f ↔ f ∈ AuxNs1597 D Γ k := aux_sym_6529.AuxNs5161.aux_iff_lem_1079

end aux_sym_4729.aux_sym_6445.AuxNs1203
