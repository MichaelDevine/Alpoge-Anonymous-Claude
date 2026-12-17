import Proofs.Polynomial.PolyMatrixTraceMem
import Proofs.Matrix.MatrixTraceFinrank17

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs502
open Matrix Finset aux_sym_6671.L aux_sym_6671.Top.U
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 aux_sym_8415)
open E.AuxNs2752 (aux_decl_138 aux_sym_3892 aux_eq_lem_2242 aux_mem_lem_1184 aux_eq_lem_2951 aux_eq_lem_2781)
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {ε : aux_sym_5046 n F} {P : Matrix (Fin n) (Fin m) F}
abbrev aux_sym_2593 (F : Type) [Field F] [NumberField F] : F →ₗ[ℚ] ℚ := Algebra.trace ℚ F
theorem eq_of_matrix_lem_13 {A B : Matrix (Fin n) (Fin m) F} (h : ∀ f : F, (f • A).map (aux_sym_2593 F) = (f • B).map (aux_sym_2593 F)) : A = B := Matrix.ext fun i j =>
  sub_eq_zero.1 ((traceForm_nondegenerate ℚ F).1 _ fun f => by
    rw [Algebra.traceForm_apply, mul_comm, mul_sub, map_sub, sub_eq_zero]; exact congrFun₂ (h f) i j)
variable (P) in
def aux_sym_3505 : Subalgebra ℚ (aux_sym_5046 n F × aux_sym_5046 m ℚ) := ((aux_sym_8248 P).restrictScalars ℚ).comap ((AlgHom.id ℚ _).prodMap (aux_sym_7115 F))
theorem aux_sym_1168 {A B} : (A, B) ∈ aux_sym_3505 P ↔ P * aux_sym_3042 F B = A * P := .rfl
theorem eq_of_ring_hom_lem_20 (τ : F →+* ℝ) {A B} (h : (A, B) ∈ aux_sym_3505 P) : P.map τ * aux_sym_1372 B = A.map τ * P.map τ := by
  rw [← Matrix.map_mul, ← aux_sym_1168.1 h, Matrix.map_mul, eq_of_matrix_ring_hom_lem_26]; rfl
variable (P) in
def aux_sym_4243 (ψ : aux_sym_5046 n ℚ) : aux_sym_5046 m ℚ := (Pᵀ * aux_sym_3042 F ψ * P).map (aux_sym_2593 F)
theorem aux_decl_76 {ψ : aux_sym_5046 n ℚ} {A B A' B'} (h : (A, B) ∈ aux_sym_3505 P) (h' : (A', B') ∈ aux_sym_3505 P) (e : Aᵀ * aux_sym_3042 F ψ = aux_sym_3042 F ψ * A') :
    Bᵀ * aux_sym_4243 P ψ = aux_sym_4243 P ψ * B' := by
  rw [aux_sym_4243, ← eq_of_linear_map_lem_22, ← eq_of_linear_map_lem_65, Matrix.mul_assoc _ P, aux_sym_1168.1 h', ← Matrix.mul_assoc (_ * _), Matrix.mul_assoc _ _ A', ← e, ← Matrix.mul_assoc Pᵀ,
    ← transpose_mul, ← aux_sym_1168.1 h, transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; rfl
theorem sum_eq_of_ring_hom_lem_2 {κ : Type} [Fintype κ] {τ : κ → F →+* ℝ} (h : ∀ x, (aux_sym_2593 F x : ℝ) = ∑ i, τ i x) (ψ : aux_sym_5046 n ℚ) :
    aux_sym_1372 (aux_sym_4243 P ψ) = ∑ i, (P.map (τ i))ᵀ * aux_sym_1372 ψ * P.map (τ i) := Matrix.ext fun a b => (h _).trans (by
  rw [Matrix.sum_apply]
  exact sum_congr rfl fun i _ => by rw [show aux_sym_1372 ψ = _ from (eq_of_matrix_ring_hom_lem_26 (τ i) ψ).symm, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]; rfl)
variable (ε P) in
structure aux_sym_10140 : Prop where
  fix : ε * P = P
  inj : ∀ x, P *ᵥ aux_sym_10744 F x = 0 → x = 0
  aux_sym_1139 : ∀ w, ∃ x, P *ᵥ aux_sym_10744 F x = ε *ᵥ w
namespace aux_sym_10140
variable (h : aux_sym_10140 ε P)
include h
theorem aux_eq_lem_2303 {x y : aux_sym_3583 m ℚ} (e : P *ᵥ aux_sym_10744 F x = P *ᵥ aux_sym_10744 F y) : x = y := sub_eq_zero.1 (h.inj _ (by rw [aux_eq_lem_2781, mulVec_sub, e, sub_self]))
theorem of_matrix_lem_155 {A B : Matrix (Fin m) (Fin k) ℚ} (e : P * aux_sym_3042 F A = P * aux_sym_3042 F B) : A = B :=
  ext_iff_mulVec.2 fun v => h.aux_eq_lem_2303 (by rw [← aux_sym_2247, ← aux_sym_2247, mulVec_mulVec, mulVec_mulVec, e])
theorem aux_lem_9409 (A : Matrix (Fin n) (Fin k) F) : ∃ B : Matrix (Fin m) (Fin k) ℚ, P * aux_sym_3042 F B = ε * A := by
  choose x hx using fun j => h.aux_sym_1139 fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem aux_lem_7641 {A B : aux_sym_5046 n F} (e : A * P = B * P) : A * ε = B * ε := by
  obtain ⟨C, c⟩ := h.aux_lem_9409 (1 : aux_sym_5046 n F)
  rw [← mul_one ε, ← c, ← Matrix.mul_assoc, e, Matrix.mul_assoc]
theorem aux_decl_6 : ε * ε = ε := (h.aux_lem_7641 (h.fix.trans (Matrix.one_mul P).symm)).trans (one_mul ε)
theorem ex {A : aux_sym_5046 n F} (c : Commute A ε) : ∃ B, (A, B) ∈ aux_sym_3505 P :=
  (h.aux_lem_9409 (A * P)).imp fun _ e => aux_sym_1168.2 (e.trans (by rw [← Matrix.mul_assoc, ← c.eq, Matrix.mul_assoc, h.fix]))
variable {A A' : aux_sym_5046 n F} {B B' : aux_sym_5046 m ℚ}
theorem aux_sym_1952 (a : (A, B) ∈ aux_sym_3505 P) (b : (A', B') ∈ aux_sym_3505 P) (e : A = A') : B = B' := h.of_matrix_lem_155 ((aux_sym_1168.1 a).trans (e ▸ (aux_sym_1168.1 b).symm))
theorem aux_sym_1126 (a : (A, B) ∈ aux_sym_3505 P) (b : (A', B') ∈ aux_sym_3505 P) (e : Commute A A') : B * B' = B' * B := h.aux_sym_1952 (aux_lem_2302 a b) (aux_lem_2302 b a) e
theorem aux_eq_lem_1533 (a : (A, B) ∈ aux_sym_3505 P) (b : (A', B') ∈ aux_sym_3505 P) (c : A * ε = A) (c' : Commute A' ε) (e : B * B' = B' * B) : A * A' = A' * A := by
  have := h.aux_lem_7641 ((aux_sym_1168.1 (aux_lem_2302 a b :)).symm.trans ((congrArg (P * aux_sym_3042 F ·) e).trans (aux_sym_1168.1 (aux_lem_2302 b a :))))
  rwa [mul_assoc, c'.eq, ← mul_assoc, c, mul_assoc, c] at this
theorem aux_sym_79 (e : (A, B) ∈ aux_sym_3505 P) : B.trace = aux_sym_2593 F (A * ε).trace := by
  let T : aux_sym_3583 m ℚ →ₗ[ℚ] aux_sym_3583 n F := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin m)
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h.inj)
  have s : ∀ x, S (P *ᵥ aux_sym_10744 F x) = x := LinearMap.congr_fun hS
  have : toLin' B = (S ∘ₗ ε.mulVecLin.restrictScalars ℚ) ∘ₗ (A.mulVecLin.restrictScalars ℚ ∘ₗ T) := LinearMap.ext fun x => by
    change B *ᵥ x = S (ε *ᵥ A *ᵥ P *ᵥ aux_sym_10744 F x)
    rw [mulVec_mulVec _ A, ← aux_sym_1168.1 e, ← mulVec_mulVec, mulVec_mulVec _ ε, h.fix, aux_sym_2247, s]
  rw [← trace_toLin'_eq, this, LinearMap.trace_comp_comm', ← E.AuxNs2752.trace_linear_map_eq_lem_7]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  change A *ᵥ P *ᵥ aux_sym_10744 F (S (ε *ᵥ w)) = (A * ε) *ᵥ w
  obtain ⟨x, hx⟩ := h.aux_sym_1139 w
  rw [← hx, s, hx, mulVec_mulVec]
theorem aux_decl_343 {ψ : aux_sym_5046 n ℚ} (s : εᵀ * aux_sym_3042 F ψ = aux_sym_3042 F ψ * ε) {C : Matrix (Fin m) (Fin n) ℚ} {f : F} (e : P * aux_sym_3042 F C = f • ε) :
    (f • (aux_sym_3042 F ψ * P)).map (aux_sym_2593 F) = Cᵀ * aux_sym_4243 P ψ := by
  rw [aux_sym_4243, ← eq_of_linear_map_lem_22, ← Matrix.mul_assoc, ← Matrix.mul_assoc, show aux_sym_3042 F Cᵀ = (aux_sym_3042 F C)ᵀ from rfl, ← transpose_mul, e, transpose_smul,
    Matrix.smul_mul, Matrix.smul_mul, s, Matrix.mul_assoc, h.fix]
theorem det {ψ : aux_sym_5046 n ℚ} (s : εᵀ * aux_sym_3042 F ψ = aux_sym_3042 F ψ * ε) (d : ψ.det ≠ 0) : (aux_sym_4243 P ψ).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  have : aux_sym_3042 F ψ * P * aux_sym_3042 F (replicateCol (Fin 1) x) = 0 := eq_of_matrix_lem_13 fun f => by
    obtain ⟨C, c⟩ := h.aux_lem_9409 (f • 1 : aux_sym_5046 n F)
    rw [← Matrix.smul_mul, eq_of_linear_map_lem_65, h.aux_decl_343 s (c.trans (by rw [mul_smul_comm, mul_one])), Matrix.mul_assoc, ← replicateCol_mulVec, e]
    simp
  refine x0 (h.inj x (mulVec_injective_of_isUnit (((isUnit_iff_isUnit_det ψ).2 d.isUnit).map (aux_sym_7115 F)) ?_))
  rw [mulVec_mulVec, mulVec_zero]
  exact funext fun i => congrFun₂ this i 0
theorem aux_decl_44 {c : aux_sym_5046 m ℚ} (o : ∀ f : F, ∃ Ω, (f • 1, Ω) ∈ aux_sym_3505 P ∧ c * Ω = Ω * c) : ∃ C, (C, c) ∈ aux_sym_3505 P ∧ C * ε = C := by
  obtain ⟨C, e⟩ := h.aux_lem_9409 (1 : aux_sym_5046 n F)
  rw [mul_one] at e
  have : ∀ w, ∃ x, P *ᵥ aux_sym_10744 F x = ε *ᵥ w ∧ (P * aux_sym_3042 F (c * C)) *ᵥ w = P *ᵥ aux_sym_10744 F (c *ᵥ x) := fun w => aux_sym_6495 (W :=
    { carrier := {w | ∃ x, P *ᵥ aux_sym_10744 F x = ε *ᵥ w ∧ (P * aux_sym_3042 F (c * C)) *ᵥ w = P *ᵥ aux_sym_10744 F (c *ᵥ x)}
      add_mem' := fun ⟨x, a, b⟩ ⟨y, a', b'⟩ => ⟨x + y, by
        simp only [mulVec_add, show ∀ x y : aux_sym_3583 m ℚ, aux_sym_10744 F (x + y) = aux_sym_10744 F x + aux_sym_10744 F y from fun _ _ => funext fun _ => Rat.cast_add _ _, a, b, a', b',
          and_self]⟩
      zero_mem' := ⟨0, by simp [show aux_sym_10744 F (0 : aux_sym_3583 m ℚ) = 0 from funext fun _ => Rat.cast_zero]⟩
      smul_mem' := fun f w ⟨x, a, b⟩ => let ⟨Ω, u, v⟩ := o f; ⟨Ω *ᵥ x, by
        rw [mulVec_mulVec _ c, v, ← mulVec_mulVec _ Ω, mulVec_smul, mulVec_smul, ← a, b, ← aux_sym_2247 Ω, ← aux_sym_2247 Ω, mulVec_mulVec, mulVec_mulVec,
          aux_sym_1168.1 u]
        simp [smul_mulVec]⟩ }) fun φ => ⟨C *ᵥ (φ ∘ w), by rw [← aux_sym_2247, mulVec_mulVec, e]; rfl, by
      rw [mulVec_mulVec _ c, ← aux_sym_2247, mulVec_mulVec]; rfl⟩
  have k : P * aux_sym_3042 F c = P * aux_sym_3042 F (c * C) * P := Matrix.ext fun i j => by
    obtain ⟨x, a, b⟩ := this (P *ᵥ aux_sym_10744 F (Pi.single j 1))
    rw [mulVec_mulVec, h.fix] at a
    rw [h.aux_eq_lem_2303 a, ← aux_sym_2247, mulVec_mulVec, mulVec_mulVec, E.AuxNs2752.aux_eq_lem_8214, mulVec_single_one, mulVec_single_one] at b
    exact (congrFun b i).symm
  exact ⟨_, aux_sym_1168.2 k, by rw [← e, ← Matrix.mul_assoc, ← k, eq_of_matrix_lem_643, Matrix.mul_assoc]⟩
end aux_sym_10140
structure aux_sym_1905 (D₀ D : AuxStruct54) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ω : F →+* aux_sym_5046 D.n ℚ) (ε : aux_sym_5046 D₀.n F) (G : Matrix (Fin D₀.n) (Fin D.n) F) :
    Prop where
  aux_sym_5619 : ∀ c, c ∈ auxDef_2239 D ↔ ∃ x, ω x = c
  g : aux_sym_10140 ε G
  c : ε ∈ aux_decl_138 D₀.L F
  i : G * aux_sym_3042 F ι = ε
  o : ∀ f, G * aux_sym_3042 F (ω f) = f • G
  l : aux_sym_10518 D.L D₀.L G
variable {D₀ D : AuxStruct54} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {ω : F →+* aux_sym_5046 D.n ℚ}
theorem aux_sym_1096 (s₀ : auxDef_194 D₀) (b : aux_sym_8415 D₀ D ι N X) (h : ∀ c, c ∈ auxDef_2239 D ↔ ∃ x, ω x = c) : ∃ ε G, aux_sym_1905 D₀ D ι ω ε G := by
  have c : ∀ f, ω f ∈ auxDef_2239 D := fun f => (h _).2 ⟨f, rfl⟩
  have u := (det_ne_zero_lem_7 (R := ℚ) D₀.mem).isUnit
  obtain ⟨M, hM⟩ : ∃ M, aux_sym_9261 D₀.L ℚ * M = ιᵀ * aux_sym_9261 D.L ℚ := ⟨_, mul_nonsing_inv_cancel_left _ _ u⟩
  obtain ⟨H, hH⟩ : ∃ H : Matrix _ _ F, ∀ f : F, (f • H).map (aux_sym_2593 F) = M * ω f := ⟨of fun i j =>
    ((Algebra.traceForm ℚ F).toDual (traceForm_nondegenerate ℚ F)).symm ((entryAddMonoidHom ℚ i j).comp
      ((addMonoidHomMulLeft M).comp ω.toAddMonoidHom)).toRatLinearMap, fun f => Matrix.ext fun i j =>
      (congrArg (aux_sym_2593 F) (mul_comm _ _)).trans (LinearMap.BilinForm.apply_toDual_symm_apply (hB := traceForm_nondegenerate ℚ F) _ f)⟩
  have ho : ∀ f, H * aux_sym_3042 F (ω f) = f • H := fun f => eq_of_matrix_lem_13 fun g => by
    rw [← Matrix.smul_mul, eq_of_linear_map_lem_65, smul_smul, hH, hH, map_mul, Matrix.mul_assoc]
  have aux_sym_8248 : ∀ A₀ A A₀' A', ι * A₀' = A' * ι → A₀'ᵀ * aux_sym_9261 D₀.L ℚ = aux_sym_9261 D₀.L ℚ * A₀ → A'ᵀ * aux_sym_9261 D.L ℚ = aux_sym_9261 D.L ℚ * A →
      (∀ f, ω f * A = A * ω f) → H * aux_sym_3042 F A = aux_sym_3042 F A₀ * H := fun A₀ A A₀' A' e e₀ e₁ k => eq_of_matrix_lem_13 fun f => by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, eq_of_linear_map_lem_65, eq_of_linear_map_lem_22, hH, Matrix.mul_assoc, k, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← nonsing_inv_mul_cancel_left _ (M * A) u, ← Matrix.mul_assoc _ M, hM, Matrix.mul_assoc ιᵀ, ← e₁, ← Matrix.mul_assoc ιᵀ, ← transpose_mul, ← e,
      transpose_mul, Matrix.mul_assoc A₀'ᵀ, ← hM, ← Matrix.mul_assoc A₀'ᵀ, e₀, Matrix.mul_assoc _ A₀, nonsing_inv_mul_cancel_left _ _ u]
  have ha : ∀ x, H * aux_sym_3042 F (ad D.L ℚ (ι *ᵥ x)) = aux_sym_3042 F (ad D₀.L ℚ x) * H := fun x => aux_sym_8248 _ _ (-_) (-_)
    (by rw [Matrix.mul_neg, Matrix.neg_mul, b.2.2.1 x]) (by rw [transpose_neg, neg_mul, aux_eq_lem_351, neg_neg])
    (by rw [transpose_neg, neg_mul, aux_eq_lem_351, neg_neg]) fun f => c f _
  have hi : ∀ x, H *ᵥ aux_sym_10744 F x = 0 → x = 0 := fun x e => eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 D.mem) (dotProduct_eq_zero _ fun v =>
    aux_sym_7990.gen b (P := LinearMap.ker (dotProductBilin ℚ ℚ (aux_sym_9261 D.L ℚ *ᵥ x))) (fun w m y => by
      obtain ⟨f, rfl⟩ := (h w).1 m
      have : (M * ω f) *ᵥ x = 0 := funext fun i => by
        simpa [← hH, mulVec, dotProduct, aux_sym_10744, mul_sum, mul_comm _ ((x _ : ℚ) : F), mul_left_comm f, pm, mul_comm (x _)] using
          congrArg (fun v => aux_sym_2593 F (f * v i)) e
      refine (dotProduct_comm (aux_sym_9261 D.L ℚ *ᵥ x) _).trans ?_
      rw [ mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, transpose_mul, Matrix.mul_assoc,
        (aux_sym_7990.aux_sym_119 m).aux_sym_9261, ← Matrix.mul_assoc, ← hM, Matrix.mul_assoc, ← mulVec_mulVec, this, mulVec_zero, dotProduct_zero]) v)
  have i0 : H * aux_sym_3042 F ι ≠ 0 := fun e => (aux_sym_7990.aux_sym_10535 s₀).ne' (by
    rw [← b.2.1, show ι = 0 from ext_iff_mulVec.2 fun x => (hi _ (by rw [← aux_sym_2247, mulVec_mulVec, e, zero_mulVec])).trans (zero_mulVec _).symm,
      rank_zero])
  have h0 : H ≠ 0 := fun e => i0 (by rw [e, Matrix.zero_mul])
  have : ∀ a ∈ aux_decl_138 D₀.L ℚ, ∃ f : F, aux_sym_3042 F a * H = f • H := fun a m => by
    obtain ⟨w, m', e⟩ := aux_sym_7990.aux_eq_lem_13612 s₀ b (aux_sym_3892.1 m)
    obtain ⟨f, rfl⟩ := (h w).1 m'
    exact ⟨f, (aux_sym_8248 _ _ _ _ e (aux_sym_7990.aux_sym_119 (aux_sym_3892.1 m)).aux_sym_9261 (aux_sym_7990.aux_sym_119 m').aux_sym_9261 fun g => by rw [← map_mul, mul_comm, map_mul]).symm.trans (ho f)⟩
  choose! j hj using this
  obtain ⟨ε, e1, e2, aux_sym_7858, aux_sym_755, aux_sym_6595⟩ := E.AuxNs2752.aux_decl_110 s₀ j (smul_left_injective F h0 ((hj 1 (one_mem _)).symm.trans (by simp [aux_eq_lem_9661])))
    fun a p a' q => ⟨smul_left_injective F h0 ((hj _ (add_mem p q)).symm.trans (by
      rw [aux_eq_lem_2684, map_add, Matrix.add_mul, ← aux_eq_lem_2684, ← aux_eq_lem_2684, hj a p, hj a' q]; exact (add_smul _ _ _).symm)),
      smul_left_injective F h0 ((hj _ (mul_mem p q)).symm.trans (by
        rw [eq_of_matrix_lem_643, Matrix.mul_assoc, hj a' q, Matrix.mul_smul, hj a p, smul_smul, mul_comm]))⟩
  have fx : ε * H = H := by
    obtain ⟨t, a, b⟩ := mem_of_matrix_submodule_lem_18 (X := ε) {
      carrier := {X | ∃ t : F, X * H = t • H ∧ X * ε = t • ε}
      add_mem' := fun ⟨t, a, b⟩ ⟨s, a', b'⟩ => ⟨t + s, by simp only [Matrix.add_mul, add_smul, a, b, a', b', and_self]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun f _ ⟨t, a, b⟩ => ⟨f * t, by simp only [Matrix.smul_mul, smul_smul, a, b, and_self]⟩ } fun φ =>
      have := aux_sym_3892.2 (mem_of_linear_map_lem_8 φ e1); ⟨_, hj _ this, aux_sym_755 _ this⟩
    rw [a, smul_left_injective F aux_sym_7858 (b.symm.trans (e2.trans (one_smul F ε).symm)), one_smul]
  have c1 : H * aux_sym_3042 F ι ∈ aux_decl_138 D₀.L F := E.AuxNs2752.aux_mem_lem_221 fun x => by
    rw [Matrix.mul_assoc, ← eq_of_matrix_lem_643, b.2.2.1, eq_of_matrix_lem_643, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  obtain ⟨t, ht⟩ := aux_sym_6595 _ c1
  rw [aux_eq_lem_2951 D₀.mem c1 e1, ← Matrix.mul_assoc, fx] at ht
  have t0 : t ≠ 0 := fun e => i0 (by rw [ht, e, zero_smul])
  have g1 : t⁻¹ • H * aux_sym_3042 F ι = ε := by rw [Matrix.smul_mul, ht, inv_smul_smul₀ t0]
  have g2 : ∀ f, t⁻¹ • H * aux_sym_3042 F (ω f) = f • t⁻¹ • H := fun f => by rw [Matrix.smul_mul, ho, smul_comm]
  have aux_sym_8244 : ε * t⁻¹ • H = t⁻¹ • H := by rw [Matrix.mul_smul, fx]
  have aux_sym_10718 : ∀ x, t⁻¹ • H * aux_sym_3042 F (ad D.L ℚ (ι *ᵥ x)) = aux_sym_3042 F (ad D₀.L ℚ x) * t⁻¹ • H := fun x => by rw [Matrix.smul_mul, Matrix.mul_smul, ha]
  have aux_sym_1654 : ∀ x, (t⁻¹ • H) *ᵥ aux_sym_10744 F x = 0 → x = 0 := fun x e => hi x ((smul_eq_zero.1 ((smul_mulVec _ _ _).symm.trans e)).resolve_left
    (inv_ne_zero t0))
  generalize t⁻¹ • H = G at g1 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654
  let W : Submodule F (aux_sym_3583 D.n F) := LinearMap.eqLocus (mulLinearMap F G ∘ₗ aux_sym_5248 D.L F)
    ((mulLinearMap F).flip G ∘ₗ aux_sym_5248 D₀.L F ∘ₗ G.mulVecLin)
  refine ⟨ε, G, h, ⟨aux_sym_8244, aux_sym_1654, fun w => aux_sym_6495 (W :=
    { carrier := {w | ∃ x, G *ᵥ aux_sym_10744 F x = ε *ᵥ w}
      add_mem' := fun ⟨x, a⟩ ⟨y, a'⟩ => ⟨x + y, by rw [mulVec_add, ← a, ← a', ← mulVec_add]; exact congrArg _ (funext fun _ => Rat.cast_add _ _)⟩
      zero_mem' := ⟨0, by simp [show aux_sym_10744 F (0 : aux_sym_3583 D.n ℚ) = 0 from funext fun _ => Rat.cast_zero]⟩
      smul_mem' := fun f w ⟨x, a⟩ => ⟨ω f *ᵥ x, by rw [← aux_sym_2247, mulVec_mulVec, g2, smul_mulVec, a, mulVec_smul]⟩ }) fun φ =>
    ⟨ι *ᵥ (φ ∘ w), by rw [← aux_sym_2247, mulVec_mulVec, g1]; rfl⟩⟩, e1, g1, g2, fun x => aux_sym_6495 (W := W) fun φ => aux_sym_7990.gen b
      (P := (W.restrictScalars ℚ).comap ((Algebra.linearMap ℚ F).compLeft _)) (fun w m y => ?_) (φ ∘ x)⟩
  obtain ⟨f, rfl⟩ := (h w).1 m
  change G * ad D.L F (aux_sym_10744 F _) = ad D₀.L F (G *ᵥ aux_sym_10744 F _) * G
  rw [aux_eq_lem_13835, (aux_sym_7990.aux_sym_119 m).ad, eq_of_matrix_lem_643, ← Matrix.mul_assoc, g2, Matrix.smul_mul, aux_sym_10718, ← aux_sym_2247, ← aux_sym_2247, mulVec_mulVec, mulVec_mulVec, g2,
    Matrix.smul_mul, g1, smul_mulVec, aux_sym_8511, aux_eq_lem_2242 e1, aux_sym_3892.1 e1, Matrix.smul_mul, Matrix.mul_assoc, aux_sym_8244, aux_eq_lem_13835]
variable {ε : aux_sym_5046 D₀.n F} {G : Matrix (Fin D₀.n) (Fin D.n) F} (g : aux_sym_1905 D₀ D ι ω ε G)
include g
theorem aux_sym_1905.aux_sym_35 (x) : ε *ᵥ G *ᵥ x = G *ᵥ x := by rw [mulVec_mulVec, g.g.fix]
theorem aux_sym_1905.aux_sym_165 (f) : (f • 1, ω f) ∈ aux_sym_3505 G := aux_sym_1168.2 ((g.o f).trans (by simp))
theorem aux_sym_1905.aux_sym_9261 : aux_sym_9261 D.L ℚ = aux_sym_4243 G (aux_sym_9261 D₀.L ℚ) := Matrix.ext fun i j => by
  have k := fun i => (aux_sym_1168 (A := ad D₀.L F (G *ᵥ Pi.single i 1))).2 (by rw [← g.l, ← aux_eq_lem_13835, E.AuxNs2752.aux_eq_lem_8214])
  have := g.g.aux_sym_79 (aux_lem_2302 (k i) (k j))
  rw [← trace_eq_lem_82, mul_assoc, ← aux_sym_3892.1 g.c, ← aux_eq_lem_2242 g.c, g.aux_sym_35, ← trace_eq_lem_82, ← vecMul_transpose G (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec] at this
  rw [aux_sym_4243, show aux_sym_3042 F (aux_sym_6671.aux_sym_9261 D₀.L ℚ) = aux_sym_6671.aux_sym_9261 D₀.L F from Matrix.ext fun _ _ => Rat.cast_intCast _]
  simpa using this
variable (b : aux_sym_8415 D₀ D ι N X)
include b
theorem aux_sym_1905.aux_sym_8248 {t₀ t} (e : t * ι = ι * t₀) (c : ∀ w ∈ auxDef_2239 D, w * t = t * w) (c₀ : ∀ w ∈ auxDef_2239 D₀, w * t₀ = t₀ * w) :
    (aux_sym_3042 F t₀, t) ∈ aux_sym_3505 G ∧ Commute (aux_sym_3042 F t₀) ε := by
  have k : Commute (aux_sym_3042 F t₀) ε := mem_of_matrix_submodule_lem_18 (LinearMap.eqLocus (.mulLeft F (aux_sym_3042 F t₀)) (.mulRight F (aux_sym_3042 F t₀))) fun φ =>
    Commute.map (c₀ _ (mem_of_linear_map_lem_8 φ g.c)).symm (aux_sym_7115 F)
  obtain ⟨t', h⟩ := g.g.ex k
  refine ⟨aux_sym_7990.aux_lem_361 b (fun w m => ?_) c (g.g.of_matrix_lem_155 ?_) ▸ h, k⟩
  · obtain ⟨f, rfl⟩ := (g.aux_sym_5619 w).1 m
    exact g.g.aux_sym_1126 (g.aux_sym_165 f) h ((Commute.one_left _).smul_left f)
  · rw [e, eq_of_matrix_lem_643, eq_of_matrix_lem_643, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_1168.1 h, Matrix.mul_assoc, g.i, k.eq]
variable (s₀ : auxDef_194 D₀)
include s₀
theorem aux_sym_1905.aux_decl_404 {c} (m : c ∈ auxDef_2239 D₀) : ∃ f, ι * c = ω f * ι ∧ ε * aux_sym_3042 F c = f • ε := by
  obtain ⟨w, m', e⟩ := aux_sym_7990.aux_eq_lem_13612 s₀ b m
  obtain ⟨f, rfl⟩ := (g.aux_sym_5619 w).1 m'
  exact ⟨f, e, by rw [← g.i, Matrix.mul_assoc, ← eq_of_matrix_lem_643, e, eq_of_matrix_lem_643, ← Matrix.mul_assoc, g.o, Matrix.smul_mul]⟩
theorem aux_sym_1905.aux_decl_35 (s : auxDef_194 D) : (D₀.n : ℚ) • ε.map (aux_sym_2593 F) = (D.n : ℚ) • 1 := sub_eq_zero.1 (E.AuxNs2752.aux_sym_115 s₀ (sub_mem
    (Subalgebra.smul_mem _ (aux_sym_3892.2 (mem_of_linear_map_lem_8 _ g.c)) _) (Subalgebra.smul_mem _ (one_mem _) _)) fun c m => by
  obtain ⟨f, e, k⟩ := g.aux_decl_404 b s₀ (aux_sym_3892.1 m)
  have t := aux_sym_7990.aux_sym_1026 s₀ s b (A₀ := aux_sym_4062 c) (A := aux_sym_4062 (ω f)) (by rw [← aux_eq_lem_15563, ← e, aux_eq_lem_15563]) fun P p => p.aux_lem_290 (aux_sym_7990.aux_sym_2907 ((g.aux_sym_5619 _).2 ⟨f, rfl⟩))
  have q : ∀ {n} (A : aux_sym_5046 n ℚ), (aux_sym_4062 A).trace = A.trace := fun A => (AddMonoidHom.map_trace (Rat.castHom ℝ) A).symm
  rw [q, q, g.g.aux_sym_79 (g.aux_sym_165 f), smul_mul_assoc, one_mul, ← k, AddMonoidHom.map_trace (aux_sym_2593 F), eq_of_linear_map_lem_65] at t
  rw [sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc, one_mul, trace_smul, trace_smul, sub_eq_zero]
  exact_mod_cast t)

end aux_sym_6671.aux_sym_6529.AuxNs502
