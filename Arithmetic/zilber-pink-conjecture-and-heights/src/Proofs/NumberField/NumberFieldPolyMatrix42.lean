import Proofs.NumberField.NumberFieldMatrixDet57

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs502
open Matrix Finset AuxStruct26 aux_sym_6671.L aux_sym_6671.Top.U Polynomial
open NormedSpace (exp)
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 aux_sym_8415 Pair)
open aux_sym_10278 (aux_sym_8639 AuxStruct249)
open E.AuxNs2752 (aux_decl_138 aux_sym_3892 aux_eq_lem_2242 of_ring_hom_lem_126 aux_eq_lem_8214)
variable {F : Type} [Field F] [NumberField F] {D₀ D : AuxStruct54} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {ω : F →+* aux_sym_5046 D.n ℚ} {ε : aux_sym_5046 D₀.n F}
  {G : Matrix (Fin D₀.n) (Fin D.n) F} {y₀ : aux_sym_3583 D₀.n ℝ} {y v : aux_sym_3583 D.n ℝ}
variable (ε G y₀) in
def aux_sym_283 (τ : F →+* ℝ) (y : aux_sym_3583 D.n ℝ) : aux_sym_3583 D₀.n ℝ := G.map τ *ᵥ y + (1 - ε.map τ) *ᵥ y₀
section
variable (g : aux_sym_1905 D₀ D ι ω ε G) (τ : F →+* ℝ)
include g
theorem aux_sym_1905.aux_sym_119 : 1 - ε.map τ ∈ aux_decl_138 D₀.L ℝ := sub_mem (one_mem _) (aux_sym_3892.2 fun x =>
  (aux_sym_2962.AuxNs4467.aux_sym_9224.map (D := D₀) (fun x => (aux_sym_3892.1 g.c x).symm) τ x).symm)
theorem aux_sym_1905.aux_sym_98 : (1 - ε.map τ) * G.map τ = 0 := by rw [Matrix.sub_mul, ← Matrix.map_mul, g.g.fix, Matrix.one_mul, sub_self]
theorem aux_sym_1905.aux_sym_4985 : aux_sym_283 ε G y₀ τ (aux_sym_816 ι y₀) = y₀ := by
  rw [aux_sym_283, aux_sym_816, mulVec_mulVec, show ι.map _ = _ from (eq_of_matrix_ring_hom_lem_26 τ ι).symm, ← Matrix.map_mul, g.i, ← add_mulVec, add_sub_cancel, one_mulVec]
theorem aux_sym_1905.ad : G.map τ * ad D.L ℝ y = ad D₀.L ℝ (aux_sym_283 ε G y₀ τ y) * G.map τ := by
  rw [aux_sym_283, aux_sym_5935, aux_eq_lem_2242 (g.aux_sym_119 τ), aux_sym_3892.1 (g.aux_sym_119 τ), Matrix.add_mul, Matrix.mul_assoc, g.aux_sym_98, Matrix.mul_zero, add_zero, of_ring_hom_lem_126 τ g.l]
theorem aux_sym_1905.pp (h : v ∈ D.pp y) : G.map τ *ᵥ v ∈ D₀.pp (aux_sym_283 ε G y₀ τ y) := by
  obtain ⟨w, rfl⟩ := h
  exact ⟨G.map τ *ᵥ w, by simp only [mulVecLin_apply, mulVec_mulVec, g.ad (y₀ := y₀)]⟩
theorem aux_sym_1905.aux_sym_208 (h₀ : y₀ ∈ D₀.X) (h₁ : aux_sym_816 ι y₀ ∈ D.X) (h : y ∈ D.X) : aux_sym_283 ε G y₀ τ y ∈ D₀.X := by
  obtain ⟨v, -, rfl, -⟩ := aux_sym_10278.A.aux_sym_2787 h₁ h
  have a := aux_sym_3907.1 (norm_exp_mem_of_subalgebra_lem (aux_sym_3907.2 (of_ring_hom_lem_126 τ g.l v) :) :)
  have b := aux_sym_3907.1 (norm_exp_mem_of_subalgebra_lem (aux_sym_3907.2 (show (1 - ε.map τ) * 0 = aux_sym_6671.ad D₀.L ℝ (G.map τ *ᵥ v) * (1 - ε.map τ) by
    rw [mul_zero, ← aux_sym_3892.1 (g.aux_sym_119 τ), ← aux_eq_lem_2242 (g.aux_sym_119 τ), mulVec_mulVec, g.aux_sym_98, zero_mulVec, aux_eq_zero_lem_1359]) :) :)
  rw [NormedSpace.exp_zero, mul_one] at b
  rw [aux_sym_283, b, mulVec_mulVec, a, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_add]
  exact exp_mem_lem_9 _ ((g.aux_sym_4985 τ).symm ▸ h₀ : aux_sym_283 ε G y₀ τ _ ∈ _)
omit g in
theorem aux_eq_lem_15742 {t₀ t} (h : (aux_sym_3042 F t₀, t) ∈ aux_sym_3505 G ∧ Commute (aux_sym_3042 F t₀) ε) (f₀ : aux_sym_816 t₀ y₀ = y₀) (f : aux_sym_816 t y = y) :
    aux_sym_816 t₀ (G.map τ *ᵥ y) = G.map τ *ᵥ y ∧ aux_sym_816 t₀ (aux_sym_283 ε G y₀ τ y) = aux_sym_283 ε G y₀ τ y := by
  have a : aux_sym_1372 t₀ *ᵥ G.map τ *ᵥ y = G.map τ *ᵥ y := by
    rw [mulVec_mulVec, show aux_sym_1372 t₀ = _ from (eq_of_matrix_ring_hom_lem_26 τ t₀).symm, ← eq_of_ring_hom_lem_20 τ h.1, ← mulVec_mulVec]; exact congrArg _ f
  have b : Commute (aux_sym_1372 t₀) (1 - ε.map τ) := (Commute.one_right _).sub_right (eq_of_matrix_ring_hom_lem_26 τ t₀ ▸ h.2.map τ.mapMatrix : Commute (aux_sym_3042 ℝ t₀) _)
  exact ⟨a, (mulVec_add _ _ _).trans (congrArg₂ _ a ((mulVec_mulVec _ _ _).trans
    ((congrArg (· *ᵥ y₀) b).trans ((mulVec_mulVec _ _ _).symm.trans (congrArg _ f₀)))))⟩
end
variable {κ : Type} [Fintype κ] {τ : κ → F →+* ℝ} (hτ : ∀ x, (aux_sym_2593 F x : ℝ) = ∑ i, τ i x)
section
variable {n m : ℕ} {P : Matrix (Fin n) (Fin m) F} {ψ : aux_sym_5046 n ℚ} {X : aux_sym_5046 m ℝ} {Y : κ → aux_sym_5046 n ℝ}
include hτ
theorem sum_eq_lem_955 (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) : aux_sym_1372 (aux_sym_4243 P ψ) * X = ∑ i, (P.map (τ i))ᵀ * (aux_sym_1372 ψ * Y i) * P.map (τ i) := by
  simp only [sum_eq_of_ring_hom_lem_2 hτ, sum_mul, Matrix.mul_assoc, h]
theorem sum_eq_lem_111 (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) (u v) :
    u ⬝ᵥ (aux_sym_1372 (aux_sym_4243 P ψ) * X) *ᵥ v = ∑ i, (P.map (τ i) *ᵥ u) ⬝ᵥ (aux_sym_1372 ψ * Y i) *ᵥ P.map (τ i) *ᵥ v := by
  simp only [sum_eq_lem_955 hτ h, sum_mulVec, dotProduct_sum, ← mulVec_mulVec, dotProduct_mulVec u _ᵀ, vecMul_transpose]
variable (d : (aux_sym_4243 P ψ).det ≠ 0)
include d
theorem aux_sym_3131 {X' : aux_sym_5046 m ℝ} (h : ∀ i, P.map (τ i) * X = P.map (τ i) * X') : X = X' :=
  (((isUnit_iff_isUnit_det _).2 d.isUnit).map aux_sym_8297).mul_left_cancel (by simp only [← aux_eq_lem_6269, sum_eq_of_ring_hom_lem_2 hτ, sum_mul, Matrix.mul_assoc, h])
theorem aux_decl_383 (h : ∀ i, P.map (τ i) * X = Y i * P.map (τ i)) {v : aux_sym_3583 m ℝ} (n : v ≠ 0)
    (k : ∀ i, P.map (τ i) *ᵥ v ≠ 0 → 0 < (P.map (τ i) *ᵥ v) ⬝ᵥ (aux_sym_1372 ψ * Y i) *ᵥ P.map (τ i) *ᵥ v) : 0 < v ⬝ᵥ (aux_sym_1372 (aux_sym_4243 P ψ) * X) *ᵥ v := by
  rw [sum_eq_lem_111 hτ h]
  refine sum_pos' (fun i _ => (em _).elim (fun e => by rw [e, zero_dotProduct]) fun e => (k i e).le) (by_contra fun z => n
    (mulVec_injective_of_isUnit (((isUnit_iff_isUnit_det _).2 d.isUnit).map aux_sym_8297) ?_))
  simp only [← aux_eq_lem_6269, sum_eq_of_ring_hom_lem_2 hτ, sum_mulVec, ← mulVec_mulVec, fun i => by_contra fun e => z ⟨i, mem_univ i, k i e⟩, mulVec_zero,
    sum_const_zero]
end
include hτ in
theorem aux_sym_1905.aux_sym_8639 (g : aux_sym_1905 D₀ D ι ω ε G) : v ⬝ᵥ aux_sym_6671.aux_sym_9261 D.L ℝ *ᵥ v = ∑ i, (G.map (τ i) *ᵥ v) ⬝ᵥ aux_sym_6671.aux_sym_9261 D₀.L ℝ *ᵥ G.map (τ i) *ᵥ v ∧
    aux_sym_8639 D (aux_sym_816 ι y₀) v = ∑ i, aux_sym_8639 D₀ y₀ (G.map (τ i) *ᵥ v) := by
  have k : ∀ D : AuxStruct54, aux_sym_6671.aux_sym_9261 D.L ℝ = aux_sym_1372 (aux_sym_6671.aux_sym_9261 D.L ℚ) := fun D => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
  refine ⟨by simpa only [mul_one, k, g.aux_sym_9261] using sum_eq_lem_111 hτ (X := 1) (Y := fun _ => 1) (by simp) v v, ?_⟩
  simp only [aux_sym_10278.aux_sym_8639, AuxStruct54.aux_sym_6532, ← mul_neg, k, g.aux_sym_9261]
  refine sum_eq_lem_111 hτ (fun i => ?_) v v
  have := aux_sym_3907.2 (g.ad (y := aux_sym_816 ι y₀) (y₀ := y₀) (τ i))
  rw [g.aux_sym_4985] at this
  exact aux_sym_3907.1 (aux_mem_lem_2173 (aux_lem_18243 aux_mem_lem_251 (aux_sym_1837 (aux_sym_544 this 2) 2)) :)
variable {m₀ m : ℕ} {ρ₀ : Fin D₀.n → aux_sym_5046 m₀ ℚ} {h_step_36782 a₀ : aux_sym_5046 m₀ ℚ} {z₀ : aux_sym_5046 m₀ ℝ} {t₀ : Fin 2 → aux_sym_5046 D₀.n ℚ} {e₀ : Fin 2 → aux_sym_5046 m₀ ℚ}
  {η : aux_sym_5046 m₀ F} {P : Matrix (Fin m₀) (Fin m) F} {s j : F} {ρ : Fin D.n → aux_sym_5046 m ℚ} {a : aux_sym_5046 m ℚ}
variable (ε G ρ₀ a₀ η P s j ρ a) in
structure aux_sym_10141 : Prop where
  v : aux_sym_10140 η P
  a2 : η ∈ Algebra.adjoin F {aux_sym_3042 F a₀ * aux_sym_3042 F a₀}
  h : (ε, η) ∈ aux_decl_381 F ρ₀
  aux_sym_4350 : aux_sym_3042 F a₀ * aux_sym_3042 F a₀ * η = j • η
  r : ∀ k, (aux_sym_4399 F ρ₀ (Gᵀ k), ρ k) ∈ aux_sym_3505 P
  a : (s • aux_sym_3042 F a₀, a) ∈ aux_sym_3505 P
  s : s ≠ 0 ∧ η ≠ 0 ∧ Algebra.adjoin ℚ {s ^ 2 * j} = ⊤
namespace aux_sym_10141
variable (V : aux_sym_10141 ε G ρ₀ a₀ η P s j ρ a) {A : aux_sym_5046 m₀ F} {c : aux_sym_5046 m ℚ}
include V
theorem aux_sym_9547 (h : Commute A (aux_sym_3042 F a₀)) : Commute A η := aux_sym_6257 h (aux_lem_10580 V.a2)
theorem aux_sym_8218 {b : aux_sym_5046 m₀ ℚ} (h : a₀ * b = b * a₀) : Commute (aux_sym_3042 F b) η := V.aux_sym_9547 (Commute.map h.symm (aux_sym_7115 F))
theorem r' (x : aux_sym_3583 D.n ℚ) : (aux_sym_4399 F ρ₀ (G *ᵥ aux_sym_10744 F x), ∑ k, x k • ρ k) ∈ aux_sym_3505 P := aux_sym_1168.2 (by rw [sum_eq_lem_269]; exact aux_sym_378 (fun k => aux_sym_1168.1 (V.r k)) _)
theorem eq_of_ring_hom_lem_456 (τ : F →+* ℝ) (x) : P.map τ * aux_sym_248 ρ x = aux_sym_248 ρ₀ (G.map τ *ᵥ x) * P.map τ :=
  aux_sym_378 (R := ℝ) (fun k => (eq_of_ring_hom_lem_20 τ (V.r k)).trans (by rw [eq_of_ring_hom_lem_311]; rfl)) x
theorem aux_sym_7430 : aux_sym_3042 F a₀ * aux_sym_3042 F a₀ * P = j • P := by rw [← V.v.fix, ← Matrix.mul_assoc, V.aux_sym_4350, Matrix.smul_mul]
theorem aux_sym_1895 : ((s ^ 2 * j) • 1, a * a) ∈ aux_sym_3505 P := aux_sym_1168.2 <| (aux_sym_1168.1 (aux_lem_2302 V.a V.a :)).trans (by
  rw [smul_mul_smul_comm, Matrix.smul_mul, V.aux_sym_7430, Matrix.smul_mul, Matrix.one_mul, smul_smul, pow_two])
theorem aux_sym_165 (f : F) : ∃ Ω ∈ Algebra.adjoin ℚ {a}, (f • 1, Ω) ∈ aux_sym_3505 P := by
  obtain ⟨Q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (V.s.2.2.ge (Algebra.mem_top (x := f)))
  have := aeval_mem_of_poly_subalgebra_lem V.aux_sym_1895 Q
  rw [← Algebra.algebraMap_eq_smul_one, aeval_algebraMap_apply, Algebra.algebraMap_eq_smul_one] at this
  exact ⟨_, aux_lem_10580 (aeval_mem_adjoin_singleton _ _), this⟩
theorem up (h : A ∈ Algebra.adjoin F {aux_sym_3042 F a₀}) : ∃ B ∈ Algebra.adjoin ℚ {a}, (A, B) ∈ aux_sym_3505 P := by
  induction h using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨Ω, u, w⟩ := V.aux_sym_165 s⁻¹
    exact ⟨_, mul_mem u (Algebra.self_mem_adjoin_singleton _ _), aux_sym_1168.2 <| (aux_sym_1168.1 (aux_lem_2302 w V.a :)).trans (by
      rw [smul_mul_assoc, one_mul, inv_smul_smul₀ V.s.1, h])⟩
  | algebraMap r => exact Algebra.algebraMap_eq_smul_one (A := aux_sym_5046 m₀ F) r ▸ V.aux_sym_165 r
  | add x y _ _ u w => exact let ⟨_, a, b⟩ := u; let ⟨_, c, d⟩ := w; ⟨_, add_mem a c, aux_lem_18243 b d⟩
  | mul x y _ _ u w => exact let ⟨_, a, b⟩ := u; let ⟨_, c, d⟩ := w; ⟨_, mul_mem a c, aux_lem_2302 b d⟩
theorem aux_decl_44 (h : c * a = a * c) : ∃ C, (C, c) ∈ aux_sym_3505 P ∧ C * aux_sym_3042 F a₀ = aux_sym_3042 F a₀ * C ∧
    ∀ b B, (aux_sym_3042 F b, B) ∈ aux_sym_3505 P → a₀ * b = b * a₀ → c * B = B * c → ∀ φ : F →ₗ[ℚ] ℚ, C.map φ * b = b * C.map φ := by
  obtain ⟨C, u, w⟩ := V.v.aux_decl_44 fun f => (V.aux_sym_165 f).imp fun _ k => ⟨k.2, aux_sym_6257 h k.1⟩
  obtain ⟨a', k, l⟩ := V.up (Algebra.self_mem_adjoin_singleton _ _)
  exact ⟨C, u, V.v.aux_eq_lem_1533 u l w (V.aux_sym_8218 rfl) (aux_sym_6257 h k), fun b B p q r φ => aux_eq_lem_10434 φ (V.v.aux_eq_lem_1533 u p w (V.aux_sym_8218 q) r)⟩
theorem AuxNs49 : P ≠ 0 := fun e => V.s.2.1 (by simpa using V.v.aux_lem_7641 (A := 1) (B := 0) (by simp [e]))
variable (p : Pair D₀ m₀ ρ₀ h_step_36782 a₀ z₀ t₀ e₀)
include p
theorem aux_sym_6198 : ηᵀ * aux_sym_3042 F h_step_36782 = aux_sym_3042 F h_step_36782 * η := aux_eq_lem_2994 (aux_lem_32393 p.cm.2.2.1) V.a2
theorem det : (aux_sym_4243 P h_step_36782).det ≠ 0 := V.v.det (V.aux_sym_6198 p) p.cm.2.1
theorem aux_sym_303 {σ : F →+* ℝ} (n : σ j < 0) : a ≠ 0 ∧ ∀ c ∈ Algebra.adjoin ℚ {a}, c ≠ 0 → IsUnit c := by
  refine ⟨fun e => smul_ne_zero (mul_ne_zero (pow_ne_zero 2 V.s.1) fun e : j = 0 => n.ne (by rw [e, map_zero])) V.AuxNs49 (by
    simpa [e, matrix_eq_zero_lem_18] using (aux_sym_1168.1 V.aux_sym_1895).symm), fun c h c0 => ?_⟩
  have k : ∀ x y x' y' : F, (x • 1 + y • aux_sym_3042 F a₀) * (x' • 1 + y' • aux_sym_3042 F a₀) * P = ((x * x' + y * y' * j) • 1 + (x * y' + y * x') • aux_sym_3042 F a₀) * P :=
    fun x y x' y' => by
      simp only [mul_add, add_mul, smul_mul_smul_comm, Matrix.add_mul, Matrix.smul_mul, V.aux_sym_7430, mul_one, one_mul, Matrix.one_mul]; module
  obtain ⟨x, y, h⟩ : ∃ x y : F, (x • 1 + y • aux_sym_3042 F a₀, c) ∈ aux_sym_3505 P := by
    clear c0
    induction h using Algebra.adjoin_induction with
    | mem x h => exact ⟨0, s, by rw [h, zero_smul, zero_add]; exact V.a⟩
    | algebraMap r => exact ⟨algebraMap ℚ F r, 0, by
        rw [zero_smul, add_zero, algebraMap_smul, ← Algebra.algebraMap_eq_smul_one]; exact algebraMap_mem (aux_sym_3505 P) r⟩
    | add _ _ _ _ u w => exact let ⟨x, y, b⟩ := u; let ⟨x', y', d⟩ := w; ⟨x + x', y + y', by
        rw [add_smul, add_smul, add_add_add_comm]; exact aux_lem_18243 b d⟩
    | mul _ _ _ _ u w => exact let ⟨x, y, b⟩ := u; let ⟨x', y', d⟩ := w; ⟨_, _, aux_sym_1168.2 ((aux_sym_1168.1 (aux_lem_2302 b d :)).trans (k _ _ _ _))⟩
  have d : x ^ 2 - y ^ 2 * j ≠ 0 := fun e => c0 (V.v.aux_sym_1952 h aux_lem_10595 (by
    have := congrArg σ e
    rw [map_sub, map_mul, map_pow, map_pow, map_zero] at this
    obtain rfl : y = 0 := by_contra fun k => by nlinarith [sq_nonneg (σ x), mul_neg_of_pos_of_neg (sq_pos_of_ne_zero ((map_ne_zero σ).2 k)) n]
    obtain rfl : x = 0 := by simpa using e
    simp))
  obtain ⟨c', -, h'⟩ := V.up (add_mem (Subalgebra.smul_mem _ (one_mem _) (x / (x ^ 2 - y ^ 2 * j))) (Subalgebra.smul_mem _
    (Algebra.self_mem_adjoin_singleton _ _) (-y / (x ^ 2 - y ^ 2 * j))))
  refine .of_mul_eq_one c' (V.v.aux_sym_1952 (aux_sym_1168.2 ((aux_sym_1168.1 (aux_lem_2302 h h' :)).trans (k _ _ _ _))) aux_mem_lem_251 ?_)
  rw [show x * _ + _ = 1 by field_simp; ring, show x * _ + _ = 0 by ring, one_smul, zero_smul, add_zero]
variable (g : aux_sym_1905 D₀ D ι ω ε G)
include g
theorem aux_sym_8305 (x) : aux_sym_4399 F ρ₀ (G *ᵥ x) * η = aux_sym_4399 F ρ₀ (G *ᵥ x) := by rw [(V.aux_sym_9547 (aux_lem_6556 p _)).eq, ← V.h, g.aux_sym_35]
theorem aux_sym_4077 (u : aux_sym_3583 D₀.n ℚ) : (aux_sym_3042 F (∑ k, u k • ρ₀ k), ∑ k, (ι *ᵥ u) k • ρ k) ∈ aux_sym_3505 P := aux_sym_1168.2 <| (aux_sym_1168.1 (V.r' _)).trans (by
  rw [← aux_sym_2247, mulVec_mulVec, g.i, V.h, ← (V.aux_sym_9547 (aux_lem_6556 p _)).eq, Matrix.mul_assoc, V.v.fix, sum_eq_lem_269])
theorem sum_mem_lem_30 (k) : (aux_sym_3042 F (ρ₀ k), ∑ i, ι i k • ρ i) ∈ aux_sym_3505 P := by simpa [Pi.single_apply] using V.aux_sym_4077 p g (Pi.single k 1)
omit g in
theorem J (τ : F →+* ℝ) {z} (h : P.map τ * z = z₀ * P.map τ) : P.map τ * aux_sym_3313 ρ z y = aux_sym_3313 ρ₀ z₀ (aux_sym_283 ε G y₀ τ y) * P.map τ := by
  have a : aux_sym_4399 ℝ ρ₀ ((1 - ε.map τ) *ᵥ y₀) = (1 - η.map τ) * _ := aux_mem_lem_2786 aux_mem_lem_251 (mem_of_ring_hom_lem_8 τ V.h) y₀
  have b : aux_sym_4399 ℝ ρ₀ y₀ * η.map τ = η.map τ * aux_sym_4399 ℝ ρ₀ y₀ := sum_eq_lem_270 ρ₀ y₀ ▸ Commute.sum_left univ _ _ fun k _ => Commute.smul_left
    (eq_of_matrix_ring_hom_lem_26 τ (ρ₀ k) ▸ (V.aux_sym_8218 (p.lie k k).2.2).map τ.mapMatrix : Commute (aux_sym_3042 ℝ (ρ₀ k)) (η.map τ)) _
  rw [aux_sym_3313, aux_sym_3313, Matrix.mul_add, Matrix.add_mul, h, Matrix.mul_smul, Matrix.smul_mul, V.eq_of_ring_hom_lem_456, aux_sym_283, show aux_sym_248 ρ₀ (_ + _) = _ from map_add (aux_sym_4399 ℝ ρ₀) _ _,
    a, sub_mul, ← b, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc _ (η.map τ), ← Matrix.map_mul, V.v.fix, one_mul, sub_self, add_zero]
  rfl
include hτ in
theorem aux_sym_7983 {b B} (h : (aux_sym_3042 F b, B) ∈ aux_sym_3505 P) (c : a₀ * b = b * a₀) (v) :
    (aux_sym_248 ρ v ^ 2 * aux_sym_1372 B).trace = ∑ i, (aux_sym_248 ρ₀ (G.map (τ i) *ᵥ v) ^ 2 * aux_sym_1372 b).trace := by
  have k : ∀ k l, (aux_sym_1372 (ρ k) * aux_sym_1372 (ρ l) * aux_sym_1372 B).trace = ∑ i, (aux_sym_4399 ℝ ρ₀ ((G.map (τ i))ᵀ k) * aux_sym_4399 ℝ ρ₀ ((G.map (τ i))ᵀ l) * aux_sym_1372 b).trace := fun k l => by
    have := V.aux_sym_8305 p g (Pi.single l 1)
    rw [mulVec_single_one] at this
    rw [aux_eq_lem_6269, aux_eq_lem_6269, aux_eq_lem_6269, ← map_mul, ← map_mul, show (aux_sym_8297 _).trace = _ from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm,
      V.v.aux_sym_79 (aux_lem_2302 (aux_lem_2302 (V.r k) (V.r l)) h), mul_assoc, (V.aux_sym_8218 c).eq, ← mul_assoc, mul_assoc _ _ η, show aux_sym_4399 F ρ₀ (Gᵀ l) * η = _ from this]
    refine (hτ _).trans (sum_congr rfl fun i _ => ?_)
    rw [AddMonoidHom.map_trace (τ i), Matrix.map_mul, Matrix.map_mul, eq_of_ring_hom_lem_311, eq_of_ring_hom_lem_311, eq_of_matrix_ring_hom_lem_26]; rfl
  simp only [show ∀ x, aux_sym_248 ρ₀ x = aux_sym_4399 ℝ ρ₀ x from fun _ => rfl, sum_eq_of_matrix_lem_29]
  simp only [aux_sym_248, pow_two, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum,
    trace_smul, k, smul_sum]
  exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
variable {t : Fin 2 → aux_sym_5046 D.n ℚ} {e : Fin 2 → aux_sym_5046 m ℚ} (he : ∀ i, (aux_sym_3042 F (e₀ i), e i) ∈ aux_sym_3505 P)
  (ht : ∀ i, (aux_sym_3042 F (t₀ i), t i) ∈ aux_sym_3505 G ∧ Commute (aux_sym_3042 F (t₀ i)) ε) (f₀ : ∀ i, aux_sym_816 (t₀ i) y₀ = y₀)
include hτ he ht f₀
theorem aux_sym_8427 {q : ℝ} {i} (h : ∀ k, ∀ u ∈ D₀.pp (aux_sym_283 ε G y₀ (τ k) y), aux_sym_816 (t₀ i) u = u →
    (aux_sym_248 ρ₀ u ^ 2 * aux_sym_1372 (e₀ i)).trace = q * (u ⬝ᵥ aux_sym_9261 D₀.L ℝ *ᵥ u)) (m : v ∈ D.pp y) (f : aux_sym_816 (t i) v = v) :
    (aux_sym_248 ρ v ^ 2 * aux_sym_1372 (e i)).trace = q * (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ v) := by
  rw [V.aux_sym_7983 hτ p g (he i) (p.inv i).2.2.2.2.2.1, (g.aux_sym_8639 hτ (y₀ := y₀)).1, mul_sum]
  exact sum_congr rfl fun k _ => h k _ (g.pp _ m) (aux_eq_lem_15742 _ (ht i) (f₀ i) f).1
theorem aux_sym_352 {σ : F →+* ℝ} (n : σ j < 0) {z} (hz : ∀ i, P.map (τ i) * z = z₀ * P.map (τ i)) (aux_sym_3384 : z ∈ Algebra.adjoin ℝ {aux_sym_1372 a})
    (h₀ : y₀ ∈ D₀.X) (h₁ : aux_sym_816 ι y₀ ∈ D.X) (aux_sym_1850 : ∀ i, D.AuxNs199 D (t i) ∧ t i * t i = 1 ∧ (∀ w ∈ auxDef_2239 D, w * t i = t i * w) ∧ aux_sym_816 (t i) (aux_sym_816 ι y₀) = aux_sym_816 ι y₀)
    (aux_sym_5955 : ∀ v ∈ D.pp (aux_sym_816 ι y₀), (∀ i, aux_sym_816 (t i) v = -v) → v = 0) (rk : (e 0).trace = (e 1).trace) : Pair D m ρ (aux_sym_4243 P h_step_36782) a z t e := by
  have sk : ∀ A B, (A, B) ∈ aux_sym_3505 P → Aᵀ * aux_sym_3042 F h_step_36782 = -(aux_sym_3042 F h_step_36782 * A) → Bᵀ * aux_sym_4243 P h_step_36782 + aux_sym_4243 P h_step_36782 * B = 0 := fun A B h k => by
    rw [aux_decl_76 h (aux_mem_lem_2173 h) (k.trans (mul_neg _ _).symm), mul_neg, neg_add_cancel]
  have aux_sym_2758 : ∀ i, e i * e i = e i := fun i => V.v.aux_sym_1952 (aux_lem_2302 (he i) (he i)) (he i) ((eq_of_matrix_lem_643 _ _).symm.trans (congrArg _ (p.inv i).2.2.2.1))
  have aux_sym_10896 := fun i => (p.inv i).2.2.2.2.2.1
  have h_step_19898 : ∀ i k, P.map (τ k) * aux_sym_1372 (e i) = aux_sym_1372 (e₀ i) * P.map (τ k) := fun i k => (eq_of_ring_hom_lem_20 _ (he i)).trans (by rw [eq_of_matrix_ring_hom_lem_26]; rfl)
  have d := V.det p
  refine ⟨fun i k => ⟨V.v.aux_sym_1952 (aux_mem_lem_2786 (aux_lem_2302 (V.r i) (V.r k)) (aux_lem_2302 (V.r k) (V.r i))) (V.r' fun l => D.L.c i l k) ?_,
    sk _ _ (V.r i) (aux_eq_lem_13897 p _), V.v.aux_sym_1126 V.a (V.r i) ((aux_lem_6556 p _).symm.smul_left s)⟩, ⟨?_, d, sk _ _ V.a (by
      rw [transpose_smul, smul_mul_assoc, aux_lem_32393 p.cm.2.2.1, mul_smul_comm, smul_neg]), aux_sym_4779 (V.aux_sym_303 p n).1 (V.aux_sym_303 p n).2, ?_, aux_sym_3384, ω (s ^ 2 * j),
      (g.aux_sym_5619 _).2 ⟨_, rfl⟩, fun i => V.v.aux_sym_1952 (V.r' _) (aux_lem_2302 V.aux_sym_1895 (V.r i)) ?_, fun w m => ?_⟩, fun i => ⟨(aux_sym_1850 i).1, (aux_sym_1850 i).2.1, (aux_sym_1850 i).2.2.1,
      aux_sym_2758 i, aux_decl_76 (he i) (he i) ((eq_of_matrix_lem_643 _ᵀ _).symm.trans ((congrArg _ (p.inv i).2.2.2.2.1).trans (eq_of_matrix_lem_643 _ _))),
      V.v.aux_sym_1126 V.a (he i) ((Commute.map (aux_sym_10896 i) (aux_sym_7115 F)).smul_left s), fun x => ?_⟩, fun i y hy f => ?_,
    p.prop.imp fun q h => ⟨h.1, fun i y hy f v => V.aux_sym_8427 hτ p g he ht f₀ fun k => h.2 i _ (g.aux_sym_208 _ h₀ h₁ hy) (aux_eq_lem_15742 _ (ht i) (f₀ i) f).2⟩,
    Nat.cast_injective ((trace_eq_lem_73 (aux_sym_2758 0)).symm.trans (rk.trans (trace_eq_lem_73 (aux_sym_2758 1)))), ?_, _, h₁, fun i => (aux_sym_1850 i).2.2.2, aux_sym_5955⟩
  · rw [show aux_sym_10744 F _ = ad D.L F (Pi.single i 1) *ᵥ Pi.single k 1 by ext; simp [ad, aux_sym_10744, Pi.single_apply], mulVec_mulVec, g.l, ← mulVec_mulVec,
      aux_eq_lem_16322 p, mulVec_single_one, mulVec_single_one]; rfl
  · rw [aux_sym_4243, ← transpose_map, transpose_mul, transpose_mul, transpose_transpose, show (aux_sym_3042 F h_step_36782)ᵀ = -aux_sym_3042 F h_step_36782 from
      (congrArg (aux_sym_3042 F) p.cm.1).trans (map_neg (aux_sym_7115 F) _), Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    exact Matrix.map_neg _ (map_neg _) _
  · rw [sum_eq_lem_955 hτ hz, sum_eq_of_ring_hom_lem_2 hτ, mul_sum, ← sum_add_distrib]
    exact sum_eq_zero fun i _ => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hz, transpose_mul, Matrix.mul_assoc _ z₀ᵀ, ← Matrix.add_mul, ← Matrix.mul_add,
        p.cm.2.2.2.2.1, Matrix.mul_zero, Matrix.zero_mul]
  · rw [smul_mul_assoc, one_mul, ← map_smul]
    exact congrArg _ (funext fun k => congrFun₂ (g.o _) k i)
  · obtain ⟨f, rfl⟩ := (g.aux_sym_5619 w).1 m
    obtain ⟨Q, rfl⟩ := Algebra.adjoin_mem_exists_aeval _ _ (V.s.2.2.ge (Algebra.mem_top (x := f)))
    exact (aeval_algHom_apply ω.toRatAlgHom _ Q ▸ aeval_mem_adjoin_singleton ℚ _ : ω.toRatAlgHom _ ∈ Algebra.adjoin ℚ _)
  · have k : aux_sym_3042 F (t₀ i) *ᵥ G *ᵥ aux_sym_10744 F x = G *ᵥ aux_sym_10744 F (t i *ᵥ x) := by rw [mulVec_mulVec, ← aux_sym_1168.1 (ht i).1, ← aux_sym_2247, mulVec_mulVec]
    exact ⟨fun h => V.v.aux_sym_1126 (V.r' x) (he i) ((aux_iff_lem_1914 p i _).1 (by rw [k,        h])), fun h => g.g.aux_eq_lem_2303 (k.symm.trans ((aux_iff_lem_1914 p i _).2
      (V.v.aux_eq_lem_1533 (V.r' x) (he i) (V.aux_sym_8305 p g _) (V.aux_sym_8218 (aux_sym_10896 i)) h)))⟩
  · have k := fun k => p.two i _ (g.aux_sym_208 (τ k) h₀ h₁ hy) (aux_eq_lem_15742 _ (ht i) (f₀ i) f).2
    have J := fun k => V.J (y := y) (y₀ := y₀) p (τ k) (hz k)
    exact ⟨aux_sym_3131 hτ d fun l => (aux_sym_3907.1 (aux_lem_2302 (aux_sym_544 (aux_sym_3907.2 (J l) :) 2) (aux_sym_3907.2 (h_step_19898 i l) :) :)).trans
      ((congrArg (· * _) (k l).1).trans (by rw [Matrix.mul_neg, Matrix.neg_mul, h_step_19898])), fun v u n => aux_decl_383 hτ d J n fun l =>
      (k l).2 _ (by rw [mulVec_mulVec, ← h_step_19898, ← mulVec_mulVec, u])⟩
  have e0 := (p.inv 0).2.2.2.1
  obtain ⟨w, -, hw⟩ := le_of_poly_finrank_lem_2 (fun _ => aux_sym_4696 p.cm.2.2.2.1) (W := aux_sym_6806 (e₀ 1) (e₀ 0)) (fun c m v h => by
    rw [aux_iff_lem_1028 e0] at h ⊢
    simp only [mulVec_mulVec, fun i => aux_sym_6257 (aux_sym_10896 i).symm m]
    rw [← mulVec_mulVec, ← mulVec_mulVec, h.1, h.2]; exact ⟨rfl, mulVec_zero _⟩) (by have := finrank_eq_lem_48 (e₀ 1) (e₀ 0); have := p.cross.2.1; omega)
  obtain ⟨x₀, hx⟩ := V.v.aux_sym_1139 (aux_sym_10744 F w)
  refine (finrank_eq_lem_48 (e 1) _).trans_le (Nat.add_le_add_left (aux_le_lem_1743 (w := x₀) fun x h => ?_) _)
  rw [aux_iff_lem_1028 (aux_sym_2758 0)] at h
  have k : ∀ A B x, (A, B) ∈ aux_sym_3505 P → A *ᵥ P *ᵥ aux_sym_10744 F x = P *ᵥ aux_sym_10744 F (B *ᵥ x) := fun A B x h => by
    rw [mulVec_mulVec, ← aux_sym_1168.1 h, ← aux_sym_2247, mulVec_mulVec]
  obtain ⟨A, m, u⟩ := aux_sym_6495 (W := aux_decl_292 (aux_sym_3042 F a₀) (aux_sym_10744 F w)) (x := P *ᵥ aux_sym_10744 F x) fun φ => by
    obtain ⟨c, m, u⟩ := hw ((aux_iff_lem_1028 e0).2 ⟨(eq_of_matrix_linear_map_lem_12 φ _ _).symm.trans (by rw [k _ _ x (he 0), h.1]), (eq_of_matrix_linear_map_lem_12 φ _ _).symm.trans (by
      rw [k _ _ x (he 1), h.2]; ext; simp [aux_sym_10744, mulVec, dotProduct])⟩)
    exact ⟨_, aux_mem_lem_554 m, (aux_sym_2247 _ _).trans (congrArg (aux_sym_10744 F) u)⟩
  obtain ⟨B, m', h'⟩ := V.up m
  refine ⟨B, m', V.v.aux_eq_lem_2303 ((k _ _ _ h').symm.trans ?_)⟩
  rw [hx, mulVec_mulVec, (V.aux_sym_9547 (aux_sym_6257 rfl m).symm).eq, ← mulVec_mulVec, show A *ᵥ _ = _ from u, mulVec_mulVec, V.v.fix]
end aux_sym_10141

end aux_sym_6671.aux_sym_6529.AuxNs502
