import Proofs.Matrix.MatrixSubmoduleLinIndepEq9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxNs2056
open Matrix aux_sym_2281.B
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_5458 aux_sym_2941 aux_sym_5808 aux_sym_822 aux_sym_345 toR AuxNs1940 AuxNs382 AuxNs459 aux_sym_1764)
variable {g n : ℕ}
section
variable {R : Type} [Field R] [CharZero R]
omit [CharZero R] in
def ev (x : aux_sym_6975 g → R) : AuxNs196 g R →ₗ[R] aux_sym_6975 g → R := ⟨⟨fun A => A *ᵥ x, fun A B => add_mulVec A B x⟩, fun c A => smul_mulVec c A x⟩

theorem aux_eq_lem_7824 (φ : AuxNs196 g R →ₗ[R] AuxNs196 g R) (h1 : ∀ A, aux_sym_2941 A → aux_sym_2941 (φ A))
    (h2 : ∀ A B, aux_sym_2941 A → aux_sym_2941 B → φ (A * B - B * A) = φ A * φ B - φ B * φ A) {e f w : aux_sym_6975 g → R} {c : R} (aux_sym_2110 : aux_sym_165 e f = 1)
    (c0 : c ≠ 0) (aux_sym_6643 : w ≠ 0) (hw : φ (aux_sym_273 e e) = c • aux_sym_273 w w) : ∃ β : AuxNs196 g R, (∀ A, aux_sym_2941 A → φ A * β = β * A) ∧
      (∀ u, φ (aux_sym_273 u u) = c • aux_sym_273 (β *ᵥ u) (β *ᵥ u)) ∧ ∀ u v, c * aux_sym_165 (β *ᵥ u) (β *ᵥ v) = aux_sym_165 u v := by
  have aux_sym_7073 : aux_sym_165 f e = -1 := by rw [aux_eq_lem_7393, aux_sym_2110]
  have aux_sym_5578 : ∀ r, c • aux_sym_273 r w = 0 → r = 0 := fun r h => aux_eq_zero_lem_1750 aux_sym_6643 ((smul_eq_zero.1 h).resolve_left c0)
  have aux_sym_5270 : ∀ A, aux_sym_2941 A → φ (aux_sym_273 (A *ᵥ e) e) = c • aux_sym_273 (φ A *ᵥ w) w := fun A a => by
    have := h2 A _ a (aux_lem_31940 e e)
    rw [aux_eq_lem_13465 a, hw, mul_smul_comm, smul_mul_assoc, ← smul_sub, aux_eq_lem_13465 (h1 A a), aux_sym_6298 e, aux_sym_6298 w, map_add] at this
    linear_combination (norm := module) (2 : R)⁻¹ • this
  have aux_sym_6786 : ∀ v, ∃ A, aux_sym_2941 A ∧ A *ᵥ e = v := fun v => ⟨-aux_sym_273 v f - (aux_sym_165 v e / 2) • aux_sym_273 f f,
    (matrixSubmoduleDef_12 g R).sub_mem ((matrixSubmoduleDef_12 g R).neg_mem (aux_lem_31940 v f)) ((matrixSubmoduleDef_12 g R).smul_mem _ (aux_lem_31940 f f)), by
      rw [sub_mulVec, neg_mulVec, smul_mulVec, aux_eq_lem_13046, aux_eq_lem_13046, aux_sym_7073]; module⟩
  obtain ⟨σ, hσ⟩ := (ev e ∘ₗ (matrixSubmoduleDef_12 g R).subtype).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 fun v => let ⟨A, a, q⟩ := aux_sym_6786 v; ⟨⟨A, a⟩, q⟩)
  obtain ⟨β, K⟩ : ∃ β : AuxNs196 g R, ∀ A, aux_sym_2941 A → φ A *ᵥ w = β *ᵥ A *ᵥ e :=
    ⟨LinearMap.toMatrix' (ev w ∘ₗ φ ∘ₗ (matrixSubmoduleDef_12 g R).subtype ∘ₗ σ), fun A a => by
      rw [← toLin'_apply (LinearMap.toMatrix' _), toLin'_toMatrix']
      have := aux_sym_5270 _ ((matrixSubmoduleDef_12 g R).sub_mem a (σ (A *ᵥ e)).2)
      rw [sub_mulVec, show (σ (A *ᵥ e)).1 *ᵥ e = A *ᵥ e from LinearMap.congr_fun hσ _, aux_eq_lem_16621, sub_self, map_zero, map_sub,
        sub_mulVec] at this
      exact sub_eq_zero.1 (aux_sym_5578 _ this.symm)⟩
  have S1 : ∀ v, φ (aux_sym_273 v e) = c • aux_sym_273 (β *ᵥ v) w := fun v => by
    obtain ⟨A, a, rfl⟩ := aux_sym_6786 v
    rw [aux_sym_5270 A a, K A a]
  have be : β *ᵥ e = w := sub_eq_zero.1 (aux_sym_5578 _ (by rw [aux_eq_lem_16621, smul_sub, ← S1, hw, sub_self]))
  obtain ⟨d, hd⟩ : ∃ d : AuxNs196 g R → (aux_sym_6975 g → R) → aux_sym_6975 g → R, ∀ A v, d A v = φ A *ᵥ β *ᵥ v - β *ᵥ A *ᵥ v := ⟨_, fun _ _ => rfl⟩
  have aux_sym_7370 : ∀ A, aux_sym_2941 A → ∀ v, φ (aux_sym_273 (A *ᵥ e) v) = c • aux_sym_273 (β *ᵥ A *ᵥ e) (β *ᵥ v) + c • aux_sym_273 (d A v) w := fun A a v => by
    have := h2 A _ a (aux_lem_31940 v e)
    rw [aux_eq_lem_13465 a, map_add, S1, S1, mul_smul_comm, smul_mul_assoc, ← smul_sub, aux_eq_lem_13465 (h1 A a), K A a, aux_sym_6298 v,
      aux_sym_6298 (β *ᵥ v)] at this
    rw [hd, aux_eq_lem_16621]
    linear_combination (norm := module) this
  have a : ∀ A t, aux_sym_2941 A → A *ᵥ e = t • e → ∀ v, d A v = 0 := fun A (t : R) a q v => aux_sym_5578 _ (by
    have := aux_sym_7370 A a v
    rw [q, mulVec_smul, aux_eq_lem_16455, aux_eq_lem_16455, map_smul, aux_sym_6298 e, S1, be, aux_sym_6298 w] at this
    linear_combination (norm := module) -this)
  have b : ∀ A, aux_sym_2941 A → φ A *ᵥ β *ᵥ e = β *ᵥ A *ᵥ e := fun A a => by rw [be, K A a]
  have he : ∀ x, aux_sym_273 x e *ᵥ e = aux_sym_165 x e • e := fun x => by rw [aux_eq_lem_13046, aux_eq_zero_lem_646, zero_smul, zero_add]
  have st : ∀ x F B v, aux_sym_2941 F → F *ᵥ e = x → aux_sym_2941 B →
      φ (aux_sym_273 x e) *ᵥ d B v = aux_sym_165 e (B *ᵥ e) • d F v + aux_sym_165 e v • d B x + aux_sym_165 e x • d B v := fun x F B v p q r => by
    have aH : ∀ v, φ (aux_sym_273 x e) *ᵥ β *ᵥ v = β *ᵥ aux_sym_273 x e *ᵥ v := fun v => sub_eq_zero.1 (hd _ v ▸ a _ _ (aux_lem_31940 x e) (he x) v)
    have := a (aux_sym_273 x e * B - B * aux_sym_273 x e + aux_sym_165 x e • B - aux_sym_165 e (B *ᵥ e) • F) (aux_sym_165 x (B *ᵥ e)) ((matrixSubmoduleDef_12 g R).sub_mem
      ((matrixSubmoduleDef_12 g R).add_mem (aux_lem_4959 (aux_lem_31940 x e) r) ((matrixSubmoduleDef_12 g R).smul_mem _ r)) ((matrixSubmoduleDef_12 g R).smul_mem _ p)) (by
        rw [sub_mulVec, add_mulVec, sub_mulVec, smul_mulVec, smul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, he, q, aux_eq_lem_13046,
          mulVec_smul]
        module) v
    rw [hd, map_sub, map_add, map_smul, map_smul, h2 _ _ (aux_lem_31940 x e) r] at this
    simp only [hd, sub_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_add, mulVec_smul, aH, aux_eq_lem_13046,
      b B r, aux_eq_lem_7393 x e] at this ⊢
    linear_combination (norm := module) this
  have aux_sym_4323 : ∀ x, c * aux_sym_165 (β *ᵥ x) w = aux_sym_165 x e := fun x => smul_left_injective R aux_sym_6643 (by
    have := K _ (aux_lem_31940 x e)
    rwa [he, mulVec_smul, be, S1, smul_mulVec, aux_eq_lem_13046, aux_eq_zero_lem_646, zero_smul, zero_add, smul_smul] at this)
  have n0 : ∀ B v, aux_sym_2941 B → aux_sym_165 w (d B v) = 0 := fun B v r => by
    obtain ⟨F, p, q⟩ := aux_sym_6786 e
    have := st e F B v p q r
    rw [a F 1 p (by rw [q, one_smul]), hd B e, b B r, sub_self, aux_eq_zero_lem_646, hw, smul_mulVec, aux_eq_lem_13046, ← two_smul R, smul_zero, smul_zero,
      zero_smul, add_zero, add_zero] at this
    simpa [c0, aux_sym_6643] using this
  have kill : ∀ z (k : ℕ), aux_sym_165 w z = 0 → φ (aux_sym_273 f e) *ᵥ z = (k + 1 : R) • z → z = 0 := fun z k p q => by
    rw [S1, smul_mulVec, aux_eq_lem_13046, p, zero_smul, zero_add] at q
    have := congrArg (aux_sym_165 (β *ᵥ f)) q
    rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm, aux_sym_4323, aux_sym_7073] at this
    have t : aux_sym_165 (β *ᵥ f) z = 0 := (mul_eq_zero.1 (by linear_combination -this : (k + 2 : R) * aux_sym_165 (β *ᵥ f) z = 0)).resolve_left
      (by exact_mod_cast (k + 1).succ_ne_zero)
    rw [t, zero_smul, smul_zero] at q
    exact (smul_eq_zero.1 q.symm).resolve_left (by exact_mod_cast k.succ_ne_zero)
  obtain ⟨F, p, q⟩ := aux_sym_6786 f
  have d1 : d F f = 0 := kill _ 2 (n0 _ _ p) (by rw [st f F F f p q p, q, aux_sym_2110]; module)
  have d2 : ∀ v, d F v = 0 := fun v => kill _ 1 (n0 _ _ p) (by rw [st f F F v p q p, q, aux_sym_2110, d1]; module)
  have d3 : ∀ B, aux_sym_2941 B → d B f = 0 := fun B r => kill _ 1 (n0 _ _ r) (by rw [st f F B f p q r, aux_sym_2110, d1]; module)
  have aux_sym_5663 : ∀ B, aux_sym_2941 B → ∀ v, d B v = 0 := fun B r v => kill _ 0 (n0 _ _ r) (by rw [st f F B v p q r, aux_sym_2110, d2, d3 B r]; module)
  refine ⟨β, fun A a => aux_decl_794 fun v => by rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← hd, aux_sym_5663 A a], fun u => ?_,
    fun u v => smul_left_injective R aux_sym_6643 ?_⟩
  · obtain ⟨A, a, q⟩ := aux_sym_6786 u
    have := aux_sym_7370 A a u
    rwa [aux_sym_5663 A a, q, ← zero_smul R w, aux_eq_lem_16455, zero_smul, smul_zero, add_zero] at this
  · have := aux_sym_5663 _ (aux_lem_31940 u e) v
    rw [hd, S1, smul_mulVec, aux_eq_lem_13046, aux_eq_lem_13046, mulVec_add, mulVec_smul, mulVec_smul, be, aux_eq_lem_7393 w, aux_eq_lem_7393 e, ← aux_sym_4323 v] at this
    linear_combination (norm := module) this
end

def aux_sym_5514 (Y : AuxNs196 g ℚ) : Prop := aux_sym_2941 Y ∧ ∃ τ ∈ aux_sym_5808 g, aux_sym_822 τ = toR Y
theorem aux_eq_lem_4133 (A B : AuxNs196 g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem aux_eq_lem_7760 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [toR, J, one_apply, apply_ite Rat.cast]
theorem aux_sym_5514.aux_sym_249 (l1 : AuxNs382) {Y : AuxNs196 g ℚ} (h : aux_sym_5514 Y) : Y * Y = -1 ∧ ∀ u, aux_sym_165 u (Y *ᵥ u) ≤ 0 := by
  obtain ⟨-, τ, t, e⟩ := h
  obtain ⟨a, -, p, -⟩ := (l1 g).1 τ t
  refine ⟨aux_injective_lem_65 (by rw [aux_eq_lem_4133, ← e, a]; exact ((map_neg (Rat.castHom ℝ).mapMatrix 1).trans (by rw [map_one])).symm),
    fun u => ?_⟩
  have := p.posSemidef.dotProduct_mulVec_nonneg fun i => (u i : ℝ)
  rw [star_trivial, aux_sym_9078.aux_sym_9137, e, ← aux_eq_lem_7760, ← aux_eq_lem_4133, neg_mulVec, dotProduct_neg, neg_nonneg] at this
  rw [aux_eq_lem_14182, mulVec_mulVec]
  simp only [dotProduct, mulVec, toR, map_apply] at this ⊢
  exact_mod_cast this
theorem aux_decl_331 (aux_sym_1247 : AuxNs459) (e : aux_sym_6975 g → ℚ) (t : ℚ) : aux_sym_5514 (J (Fin g) ℚ + t • (aux_sym_273 e e * J (Fin g) ℚ - J (Fin g) ℚ * aux_sym_273 e e) +
    (t ^ 2 * (2 * e ⬝ᵥ e)) • aux_sym_273 e e) := by
  refine ⟨(matrixSubmoduleDef_12 g ℚ).add_mem ((matrixSubmoduleDef_12 g ℚ).add_mem aux_lem_30949 ((matrixSubmoduleDef_12 g ℚ).smul_mem _ (aux_lem_4959 (aux_lem_31940 e e) aux_lem_30949)))
    ((matrixSubmoduleDef_12 g ℚ).smul_mem _ (aux_lem_31940 e e)), ?_⟩
  obtain ⟨τ, t0, c⟩ := aux_sym_2281.MatrixTraceNs6.aux_lem_10087 (J_squared (Fin g) ℝ) (by rw [J_squared, neg_neg]; exact PosDef.one)
  have x0 : t • aux_sym_273 e e * t • aux_sym_273 e e = 0 := by
    have := aux_eq_lem_4901 e 1
    rw [mul_one, one_mulVec, aux_eq_zero_lem_646, mul_zero, zero_smul] at this
    rw [smul_mul_smul_comm, this, smul_zero]
  have s : aux_sym_2941 (t • aux_sym_273 e e) := (matrixSubmoduleDef_12 g ℚ).smul_mem _ (aux_lem_31940 e e)
  obtain ⟨m, q, -⟩ := ((aux_sym_1247 g).2.2.2 (1 + t • aux_sym_273 e e) (SymplecticGroup.mem_iff'.2 (by
    unfold aux_sym_2941 at s
    rw [transpose_add, transpose_one]
    generalize t • aux_sym_273 e e = x at *
    linear_combination (norm := noncomm_ring) s + s * x - J (Fin g) ℚ * x0))).2 τ t0
  refine ⟨_, m, ?_⟩
  rw [q, c, inv_eq_right_inv (B := toR (1 - t • aux_sym_273 e e)) (by
    rw [← aux_eq_lem_4133, show (1 + t • aux_sym_273 e e) * (1 - t • aux_sym_273 e e) = 1 by
      generalize t • aux_sym_273 e e = x at *
      linear_combination (norm := noncomm_ring) -x0]
    exact map_one (Rat.castHom ℝ).mapMatrix), ← aux_eq_lem_7760, ← aux_eq_lem_4133, ← aux_eq_lem_4133]
  congr 1
  simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, aux_eq_lem_4901, aux_eq_lem_13844]
  module
theorem aux_lem_13353 {q : ℚ} {m : ℤ} (h : q * q = m) : ∃ k : ℤ, q = k := by
  have := Rat.mul_self_den q
  rw [h, Rat.den_intCast] at this
  exact ⟨q.num, (Rat.coe_int_num_of_den_eq_one (Nat.eq_one_of_mul_eq_one_left this.symm)).symm⟩
theorem aux_sym_168 {κ : Type} [Fintype κ] (x : κ → ℚ) : ∃ m y : κ → ℤ, ∀ a, x a = (∑ b, x b * m b) * y a := by
  classical
  obtain ⟨⟨d, d0⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) x
  choose B hB using h
  obtain ⟨m, hm⟩ := Finset.gcd_eq_sum_mul Finset.univ B
  choose y hy using fun a => Finset.gcd_dvd (f := B) (Finset.mem_univ a)
  have e : ∀ a, (d : ℚ) * x a = B a := fun a => (zsmul_eq_mul _ _).symm.trans (hB a).symm
  refine ⟨m, y, fun a => mul_left_cancel₀ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero d0) : (d : ℚ) ≠ 0) ?_⟩
  rw [e, ← mul_assoc, Finset.mul_sum, hy a, hm]
  simp only [← mul_assoc, e]
  push_cast
  rfl

theorem aux_decl_300 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (φ : AuxNs196 g ℚ →ₗ[ℚ] AuxNs196 g ℚ) (h1 : ∀ A, aux_sym_2941 A → aux_sym_2941 (φ A))
    (h2 : ∀ A B, aux_sym_2941 A → aux_sym_2941 B → φ (A * B - B * A) = φ A * φ B - φ B * φ A) (h3 : ∀ B, aux_sym_2941 B → ∃ A, aux_sym_2941 A ∧ φ A = B)
    (h4 : ∀ A, aux_sym_2941 A → φ A = 0 → A = 0) (h5 : ∀ Y, aux_sym_5514 Y → aux_sym_5514 (φ Y)) (aux_sym_10106 : ∀ A, aux_sym_2941 A → ∃ B, φ (aux_sym_345 A) = aux_sym_345 B) :
    ∃ β : aux_sym_5458 g, ∀ A, aux_sym_2941 A → φ A * aux_sym_345 β.1 = aux_sym_345 β.1 * A := by
  rcases isEmpty_or_nonempty (aux_sym_6975 g) with z | ⟨⟨i⟩⟩
  · exact ⟨1, fun _ _ => Matrix.ext fun i => z.elim i⟩
  obtain ⟨e, aux_sym_2758⟩ : ∃ e : aux_sym_6975 g → ℚ, e ⬝ᵥ e = 1 := ⟨Pi.single i 1, by simp⟩
  have e0 : e ≠ 0 := fun z => by simp [z] at aux_sym_2758
  obtain ⟨f, aux_sym_2110⟩ := aux_eq_lem_7672 e0
  have aux_sym_9368 : φ (aux_sym_273 e e) * φ (aux_sym_273 e e) = 0 := by
    have k := fun t => ((h5 _ (aux_decl_331 aux_sym_1247 e t)).aux_sym_249 l1).1
    simp only [aux_sym_2758, map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at k
    linear_combination (norm := module) (96 : ℚ)⁻¹ • (k 2 - (4 : ℚ) • k 1 + (6 : ℚ) • k 0 - (4 : ℚ) • k (-1) + k (-2))
  obtain ⟨u, aux_sym_6643⟩ : ∃ u, φ (aux_sym_273 e e) *ᵥ u ≠ 0 := by_contra fun z => e0 (aux_eq_zero_lem_1750 e0 (h4 _ (aux_lem_31940 e e) (aux_decl_794 fun u => by
    rw [zero_mulVec]; exact by_contra fun y => z ⟨u, y⟩)))
  obtain ⟨c, c0, hw⟩ : ∃ c : ℚ, c ≠ 0 ∧ φ (aux_sym_273 e e) = c • aux_sym_273 (φ (aux_sym_273 e e) *ᵥ u) (φ (aux_sym_273 e e) *ᵥ u) := by
    obtain ⟨A, a, q⟩ := h3 _ (aux_lem_31940 u u)
    have s := aux_lem_31940 e e
    have x0 := aux_eq_lem_4901 e 1
    rw [mul_one, one_mulVec, aux_eq_zero_lem_646, mul_zero, zero_smul] at x0
    have k := h2 _ _ s (aux_lem_4959 s a)
    rw [show aux_sym_273 e e * (aux_sym_273 e e * A - A * aux_sym_273 e e) - (aux_sym_273 e e * A - A * aux_sym_273 e e) * aux_sym_273 e e = -(aux_sym_273 e e * A * aux_sym_273 e e + aux_sym_273 e e * A * aux_sym_273 e e) by
      linear_combination (norm := noncomm_ring) x0 * A + A * x0, aux_eq_lem_4901, h2 _ _ s a, q, aux_eq_lem_13465 (h1 _ s), aux_sym_6298 u, mul_add,
      add_mul, add_sub_add_comm, aux_eq_lem_13465 (h1 _ s), mulVec_mulVec, aux_sym_9368, zero_mulVec, ← zero_smul ℚ u, aux_eq_lem_16455, zero_smul, zero_add,
      map_neg, map_add, map_smul] at k
    have k' : aux_sym_273 (φ (aux_sym_273 e e) *ᵥ u) (φ (aux_sym_273 e e) *ᵥ u) = (-2 * aux_sym_165 e (A *ᵥ e)) • φ (aux_sym_273 e e) := by
      linear_combination (norm := module) -((2 : ℚ)⁻¹ • k)
    have aux_sym_7933 : -2 * aux_sym_165 e (A *ᵥ e) ≠ 0 := fun z => aux_sym_6643 (aux_eq_zero_lem_1750 aux_sym_6643 (by rw [k', z, zero_smul]))
    exact ⟨_, inv_ne_zero aux_sym_7933, by rw [k', inv_smul_smul₀ aux_sym_7933]⟩
  obtain ⟨β, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_eq_lem_7824 φ h1 h2 aux_sym_2110 c0 aux_sym_6643 hw
  have cp : 0 < c := by
    have := ((h5 _ (aux_decl_331 aux_sym_1247 e 0)).aux_sym_249 l1).2 (β *ᵥ e)
    have q := aux_sym_5404 e (J (Fin g) ℚ *ᵥ e)
    rw [zero_smul, zero_pow two_ne_zero, zero_mul, zero_smul, add_zero, add_zero, mulVec_mulVec, aux_sym_8407 _ aux_lem_30949, ← mulVec_mulVec] at this
    rw [aux_eq_lem_13844, aux_sym_2758] at q
    by_contra z
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 z) this]
  have aux_sym_7635 : ∀ a : aux_sym_6975 g × aux_sym_6975 g, ∃ m : ℤ, c * β a.1 a.2 * β a.1 a.2 = m := fun ⟨k, j⟩ => by
    have aux_sym_3336 : aux_sym_345 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [aux_sym_345, J, one_apply]
    have s : aux_sym_273 (Pi.single j 1) (Pi.single j 1) = (2 : ℚ) • aux_sym_345 (single j j 1 * J (Fin g) ℤ) := by
      rw [aux_sym_9078.aux_sym_918.aux_sym_2869, aux_sym_3336, aux_sym_273, ← two_smul ℚ, smul_mul_assoc]
      congr 2
      ext p q
      by_cases a : j = p <;> by_cases b : j = q <;> simp [aux_sym_345, vecMulVec_apply, single_apply, Pi.single_apply, a, b, eq_comm]
    obtain ⟨B, hB⟩ := aux_sym_10106 (single j j 1 * J (Fin g) ℤ) (aux_lem_23106 (by
      rw [← inv_smul_smul₀ (two_ne_zero (α := ℚ)) (aux_sym_345 _), ← s]; exact (matrixSubmoduleDef_12 g ℚ).smul_mem _ (aux_lem_31940 _ _)))
    have := congrArg (fun M => (M * J (Fin g) ℚ) k k) (aux_sym_6691 (Pi.single j 1))
    simp only [s, map_smul, hB] at this
    rw [aux_sym_273, smul_mul_assoc, smul_mul_assoc, mul_assoc, J_squared, ← aux_sym_3336, ← aux_sym_9078.aux_sym_918.aux_sym_2869] at this
    refine ⟨-(B * J (Fin g) ℤ) k k, ?_⟩
    simp only [aux_sym_345, mulVec_single_one, mul_neg, mul_one, Matrix.smul_apply, Matrix.neg_apply, Matrix.add_apply, vecMulVec_apply,
      map_apply, col_apply, smul_eq_mul] at this
    rw [Int.cast_neg]
    linear_combination this / 2
  choose m1 aux_sym_7635 using aux_sym_7635
  choose aux_sym_1112 aux_sym_4725 using fun a a' : aux_sym_6975 g × aux_sym_6975 g => aux_lem_13353 (q := c * β a.1 a.2 * β a'.1 a'.2) (m := m1 a * m1 a') (by
    rw [Int.cast_mul, ← aux_sym_7635, ← aux_sym_7635]; ring)
  obtain ⟨m, y, hy⟩ := aux_sym_168 fun a : aux_sym_6975 g × aux_sym_6975 g => β a.1 a.2
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c * ((∑ a : aux_sym_6975 g × aux_sym_6975 g, β a.1 a.2 * m a) * ∑ a : aux_sym_6975 g × aux_sym_6975 g, β a.1 a.2 * m a) = k :=
    ⟨∑ a, ∑ a', aux_sym_1112 a a' * (m a * m a'), by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a' _ => by rw [← aux_sym_4725]; ring⟩
  generalize (∑ a : aux_sym_6975 g × aux_sym_6975 g, β a.1 a.2 * m a) = r at hy hk
  obtain rfl : β = r • aux_sym_345 (of fun p q => y (p, q)) := Matrix.ext fun p q => hy (p, q)
  generalize (of fun p q => y (p, q) : AuxNs196 g ℤ) = B at *
  have s : k • (Bᵀ * J (Fin g) ℤ * B) = J (Fin g) ℤ := aux_sym_5009 (by
    have aux_sym_3336 : aux_sym_345 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [aux_sym_345, J, one_apply]
    refine (map_zsmul (Int.castRingHom ℚ).mapMatrix _ _).trans ?_
    change k • aux_sym_345 _ = _
    rw [aux_sym_9078.aux_sym_918.aux_sym_2869, aux_sym_9078.aux_sym_918.aux_sym_2869, aux_sym_3336, ← Int.cast_smul_eq_zsmul ℚ, ← hk]
    refine aux_lem_10768 fun u v => ?_
    rw [← aux_eq_lem_14182, ← aux_sym_5404, smul_mulVec, smul_mulVec, smul_mulVec, map_smul, map_smul, LinearMap.smul_apply, dotProduct_smul,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, show aux_sym_345 Bᵀ = (aux_sym_345 B)ᵀ from rfl, vecMul_transpose, aux_eq_lem_14182]
    simp only [smul_eq_mul]
    ring)
  have aux_sym_5336 : k = 1 := Int.eq_one_of_dvd_one (by exact_mod_cast hk ▸ mul_nonneg cp.le (mul_self_nonneg r))
    ⟨-((Bᵀ * J (Fin g) ℤ * B) * J (Fin g) ℤ) i i, by
      have := congrArg (fun M => (M * J (Fin g) ℤ) i i) s
      simp only [smul_mul_assoc, J_squared, Matrix.smul_apply, Matrix.neg_apply, one_apply_eq, smul_eq_mul] at this
      rw [mul_neg, this, neg_neg]⟩
  rw [aux_sym_5336, one_smul] at s
  refine ⟨⟨B, SymplecticGroup.mem_iff'.2 s⟩, fun A a => smul_right_injective _ (r := r) (fun z => by simp [z, aux_sym_5336] at hk) ?_⟩
  simpa only [mul_smul_comm, smul_mul_assoc] using aux_sym_8407 A a

theorem aux_eq_lem_12821 (γ : aux_sym_5527 n) (a : aux_sym_3583 n ℚ) : aux_sym_8218 (aux_sym_5088 γ *ᵥ a) = aux_sym_47 γ (aux_sym_8218 a) := funext fun i => by
  simp [aux_sym_8218, aux_sym_5088, aux_sym_47, mulVec, dotProduct]
theorem aux_sym_6412.aux_decl_416 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) {D : AuxStruct54} {b : Fin D.n → AuxNs196 g ℤ} {π} (h : aux_sym_6412 D b π) {γ} (a : auxDef_4889 D.L D.y₀ γ) :
    ∃ β : aux_sym_5458 g, ∀ x, aux_sym_74 ℚ b (aux_sym_5088 γ *ᵥ x) * aux_sym_345 β.1 = aux_sym_345 β.1 * aux_sym_74 ℚ b x := by
  obtain ⟨l, hl⟩ := (aux_sym_74 ℚ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.aux_sym_9417)
  obtain ⟨φ, e⟩ : ∃ φ : AuxNs196 g ℚ →ₗ[ℚ] AuxNs196 g ℚ, ∀ x, φ (aux_sym_74 ℚ b x) = aux_sym_74 ℚ b (aux_sym_7426 ℚ γ *ᵥ x) :=
    ⟨aux_sym_74 ℚ b ∘ₗ (aux_sym_7426 ℚ γ).mulVecLin ∘ₗ l, fun x => congrArg (fun y => aux_sym_74 ℚ b (aux_sym_7426 ℚ γ *ᵥ y)) (LinearMap.congr_fun hl x)⟩
  refine (aux_decl_300 l1 aux_sym_1247 φ (fun A s => ?_) (fun A B s s' => ?_) (fun A s => ?_) (fun A s z => ?_) (fun A ⟨s, τ, t, c⟩ => ?_)
    fun A s => ?_).imp fun β q x => (congrArg (· * _) (e x).symm).trans (q _ (h.aux_sym_2041 x))
  rotate_right
  · obtain ⟨x, rfl⟩ := h.aux_sym_625 A s
    exact ⟨aux_sym_74 ℤ b (γ.1 *ᵥ x), by
      rw [aux_eq_lem_10359, aux_eq_lem_10359, e]; exact congrArg _ (funext fun i => ((Int.castRingHom ℚ).map_mulVec γ.1 x i).symm)⟩
  all_goals obtain ⟨x, rfl⟩ := h.aux_eq_lem_4432 s
  · exact e x ▸ h.aux_sym_2041 _
  · obtain ⟨y, rfl⟩ := h.aux_eq_lem_4432 s'
    rw [← h.aux_sym_1028, e, e, e, ← h.aux_sym_1028, mulVec_mulVec, aux_eq_lem_13218 a, mulVec_mulVec]
  · exact ⟨_, h.aux_sym_2041 (aux_sym_7426 ℚ γ⁻¹ *ᵥ x), by rw [e, mulVec_mulVec, (aux_eq_lem_10532 γ).1, one_mulVec]⟩
  · rw [← one_mulVec x, ← (aux_eq_lem_10532 γ).2, ← mulVec_mulVec, h.aux_sym_9417 ((e x).symm.trans (z.trans (map_zero _).symm)), mulVec_zero,
      map_zero]
  · obtain ⟨τ', t', c'⟩ := h.bij.2.2 (a.2.le ⟨_, h.bij.1 t, rfl⟩)
    rw [h.aux_sym_822 τ t, aux_sym_8403, ← map_smul] at c
    refine ⟨e x ▸ h.aux_sym_2041 _, τ', t', ?_⟩
    rw [h.aux_sym_822 τ' t', c', e, aux_sym_8403, show aux_sym_8218 (aux_sym_7426 ℚ γ *ᵥ x) = _ from aux_eq_lem_12821 γ x, ← h.aux_sym_9417 c, aux_sym_47, aux_sym_47, mulVec_smul, map_smul]

theorem aux_sym_1539 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) : auxDef_6171 := fun _ _ _ _ s _ a => by
  obtain ⟨b, rfl, h⟩ := eq_of_linear_map_lem_29 s
  exact h.aux_decl_416 l1 aux_sym_1247 a

end aux_sym_6671.aux_sym_2902.AuxNs2056
