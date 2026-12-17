import Proofs.Matrix.MatrixDetTraceEq43

set_option autoImplicit false
noncomputable section
namespace aux_sym_2281.MatrixTraceNs10
open Matrix Complex AuxNs383 Finset aux_sym_2281.B
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_5458 Lie aux_sym_6975 aux_sym_47 den auxDef_6068 aux_sym_108 aux_sym_5808 aux_sym_822 toR aux_sym_345 aux_sym_7570 aux_sym_5355 aux_sym_4713 aux_sym_19 aux_sym_2941 AuxNs382 AuxNs459 aux_sym_6390 aux_sym_1764 aux_sym_10759 AuxNs5361 aux_sym_8971 aux_sym_9137 aux_sym_5787 aux_sym_179)
open aux_sym_6671 (MatrixSumStruct ad aux_sym_9261 aux_sym_8060 aux_sym_94 aux_sym_3558 aux_sym_2504 AuxNs564 auxDef_4889 AuxNs326)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m : ℕ} {L : MatrixSumStruct n} {J₀ : Fin n → ℝ}

theorem aux_lem_13115 {κ : Type} [Fintype κ] [DecidableEq κ] {G A A' : Matrix κ κ ℝ} (p : G.PosDef) (e : Aᵀ * G = G * A')
    (n : A ≠ 0) : 0 < (A * A').trace := by
  have := (p.inv.transpose.kronecker p).dotProduct_mulVec_pos (x := A.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, e, trace_mul_comm, ← mul_assoc, ← mul_assoc, nonsing_inv_mul _ p.det_pos.ne'.isUnit, one_mul,
    trace_mul_comm] at this

theorem trace_lt_lem_2 (l1 : AuxNs382) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {A : AuxNs196 g ℝ} (a : aux_sym_2941 A) (n : A ≠ 0) :
    0 < (A * (aux_sym_822 τ * A * aux_sym_822 τ)).trace := by
  obtain ⟨s, -, p, -⟩ := (l1 g).1 τ h
  refine aux_lem_13115 p ?_ n
  unfold aux_sym_2941 at a
  unfold aux_sym_9137
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * s * A * aux_sym_822 τ - a * aux_sym_822 τ

variable (L) in
abbrev aux_sym_5344 (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 + (2 : ℝ) • ad L ℝ x ^ 2

theorem aux_sym_8293 {T : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (s : Tᵀ = T) (i : (ad L ℝ x)ᵀ * T + T * ad L ℝ x = 0) :
    (-(T * aux_sym_5344 L x)).IsHermitian := by
  refine IsHermitian.neg ?_
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, s, transpose_add, transpose_one, transpose_smul,
    pow_two, transpose_mul, aux_sym_5344, pow_two, two_smul, two_smul]
  linear_combination (norm := noncomm_ring) (ad L ℝ x)ᵀ * i + (ad L ℝ x)ᵀ * i - i * ad L ℝ x - i * ad L ℝ x

variable (c : aux_sym_280 L J₀ g m)

theorem aux_eq_lem_11092 {R : Type} [Field R] [CharZero R] (h₀ : J₀ ∈ aux_sym_8060 L) :
    ∃ π : AuxNs196 g R →ₗ[R] Fin n → R, ∀ x w, π (aux_sym_3178 R c x + aux_sym_10856 R c w) = x := by
  obtain ⟨p, hp⟩ := ((aux_sym_10856 R c).range.mkQ ∘ₗ aux_sym_3178 R c).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 fun x e => by
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero _).1 e
    exact aux_eq_lem_14169 c h₀ (fun _ => Commute.zero_left _) (aux_lem_13279 c w) (by rw [map_zero, add_zero, zero_add, hw]))
  refine ⟨p ∘ₗ (aux_sym_10856 R c).range.mkQ, fun x w => ?_⟩
  have : (aux_sym_10856 R c).range.mkQ (aux_sym_10856 R c w) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩
  rw [LinearMap.comp_apply, map_add, this, add_zero]
  exact LinearMap.congr_fun hp x

theorem aux_lem_9645 (aux_sym_3490 : aux_sym_1764) {𝔥 : Lie g} (h : aux_sym_9078.auxDef_7669 𝔥) {Y : AuxNs196 g ℝ} (y : Y ∈ aux_sym_4713 𝔥) : aux_sym_2941 Y := by
  obtain ⟨𝔰, h1, h2⟩ := (aux_sym_3490 g).2.1
  exact (h2 Y).1 (Submodule.span_mono (Set.image_mono fun A a => (h1 A).2 (h A a)) y)

theorem aux_lem_11230 (aux_sym_3490 : aux_sym_1764) (y : Fin n → ℝ) : aux_sym_2941 (aux_sym_3178 ℝ c y) :=
  aux_lem_9645 aux_sym_3490 (aux_lem_26047 c aux_sym_3490) ((aux_lem_33201 c _).2 ⟨y, 0, by rw [map_zero, add_zero]⟩)

def aux_sym_6746 (R : Type) [Field R] : Matrix (Fin n) (Fin n) R :=
  of fun i j => ((c.ρ i).map (Rat.cast : ℚ → R) * (c.ρ j).map (Rat.cast : ℚ → R)).trace

section
variable {R : Type} [Field R] [CharZero R]
theorem aux_eq_lem_12492 (x y : Fin n → R) : x ⬝ᵥ aux_sym_6746 c R *ᵥ y = (aux_sym_3178 R c x * aux_sym_3178 R c y).trace := by
  rw [aux_sym_3178, Fintype.linearCombination_apply, Fintype.linearCombination_apply, sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul, mulVec, dotProduct, mul_sum, smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (mul_assoc _ _ _).symm.trans (mul_right_comm _ _ _)
theorem aux_eq_lem_7014 : (aux_sym_6746 c R)ᵀ = aux_sym_6746 c R := Matrix.ext fun i j => by
  rw [transpose_apply, aux_sym_6746, of_apply, of_apply, trace_mul_comm]
theorem aux_lem_19374 (x : Fin n → R) : (ad L R x)ᵀ * aux_sym_6746 c R + aux_sym_6746 c R * ad L R x = 0 := aux_lem_10768 fun u v => by
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, aux_eq_lem_12492, aux_eq_lem_12492,
    aux_eq_lem_9621, aux_eq_lem_9621, zero_mulVec, dotProduct_zero, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc,
    trace_mul_comm (aux_sym_3178 R c x), mul_assoc, mul_assoc]
  ring
end

section
variable {x : Fin n → ℝ} (s : c.aux_sym_180 x * c.aux_sym_180 x = -1)
include s
theorem aux_eq_lem_7111 (y : Fin n → ℝ) : aux_sym_3178 ℝ c (aux_sym_5344 L x *ᵥ y) = -(c.aux_sym_180 x * aux_sym_3178 ℝ c y * c.aux_sym_180 x) := by
  have e := aux_eq_lem_9753 c x y
  rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul, ← aux_eq_lem_9753]
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [two_smul] at e ⊢
  linear_combination (norm := noncomm_ring) e * c.aux_sym_180 x - c.aux_sym_180 x * e + s * aux_sym_3178 ℝ c y + aux_sym_3178 ℝ c y * s

theorem aux_sym_8728 : ad L ℝ x ^ 3 = -ad L ℝ x := by
  have : aux_sym_5344 L x * ad L ℝ x = -ad L ℝ x := aux_lem_10768 fun u y => congrArg _ (aux_injective_lem_357 c (by
    have e := aux_eq_lem_9753 c x y
    rw [← mulVec_mulVec, aux_eq_lem_7111 c s, neg_mulVec, map_neg]
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [two_smul] at e ⊢
    linear_combination (norm := noncomm_ring) c.aux_sym_180 x * e * c.aux_sym_180 x - e - s * aux_sym_3178 ℝ c y * c.aux_sym_180 x + c.aux_sym_180 x * aux_sym_3178 ℝ c y * s))
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only [aux_sym_5344, two_smul] at this ⊢
  linear_combination (norm := noncomm_ring) this

theorem aux_eq_lem_5760 (y : Fin n → ℝ) : ad L ℝ y * aux_sym_5344 L x = aux_sym_5344 L x * ad L ℝ (aux_sym_5344 L x *ᵥ y) :=
  aux_lem_10768 fun u v => congrArg _ (aux_injective_lem_357 c (by
    rw [← mulVec_mulVec, ← mulVec_mulVec, aux_eq_lem_9621, aux_eq_lem_7111 c s, aux_eq_lem_7111 c s, aux_eq_lem_9621, aux_eq_lem_7111 c s]
    linear_combination (norm := noncomm_ring) c.aux_sym_180 x * aux_sym_3178 ℝ c v * c.aux_sym_180 x * aux_sym_3178 ℝ c y * s
      - s * aux_sym_3178 ℝ c y * c.aux_sym_180 x * aux_sym_3178 ℝ c v * c.aux_sym_180 x))
end

variable {c}
theorem aux_eq_lem_8191 (l1 : AuxNs382) {τ : aux_sym_3628 g} {x : Fin n → ℝ} (h : c.aux_sym_9773 τ x) : c.aux_sym_180 x * c.aux_sym_180 x = -1 :=
  h.2 ▸ ((l1 g).1 τ h.1.1).1

theorem aux_lem_6438 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) {τ : aux_sym_3628 g} {x : Fin n → ℝ} (h : c.aux_sym_9773 τ x) : (-(aux_sym_6746 c ℝ * aux_sym_5344 L x)).PosDef :=
  .of_dotProduct_mulVec_pos (aux_sym_8293 (aux_eq_lem_7014 c) (aux_lem_19374 c x)) fun y aux_sym_3129 => by
    rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, aux_eq_lem_12492, aux_eq_lem_7111 c (aux_eq_lem_8191 l1 h), mul_neg, trace_neg, neg_neg,
      ← h.2]
    exact trace_lt_lem_2 l1 h.1.1 (aux_lem_11230 c aux_sym_3490 y) fun e => aux_sym_3129 (aux_injective_lem_357 c (e.trans (map_zero _).symm))

theorem aux_lem_8533 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) (h₀ : J₀ ∈ aux_sym_8060 L) {τ : aux_sym_3628 g} {x : Fin n → ℝ} (h : c.aux_sym_9773 τ x) : x ∈ aux_sym_8060 L :=
  ⟨aux_sym_8728 c (aux_eq_lem_8191 l1 h), .of_dotProduct_mulVec_pos (aux_sym_8293 aux_eq_lem_13520 (aux_eq_zero_lem_1453 x)) fun y aux_sym_3129 => by
    rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, trace_eq_lem_82, ← trace_neg, ← mul_neg]
    refine aux_lem_13115 (aux_lem_6438 l1 aux_sym_3490 h) ?_ fun e => aux_sym_3129 (aux_eq_zero_lem_300 h₀ e)
    have a := aux_lem_19374 c y
    have b := aux_eq_lem_5760 c (aux_eq_lem_8191 l1 h) y
    change _ = _ * -ad L ℝ (aux_sym_5344 L x *ᵥ y)
    generalize ad L ℝ (aux_sym_5344 L x *ᵥ y) = E at *
    generalize aux_sym_5344 L x = θ at *
    linear_combination (norm := noncomm_ring) aux_sym_6746 c ℝ * b - a * θ⟩

variable (c)
def aux_sym_5243 : Lie g := { (aux_sym_3178 ℚ c).range with
  lie_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨_, aux_eq_lem_9621 c x y⟩ }

theorem aux_mem_lem_513 {k : ℕ} (𝔨 : Lie g) (v : Fin k → AuxNs196 g ℚ) (h : ∀ i, v i ∈ 𝔨) (x : Fin k → ℝ) :
    Fintype.linearCombination ℝ (fun i => (v i).map (Rat.cast : ℚ → ℝ)) x ∈ aux_sym_4713 𝔨 := by
  rw [Fintype.linearCombination_apply]
  exact (aux_sym_4713 𝔨).sum_mem fun i _ => (aux_sym_4713 𝔨).smul_mem _ (Submodule.subset_span ⟨_, h i, rfl⟩)

theorem aux_iff_lem_1780 (Y : AuxNs196 g ℝ) : Y ∈ aux_sym_4713 (aux_sym_5243 c) ↔ ∃ x, aux_sym_3178 ℝ c x = Y := by
  refine ⟨fun h => (Submodule.span_le (p := (aux_sym_3178 ℝ c).range)).2 ?_ h, ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, (aux_eq_lem_799 c x).symm⟩
  · rintro ⟨x, rfl⟩
    exact aux_mem_lem_513 (aux_sym_5243 c) c.ρ (fun i => ⟨Pi.single i 1, (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)⟩) x

theorem aux_exists_lem_482 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) (aux_sym_5791 : aux_sym_10759) (aux_sym_9088 : AuxNs5361) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_108 c.aux_sym_260) : ∃ x, c.aux_sym_9773 τ x := by
  have o := aux_lem_16505 c l1
  obtain ⟨N, e, -⟩ := (aux_sym_9088 g c.τ₀).2.1 _ (aux_decl_282 aux_sym_3490 o)
  have N' : aux_sym_5787 (aux_sym_5243 c) c.τ₀ := ⟨c.mem, fun A ⟨x, a⟩ => aux_lem_26047 c aux_sym_3490 A ((aux_iff_lem_1141 c A).2 ⟨x, 0, by rw [map_zero, add_zero, a]⟩),
    fun A ⟨x, a⟩ => (aux_iff_lem_1780 c _).2 (by rw [o.2, ← a, aux_eq_lem_799, aux_eq_lem_9753, ← map_smul]; exact ⟨_, rfl⟩)⟩
  obtain ⟨y, hy⟩ := (aux_iff_lem_1780 c _).1 (((aux_sym_5791 g _ _ N).2.2.2.1 _ N').1.2 (by
    rw [aux_sym_9331 l1 o]
    rintro _ ⟨y, -, rfl⟩
    exact (aux_iff_lem_1780 c _).2 ⟨y, rfl⟩) (e ▸ h)).2
  refine ⟨J₀ + (1 / 2 : ℝ) • y, h, ?_⟩
  rw [aux_eq_lem_5116, map_add, map_smul, hy, o.2, aux_eq_lem_5116]
  module

theorem aux_lem_12873 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) (aux_sym_5791 : aux_sym_10759) (aux_sym_9088 : AuxNs5361) (a3 : aux_sym_8971) : auxDef_2992 := fun g n m L J₀ c h₀ τ h => by
  obtain ⟨π, hπ⟩ := aux_eq_lem_11092 (R := ℝ) c h₀
  have h_step_41578 := aux_lem_16505 c l1
  have e : ∀ τ x, c.aux_sym_9773 τ x → (1 / 2 : ℝ) • π (aux_sym_822 τ) = x := fun τ x o => by
    rw [o.2, aux_eq_lem_5116, ← map_smul (aux_sym_3178 ℝ c), hπ, smul_smul]
    simp
  have d : IsPreconnected (aux_sym_108 c.aux_sym_260) := by
    obtain ⟨N, e, -⟩ := (aux_sym_9088 g c.τ₀).2.1 _ (aux_decl_282 aux_sym_3490 h_step_41578)
    obtain ⟨D, Φ, ch⟩ := a3 g _ _ N
    rw [e, ← ch.aux_sym_4418]
    exact ch.conv.isPreconnected.image _ ch.aux_sym_5811.continuousOn
  obtain ⟨x, o⟩ := aux_exists_lem_482 c l1 aux_sym_3490 aux_sym_5791 aux_sym_9088 h
  refine ⟨x, (d.image (fun τ => (1 / 2 : ℝ) • π (aux_sym_822 τ)) ((π.continuous_of_finiteDimensional.comp_continuousOn
    ((l1 g).2.2.1.mono (t := aux_sym_108 c.aux_sym_260) fun _ h => h.1)).const_smul (1 / 2 : ℝ))).subset_connectedComponentIn ⟨_, h_step_41578.1, e _ _ h_step_41578⟩ ?_ ⟨τ, h, e _ _ o⟩, o⟩
  rintro _ ⟨τ, h, rfl⟩
  obtain ⟨x, o⟩ := aux_exists_lem_482 c l1 aux_sym_3490 aux_sym_5791 aux_sym_9088 h
  exact (congrArg (· ∈ aux_sym_8060 L) (e _ _ o)).mpr (aux_lem_8533 l1 aux_sym_3490 h₀ o)

variable {c}
theorem aux_mem_lem_903 (p : auxDef_2992) (h₀ : J₀ ∈ aux_sym_8060 L) {τ : aux_sym_3628 g} {x : Fin n → ℝ} (h : c.aux_sym_9773 τ x) : x ∈ aux_sym_94 L J₀ :=
  let ⟨_, d, o⟩ := p g n m L J₀ c h₀ τ h.1
  aux_injective_lem_323 c (o.2.symm.trans h.2) ▸ d

end aux_sym_2281.MatrixTraceNs10
