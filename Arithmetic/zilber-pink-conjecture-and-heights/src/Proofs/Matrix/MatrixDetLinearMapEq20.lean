import Proofs.Convex.ConvexIntermediateFieldMatrix
import Proofs.Matrix.MatrixTraceSubmoduleEqZero3
import Proofs.Matrix.MatrixSubgroupComplexEq7

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_298.aux_sym_9507
open Matrix Complex aux_sym_2281.B

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {E W : V →ₗ[ℂ] V} {s : ℂ} (hs : s * s = -1)
  (h3 : ∀ x, E (E (E x)) = -E x) (hw : ∀ x, E (W x) = W (E x) + s • W x)
include hs h3 hw

lemma aux_sym_3055 (x : V) : W (E (E x)) = -(s • W (E x)) := by
  have := h3 (W x)
  simp only [hw, map_add, map_smul] at this
  rw [h3 x, map_neg] at this
  linear_combination (norm := module) (-s / 3) • this + hs • (W (E (E x)) + s • W (E x) + (s * s / 3) • W x)
lemma aux_sym_2416 (x : V) : W (W (E x)) = -(s • W (W x)) := by
  have a := aux_sym_3055 hs h3 hw (W x)
  have b := congrArg W (aux_sym_3055 hs h3 hw x)
  simp only [hw, map_add, map_smul, map_neg] at a b
  linear_combination (norm := module) (-s / 2) • (a - b) + hs • (W (W (E x)) + s • W (W x))
lemma aux_sym_9490 (x : V) : W (W (W x)) = 0 := by
  have a := aux_sym_2416 hs h3 hw (W x)
  have b := congrArg W (aux_sym_2416 hs h3 hw x)
  simp only [hw, map_add, map_smul, map_neg] at a b
  linear_combination (norm := module) (-s) • (a - b) + hs • W (W (W x))
lemma aux_sym_4648 {x : V} (h : E (E x) = s • E x) : W (E x) = 0 := by
  have a := aux_sym_3055 hs h3 hw x
  rw [h, map_smul] at a
  linear_combination (norm := module) (-s / 2) • a + hs • W (E x)
lemma aux_sym_6643 {x : V} (h : E x = s • x) : W x = 0 := by
  have a := aux_sym_4648 hs h3 hw (x := x) (by conv_lhs => rw [h, map_smul])
  rw [h, map_smul] at a
  linear_combination (norm := module) (-s) • a + hs • W x
lemma aux_sym_5336 {x : V} (h : E x - s • x = W x) : E x = s • x := by
  have a : E (E (W x)) = s • E (W x) := by
    simp only [hw, map_add, map_smul, aux_sym_3055 hs h3 hw x]
    module
  simp only [← h, map_sub, map_smul, h3] at a
  have b : E (E x) = s • E x := by
    linear_combination (norm := module) (s / 2) • a + hs • (E (E x) - (s / 2) • E x)
  have d := hw x
  rw [aux_sym_4648 hs h3 hw b, ← h, map_sub, map_smul, b] at d
  linear_combination (norm := module) s • d + hs • (E x - s • x)
lemma aux_sym_5555 {x : V} (h : E x + s • x = W x) (b : E (E x) = s • E x) : x = 0 := by
  have d := hw x
  rw [aux_sym_4648 hs h3 hw b, ← h, map_add, map_smul, b] at d
  have e : E x = s • x := by linear_combination (norm := module) (-s) • d + hs • (E x - s • x)
  rw [aux_sym_6643 hs h3 hw e, e] at h
  linear_combination (norm := module) (-s / 2) • h + hs • x
end

lemma aux_sym_19 {κ : Type} [Fintype κ] [DecidableEq κ] {E A : Matrix κ κ ℝ} (h3 : E ^ 3 = -E)
    (h : E * (E * A - A * E) - (E * A - A * E) * E = -A) : (1 + (2 : ℝ) • E ^ 2) * A = -(A * (1 + (2 : ℝ) • E ^ 2)) := by
  have e1 : E * A * E + (E * (E * A * E) * E + E * (E * A * E) * E) = 0 :=
    calc _ = E ^ 3 * A * E + E * A * E ^ 3 + E * A * E - E * (E * (E * A - A * E) - (E * A - A * E) * E) * E := by
          noncomm_ring
      _ = 0 := by rw [h, h3]; noncomm_ring
  have e2 : E * (E * A * E) * E + (E * A * E + E * A * E) = 0 :=
    calc _ = E * (E * A * E) * E + (E ^ 3 * A * E ^ 3 + E ^ 3 * A * E ^ 3) := by rw [h3]; noncomm_ring
      _ = E * (E * A * E + (E * (E * A * E) * E + E * (E * A * E) * E)) * E := by noncomm_ring
      _ = 0 := by rw [e1, mul_zero, zero_mul]
  have aux_sym_7858 : E * A * E = 0 := by linear_combination (norm := module) (2 / 3 : ℝ) • e2 - (1 / 3 : ℝ) • e1
  simp only [mul_sub, sub_mul, ← mul_assoc, aux_sym_7858] at h
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, pow_two, ← mul_assoc]
  linear_combination (norm := module) (2 : ℝ) • h

section
variable {n : ℕ} {L : MatrixSumStruct n}
def linearMapComplexDef_32 (n : ℕ) : aux_sym_3583 n ℂ →ₗ[ℝ] aux_sym_3583 n ℝ := reLm.compLeft (Fin n)
def auxDef_13428 (n : ℕ) : aux_sym_3583 n ℂ →ₗ[ℝ] aux_sym_3583 n ℝ := imLm.compLeft (Fin n)
def linearMapComplexDef_12 (n : ℕ) : aux_sym_3583 n ℝ →ₗ[ℝ] aux_sym_3583 n ℂ := ofRealAm.toLinearMap.compLeft (Fin n)
lemma aux_eq_lem_15104 (x : aux_sym_3583 n ℝ) : aux_sym_135 x = linearMapComplexDef_12 n x := rfl
lemma eq_of_complex_lem_1115 (ξ : aux_sym_3583 n ℂ) : ξ = aux_sym_135 (linearMapComplexDef_32 n ξ) + I • aux_sym_135 (auxDef_13428 n ξ) := funext fun i =>
  (re_add_im (ξ i)).symm.trans (congrArg _ (mul_comm _ _))
lemma aux_eq_lem_7149 (a b : aux_sym_3583 n ℝ) : linearMapComplexDef_32 n (aux_sym_135 a + I • aux_sym_135 b) = a := funext fun i => by
  change ((a i : ℂ) + I * b i).re = _; simp
lemma aux_eq_lem_3167 (a b : aux_sym_3583 n ℝ) : auxDef_13428 n (aux_sym_135 a + I • aux_sym_135 b) = b := funext fun i => by
  change ((a i : ℂ) + I * b i).im = _; simp
lemma aux_eq_lem_5369 (y : aux_sym_3583 n ℝ) : ad L ℂ (aux_sym_135 y) = ofRealHom.mapMatrix (ad L ℝ y) := by
  ext p q; simp [ad, aux_sym_135, Matrix.sum_apply]
lemma complex_eq_lem_298 (y x : aux_sym_3583 n ℝ) : ad L ℂ (aux_sym_135 y) *ᵥ aux_sym_135 x = aux_sym_135 (ad L ℝ y *ᵥ x) := by
  rw [aux_eq_lem_5369]; exact funext fun i => (RingHom.map_mulVec ofRealHom _ x i).symm
lemma aux_sym_8728 {y : aux_sym_3583 n ℝ} (h : y ∈ aux_sym_8060 L) (x : aux_sym_3583 n ℂ) :
    ad L ℂ (aux_sym_135 y) *ᵥ ad L ℂ (aux_sym_135 y) *ᵥ ad L ℂ (aux_sym_135 y) *ᵥ x = -(ad L ℂ (aux_sym_135 y) *ᵥ x) := by
  rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', aux_eq_lem_5369, ← map_pow, h.1, map_neg, neg_mulVec]
lemma shift {a ξ : aux_sym_3583 n ℂ} {s : ℂ} (h : ad L ℂ a *ᵥ ξ = s • ξ) (x : aux_sym_3583 n ℂ) :
    ad L ℂ a *ᵥ ad L ℂ ξ *ᵥ x = ad L ℂ ξ *ᵥ ad L ℂ a *ᵥ x + s • ad L ℂ ξ *ᵥ x := by
  have := congrArg (· *ᵥ x) (aux_eq_lem_5927 (L := L) a ξ)
  simp only [h, sub_mulVec, ← mulVec_mulVec] at this
  rw [aux_eq_lem_15803, map_smul, smul_mulVec, ← aux_eq_lem_15803] at this
  rw [this, add_sub_cancel]
lemma aux_iff_lem_462 {J b : aux_sym_3583 n ℝ} : b ∈ Lie.pp L J ↔ ad L ℝ J *ᵥ ad L ℝ J *ᵥ b = -b := by
  rw [Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_comm,
    add_eq_zero_iff_eq_neg]
lemma complex_eq_lem_679 {J b : aux_sym_3583 n ℝ} (h : b ∈ Lie.pp L J) : ad L ℂ (aux_sym_135 J) *ᵥ Lie.aux_sym_6817 L J b = -I • Lie.aux_sym_6817 L J b := by
  rw [Lie.aux_sym_6817, Lie.aux_sym_1028, mulVec_add, mulVec_smul, complex_eq_lem_298, complex_eq_lem_298, aux_iff_lem_462.1 h, aux_eq_lem_15104 (-b), map_neg, ← aux_eq_lem_15104]
  linear_combination (norm := module) I_mul_I • aux_sym_135 (ad L ℝ J *ᵥ b)
lemma aux_sym_4368 {J : aux_sym_3583 n ℝ} {ξ : aux_sym_3583 n ℂ} (h : ad L ℂ (aux_sym_135 J) *ᵥ ξ = -I • ξ) :
    linearMapComplexDef_32 n ξ ∈ Lie.pp L J ∧ Lie.aux_sym_6817 L J (linearMapComplexDef_32 n ξ) = ξ := by
  have e : aux_sym_135 (ad L ℝ J *ᵥ linearMapComplexDef_32 n ξ) + I • aux_sym_135 (ad L ℝ J *ᵥ auxDef_13428 n ξ) = aux_sym_135 (auxDef_13428 n ξ) + I • aux_sym_135 (-linearMapComplexDef_32 n ξ) := by
    rw [← complex_eq_lem_298, ← complex_eq_lem_298, ← mulVec_smul, ← mulVec_add, ← eq_of_complex_lem_1115, h, aux_eq_lem_15104 (-_), map_neg, ← aux_eq_lem_15104]
    conv_lhs => rw [eq_of_complex_lem_1115 ξ]
    linear_combination (norm := module) -(I_mul_I • aux_sym_135 (auxDef_13428 n ξ))
  have a := congrArg (linearMapComplexDef_32 n) e
  have b := congrArg (auxDef_13428 n) e
  rw [aux_eq_lem_7149, aux_eq_lem_7149] at a
  rw [aux_eq_lem_3167, aux_eq_lem_3167] at b
  exact ⟨aux_iff_lem_462.2 (by rw [a, b]), by rw [Lie.aux_sym_6817, Lie.aux_sym_1028, a, ← eq_of_complex_lem_1115]⟩
lemma aux_eq_lem_12688 {J b : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) (h : b ∈ Lie.pp L J) :
    (1 + (2 : ℝ) • ad L ℝ J ^ 2) * ad L ℝ b = -(ad L ℝ b * (1 + (2 : ℝ) • ad L ℝ J ^ 2)) :=
  aux_sym_19 aux_sym_5952.1 (by rw [← aux_eq_lem_5927, ← aux_eq_lem_5927, aux_iff_lem_462.1 h, aux_eq_lem_15803, map_neg, ← aux_eq_lem_15803])
lemma sym {J b : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) (h : b ∈ Lie.pp L J) : (ad L ℝ b)ᵀ * Lie.aux_sym_9137 L J = Lie.aux_sym_9137 L J * ad L ℝ b := by
  rw [Lie.aux_sym_9137, mul_neg, neg_mul, mul_assoc, aux_eq_lem_12688 aux_sym_5952 h, ← mul_assoc, eq_neg_of_add_eq_zero_left (aux_eq_zero_lem_1453 b), neg_mul, mul_neg,
    mul_assoc]
lemma aux_sym_303 {J b : aux_sym_3583 n ℝ} (h : b ∈ Lie.aux_decl_65 L J) : (1 - ad L ℝ b).det ≠ 0 := by
  have := h.2.det_pos.ne'
  rw [show 1 - ad L ℝ b ^ 2 = (1 + ad L ℝ b) * (1 - ad L ℝ b) by noncomm_ring, det_mul, det_mul] at this
  exact right_ne_zero_of_mul (right_ne_zero_of_mul this)
end

variable {D : AuxStruct54}
lemma aux_mem_lem_2691 {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) : y ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ h
lemma aux_mem_lem_1004 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
lemma aux_lem_7335 {M : ℕ} {γ : aux_sym_5527 D.n} (h : γ ∈ D.aux_sym_5807 M) : auxDef_4889 D.L D.y₀ γ :=
  (Subgroup.closure_le (aux_sym_2281.aux_sym_2678.aux_sym_21 D.L D.y₀)).2 (fun _ h => h.1) h
lemma aux_sym_9938 {γ : aux_sym_5527 D.n} (h : auxDef_4889 D.L D.y₀ γ) {y : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) : aux_sym_47 γ y ∈ D.X := h.2.le ⟨y, hy, rfl⟩
lemma aux_eq_lem_4368 (y : aux_sym_3583 D.n ℝ) (x : aux_sym_3583 D.n ℂ) : D.pm y *ᵥ x = (2 : ℂ)⁻¹ • (I • D.aux_sym_905 y *ᵥ x - D.aux_sym_905 y *ᵥ D.aux_sym_905 y *ᵥ x) := by
  rw [AuxStruct54.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
lemma complex_eq_lem_656 (y : aux_sym_3583 D.n ℝ) (x : aux_sym_3583 D.n ℂ) : D.aux_sym_68 y *ᵥ x = -((2 : ℂ)⁻¹ • (I • D.aux_sym_905 y *ᵥ x + D.aux_sym_905 y *ᵥ D.aux_sym_905 y *ᵥ x)) := by
  rw [AuxStruct54.aux_sym_68, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
variable {y y₁ : aux_sym_3583 D.n ℝ}
lemma eq_of_complex_lem_819 (h : y ∈ aux_sym_8060 D.L) (x : aux_sym_3583 D.n ℂ) : D.aux_sym_905 y *ᵥ D.pm y *ᵥ x = -I • D.pm y *ᵥ x := by
  rw [aux_eq_lem_4368, mulVec_smul, mulVec_sub, mulVec_smul, show D.aux_sym_905 y *ᵥ D.aux_sym_905 y *ᵥ D.aux_sym_905 y *ᵥ x = -(D.aux_sym_905 y *ᵥ x) from aux_sym_8728 h x]
  linear_combination (norm := module) I_mul_I • (2 : ℂ)⁻¹ • D.aux_sym_905 y *ᵥ x
lemma eq_of_complex_lem_411 (h : y ∈ aux_sym_8060 D.L) (x : aux_sym_3583 D.n ℂ) : D.aux_sym_905 y *ᵥ D.aux_sym_68 y *ᵥ x = I • D.aux_sym_68 y *ᵥ x := by
  rw [complex_eq_lem_656, mulVec_neg, mulVec_smul, mulVec_add, mulVec_smul,
    show D.aux_sym_905 y *ᵥ D.aux_sym_905 y *ᵥ D.aux_sym_905 y *ᵥ x = -(D.aux_sym_905 y *ᵥ x) from aux_sym_8728 h x]
  linear_combination (norm := module) I_mul_I • (2 : ℂ)⁻¹ • D.aux_sym_905 y *ᵥ x
lemma eq_of_complex_lem_754 {x : aux_sym_3583 D.n ℂ} (e : D.aux_sym_905 y *ᵥ x = -I • x) : D.pm y *ᵥ x = x := by
  rw [aux_eq_lem_4368, e, mulVec_smul, e]
  linear_combination (norm := module) -(I_mul_I • x)
lemma aux_eq_lem_10497 {x : aux_sym_3583 D.n ℂ} (e : D.aux_sym_905 y *ᵥ x = I • x) : D.aux_sym_68 y *ᵥ x = x := by
  rw [complex_eq_lem_656, e, mulVec_smul, e]
  linear_combination (norm := module) -(I_mul_I • x)
lemma aux_eq_lem_1629 (h : y ∈ aux_sym_8060 D.L) : D.aux_sym_68 y * D.aux_sym_68 y = D.aux_sym_68 y := aux_lem_10768 fun u v => by rw [← mulVec_mulVec, aux_eq_lem_10497 (eq_of_complex_lem_411 h v)]
lemma aux_sym_1400 : -I * -I = -1 := by simp
lemma aux_eq_lem_2314 (h : y ∈ aux_sym_8060 D.L) {ξ : aux_sym_3583 D.n ℂ} (e : D.aux_sym_905 y *ᵥ ξ = -I • ξ) : D.e2 (-ξ) * D.e2 ξ = 1 := by
  have z : ad D.L ℂ ξ * (ad D.L ℂ ξ * ad D.L ℂ ξ) = 0 := aux_lem_10768 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact congrArg _ (aux_sym_9490 (E := (D.aux_sym_905 y).mulVecLin) (W := (ad D.L ℂ ξ).mulVecLin) aux_sym_1400 (aux_sym_8728 h) (shift e) v)
  rw [AuxStruct54.e2, AuxStruct54.e2, aux_eq_lem_15803 (-ξ), map_neg, ← aux_eq_lem_15803]
  simp only [pow_two, add_mul, mul_add, neg_mul, mul_neg, neg_neg, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc, z, mul_zero]
  module

section
variable (hc : Lie.aux_sym_8163) (ce : Lie.AuxNs2224)
include hc ce
lemma aux_sym_187 (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : ∃ b ∈ Lie.aux_decl_65 D.L y₁, y = Lie.AuxNs3026 D.L y₁ b ∧ D.co y₁ y = Lie.aux_sym_6817 D.L y₁ b := by
  obtain ⟨b, hb, rfl⟩ := (hc _ D.L y₁ (aux_mem_lem_2691 h₁)).1.surjOn ((ce D y₁ h₁).1.ge h)
  exact ⟨b, hb, rfl, ((ce D y₁ h₁).2.2 b hb).1⟩
lemma rel (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : D.aux_sym_905 y₁ *ᵥ D.co y₁ y = -I • D.co y₁ y ∧
    D.aux_sym_905 y *ᵥ (aux_sym_135 y - (aux_sym_135 y₁ + I • D.co y₁ y)) = I • (aux_sym_135 y - (aux_sym_135 y₁ + I • D.co y₁ y)) := by
  obtain ⟨b, hb, rfl, e⟩ := aux_sym_187 hc ce h₁ h
  have a : D.aux_sym_905 y₁ *ᵥ Lie.aux_sym_6817 D.L y₁ b = -I • Lie.aux_sym_6817 D.L y₁ b := complex_eq_lem_679 hb.1
  have t := ((ce D y₁ h₁).2.2 b hb).2.2
  have u : ad D.L ℂ (Lie.aux_sym_6817 D.L y₁ b) *ᵥ aux_sym_135 y₁ = I • Lie.aux_sym_6817 D.L y₁ b := by
    rw [aux_eq_lem_10312, complex_eq_lem_679 hb.1, neg_smul, neg_neg]
  have z : ad D.L ℂ (Lie.aux_sym_6817 D.L y₁ b) *ᵥ Lie.aux_sym_6817 D.L y₁ b = 0 :=
    aux_sym_6643 (E := (D.aux_sym_905 y₁).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) aux_sym_1400 (aux_sym_8728 (aux_mem_lem_2691 h₁)) (shift a) a
  rw [AuxStruct54.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, u, mulVec_smul, z, smul_zero,
    smul_zero, add_zero] at t
  rw [e]
  exact ⟨a, by rw [← t]; exact eq_of_complex_lem_411 (aux_mem_lem_2691 h) _⟩
lemma trans (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) {η : aux_sym_3583 D.n ℂ} (a : D.aux_sym_905 y₁ *ᵥ η = -I • η) (b : D.pm y *ᵥ η = 0) : η = 0 := by
  obtain ⟨r1, r2⟩ := rel hc ce h₁ h
  have z : ad D.L ℂ (D.co y₁ y) *ᵥ η = 0 :=
    aux_sym_6643 (E := (D.aux_sym_905 y₁).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) aux_sym_1400 (aux_sym_8728 (aux_mem_lem_2691 h₁)) (shift r1) a
  rw [aux_eq_lem_4368] at b
  refine aux_sym_5555 (E := (D.aux_sym_905 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (aux_sym_8728 (aux_mem_lem_2691 h)) (shift r2) ?_
    (sub_eq_zero.1 ((smul_eq_zero.1 b).resolve_left (inv_ne_zero two_ne_zero))).symm
  rw [mulVecLin_apply, mulVecLin_apply, aux_eq_lem_15803, map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec, ← aux_eq_lem_15803,
    ← aux_eq_lem_15803, ← aux_eq_lem_15803, z, show ad D.L ℂ (aux_sym_135 y₁) *ᵥ η = _ from a, smul_zero, add_zero, neg_smul, sub_neg_eq_add]
  rfl
theorem aux_sym_8781 (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : (D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)).det ≠ 0 := fun d => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 d
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec] at e
  have e' := congrArg (D.pm y *ᵥ ·) e
  simp only [mulVec_add, mulVec_sub, eq_of_complex_lem_754 (eq_of_complex_lem_819 (aux_mem_lem_2691 h) _), sub_self, add_zero, mulVec_zero] at e'
  have a := trans hc ce h₁ h (eq_of_complex_lem_819 (aux_mem_lem_2691 h₁) x) e'
  rw [sub_mulVec, one_mulVec, a, mulVec_zero, zero_add, sub_zero, sub_eq_zero] at e
  exact x0 (trans hc ce h h₁ (by rw [e]; exact eq_of_complex_lem_819 (aux_mem_lem_2691 h) x) a)
end

end aux_sym_6671.aux_sym_298.aux_sym_9507
