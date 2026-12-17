import Proofs.MvPolynomial.MvpolyPolyMatrixDefs2
import Proofs.Matrix.MatrixTraceSubmoduleLt2
import Proofs.Matrix.MatrixTraceSubmoduleEqZero3
import Proofs.MvPolynomial.MvpolyMatrixFinrank16

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxNs2056
open Matrix aux_sym_2281.B
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_5458 aux_sym_2941 aux_sym_5808 aux_sym_822 aux_sym_345 toR AuxNs1940 AuxNs382 AuxNs459 aux_sym_1764)
variable {g n : ℕ}
section
variable {R : Type} [CommRing R]
theorem aux_decl_794 {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ R} (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B :=
  aux_lem_10768 fun _ v => congrArg _ (h v)
def aux_sym_165 : (aux_sym_6975 g → R) →ₗ[R] (aux_sym_6975 g → R) →ₗ[R] R := Matrix.toBilin' (J (Fin g) R)
theorem aux_eq_lem_14182 (u v : aux_sym_6975 g → R) : aux_sym_165 u v = u ⬝ᵥ J (Fin g) R *ᵥ v := toBilin'_apply' _ u v
theorem aux_eq_lem_7393 (u v : aux_sym_6975 g → R) : aux_sym_165 u v = -aux_sym_165 v u := by
  rw [aux_eq_lem_14182, aux_eq_lem_14182, dotProduct_mulVec u, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
theorem aux_eq_lem_13844 (u v : aux_sym_6975 g → R) : aux_sym_165 u (J (Fin g) R *ᵥ v) = -(u ⬝ᵥ v) := by
  rw [aux_eq_lem_14182, mulVec_mulVec, J_squared, neg_mulVec, one_mulVec, dotProduct_neg]
theorem aux_iff_lem_1501 {A : AuxNs196 g R} : aux_sym_2941 A ↔ ∀ u v, aux_sym_165 (A *ᵥ u) v = -aux_sym_165 u (A *ᵥ v) := by
  have e : ∀ u v, u ⬝ᵥ (Aᵀ * J (Fin g) R + J (Fin g) R * A) *ᵥ v = aux_sym_165 (A *ᵥ u) v + aux_sym_165 u (A *ᵥ v) := fun u v => by
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u Aᵀ, vecMul_transpose, aux_eq_lem_14182, aux_eq_lem_14182]
  exact ⟨fun h u v => eq_neg_of_add_eq_zero_left (by rw [← e, h, zero_mulVec, dotProduct_zero]),
    fun h => aux_lem_10768 fun u v => by rw [e, h, neg_add_cancel, zero_mulVec, dotProduct_zero]⟩
variable (g R) in
def matrixSubmoduleDef_12 : Submodule R (AuxNs196 g R) where
  carrier := {A | aux_sym_2941 A}
  add_mem' := fun {A B} (a : aux_sym_2941 A) (b : aux_sym_2941 B) => show aux_sym_2941 (A + B) by
    unfold aux_sym_2941 at *; rw [transpose_add]; linear_combination (norm := noncomm_ring) a + b
  zero_mem' := show aux_sym_2941 0 by simp [aux_sym_2941]
  smul_mem' := fun c A (a : aux_sym_2941 A) => show aux_sym_2941 (c • A) by
    unfold aux_sym_2941 at *; rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, a, smul_zero]
theorem aux_lem_4959 {A B : AuxNs196 g R} (a : aux_sym_2941 A) (b : aux_sym_2941 B) : aux_sym_2941 (A * B - B * A) := by
  unfold aux_sym_2941 at *
  rw [transpose_sub, transpose_mul, transpose_mul]
  linear_combination (norm := noncomm_ring) Bᵀ * a - Aᵀ * b + a * B - b * A
theorem aux_lem_30949 : aux_sym_2941 (J (Fin g) R) := by rw [aux_sym_2941, J_transpose, neg_mul, neg_add_cancel]
theorem aux_lem_22712 {S : Type} [CommRing S] (f : R →+* S) {A : AuxNs196 g R} (a : aux_sym_2941 A) : aux_sym_2941 (A.map f) := by
  have := congrArg f.mapMatrix a
  rw [map_add, map_mul, map_mul, map_zero] at this
  have e : f.mapMatrix (J (Fin g) R) = J (Fin g) S := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
  rwa [e] at this
theorem aux_eq_lem_7312 (u v w : aux_sym_6975 g → R) : vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := funext fun i => by
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
def aux_sym_273 (u v : aux_sym_6975 g → R) : AuxNs196 g R := (vecMulVec u v + vecMulVec v u) * J (Fin g) R
theorem aux_eq_lem_13046 (u v z : aux_sym_6975 g → R) : aux_sym_273 u v *ᵥ z = aux_sym_165 v z • u + aux_sym_165 u z • v := by
  rw [aux_sym_273, ← mulVec_mulVec, add_mulVec, aux_eq_lem_7312, aux_eq_lem_7312, aux_eq_lem_14182, aux_eq_lem_14182]
theorem aux_sym_6298 (u v : aux_sym_6975 g → R) : aux_sym_273 u v = aux_sym_273 v u := by rw [aux_sym_273, aux_sym_273, add_comm]
theorem aux_lem_31940 (u v : aux_sym_6975 g → R) : aux_sym_2941 (aux_sym_273 u v) := aux_iff_lem_1501.2 fun a b => by
  simp only [aux_eq_lem_13046, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [aux_eq_lem_7393 a u, aux_eq_lem_7393 a v]; ring
theorem aux_eq_lem_13465 {A : AuxNs196 g R} (a : aux_sym_2941 A) (u v : aux_sym_6975 g → R) : A * aux_sym_273 u v - aux_sym_273 u v * A = aux_sym_273 (A *ᵥ u) v + aux_sym_273 u (A *ᵥ v) :=
  aux_decl_794 fun z => by
    simp only [sub_mulVec, add_mulVec, ← mulVec_mulVec, aux_eq_lem_13046, mulVec_add, mulVec_smul, aux_iff_lem_1501.1 a]
    module
theorem aux_eq_lem_4901 (u : aux_sym_6975 g → R) (A : AuxNs196 g R) : aux_sym_273 u u * A * aux_sym_273 u u = (2 * aux_sym_165 u (A *ᵥ u)) • aux_sym_273 u u := aux_decl_794 fun z => by
  simp only [smul_mulVec, ← mulVec_mulVec, aux_eq_lem_13046, mulVec_add, mulVec_smul, map_add, map_smul, smul_eq_mul]
  module
theorem aux_eq_lem_16621 (u u' v : aux_sym_6975 g → R) : aux_sym_273 (u - u') v = aux_sym_273 u v - aux_sym_273 u' v := aux_decl_794 fun z => by
  simp only [sub_mulVec, aux_eq_lem_13046, map_sub, LinearMap.sub_apply]; module
theorem aux_eq_lem_16455 (c : R) (u v : aux_sym_6975 g → R) : aux_sym_273 (c • u) v = c • aux_sym_273 u v := aux_decl_794 fun z => by
  simp only [smul_mulVec, aux_eq_lem_13046, map_smul, LinearMap.smul_apply, smul_eq_mul]; module

variable (R) in
def aux_sym_74 (b : Fin n → AuxNs196 g ℤ) : aux_sym_3583 n R →ₗ[R] AuxNs196 g R := Fintype.linearCombination R fun i => (b i).map (Int.cast : ℤ → R)
variable {b : Fin n → AuxNs196 g ℤ}
theorem aux_eq_lem_14167 (x : aux_sym_3583 n R) : aux_sym_74 R b x = ∑ i, x i • (b i).map (Int.cast : ℤ → R) := rfl
theorem eq_of_ring_hom_lem_126 {S : Type} [CommRing S] (f : R →+* S) (x : aux_sym_3583 n R) : (aux_sym_74 R b x).map f = aux_sym_74 S b (f ∘ x) := by
  ext p q; simp [aux_eq_lem_14167, Matrix.sum_apply]
end
structure AuxStruct24 (L : MatrixSumStruct n) (b : Fin n → AuxNs196 g ℤ) : Prop where
  inj : Function.Injective (aux_sym_74 ℤ b)
  sp : ∀ i, aux_sym_2941 (b i)
  aux_sym_625 : ∀ A, aux_sym_2941 A → ∃ a, aux_sym_74 ℤ b a = A
  lie : ∀ i j, b i * b j - b j * b i = ∑ k, L.c i k j • b k

theorem aux_sym_5846 (g : ℕ) : ∃ (n : ℕ) (L : MatrixSumStruct n) (b : Fin n → AuxNs196 g ℤ), AuxStruct24 L b := by
  obtain ⟨n, B⟩ := Submodule.basisOfPid (Module.Free.chooseBasis ℤ (AuxNs196 g ℤ)) (matrixSubmoduleDef_12 g ℤ)
  let b : Fin n → AuxNs196 g ℤ := fun i => (B i).1
  have e : ∀ a, aux_sym_74 ℤ b a = (B.equivFun.symm a).1 := fun a => by
    rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]; rfl
  have inj : Function.Injective (aux_sym_74 ℤ b) := fun x y h => B.equivFun.symm.injective (Subtype.ext (by rw [← e, ← e, h]))
  have aux_sym_625 : ∀ A, aux_sym_2941 A → ∃ a, aux_sym_74 ℤ b a = A := fun A a => ⟨B.equivFun ⟨A, a⟩, by rw [e, LinearEquiv.symm_apply_apply]⟩
  choose c hc using fun i j => aux_sym_625 (b i * b j - b j * b i) (aux_lem_4959 (B i).2 (B j).2)
  have z : ∀ x, aux_sym_74 ℤ b x = ∑ i, x i • b i := fun _ => rfl
  have k : ∀ i x, aux_sym_74 ℤ b ((of fun k j => c i j k) *ᵥ x) = b i * aux_sym_74 ℤ b x - aux_sym_74 ℤ b x * b i := fun i x => by
    rw [show (of fun k j => c i j k) *ᵥ x = ∑ j, x j • c i j from funext fun k => by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, z x, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hc, smul_sub, mul_smul_comm, smul_mul_assoc]
  refine ⟨n, ⟨fun i => of fun k j => c i j k, fun i j k => congrFun (inj (a₁ := c i j) (a₂ := -c j i) (by
    rw [map_neg, hc, hc, neg_sub])) k, fun i j => aux_decl_794 fun x => inj ?_⟩, b, inj, fun i => (B i).2, aux_sym_625, fun i j => (hc i j).symm⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_sub, k, k, k, k, sum_mulVec, map_sum]
  simp only [smul_mulVec, map_smul, k, smul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc, ← Finset.sum_mul, of_apply]
  simp only [smul_mul_assoc]
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  rw [← z (c i j), hc]
  noncomm_ring

section
variable {L : MatrixSumStruct n} {b : Fin n → AuxNs196 g ℤ} (h : AuxStruct24 L b)
include h
section
variable {R : Type} [CommRing R]
theorem AuxStruct24.aux_sym_1028 (x y : aux_sym_3583 n R) : aux_sym_74 R b (ad L R x *ᵥ y) = aux_sym_74 R b x * aux_sym_74 R b y - aux_sym_74 R b y * aux_sym_74 R b x :=
  aux_sym_2281.B.aux_sym_1028 _ (fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (h.lie i j)
    rw [map_sub, map_mul, map_mul, map_sum] at this
    exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul R _ _).symm)) x y
theorem AuxStruct24.aux_sym_2041 (x : aux_sym_3583 n R) : aux_sym_2941 (aux_sym_74 R b x) :=
  aux_eq_lem_14167 (b := b) x ▸ (matrixSubmoduleDef_12 g R).sum_mem fun i _ => (matrixSubmoduleDef_12 g R).smul_mem (x i) (aux_lem_22712 (Int.castRingHom R) (h.sp i))
end
theorem AuxStruct24.aux_sym_3339 {N : ℕ} (p : 0 < N) : Function.Injective (aux_sym_74 (ZMod N) b) := (injective_iff_map_eq_zero _).2 fun x e => by
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  have : ∀ i j, ∃ c, aux_sym_74 ℤ b a i j = N * c := fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1
    (congrFun₂ ((eq_of_ring_hom_lem_126 (Int.castRingHom (ZMod N)) a).trans ((congrArg _ (funext ha)).trans e)) i j)
  choose B hB using this
  have e' : aux_sym_74 ℤ b a = (N : ℤ) • of B := Matrix.ext hB
  obtain ⟨a', q⟩ := h.aux_sym_625 (of B) (by
    have := h.aux_sym_2041 a
    rw [e', aux_sym_2941, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add] at this
    exact (smul_eq_zero.1 this).resolve_left (Int.natCast_ne_zero.2 p.ne'))
  rw [← q, ← map_smul] at e'
  ext i
  rw [← ha, h.inj e']
  simp
variable {R : Type} [Field R] [CharZero R]
theorem AuxStruct24.aux_sym_9417 : Function.Injective (aux_sym_74 R b) := by
  have a : LinearIndependent ℤ fun i (p : aux_sym_6975 g × aux_sym_6975 g) => b i p.1 p.2 := Fintype.linearIndependent_iff.2 fun x e =>
    congrFun (h.inj (a₁ := x) (a₂ := 0) (Matrix.ext fun p q => by
      simpa [aux_eq_lem_14167, Matrix.sum_apply, -zsmul_eq_mul] using congrFun e (p, q)))
  refine (injective_iff_map_eq_zero _).2 fun x e => funext (Fintype.linearIndependent_iff.1
    ((linearIndependent_algebraMap_comp_iff (S := R)).2 a) x (funext fun p => ?_))
  simpa [aux_eq_lem_14167, Matrix.sum_apply] using congrFun (congrFun e p.1) p.2
theorem AuxStruct24.aux_eq_lem_4432 {A : AuxNs196 g R} (a : aux_sym_2941 A) : ∃ x, aux_sym_74 R b x = A := by
  have e : ∀ S : AuxNs196 g R, S - J (Fin g) R * -Sᵀ * J (Fin g) R ∈ (aux_sym_74 R b).range := fun S => by
    induction S using Matrix.induction_on' with
    | h_zero => simp
    | h_add p q u v => simpa only [transpose_add, neg_add, mul_add, add_mul, add_sub_add_comm] using add_mem u v
    | h_std_basis i j x =>
      obtain ⟨c, hc⟩ := h.aux_sym_625 (single i j 1 - J (Fin g) ℤ * -(single i j 1)ᵀ * J (Fin g) ℤ) (by
        have := J_squared (Fin g) ℤ
        rw [aux_sym_2941, transpose_sub, transpose_mul, transpose_mul, transpose_neg, transpose_transpose, J_transpose]
        generalize (single i j 1 : AuxNs196 g ℤ)ᵀ = T
        linear_combination (norm := noncomm_ring) J (Fin g) ℤ * single i j 1 * this + this * T * J (Fin g) ℤ)
      refine ⟨x • (Int.castRingHom R ∘ c), ?_⟩
      have aux_sym_3336 : (Int.castRingHom R).mapMatrix (J (Fin g) ℤ) = J (Fin g) R := by
        ext (i | i) (j | j) <;> simp [J, one_apply]
      have s0 : ∀ i j, x • (Int.castRingHom R).mapMatrix (single i j 1 : AuxNs196 g ℤ) = single i j x := fun i j => by
        ext p q; simp [single_apply]
      rw [map_smul, ← eq_of_ring_hom_lem_126, hc, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_mul, map_neg, aux_sym_3336, transpose_single,
        transpose_single, smul_sub, ← smul_mul_assoc, ← mul_smul_comm, smul_neg, s0, s0]
  obtain ⟨x, hx⟩ := e A
  refine ⟨(2 : R)⁻¹ • x, ?_⟩
  have := J_squared (Fin g) R
  unfold aux_sym_2941 at a
  rw [map_smul, hx, inv_smul_eq_iff₀ two_ne_zero, two_smul]
  linear_combination (norm := noncomm_ring) J (Fin g) R * a - this * A
end
section
variable {R : Type} [Field R] [CharZero R]
theorem aux_eq_zero_lem_646 (u : aux_sym_6975 g → R) : aux_sym_165 u u = 0 := CharZero.eq_neg_self_iff.1 (aux_eq_lem_7393 u u)
omit [CharZero R] in
theorem aux_eq_lem_7672 {w : aux_sym_6975 g → R} (h : w ≠ 0) : ∃ z, aux_sym_165 w z = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact ⟨J (Fin g) R *ᵥ Pi.single i (-(w i)⁻¹), by rw [aux_eq_lem_13844, dotProduct_single, mul_neg, neg_neg, mul_inv_cancel₀ hi]⟩
theorem aux_eq_zero_lem_1750 {r w : aux_sym_6975 g → R} (h : w ≠ 0) (e : aux_sym_273 r w = 0) : r = 0 := by
  obtain ⟨z, hz⟩ := aux_eq_lem_7672 h
  have a := aux_eq_lem_13046 r w z
  rw [e, zero_mulVec, hz, one_smul] at a
  have := congrArg (aux_sym_165 · z) a
  simp only [map_zero, map_add, map_smul, LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply, hz, smul_eq_mul,
    mul_one] at this
  rwa [add_self_eq_zero.1 this.symm, zero_smul, add_zero, eq_comm] at a
theorem aux_lem_4078 {A : AuxNs196 g R} (a : aux_sym_2941 A) (h : ∀ u, u ≠ 0 → A * aux_sym_273 u u - aux_sym_273 u u * A = 0) : A = 0 := aux_decl_794 fun u => by
  by_cases z : u = 0
  · rw [z, mulVec_zero, mulVec_zero]
  have := h u z
  rw [aux_eq_lem_13465 a, aux_sym_6298 u, ← two_smul R] at this
  rw [aux_eq_zero_lem_1750 z ((smul_eq_zero.1 this).resolve_left two_ne_zero), zero_mulVec]
end

theorem aux_eq_lem_10359 {b : Fin n → AuxNs196 g ℤ} (a : aux_sym_3583 n ℤ) : aux_sym_345 (aux_sym_74 ℤ b a) = aux_sym_74 ℚ b (aux_sym_7755 a) := eq_of_ring_hom_lem_126 (Int.castRingHom ℚ) a
theorem aux_sym_8403 {b : Fin n → AuxNs196 g ℤ} (a : aux_sym_3583 n ℚ) : toR (aux_sym_74 ℚ b a) = aux_sym_74 ℝ b (aux_sym_8218 a) := eq_of_ring_hom_lem_126 (Rat.castHom ℝ) a
theorem aux_sym_5009 : Function.Injective (aux_sym_345 : AuxNs196 g ℤ → _) := Matrix.map_injective Int.cast_injective
theorem aux_injective_lem_65 : Function.Injective (toR : AuxNs196 g ℚ → _) := Matrix.map_injective Rat.cast_injective
theorem aux_lem_23106 {B : AuxNs196 g ℤ} (h : aux_sym_2941 (aux_sym_345 B)) : aux_sym_2941 B := aux_sym_5009 (by
  have e : (Int.castRingHom ℚ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [J, one_apply]
  change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
  rw [map_add, map_mul, map_mul, map_zero, e]
  exact h)
theorem aux_eq_lem_14652 {b : Fin n → AuxNs196 g ℤ} (i : Fin n) : aux_sym_74 ℚ b (Pi.single i 1) = aux_sym_345 (b i) :=
  (Fintype.linearCombination_apply_single _ _ _ _).trans (one_smul _ _)
theorem aux_eq_lem_16323 {R : Type} [Field R] [CharZero R] (B : AuxNs196 g ℤ) : (aux_sym_345 B).map (Rat.cast : ℚ → R) = B.map (Int.cast : ℤ → R) :=
  Matrix.ext fun _ _ => Rat.cast_intCast _
structure aux_sym_6412 (D : AuxStruct54) (b : Fin D.n → AuxNs196 g ℤ) (π : aux_sym_3628 g → aux_sym_3583 D.n ℝ) : Prop extends AuxStruct24 D.L b where
  bij : Set.BijOn π (aux_sym_5808 g) D.X
  aux_sym_822 : ∀ τ ∈ aux_sym_5808 g, aux_sym_822 τ = (2 : ℝ) • aux_sym_74 ℝ b (π τ)
theorem eq_of_linear_map_lem_29 {D : AuxStruct54} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {π} (h : linearMapSumDef_7 D ρ π) : ∃ b, ρ = aux_sym_74 ℚ b ∧ aux_sym_6412 D b π := by
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106⟩ := h
  choose b hb using fun i => (h3 (Pi.single i 1)).1 ⟨Pi.single i 1, funext fun j => by by_cases e : j = i <;> simp [aux_sym_7755, e]⟩
  obtain rfl : ρ = aux_sym_74 ℚ b := (Pi.basisFun ℚ _).ext fun i => by rw [Pi.basisFun_apply, hb, aux_eq_lem_14652]
  refine ⟨b, rfl, ⟨fun x y e => funext fun i => Int.cast_injective (congrFun (h1 (a₁ := aux_sym_7755 x) (a₂ := aux_sym_7755 y) (by
    rw [← aux_eq_lem_10359, ← aux_eq_lem_10359, e])) i), fun i => aux_lem_23106 ((h2 _).2 ⟨_, hb i⟩), fun A a => ?_, fun i j => aux_sym_5009 ?_⟩, h5,
    fun τ t => (aux_sym_10106 τ t).trans (congrArg _ (Finset.sum_congr rfl fun i _ => by rw [hb, toR, aux_eq_lem_16323]))⟩
  · obtain ⟨x, hx⟩ := (h2 _).1 (aux_lem_22712 (Int.castRingHom ℚ) a)
    obtain ⟨c, rfl⟩ := (h3 x).2 ⟨A, hx⟩
    exact ⟨c, aux_sym_5009 ((aux_eq_lem_10359 c).trans hx)⟩
  · have := h4 (Pi.single i 1) (Pi.single j 1)
    rw [hb, hb, ← aux_sym_9078.aux_sym_918.aux_sym_2869, ← aux_sym_9078.aux_sym_918.aux_sym_2869] at this
    refine ((map_sub (Int.castRingHom ℚ).mapMatrix _ _).trans (this.symm.trans (congrArg _ ?_))).trans
      (aux_eq_lem_10359 (b := b) fun k => D.L.c i k j).symm
    rw [aux_eq_lem_15803, aux_sym_5248, Fintype.linearCombination_apply_single, one_smul, mulVec_single_one]
    rfl

theorem aux_sym_8210 (l1 : AuxNs382) (aux_sym_3490 : aux_sym_1764) (pt : aux_sym_2281.auxDef_2992) (on : aux_sym_2281.auxDef_3747) : linearMapDef_113 := fun g => by
  obtain ⟨n, L, b, h⟩ := aux_sym_5846 g
  have p0 : ∀ τ, ∃ x, τ ∈ aux_sym_5808 g → aux_sym_822 τ = (2 : ℝ) • aux_sym_74 ℝ b x := fun τ => by
    by_cases t : τ ∈ aux_sym_5808 g
    · obtain ⟨x, hx⟩ := h.aux_eq_lem_4432 ((l1 g).1 τ t).2.1
      exact ⟨(2 : ℝ)⁻¹ • x, fun _ => by rw [map_smul, hx, smul_inv_smul₀ two_ne_zero]⟩
    · exact ⟨0, fun u => absurd u t⟩
  choose π hπ using p0
  obtain ⟨τ₀, t₀⟩ := (l1 g).2.2.2
  let c : aux_sym_2281.aux_sym_280 L (π τ₀) g 0 := ⟨fun i => aux_sym_345 (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.aux_sym_9417 (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => aux_lem_22712 (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀, (((l1 g).1 _ t₀).2.2.2.2 _).2 (by
      rw [Fin.sum_univ_zero, add_zero, hπ _ t₀, aux_eq_lem_14167]; simp only [aux_eq_lem_16323])⟩
  have io : ∀ x, c.aux_sym_180 x = (2 : ℝ) • aux_sym_74 ℝ b x := fun x => by
    rw [aux_eq_lem_5116, sum_eq_lem_212, Fin.sum_univ_zero, add_zero, aux_eq_lem_11820, aux_eq_lem_14167]; simp only [c, aux_eq_lem_16323]
  have aux_sym_7136 : ∀ τ ∈ aux_sym_5808 g, c.aux_sym_9773 τ (π τ) := fun τ t => aux_lem_25057 c l1 t ((hπ τ t).trans (io _).symm)
  have o := aux_sym_7136 _ t₀
  have m : π τ₀ ∈ aux_sym_8060 L := open aux_sym_2281.MatrixTraceNs10 in
    ⟨aux_sym_8728 c (aux_eq_lem_8191 l1 o), .of_dotProduct_mulVec_pos (aux_sym_8293 aux_eq_lem_13520 (aux_eq_zero_lem_1453 _)) fun y aux_sym_3129 => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, trace_eq_lem_82, ← trace_neg, ← mul_neg]
      refine aux_lem_13115 (aux_lem_6438 l1 aux_sym_3490 o) ?_ fun e => aux_sym_3129 (h.aux_sym_9417 ((aux_lem_4078 (h.aux_sym_2041 y) fun u _ => ?_).trans (map_zero _).symm))
      · have a := aux_lem_19374 c y
        have b := aux_eq_lem_5760 c (aux_eq_lem_8191 l1 o) y
        change _ = _ * -ad L ℝ (aux_sym_5344 L _ *ᵥ y)
        generalize ad L ℝ (aux_sym_5344 L _ *ᵥ y) = E at *
        generalize aux_sym_5344 L _ = θ at *
        linear_combination (norm := noncomm_ring) aux_sym_6746 c ℝ * b - a * θ
      · obtain ⟨x, hx⟩ := h.aux_eq_lem_4432 (aux_lem_31940 u u)
        rw [← hx, ← h.aux_sym_1028, e, zero_mulVec, map_zero]⟩
  refine ⟨⟨n, L, π τ₀, m⟩, aux_sym_74 ℚ b, π, h.aux_sym_9417, fun A => ⟨h.aux_eq_lem_4432, fun ⟨x, e⟩ => e ▸ h.aux_sym_2041 x⟩,
    fun a => ⟨fun ⟨c, e⟩ => ⟨_, e ▸ (aux_eq_lem_10359 c).symm⟩, fun ⟨B, e⟩ => ?_⟩, h.aux_sym_1028,
    ⟨fun τ t => aux_sym_2281.MatrixTraceNs10.aux_mem_lem_903 pt m (aux_sym_7136 τ t), fun τ t τ' t' e => (l1 g).2.1 t t' (by rw [hπ τ t, hπ τ' t', e]), fun x hx => ?_⟩,
    fun τ t => (hπ τ t).trans (by simp only [aux_eq_lem_14652, toR, aux_eq_lem_16323]; rfl)⟩
  · obtain ⟨c, rfl⟩ := h.aux_sym_625 B (aux_lem_23106 (e ▸ h.aux_sym_2041 a))
    exact ⟨c, h.aux_sym_9417 (e.trans (aux_eq_lem_10359 c))⟩
  · obtain ⟨τ, o⟩ := on g n 0 L _ c m x hx
    exact ⟨τ, o.1.1, aux_injective_lem_323 c ((aux_sym_7136 τ o.1.1).2.symm.trans o.2)⟩

end aux_sym_6671.aux_sym_2902.AuxNs2056
