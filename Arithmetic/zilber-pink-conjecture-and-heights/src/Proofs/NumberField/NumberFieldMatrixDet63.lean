import Proofs.NumberField.NumberFieldMatrixDetEq21

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.E.AuxNs2752
open Matrix Module aux_sym_6671.L aux_sym_6671.Top.U NumberField
variable {F : Type} [Field F] [NumberField F] {n m k : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct m} {ε : aux_sym_5046 n F}
  {P : Matrix (Fin n) (Fin m) F}

abbrev aux_sym_10762 (F : Type) [Field F] : 𝓞 F →+* F := algebraMap (𝓞 F) F
abbrev aux_sym_3395 (A : Matrix (Fin m) (Fin k) ℤ) : Matrix (Fin m) (Fin k) ℚ := A.map (Int.cast : ℤ → ℚ)
theorem aux_eq_lem_10227 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : aux_sym_3583 n R) : (ad L R x).map f = ad L S (f ∘ x) :=
  Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
theorem aux_eq_lem_2050 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix (Fin m) (Fin n) R) (x : aux_sym_3583 n R) :
    f ∘ (A *ᵥ x) = A.map f *ᵥ (f ∘ x) := funext fun i => f.map_mulVec A x i
theorem eq_of_matrix_lem_232 (A : Matrix (Fin m) (Fin k) ℤ) : aux_sym_3042 F (aux_sym_3395 A) = A.map (Int.cast : ℤ → F) := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem aux_eq_lem_15123 (c : ℚ) (x : aux_sym_3583 m ℚ) : aux_sym_10744 F (c • x) = (c : F) • aux_sym_10744 F x := funext fun _ => Rat.cast_mul _ _
theorem aux_eq_lem_2781 (x y : aux_sym_3583 m ℚ) : aux_sym_10744 F (x - y) = aux_sym_10744 F x - aux_sym_10744 F y := funext fun _ => Rat.cast_sub _ _
variable (L ε P) in
structure AuxStruct24 : Prop where
  cf : ε ∈ aux_decl_138 L F
  id : ε * ε = ε
  int : ∃ P₀ : Matrix (Fin n) (Fin m) (𝓞 F), P = ε * P₀.map (aux_sym_10762 F)
  inj : ∀ x, P *ᵥ aux_sym_10744 F x = 0 → x = 0
  aux_sym_1139 : ∀ v : aux_sym_3583 n (𝓞 F), ∃ x, P *ᵥ aux_sym_10744 F (aux_sym_7755 x) = ε *ᵥ (aux_sym_10762 F ∘ v)
theorem aux_sym_5846 (c : ε ∈ aux_decl_138 L F) (i : ε * ε = ε) : ∃ (m : ℕ) (P : Matrix (Fin n) (Fin m) F), m ≤ n * finrank ℚ F ∧ AuxStruct24 L ε P := by
  let π : aux_sym_3583 n (𝓞 F) →ₗ[ℤ] aux_sym_3583 n F := (ε.mulVecLin.toAddMonoidHom.comp ((aux_sym_10762 F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap
  let b := finBasis ℤ (LinearMap.range π)
  choose v aux_sym_6589 using fun k => LinearMap.mem_range.1 (b k).2
  have li : LinearIndependent ℚ fun k => (b k).1 := (LinearIndependent.iff_fractionRing ℤ ℚ).1
    (b.linearIndependent.map' (LinearMap.range π).subtype (Submodule.ker_subtype _))
  have e : ∀ x, (of fun i k => (b k).1 i) *ᵥ aux_sym_10744 F x = ∑ k, x k • (b k).1 := fun x => funext fun i => by
    simp only [mulVec, dotProduct, of_apply, aux_sym_10744, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mul_comm]
  refine ⟨_, of fun i k => (b k).1 i, π.finrank_range_le.trans_eq ?_, c, i, ⟨of fun i k => v k i, Matrix.ext fun i k =>
    (congrFun (aux_sym_6589 k) i).symm⟩, fun x z => funext (Fintype.linearIndependent_iff.1 li x ((e x).symm.trans z)), fun w => ?_⟩
  · rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, RingOfIntegers.rank, smul_eq_mul]
  · refine ⟨b.repr ⟨π w, w, rfl⟩, (e _).trans (Eq.trans ?_ (congrArg Subtype.val (b.sum_repr ⟨π w, w, rfl⟩)))⟩
    simp only [aux_sym_7755, Int.cast_smul_eq_zsmul, Submodule.coe_sum, Submodule.coe_smul]

namespace AuxStruct24
variable (h : AuxStruct24 L ε P)
include h
theorem aux_sym_35 : ε * P = P := by
  obtain ⟨P₀, e⟩ := h.int
  rw [e, ← Matrix.mul_assoc, h.id]
theorem aux_eq_lem_2303 {x y : aux_sym_3583 m ℚ} (e : P *ᵥ aux_sym_10744 F x = P *ᵥ aux_sym_10744 F y) : x = y :=
  sub_eq_zero.1 (h.inj _ (by rw [aux_eq_lem_2781, mulVec_sub, e, sub_self]))
theorem of_matrix_lem_155 {A B : Matrix (Fin m) (Fin k) ℚ} (e : P * aux_sym_3042 F A = P * aux_sym_3042 F B) : A = B :=
  ext_iff_mulVec.2 fun v => h.aux_eq_lem_2303 (by rw [← aux_sym_2247, ← aux_sym_2247, mulVec_mulVec, mulVec_mulVec, e])
theorem aux_eq_lem_14333 (w : aux_sym_3583 n F) : ∃ x, P *ᵥ aux_sym_10744 F x = ε *ᵥ w := by
  classical
  obtain ⟨N, aux_sym_3759, hN⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image w)
  obtain ⟨x, e⟩ := h.aux_sym_1139 fun i => ⟨N • w i, hN _ (Finset.mem_image_of_mem w (Finset.mem_univ i))⟩
  refine ⟨(N : ℚ)⁻¹ • aux_sym_7755 x, ?_⟩
  rw [aux_eq_lem_15123, mulVec_smul, e, ← mulVec_smul]
  refine congrArg _ (funext fun i => ?_)
  change _ * (N • w i) = _
  rw [zsmul_eq_mul, Rat.cast_inv, Rat.cast_intCast, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 aux_sym_3759)]
theorem aux_lem_9409 (A : Matrix (Fin n) (Fin k) F) : ∃ B : Matrix (Fin m) (Fin k) ℚ, P * aux_sym_3042 F B = ε * A := by
  choose x hx using fun j => h.aux_eq_lem_14333 fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem aux_sym_850 (A : Matrix (Fin n) (Fin k) (𝓞 F)) :
    ∃ B : Matrix (Fin m) (Fin k) ℤ, P * aux_sym_3042 F (aux_sym_3395 B) = ε * A.map (aux_sym_10762 F) := by
  choose x hx using fun j => h.aux_sym_1139 fun i => A i j
  exact ⟨of fun a j => x j a, Matrix.ext fun i j => congrFun (hx j) i⟩
theorem aux_eq_lem_6572 (v : aux_sym_3583 n F) : ad L F (ε *ᵥ v) * P = ad L F v * P := by
  rw [aux_eq_lem_2242 h.cf, aux_sym_3892.1 h.cf, Matrix.mul_assoc, h.aux_sym_35]
theorem aux_decl_27 : ∃ L' : MatrixSumStruct m, aux_sym_10518 L' L P := by
  obtain ⟨P₀, e⟩ := h.int
  choose c hc using fun i => h.aux_sym_850 (ad L (𝓞 F) (fun a => P₀ a i) * P₀)
  have c2 : ∀ i, P * (c i).map (Int.cast : ℤ → F) = ad L F (P *ᵥ Pi.single i 1) * P := fun i => by
    have q : P *ᵥ Pi.single i 1 = ε *ᵥ (aux_sym_10762 F ∘ fun a => P₀ a i) := by
      rw [e, ← mulVec_mulVec, mulVec_single_one]; rfl
    refine ((congrArg (P * ·) (eq_of_matrix_lem_232 _).symm).trans (hc i)).trans ?_
    rw [q, h.aux_eq_lem_6572, Matrix.map_mul, aux_eq_lem_10227, ← Matrix.mul_assoc, aux_sym_3892.1 h.cf, Matrix.mul_assoc, ← e]
  have aux_sym_10448 : ∀ x : aux_sym_3583 m F, P * ∑ i, x i • (c i).map (Int.cast : ℤ → F) = ad L F (P *ᵥ x) * P := fun x => by
    rw [congrArg P.mulVec (pi_eq_sum_univ' x)]
    simp only [aux_eq_lem_15803, map_sum, map_smul, mulVec_sum, mulVec_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, c2]
  have hw : ∀ i j, P *ᵥ aux_sym_10744 F (aux_sym_7755 fun a => c i a j) = ad L F (P *ᵥ Pi.single i 1) *ᵥ P *ᵥ Pi.single j 1 := fun i j => by
    rw [mulVec_mulVec, ← c2, ← mulVec_mulVec, mulVec_single_one, ← eq_of_matrix_lem_232 (F := F)]; rfl
  refine ⟨⟨c, fun i j a => ?_, fun i j => Matrix.map_injective (Int.cast_injective (α := ℚ)) (h.of_matrix_lem_155 ?_)⟩, aux_sym_10448⟩
  · have : (aux_sym_7755 fun a => c i a j) = (-1 : ℚ) • aux_sym_7755 fun a => c j a i := h.aux_eq_lem_2303 (by
      rw [aux_eq_lem_15123, mulVec_smul, hw, hw, aux_eq_lem_10312, Rat.cast_neg, Rat.cast_one, neg_one_smul])
    have := congrFun this a
    rw [Pi.smul_apply, neg_one_smul, aux_sym_7755, aux_sym_7755] at this
    exact_mod_cast this
  · have s : (∑ a, c i a j • c a).map (Int.cast : ℤ → F) = ∑ a, aux_sym_10744 F (aux_sym_7755 fun a => c i a j) a • (c a).map (Int.cast : ℤ → F) :=
      Matrix.ext fun p q => by
        simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, aux_sym_10744, aux_sym_7755, Rat.cast_intCast]
    have t : (c i * c j - c j * c i).map (Int.cast : ℤ → F) = (c i).map (Int.cast : ℤ → F) * (c j).map (Int.cast : ℤ → F) -
        (c j).map (Int.cast : ℤ → F) * (c i).map (Int.cast : ℤ → F) := Matrix.ext fun p q => by simp [mul_apply]
    rw [eq_of_matrix_lem_232, eq_of_matrix_lem_232, s, t, aux_sym_10448, hw, aux_eq_lem_5927, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c2, c2,
      Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
theorem aux_sym_79 {A : aux_sym_5046 n F} {B : aux_sym_5046 m ℚ} (e : P * aux_sym_3042 F B = A * P) (e' : A * ε = A) : B.trace = Algebra.trace ℚ F A.trace := by
  let T : aux_sym_3583 m ℚ →ₗ[ℚ] aux_sym_3583 n F := P.mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ F).compLeft (Fin m)
  have hT : ∀ x, T x = P *ᵥ aux_sym_10744 F x := fun _ => rfl
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h.inj)
  have s : ∀ x, S (P *ᵥ aux_sym_10744 F x) = x := LinearMap.congr_fun hS
  have : toLin' B = (S ∘ₗ ε.mulVecLin.restrictScalars ℚ) ∘ₗ (A.mulVecLin.restrictScalars ℚ ∘ₗ T) := LinearMap.ext fun x => by
    change B *ᵥ x = S (ε *ᵥ A *ᵥ P *ᵥ aux_sym_10744 F x)
    rw [mulVec_mulVec _ A, ← e, ← mulVec_mulVec, mulVec_mulVec _ ε, h.aux_sym_35, aux_sym_2247, s]
  rw [← trace_toLin'_eq, this, LinearMap.trace_comp_comm', ← trace_linear_map_eq_lem_7]
  refine congrArg _ (LinearMap.ext fun w => ?_)
  change A *ᵥ P *ᵥ aux_sym_10744 F (S (ε *ᵥ w)) = A *ᵥ w
  obtain ⟨x, hx⟩ := h.aux_eq_lem_14333 w
  rw [← hx, s, hx, mulVec_mulVec, e']
variable (l : aux_sym_10518 L' L P)
include l
theorem aux_sym_130 (u v : aux_sym_3583 m ℚ) : u ⬝ᵥ aux_sym_9261 L' ℚ *ᵥ v = Algebra.trace ℚ F ((P *ᵥ aux_sym_10744 F u) ⬝ᵥ aux_sym_9261 L F *ᵥ P *ᵥ aux_sym_10744 F v) := by
  rw [trace_eq_lem_82, trace_eq_lem_82]
  refine h.aux_sym_79 ?_ ?_
  · rw [eq_of_matrix_lem_643, ← aux_eq_lem_13835, ← aux_eq_lem_13835, ← Matrix.mul_assoc, l, Matrix.mul_assoc, l, Matrix.mul_assoc]
  · rw [mul_assoc, ← aux_sym_3892.1 h.cf, ← aux_eq_lem_2242 h.cf, mulVec_mulVec _ ε, h.aux_sym_35]
theorem aux_decl_343 {u : aux_sym_3583 m ℚ} {i : Fin n} {t : F} (e : P *ᵥ aux_sym_10744 F u = ε *ᵥ Pi.single i t) (x : aux_sym_3583 m ℚ) :
    u ⬝ᵥ aux_sym_9261 L' ℚ *ᵥ x = Algebra.trace ℚ F ((aux_sym_9261 L F *ᵥ P *ᵥ aux_sym_10744 F x) i * t) := by
  rw [h.aux_sym_130 l, e, aux_eq_lem_11030 h.cf, mulVec_mulVec _ ε, h.aux_sym_35, single_dotProduct, mul_comm]
theorem det {J : aux_sym_3583 n ℝ} (p : J ∈ aux_sym_8060 L) : (aux_sym_9261 L' ℚ).det ≠ 0 := fun z => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
  refine x0 (h.inj x (eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_7 p) (funext fun i => by_contra fun w => ?_)))
  obtain ⟨u, hu⟩ := h.aux_eq_lem_14333 (Pi.single i ((aux_sym_9261 L F *ᵥ P *ᵥ aux_sym_10744 F x) i)⁻¹)
  have := h.aux_decl_343 l hu x
  rw [e, dotProduct_zero, mul_inv_cancel₀ w, ← map_one (algebraMap ℚ F), Algebra.trace_algebraMap, nsmul_one] at this
  exact finrank_pos.ne' (Nat.cast_eq_zero.1 this.symm)
theorem den {x : aux_sym_3583 m ℚ} {z : aux_sym_3583 m ℤ} (e : aux_sym_9261 L' ℚ *ᵥ x = aux_sym_7755 z) : ∃ x', aux_sym_7755 x' = ((discr F * (aux_sym_9261 L ℤ).det : ℤ) : ℚ) • x := by
  have : ∀ i, ∃ b : 𝓞 F, (discr F : F) * (aux_sym_9261 L F *ᵥ P *ᵥ aux_sym_10744 F x) i = b := fun i => of_trace_lem_2 fun b => by
    obtain ⟨u, hu⟩ := h.aux_sym_1139 (Pi.single i b)
    rw [show aux_sym_10762 F ∘ Pi.single i b = Pi.single i (b : F) from funext fun a => by
      by_cases q : a = i <;> simp [Pi.single_apply, q]] at hu
    exact ⟨u ⬝ᵥ z, by rw [← h.aux_decl_343 l hu, e]; simp [dotProduct, aux_sym_7755]⟩
  choose b hb using this
  obtain ⟨x', q⟩ := h.aux_sym_1139 ((aux_sym_9261 L ℤ).adjugate.map (Int.cast : ℤ → 𝓞 F) *ᵥ b)
  refine ⟨x', h.aux_eq_lem_2303 ?_⟩
  have s : aux_sym_10762 F ∘ b = (discr F : F) • (aux_sym_9261 L ℤ).map (Int.cast : ℤ → F) *ᵥ P *ᵥ aux_sym_10744 F x := funext fun i => (hb i).symm
  have t : ((aux_sym_9261 L ℤ).adjugate.map (Int.cast : ℤ → 𝓞 F)).map (aux_sym_10762 F) = (aux_sym_9261 L ℤ).adjugate.map (Int.cast : ℤ → F) :=
    Matrix.ext fun _ _ => map_intCast (aux_sym_10762 F) _
  rw [q, aux_eq_lem_2050, s, t, mulVec_smul, ← aux_decl_76, smul_smul, mulVec_smul, mulVec_mulVec _ ε, h.aux_sym_35, aux_eq_lem_15123, mulVec_smul,
    Rat.cast_intCast, Int.cast_mul]
theorem bound {J : aux_sym_3583 n ℝ} (p : J ∈ aux_sym_8060 L) : (aux_sym_9261 L' ℤ).det.natAbs ≤ ((discr F).natAbs * (aux_sym_9261 L ℤ).det.natAbs) ^ m := by
  choose x hx using fun i => h.den l (x := (aux_sym_9261 L' ℚ)⁻¹ *ᵥ aux_sym_7755 (Pi.single i 1)) (z := Pi.single i 1) (by
    rw [mulVec_mulVec, mul_nonsing_inv _ (h.det l p).isUnit, one_mulVec])
  have e : aux_sym_9261 L' ℤ * of (fun a i => x i a) = (discr F * (aux_sym_9261 L ℤ).det) • 1 := Matrix.ext fun a i => by
    have := congrFun (congrArg (aux_sym_9261 L' ℚ).mulVec (hx i)) a
    rw [mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (h.det l p).isUnit, one_mulVec] at this
    refine Int.cast_injective (α := ℚ) (Eq.trans ?_ (this.trans ?_))
    · simp [mul_apply, mulVec, dotProduct, aux_sym_7755, aux_sym_9261]
    · simp only [aux_sym_7755, Matrix.smul_apply, Pi.smul_apply, one_apply, Pi.single_apply, smul_eq_mul, Int.cast_mul]
  have d : (aux_sym_9261 L ℤ).det ≠ 0 := fun z => det_ne_zero_lem_7 (R := ℚ) p ((Int.cast_det (aux_sym_9261 L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  rw [← Int.natAbs_mul, ← Int.natAbs_pow]
  refine Int.natAbs_le_of_dvd_ne_zero ⟨(of fun a i => x i a).det, ?_⟩ (pow_ne_zero _ (mul_ne_zero (discr_ne_zero F) d))
  rw [← det_mul, e, det_smul, det_one, mul_one, Fintype.card_fin]
end AuxStruct24

end aux_sym_6671.E.AuxNs2752
