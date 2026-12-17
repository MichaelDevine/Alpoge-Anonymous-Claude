import Proofs.IntermediateField.IntermediateFieldPolyMatrix37
import Proofs.Matrix.MatrixDetFinrankEqZero
import Proofs.Matrix.MatrixDetSubmodule19

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.A
open Matrix aux_sym_6671.L aux_sym_6671.Lie Complex
variable {n m k : ℕ} {L : MatrixSumStruct n} {L' : MatrixSumStruct m}

def aux_sym_364 (x : aux_sym_3583 n ℤ) : aux_sym_3583 n ℂ := fun i => x i
def aux_decl_38 (x : aux_sym_3583 n ℚ) : aux_sym_3583 n ℂ := fun i => x i
def aux_sym_10798 (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℂ := M.map Int.cast
section
variable (σ : aux_sym_5908) (M : Matrix (Fin m) (Fin n) ℤ)
theorem aux_eq_lem_1060 (x y : aux_sym_3583 n ℤ) : aux_sym_364 (ad L ℤ x *ᵥ y) = B L (aux_sym_364 x) (aux_sym_364 y) := funext fun i => by
  simp only [aux_sym_364, complex_eq_lem_416, ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]
theorem aux_eq_lem_12169 (x y : aux_sym_3583 n ℚ) : aux_decl_38 (ad L ℚ x *ᵥ y) = B L (aux_decl_38 x) (aux_decl_38 y) := funext fun i => by
  simp [aux_decl_38, complex_eq_lem_416, ad, mulVec, dotProduct, Matrix.sum_apply]
theorem aux_sym_1428 (x : aux_sym_3583 n ℤ) : aux_sym_364 (M *ᵥ x) = aux_sym_10798 M *ᵥ aux_sym_364 x := funext fun i => by simp [aux_sym_364, aux_sym_10798, mulVec, dotProduct]
theorem aux_eq_lem_12289 (x : aux_sym_3583 n ℚ) : aux_decl_38 (M.map Int.cast *ᵥ x) = aux_sym_10798 M *ᵥ aux_decl_38 x := funext fun i => by simp [aux_decl_38, aux_sym_10798, mulVec, dotProduct]
theorem aux_eq_lem_3172 (x : aux_sym_3583 n ℝ) : aux_sym_135 (aux_sym_833 M *ᵥ x) = aux_sym_10798 M *ᵥ aux_sym_135 x := funext fun i => by simp [aux_sym_135, aux_sym_833, aux_sym_10798, mulVec, dotProduct]
theorem aux_eq_lem_9132 (x : aux_sym_3583 n ℤ) : S σ (aux_sym_364 x) = aux_sym_364 x := funext fun _ => map_intCast σ _
theorem aux_sym_1555 (x : aux_sym_3583 n ℚ) : S σ (aux_decl_38 x) = aux_decl_38 x := funext fun _ => map_ratCast σ _
theorem eq_of_complex_lem_467 (x : aux_sym_3583 n ℂ) : S σ (aux_sym_10798 M *ᵥ x) = aux_sym_10798 M *ᵥ S σ x :=
  (eq_of_matrix_complex_lem_243 σ x _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_intCast σ _))
theorem aux_eq_lem_14325 (i : Fin n) : aux_sym_364 (Pi.single i 1) = Pi.single i 1 := funext fun j => by simp [aux_sym_364, Pi.single_apply]
theorem aux_eq_lem_8533 (i : Fin n) : aux_decl_38 (Pi.single i 1) = Pi.single i 1 := funext fun j => by
  by_cases h : j = i <;> simp [aux_decl_38, Pi.single_apply, h]
theorem aux_lem_29068 : Function.Injective (aux_decl_38 (n := n)) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
theorem AuxStruct101.aux_sym_10798 {E : IntermediateField ℚ ℂ} {x : aux_sym_3583 n ℂ} (h : AuxStruct101 E x) : AuxStruct101 E (aux_sym_10798 M *ᵥ x) := fun i =>
  show ∑ j, (M i j : ℂ) * x j ∈ E from sum_mem fun j _ => mul_mem (intCast_mem E _) (h j)
theorem aux_sym_6158 {Θ : Matrix (Fin m) (Fin n) ℂ} {W : Submodule ℂ (aux_sym_3583 m ℂ)} (h : ∀ j, Θ *ᵥ Pi.single j 1 ∈ W) (x : aux_sym_3583 n ℂ) :
    Θ *ᵥ x ∈ W := by
  rw [pi_eq_sum_univ' x, mulVec_sum]
  exact sum_mem fun j _ => by rw [mulVec_smul]; exact W.smul_mem _ (h j)
end

theorem aux_sym_5846 {Λ : Submodule ℤ (aux_sym_3583 m ℂ)} (fg : Λ.FG) (s : ∀ x ∈ Λ, ∀ y ∈ Λ, B L' x y ∈ Λ) :
    ∃ (n : ℕ) (L : MatrixSumStruct n) (Θ : Matrix (Fin m) (Fin n) ℂ), (Function.Injective fun x => Θ *ᵥ aux_sym_364 x) ∧
      (∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ aux_sym_364 x = v) ∧ ∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y) := by
  have : Module.Finite ℤ Λ := Module.Finite.iff_fg.2 fg
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℤ Λ) := ⟨_, ⟨Module.finBasis ℤ Λ⟩⟩
  let Θ : Matrix (Fin m) (Fin n) ℂ := of fun i j => (b j).1 i
  have hΘ : ∀ x, Θ *ᵥ aux_sym_364 x = (b.equivFun.symm x).1 := fun x => funext fun i => by simp [Θ, aux_sym_364, mulVec, dotProduct, mul_comm]
  have inj : Function.Injective fun x => Θ *ᵥ aux_sym_364 x := fun x y e =>
    b.equivFun.symm.injective (Subtype.ext ((hΘ x).symm.trans (e.trans (hΘ y))))
  have la : ∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ aux_sym_364 x = v := fun v => ⟨fun a => ⟨b.equivFun ⟨v, a⟩, by
    rw [hΘ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [← e, hΘ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la _).1 (s _ (b i).2 _ (b j).2)
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin n → aux_sym_5046 n ℤ, (∀ i k j, c i k j = w i j k) ∧ ∀ i, Θ * aux_sym_10798 (c i) = ad L' ℂ (b i).1 * Θ :=
    ⟨fun i => of fun k j => w i j k, fun _ _ _ => rfl, fun i => Matrix.ext fun p j => congrFun (hw i j) p⟩
  have aux_sym_10448 : ∀ x : aux_sym_3583 n ℂ, Θ * ∑ i, x i • aux_sym_10798 (c i) = ad L' ℂ (Θ *ᵥ x) * Θ := fun x => by
    rw [show Θ *ᵥ x = ∑ i, x i • (b i).1 from funext fun i => by simp [Θ, mulVec, dotProduct, mul_comm]]
    simp only [sum_eq_of_finset_lem_161, aux_sym_8511, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c2]
  have can : ∀ M N : aux_sym_5046 n ℤ, Θ * aux_sym_10798 M = Θ * aux_sym_10798 N → M = N := fun M N e => Matrix.ext fun k j =>
    congrFun (inj (a₁ := fun k => M k j) (a₂ := fun k => N k j) (funext fun p => congrFun (congrFun e p) j)) k
  refine ⟨n, ⟨c, fun i j k => ?_, fun i j => can _ _ ?_⟩, Θ, inj, la, fun x y => ?_⟩
  · rw [c1, c1]
    exact congrFun (inj (show Θ *ᵥ aux_sym_364 (w i j) = Θ *ᵥ aux_sym_364 (-w j i) by
      rw [show aux_sym_364 (-w j i) = -aux_sym_364 (w j i) from funext fun _ => Int.cast_neg _, mulVec_neg, hw, hw, aux_sym_144])) k
  · rw [show aux_sym_10798 (∑ k, c i k j • c k) = ∑ k, aux_sym_364 (w i j) k • aux_sym_10798 (c k) from Matrix.ext fun p q => by
      simp only [aux_sym_10798, aux_sym_364, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, ← c1 i _ j], show aux_sym_10798 (c i * c j - c j * c i) = aux_sym_10798 (c i) * aux_sym_10798 (c j) - aux_sym_10798 (c j) * aux_sym_10798 (c i) from
      Matrix.ext fun p q => by simp [aux_sym_10798, mul_apply], aux_sym_10448, hw, complex_eq_lem_416, aux_eq_lem_5927, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [complex_eq_lem_416, complex_eq_lem_416, mulVec_mulVec y, mulVec_mulVec y, ← aux_sym_10448]; rfl
theorem aux_decl_68 {Θ : Matrix (Fin m) (Fin n) ℂ} (ψ : aux_sym_3583 k ℂ →ₗ[ℂ] aux_sym_3583 m ℂ) (h : ∀ j, ∃ x, Θ *ᵥ aux_sym_364 x = ψ (Pi.single j 1)) :
    ∃ M : Matrix (Fin n) (Fin k) ℤ, ∀ x, Θ *ᵥ aux_sym_10798 M *ᵥ x = ψ x := by
  choose w hw using h
  refine ⟨of fun i j => w j i, LinearMap.congr_fun (f := Θ.mulVecLin ∘ₗ (aux_sym_10798 _).mulVecLin) ((Pi.basisFun ℂ _).ext fun j => ?_)⟩
  rw [Pi.basisFun_apply, ← hw]
  exact congrArg (Θ *ᵥ ·) (mulVec_single_one _ j)

theorem eq_of_complex_lem_251 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) {c : ℂ} (h : ∀ σ : aux_sym_5908, σ c = c) : ∃ q : ℚ, (q : ℂ) = c := by
  obtain ⟨-, a, b⟩ := a2 (Rat.castHom ℂ).fieldRange (Set.countable_range (Rat.castHom ℂ)).to_subtype
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, -, rfl⟩; exact h σ))
  have x : ∀ i, IsAlgebraic (Rat.castHom ℂ).fieldRange (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, -, -, ⟨L, _, l1, aux_sym_1247⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨⟨_, q, rfl⟩, e⟩ := IntermediateField.mem_bot.1 (aux_sym_1247 0 1)
  exact ⟨q, e.trans (div_one c)⟩
theorem den (q : aux_sym_3583 n ℚ) : ∃ (d : ℤ) (x : aux_sym_3583 n ℤ), d ≠ 0 ∧ aux_sym_7755 x = (d : ℚ) • q ∧ aux_sym_364 x = (d : ℂ) • aux_decl_38 q := by
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose x hx using h
  have : ∀ i, (x i : ℚ) = d * q i := fun i => (hx i).trans (zsmul_eq_mul _ _)
  exact ⟨d, x, nonZeroDivisors.ne_zero hd, funext this, funext fun i => show (x i : ℂ) = d * q i by exact_mod_cast this i⟩
theorem aux_decl_209 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) {Θ : Matrix (Fin m) (Fin n) ℂ} (inj : Function.Injective fun x => Θ *ᵥ aux_sym_364 x) (v : aux_sym_3583 n ℂ)
    (h : ∀ σ, Θ *ᵥ S σ v = 0) : v = 0 := by
  classical
  induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
  subst hn
  refine funext fun k => by_contra fun (d : v k ≠ 0) => ?_
  have a : ∀ ρ, S ρ ((v k)⁻¹ • v) - (v k)⁻¹ • v = 0 := fun ρ => by
    refine ih _ ?_ _ (fun σ => ?_) rfl
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i a => ?_).2 ⟨k, by simpa using d, fun z => ?_⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, fun z => (Finset.mem_filter.1 a).2
        (show ρ ((v k)⁻¹ * v i) - (v k)⁻¹ * v i = 0 by simp [z])⟩
    · exact (Finset.mem_filter.1 z).2 (show ρ ((v k)⁻¹ * v k) - (v k)⁻¹ * v k = 0 by simp [d])
    · simp only [map_sub, eq_of_complex_lem_864, mulVec_sub, mulVec_smul, aux_eq_lem_10052, h, smul_zero, sub_zero]
  choose q hq using fun i => eq_of_complex_lem_251 a2 (c := ((v k)⁻¹ • v) i) fun ρ => congrFun (sub_eq_zero.1 (a ρ)) i
  obtain ⟨e, x, e0, -, hx⟩ := den q
  rw [show aux_decl_38 q = (v k)⁻¹ • v from funext hq] at hx
  obtain rfl : x = 0 := inj (show Θ *ᵥ aux_sym_364 x = Θ *ᵥ aux_sym_364 0 by
    rw [hx, mulVec_smul, mulVec_smul, show Θ *ᵥ v = 0 from h (.refl ℂ), show aux_sym_364 0 = (0 : aux_sym_3583 n ℂ) from funext fun _ => Int.cast_zero]
    simp)
  simpa [aux_sym_364, d, e0] using (congrFun hx k).symm

theorem aux_sym_8424 {Q A B : aux_sym_5046 n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := aux_lem_15494 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * e * P - t * P' * B * P - Pᵀ * Aᵀ * P'ᵀ * i'
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    linear_combination (norm := noncomm_ring) P * e * P' - i * A * P * P' - A * i)
  rw [show A * B = A * P * (P' * B * P) * P' by linear_combination (norm := noncomm_ring) -(A * i * B * P * P') - A * B * i,
    trace_mul_comm, ← mul_assoc P', ← mul_assoc P', b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)

variable {J : aux_sym_3583 n ℝ} {J' : aux_sym_3583 m ℝ} {ι : Type} (T : Finset ι)
theorem pull {R : ι → Matrix (Fin m) (Fin n) ℝ} (h : J' ∈ aux_sym_8060 L') (hm : ∀ s x, R s * ad L ℝ x = ad L' ℝ (R s *ᵥ x) * R s)
    (hj : ∀ s, R s * ad L ℝ J = ad L' ℝ J' * R s) (inj : ∀ x, (∀ s ∈ T, R s *ᵥ x = 0) → x = 0)
    (aux_sym_5619 : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ aux_sym_8060 L := by
  have e' : ∀ s (M : aux_sym_5046 n ℝ), R s * (ad L ℝ J * M) = ad L' ℝ J' * (R s * M) := fun s M => by
    rw [← Matrix.mul_assoc, hj, Matrix.mul_assoc]
  have aux_sym_4369 : ∀ s, R s * aux_sym_2332 L J = aux_sym_2332 L' J' * R s := fun s => by
    rw [aux_sym_2332, aux_sym_2332, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, e', hj, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  have s0 := fun s => (aux_lem_13689 h).posSemidef.conjTranspose_mul_mul_same (R s)
  have q : (∑ s ∈ T, (R s)ᴴ * aux_sym_6671.L.aux_sym_9137 L' J' * R s).PosDef := by
    refine .of_dotProduct_mulVec_pos (posSemidef_sum _ fun s _ => s0 s).1 fun v v0 => ?_
    obtain ⟨j, hj⟩ := not_forall.1 (mt (inj v) v0)
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s0 i).dotProduct_mulVec_nonneg v) ⟨j, (Classical.not_imp.1 hj).1, ?_⟩
    have := (aux_lem_13689 h).dotProduct_mulVec_pos (Classical.not_imp.1 hj).2
    rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
  refine ⟨ext_iff_mulVec.2 fun v => sub_eq_zero.1 (inj _ fun s _ => ?_), .of_dotProduct_mulVec_pos ?_ fun x x0 => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, pow_three, e', e', Matrix.mul_neg, hj, ← Matrix.neg_mul, ← h.1, pow_three,
      Matrix.mul_assoc, Matrix.mul_assoc, sub_self]
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_neg, transpose_mul, aux_eq_lem_13520, transpose_add, transpose_one, transpose_smul, sq, transpose_mul, add_mul,
      mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, aux_eq_lem_351, mul_neg, ← mul_assoc, aux_eq_lem_351, neg_mul, neg_neg, one_mul,
      mul_one, mul_assoc]
  · rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, trace_eq_lem_82, neg_pos]
    refine aux_sym_8424 q ?_ (mt (aux_sym_5619 x) x0)
    change _ = -(_ * ad L ℝ (aux_sym_2332 L J *ᵥ x))
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have t := aux_lem_19859 h.1 (aux_sym_2332 L' J' *ᵥ R s *ᵥ x)
    rw [aux_decl_268 h] at t
    have u : (ad L' ℝ (R s *ᵥ x))ᵀ * aux_sym_6671.L.aux_sym_9137 L' J' = -(aux_sym_6671.L.aux_sym_9137 L' J' * ad L' ℝ (aux_sym_2332 L' J' *ᵥ R s *ᵥ x)) := by
      rw [aux_sym_6671.L.aux_sym_9137, mul_neg, neg_mul, ← mul_assoc, aux_eq_lem_351, neg_mul, mul_assoc, mul_assoc, t]
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc _ (R s), hm, mulVec_mulVec, aux_sym_4369, ← mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hm, transpose_mul, Matrix.mul_assoc (R s)ᵀ, u, Matrix.mul_neg,
      Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
theorem aux_sym_10658 {Θ : ι → Matrix (Fin m) (Fin n) ℂ} (h : J' ∈ aux_sym_8060 L') (re : ∀ s i j, star (Θ s i j) = Θ s i j)
    (hm : ∀ s x y, Θ s *ᵥ B L x y = B L' (Θ s *ᵥ x) (Θ s *ᵥ y)) (hj : ∀ s y, Θ s *ᵥ B L (aux_sym_135 J) y = B L' (aux_sym_135 J') (Θ s *ᵥ y))
    (inj : ∀ x, (∀ s ∈ T, Θ s *ᵥ x = 0) → x = 0) (aux_sym_5619 : ∀ x, (∀ y, B L x y = 0) → x = 0) : J ∈ aux_sym_8060 L := by
  have e : ∀ s x, aux_sym_135 ((Θ s).map Complex.re *ᵥ x) = Θ s *ᵥ aux_sym_135 x := fun s x =>
    (eq_of_matrix_lem_759 _ x).trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => conj_eq_iff_re.1 (re s i j)))
  exact pull T (R := fun s => (Θ s).map Complex.re) h
    (fun s x => ext_iff_mulVec.2 fun v => aux_injective_lem_170 (by simp only [← mulVec_mulVec, e, aux_eq_lem_7569, hm]))
    (fun s => ext_iff_mulVec.2 fun v => aux_injective_lem_170 (by simp only [← mulVec_mulVec, e, aux_eq_lem_7569, hj]))
    (fun x a => aux_injective_lem_170 (inj _ fun s b => (e s x).symm.trans (congrArg aux_sym_135 (a s b)))) fun x a => aux_injective_lem_170 (aux_sym_5619 _ fun y => by
      rw [complex_eq_lem_416, complex_eq_lem_106, a, Matrix.map_zero _ ofReal_zero, zero_mulVec])

variable {W : Submodule ℂ (aux_sym_3583 n ℂ)} (h : J ∈ aux_sym_8060 L) (a : ∀ w ∈ W, S aux_sym_4629 w ∈ W) (b : ∀ w ∈ W, B L (aux_sym_135 J) w ∈ W)
include h a b
open scoped ComplexOrder in
theorem aux_sym_115 : ∀ w ∈ W, (∀ x ∈ W, w ⬝ᵥ aux_sym_9261 L ℂ *ᵥ x = 0) → w = 0 := fun w m z => by_contra fun d => by
  have p := ((aux_sym_5219 h.2).dotProduct_mulVec_pos (aux_ne_zero_lem_852 (σ := aux_sym_4629) d)).ne'
  have e : (-(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).map ofReal = -(aux_sym_9261 L ℂ * (1 + (2 : ℂ) • ad L ℂ (aux_sym_135 J) ^ 2)) := by
    rw [complex_eq_lem_278, complex_eq_lem_106, two_smul, two_smul]
    change ofRealHom.mapMatrix _ = _
    simp only [map_neg, map_mul, map_add, map_pow, map_one]; rfl
  rw [show star (S aux_sym_4629 w) = w from aux_eq_lem_9623 w, e, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, add_mulVec, one_mulVec, smul_mulVec, sq,
    ← mulVec_mulVec, ← complex_eq_lem_416, ← complex_eq_lem_416, z _ (add_mem (a w m) (W.smul_mem _ (b _ (b _ (a w m))))), neg_zero] at p
  exact p rfl
theorem aux_decl_456 (s : Lie.Sub L W) {z : aux_sym_3583 n ℂ} (c : ∀ w ∈ W, B L z w ∈ W) : ∃ u ∈ W, ∀ w ∈ W, B L (z - u) w = 0 := by
  obtain ⟨u, u1, aux_sym_8753⟩ := eq_zero_of_submodule_lem_9 W (aux_sym_115 h a b) z
  refine ⟨u, u1, fun w d => aux_sym_115 h a b _ (by rw [map_sub, LinearMap.sub_apply]; exact sub_mem (c w d) (s u u1 w d)) fun x e => ?_⟩
  rw [aux_sym_144, neg_dotProduct, complex_eq_lem_416, aux_eq_lem_8861, neg_neg]
  exact aux_sym_8753 _ (s w d x e)

end aux_sym_6671.LT.A
