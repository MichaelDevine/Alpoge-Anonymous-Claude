import Proofs.Matrix.MatrixTraceFinrank17
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixComplexLe2
import Proofs.Measure.MeasureMatrixSubmodule15
import Proofs.Matrix.MatrixEq10
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.aux_sym_7990
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2962.AuxNs4467 aux_sym_6671.aux_sym_10278 aux_sym_6671.aux_sym_10278.A
open W (auxDef_2239 aux_sym_1372 aux_sym_816 auxDef_194 aux_sym_8415 matrixDef_334 aux_sym_2678 AuxNs5263 aux_sym_5458)
variable {D₀ D : AuxStruct54} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {N X : ℕ} {e : aux_sym_5046 D.n ℝ} {s : Matrix (Fin D₀.n) (Fin D.n) ℝ}
section
variable (a : AuxNs51 D e) (S : Sc D₀ D (e * aux_sym_4062 ι) e s)
include S
include a
end
theorem aux_le_lem_6710 (num : AuxNs3008) (aux_sym_5619 : AuxNs3924) (s₀ : auxDef_194 D₀) {y : aux_sym_3583 D₀.n ℝ} (hy : y ∈ D₀.X) (n : ℕ) : aux_sym_4729.aux_sym_10314.aux_sym_2678 ((aux_sym_4729.aux_sym_10314.aux_sym_10453 D₀).aux_decl_400 ((aux_sym_4729.aux_sym_10314.aux_sym_10208 y).aux_decl_400 (aux_sym_4729.aux_sym_10314.aux_sym_10453 n))) (aux_sym_4729.aux_sym_10314.aux_sym_326 9) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun (c : ℕ) => ∀ D ι X, auxDef_194 D →
    D.n ≤ n → aux_sym_8415 D₀ D ι X X → AuxNs5263 D ((X + 2) ^ c) (aux_sym_816 ι y) := by
  obtain ⟨c, aux_sym_5619⟩ := aux_sym_5619 n
  obtain ⟨_, -, num⟩ := num n
  obtain ⟨K, k⟩ := aux_sym_4729.aux_sym_10314.AuxNs6209.aux_le_lem_1500 D₀ y
  refine ⟨2 + c + n * K, fun D ι X s₁ l b => ?_⟩
  have m := b.2.2.2.1 y hy
  obtain ⟨-, S, e, sz⟩ := aux_sym_5619 D X l s₁ b.2.2.2.2.1
  obtain ⟨q, q0, aux_sym_1323, hq⟩ := aux_le_lem_5732 b.1
  refine ⟨m, fun a a0 => ?_⟩
  obtain ⟨ω, w, i, h⟩ : ∃ ω ∈ S, ∃ i, aux_sym_7755 a ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ aux_sym_7836.aux_sym_3395 ω *ᵥ ι *ᵥ aux_sym_7755 (Pi.single i 1) ≠ 0 := by
    by_contra! z
    have : ∀ v, (aux_sym_7755 a ᵥ* aux_sym_9261 D.L ℚ) ⬝ᵥ v = 0 := gen b (P := LinearMap.ker (dotProductBilin ℚ ℚ (aux_sym_7755 a ᵥ* aux_sym_9261 D.L ℚ))) fun ω w x => by
      change (aux_sym_7755 a ᵥ* aux_sym_9261 D.L ℚ) ⬝ᵥ _ = 0
      replace w := e.ge w
      induction w using Submodule.span_induction with
      | mem ω w =>
        obtain ⟨ω, w, rfl⟩ := w
        rw [← dotProduct_mulVec, pi_eq_sum_univ' x]
        simp only [mulVec_sum, dotProduct_sum, mulVec_smul, dotProduct_smul]
        exact Finset.sum_eq_zero fun i _ => by
          rw [show Pi.single i (1 : ℚ) = aux_sym_7755 (Pi.single i 1) from funext fun j => by simp [aux_sym_7755, Pi.single_apply], z ω w i, smul_zero]
      | zero => simp
      | add _ _ u v p r => rw [add_mulVec, dotProduct_add, p, r, add_zero]
      | smul _ _ u p => rw [smul_mulVec, dotProduct_smul, p, smul_zero]
    have := eq_zero_of_vecMul_eq_zero (det_ne_zero_lem_7 D.mem) (dotProduct_eq_zero _ this)
    exact a0 (funext fun i => Int.cast_eq_zero.1 (congrFun this i))
  obtain ⟨v, aux_sym_6589⟩ := hq (Pi.single i 1)
  have z : a ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ ω *ᵥ v ≠ 0 := fun z => mul_ne_zero (Nat.cast_ne_zero.2 q0.ne' : (q : ℚ) ≠ 0) h (by
    rw [← smul_eq_mul, ← dotProduct_smul, ← mulVec_smul, ← mulVec_smul, ← aux_sym_6589]
    simpa [aux_sym_7755, aux_sym_7836.aux_sym_3395, aux_sym_5119, mulVec, dotProduct] using congrArg (Int.cast : ℤ → ℚ) z)
  have aux_sym_5336 := ((num D l _ m _ m).2.2.2.2.2.2.2 (aux_sym_8218 (aux_sym_7755 a)) (ω.map Int.cast *ᵥ aux_sym_8218 (aux_sym_7755 v))).2
  rw [show aux_sym_8218 (aux_sym_7755 a) ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ ω.map Int.cast *ᵥ aux_sym_8218 (aux_sym_7755 v) = (a ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ ω *ᵥ v : ℤ) by
    simp [aux_sym_8218, aux_sym_7755, aux_sym_9261, mulVec, dotProduct]] at aux_sym_5336
  have aux_sym_5555 : aux_sym_8639 D (aux_sym_816 ι y) (aux_sym_8218 (aux_sym_7755 v)) ≤ (X + 2) ^ 2 * (X + 2) ^ (n * K) := by
    have t := aux_eq_lem_12066 s₀ s₁ b y (aux_sym_8218 (aux_sym_7755 (Pi.single i 1)))
    have n0 : (1 : ℝ) ≤ D₀.n := Nat.one_le_cast.2 (aux_sym_10535 s₀)
    have p0 := aux_le_lem_9115 m (aux_sym_4062 ι *ᵥ aux_sym_8218 (aux_sym_7755 (Pi.single i 1)))
    have t2 : aux_sym_8639 D (aux_sym_816 ι y) (aux_sym_4062 ι *ᵥ aux_sym_8218 (aux_sym_7755 (Pi.single i 1))) ≤ (n * K : ℕ) := (le_mul_of_one_le_left p0 n0).trans (t.trans_le (by
      push_cast; exact mul_le_mul (Nat.cast_le.2 l) (k i) (aux_le_lem_9115 hy _) n.cast_nonneg))
    rw [aux_sym_6589, aux_eq_lem_3820, ← eq_of_matrix_lem_481, aux_sym_8639, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← pow_two]
    exact mul_le_mul (by exact_mod_cast Nat.pow_le_pow_left (by omega) 2) (t2.trans (by exact_mod_cast aux_le_lem_10351 _ _)) p0 (by positivity)
  refine (show (1 : ℝ) ≤ _ by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs z)).trans (aux_sym_5336.trans ?_)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ((sz ω w _ m _).trans ((mul_le_mul_of_nonneg_left aux_sym_5555 (by positivity)).trans_eq ?_)) (aux_le_lem_9115 m _)
  push_cast; ring
theorem aux_lem_5854 (num : AuxNs3008) (aux_sym_5619 : AuxNs3924) : AuxNs5313 := by
  intro D₀ y₀ t₀ C n
  have s₀ := C.aux_sym_10990.1
  obtain ⟨c₁, h1⟩ := aux_le_lem_6710 num aux_sym_5619 s₀ C.aux_sym_10990.2.2.2 n
  choose c h_step_33965 hc using fun i => (aux_eq_lem_2581 s₀ (C.inv i).2.2.1).ex
  obtain ⟨c₂, l₂⟩ : aux_sym_4729.aux_sym_10314.aux_sym_2678 (aux_sym_4729.aux_sym_10314.aux_sym_1100 D₀ y₀ t₀) (aux_sym_4729.aux_sym_10314.aux_sym_326 3) aux_sym_4729.aux_sym_10314.aux_sym_10453 fun c₂ : ℕ => ∀ i, c i ≤ c₂ := .intro (Finset.univ.sup c)
    (b := ⟨fun R s => Finset.sup_le fun i _ => (h_step_33965 i).le R ⟨s.1.1, s.2.2 i⟩⟩) fun i => Finset.le_sup (Finset.mem_univ i)
  clear h_step_33965
  refine ⟨c₁ + c₂ + 3, (), trivial, fun D ι X t s₁ l b E => ?_⟩
  obtain ⟨r, e, s, p, e1, -, S, k⟩ := aux_decl_200 s₀ s₁ b
  have h := aux_eq_lem_6556 (α := ι) ⟨b.2.2.1, b.2.2.2.1⟩
  have aux_sym_1530 : ∀ i, aux_sym_4062 (t i) * aux_sym_4062 ι = aux_sym_4062 ι * aux_sym_4062 (t₀ i) := fun i => by rw [← aux_eq_lem_15563, (E i).1, aux_eq_lem_15563]
  have st : ∀ i j, s j * aux_sym_4062 (t i) = aux_sym_4062 (t₀ i) * s j := fun i j =>
    aux_eq_lem_1286 (p j) (S j) (aux_sym_1530 i) (fun _ => aux_lem_7364 (E i).2) fun _ => aux_lem_7364 (C.inv i).2.2.1
  have fx : ∀ i v, aux_sym_816 (t₀ i) v = v → aux_sym_816 (t i) (aux_sym_816 ι v) = aux_sym_816 ι v := fun i v f =>
    (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (aux_sym_1530 i)).trans ((mulVec_mulVec _ _ _).symm.trans (congrArg _ f)))
  refine ⟨?_, aux_lem_18024 (h1 D ι X s₁ l b) (Nat.pow_le_pow_right (by omega) (by omega)), ?_, fun i => ?_⟩
  · obtain ⟨h_step_36316, w₀, q⟩ := C.aux_sym_10990.2.1
    obtain ⟨ω, w, z⟩ := aux_eq_lem_13612 s₀ b w₀
    refine ⟨ω, w, fun a o => q a (mulVec_injective (funext fun v => ?_))⟩
    have : Function.Injective ι.mulVecLin := LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by
      have := ι.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_fin_fun, show Module.finrank ℚ _ = D₀.n from b.2.1] at this
      omega))
    refine this ?_
    simp only [mulVecLin_apply, mulVec_mulVec, z, o, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul]
  · rintro _ ⟨u, rfl⟩ f
    rw [← one_mulVec (mulVecLin _ u), ← e1, sum_mulVec]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← (S j).aux_sym_6886, ← mulVec_mulVec, C.tr (s j *ᵥ _) ⟨s j *ᵥ u, ?_⟩ fun i => ?_, mulVec_zero]
    · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ u) (aux_lem_19021 (p j) (S j) b y₀)).symm.trans (mulVec_mulVec _ _ _).symm)
    · rw [← mulVec_neg, ← f i]
      exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ _) (st i j)).symm.trans (mulVec_mulVec _ _ _).symm)
  have cm : ∀ {A B : aux_sym_5046 D.n ℚ}, (∀ ω ∈ auxDef_2239 D, ω * A = A * ω) → (∀ ω ∈ auxDef_2239 D, ω * B = B * ω) → ∀ ω ∈ auxDef_2239 D, ω * (A * B) = A * B * ω :=
    fun u v ω w => by rw [← mul_assoc, u ω w, mul_assoc, v ω w, mul_assoc]
  have t2 : t i * t i = 1 := aux_lem_361 b (cm (E i).2 (E i).2) (fun _ _ => by simp) (by
    rw [Matrix.mul_assoc, (E i).1, ← Matrix.mul_assoc, (E i).1, Matrix.mul_assoc, (C.inv i).2.1, Matrix.mul_one, Matrix.one_mul])
  have hm : aux_sym_10576 D.L (t i) := gen b (P := LinearMap.eqLocus (LinearMap.mulLeft ℚ (t i) ∘ₗ aux_sym_5248 D.L ℚ)
      (LinearMap.mulRight ℚ (t i) ∘ₗ aux_sym_5248 D.L ℚ ∘ₗ (t i).mulVecLin)) fun ω w x => by
    change t i * ad D.L ℚ _ = ad D.L ℚ (t i *ᵥ _) * t i
    rw [mulVec_mulVec _ (t i), ← (E i).2 ω w, ← mulVec_mulVec, (aux_sym_119 w).ad, (aux_sym_119 w).ad, ← mul_assoc, ← (E i).2 ω w, mul_assoc, mul_assoc]
    refine congrArg _ (aux_lem_361 b (cm (E i).2 fun _ w => w _) (cm (fun _ w => w _) (E i).2) ?_)
    rw [Matrix.mul_assoc, ← b.2.2.1, ← Matrix.mul_assoc, (E i).1, Matrix.mul_assoc, (C.inv i).1.2.2.1, Matrix.mul_assoc, (E i).1,
      mulVec_mulVec, (E i).1, ← mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b.2.2.1]
  have m := b.2.2.2.1 y₀ C.aux_sym_10990.2.2.2
  have aux_sym_1305 := fx i y₀ (C.inv i).2.2.2
  have I : Is D.L D.L (aux_sym_4062 (t i)) (aux_sym_4062 (t i)) := ⟨by rw [← aux_eq_lem_15563, t2, aux_eq_lem_4667], fun x => by
      induction (aux_lem_29828 : x ∈ _) using Submodule.span_induction with
      | mem x a => obtain ⟨x, -, rfl⟩ := a; rw [eq_of_matrix_lem_481, aux_eq_lem_11692, aux_eq_lem_11692, ← aux_eq_lem_15563, hm, aux_eq_lem_15563]
      | zero => simp [aux_eq_zero_lem_1359]
      | add x z _ _ a b => rw [mulVec_add, aux_sym_5935, aux_sym_5935, Matrix.mul_add, Matrix.add_mul, a, b]
      | smul c x _ a => rw [mulVec_smul, aux_sym_8511, aux_sym_8511, Matrix.mul_smul, Matrix.smul_mul, a]⟩
  have io : D.AuxNs199 D (t i) := ⟨aux_sym_303.2 (IsUnit.of_mul_eq_one _ t2), rfl, hm, fun x o =>
    I.aux_sym_94 (a := aux_sym_816 ι y₀) ((congrArg (· ∈ D.X) aux_sym_1305).mpr m) (aux_sym_10142 m) ((aux_eq_lem_12938 m).ge o)⟩
  refine ⟨io, t2, aux_sym_1305, ?_, ?_⟩
  · obtain ⟨P, p1, p2, aux_sym_838, aux_sym_2364⟩ := C.nd i
    obtain ⟨r₀, f, q, f1, -⟩ := aux_lem_23334 D₀
    obtain ⟨j, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := fun j => P * f j)
      (by rwa [← Finset.mul_sum, f1, mul_one])
    obtain ⟨a, u⟩ := (q j).2.2.2 P (of_submodule_lem_19 p1)
    have u' : P * f j = f j := smul_right_injective _ (fun o : a = 0 => z (by rw [u, o, zero_smul]))
      (show a • (P * f j) = a • f j by rw [← mul_smul_comm, ← u, ← mul_assoc, aux_sym_838])
    obtain ⟨⟨j', g⟩⟩ := (Nat.card_ne_zero.1 (left_ne_zero_of_mul ((k _ (q j)).trans_ne (aux_sym_10535 s₁).ne'))).1
    have aux_sym_5314 := aux_sym_6886 (S j')
    refine ⟨e j', aux_sym_8584 (p j').1, (p j').2.2.1, (p j').2.1, fun W w => (Submodule.eq_bot_iff _).2 fun x o => ?_⟩
    have := aux_sym_2364 (W.map (s j').mulVecLin) (by
      rintro _ ⟨x, o, rfl⟩
      obtain ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := w x o
      rw [mulVecLin_apply]
      refine ⟨by rw [mulVec_mulVec, ← aux_sym_5314, g, ← Matrix.mul_assoc, u'], ?_, ?_⟩
      · rw [trace_eq_lem_82, ← aux_sym_3055, ← (S j').aux_sym_6886, ← mulVec_mulVec, (S j').ad, ← Matrix.mul_assoc, trace_mul_comm] at aux_sym_2416
        have A := (S j').pm.1.ad (s j' *ᵥ x)
        rw [mulVec_mulVec, aux_sym_5314] at A
        exact (trace_eq_lem_82 _ _).trans ((congrArg trace (congrArg₂ (· * ·) A A)).trans (by simpa only [Matrix.mul_assoc] using aux_sym_2416))
      · rintro _ ⟨v, rfl⟩ aux_sym_6865
        refine ⟨_, aux_sym_9490 (aux_sym_816 ι _) ⟨aux_sym_4062 ι *ᵥ v, ?_⟩ (fx i _ aux_sym_6865), ?_⟩
        · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ v) (h y₀)).symm.trans (mulVec_mulVec _ _ _).symm)
        · exact (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) (aux_lem_19021 (p j') (S j') b _)).trans (mulVec_mulVec _ _ _).symm))
    rw [← (w x o).1, ← (S j').aux_sym_6886, ← mulVec_mulVec, show s j' *ᵥ x = 0 from this.le ⟨x, o, rfl⟩, mulVec_zero]
  rintro B l' ⟨α, ⟨a1, -, a2⟩, a3⟩
  obtain rfl : l' = α * t i * α⁻¹ := by rw [← a3, mul_assoc, aux_decl_695 a1, mul_one]
  obtain ⟨t', aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := hc i D ι X X b
  obtain rfl := aux_lem_361 b aux_sym_1492 (E i).2 (aux_sym_1323.trans (E i).1.symm)
  refine ⟨aux_lem_28435 (aux_lem_28435 a1 io) (aux_lem_29732 a1), by rw [← mul_assoc, ← mul_assoc, a3, mul_assoc α, t2, mul_one, aux_decl_695 a1],
    aux_lem_9774 (aux_lem_296 (aux_lem_296 a2 aux_sym_4257) (of_det_lem_2 a1 b.2.2.2.2.1 a2)) ?_⟩
  have : c i ≤ c₁ + c₂ := (l₂ i).trans le_add_self
  rw [show ∀ S k : ℕ, S ^ (k + 3) = S * S ^ k * (S * S) from fun S k => by ring]
  gcongr <;> omega
end aux_sym_6671.aux_sym_6529.aux_sym_7990
