import Proofs.Polynomial.PolyMatrixDet81
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.IntermediateField.IntermediateFieldPolyMatrix23
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs5964
open Matrix Polynomial AuxStruct54
open aux_sym_7836 (AuxNs5604 aux_sym_3395 Eqv AuxNs34 aux_sym_3308)
theorem aux_lem_3809 : auxDef_5429 := by
  intro h_step_18688 h_step_13666 aux_sym_6437 D r₀ aux_sym_6612
  obtain ⟨aux_sym_10311, h_step_21048, hA⟩ := h_step_13666 D.n
  choose aux_sym_10075 aux_sym_1120 h_step_3614 h_step_14040 using fun q : Nat.Primes => (aux_sym_6437 D.n q.1).ex
  have h_step_52357 : ∀ q : ℕ, aux_sym_4729.Y.aux_sym_6738 ((aux_sym_4729.Y.aux_sym_10453 D.n).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 q)) (aux_sym_4729.Y.aux_sym_10453 (if h : q.Prime then aux_sym_10075 ⟨q, h⟩ else 1)) (aux_sym_4729.Y.aux_sym_326 2) := fun q => by
    split_ifs with h
    exacts [aux_sym_1120 ⟨q, h⟩, inferInstance]
  let T := ∏ q ∈ Finset.range (r₀ + 1), (if h : q.Prime then aux_sym_10075 ⟨q, h⟩ else 1)
  have aux_sym_8380 : 0 < T := Finset.prod_pos fun q _ => by
    by_cases h : q.Prime
    · rw [dif_pos h]; exact h_step_3614 _
    · rw [dif_neg h]; exact one_pos
  have aux_sym_9411 : ∀ q : Nat.Primes, q.1 ∣ r₀ → aux_sym_10075 q ∣ T := fun q hq => by
    have := Finset.dvd_prod_of_mem (fun q => if h : q.Prime then aux_sym_10075 ⟨q, h⟩ else 1)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd aux_sym_6612 hq)))
    rwa [dif_pos q.2] at this
  refine ⟨aux_sym_10311 * T, mul_pos h_step_21048 aux_sym_8380, fun p _ x 𝔱 δ' g f aux_sym_1305 aux_sym_4537 it _ _ hg => ?_⟩
  have e : ∀ a, aux_sym_4062 δ' *ᵥ aux_sym_8218 a = aux_sym_8218 (δ' *ᵥ a) := fun a =>
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ' a i).symm
  have fx : aux_sym_4062 δ' *ᵥ x = x := by
    have : Submodule.span ℝ (aux_sym_8218 '' (𝔱 : Set (aux_sym_3583 D.n ℚ))) ≤ LinearMap.eqLocus (aux_sym_4062 δ').mulVecLin LinearMap.id :=
      Submodule.span_le.2 (by
        rintro _ ⟨a, ha, rfl⟩
        exact LinearMap.mem_eqLocus.2 ((e a).trans (congrArg aux_sym_8218 (it.2.2 a ha))))
    exact LinearMap.mem_eqLocus.1 (this aux_sym_4537.1.2.2)
  obtain ⟨-, sep, -, hP⟩ := h_step_18688 D x aux_sym_4537.1.1 δ' it.1.1 it.2.1 fx
  have hp : p.Prime := Fact.out
  have ev : ∀ q : {q : Nat.Primes // q.1 ≠ p},
      ((Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g) ^ f =
        δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) := fun q =>
    (map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g f).symm.trans
      (congrArg (fun m => m.map (· q)) hg)
  obtain ⟨P, hPe, h_step_1237⟩ := hA δ' f p aux_sym_1305 hp.pos sep it.2.1 fun l _ hl =>
    ⟨_, ev ⟨⟨l, Fact.out⟩, fun h => hl ⟨1, ((mul_one l).trans h).symm⟩⟩⟩
  have d1 : (aeval δ' P).det ≠ 0 := fun h => it.2.1 ((pow_eq_zero_iff h_step_21048.ne').1
    (by rw [← det_pow, ← hPe, det_pow, h, zero_pow aux_sym_1305.ne']))
  obtain ⟨iso, fix⟩ := hP (P ^ T) (of_poly_complex_lem_12 h_step_1237 T)
  rw [map_pow] at iso fix
  refine ⟨aeval δ' P ^ T, ⟨iso.2.2, ?_, fun a ha => fix a (it.2.2 a ha)⟩, ?_, fun q hq => ?_⟩
  · rw [det_pow]; exact pow_ne_zero _ d1
  · rw [← pow_mul, mul_comm T f, pow_mul, hPe, ← pow_mul]
  obtain ⟨G, hG, h_step_32086⟩ : ∃ G : aux_sym_5046 D.n ℚ_[q.1.1], G ^ f = δ'.map (Rat.cast : ℚ → ℚ_[q.1.1]) ∧
      ∀ k, (g ^ k).map (· q) = G ^ k :=
    ⟨_, ev q, fun k => map_pow (Pi.evalRingHom (fun q : {q : Nat.Primes // q.1 ≠ p} => ℚ_[q.1.1]) q).mapMatrix g k⟩
  have hB : (aeval δ' P).map (Rat.cast : ℚ → ℚ_[q.1.1]) = aeval (G ^ f) P := by
    rw [aeval_eq_of_poly_lem_44, ← hG]
  have hBf : aeval (G ^ f) P ^ f = (G ^ f) ^ aux_sym_10311 := by
    rw [← hB, hG]
    exact (aux_eq_lem_3649 _ _).symm.trans ((congrArg (fun M => M.map (Rat.cast : ℚ → ℚ_[q.1.1])) hPe).trans (aux_eq_lem_3649 _ _))
  have hd : IsUnit (aeval (G ^ f) P).det := isUnit_iff_ne_zero.2 fun h => d1 (by
    rw [← hB] at h
    exact (map_eq_zero (Rat.castHom ℚ_[q.1.1])).1 (((Rat.castHom ℚ_[q.1.1]).map_det _).trans h))
  show (aeval δ' P ^ T).map (Rat.cast : ℚ → ℚ_[q.1.1]) = (g ^ (aux_sym_10311 * T)).map (· q)
  rw [h_step_32086, aux_eq_lem_3649, hB]
  exact aeval_eq_of_poly_det_lem G P f aux_sym_10311 T hBf hd fun ζ h => by
    obtain ⟨s, hs⟩ := aux_sym_9411 q.1 hq
    rw [hs, pow_mul, h_step_14040 q.1 ζ f aux_sym_1305 h, one_pow]
end aux_sym_6671.AuxNs5964
