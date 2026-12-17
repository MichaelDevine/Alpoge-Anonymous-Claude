module

public import Proofs.Polynomial.PolyMatrixFinset15
public import Proofs.Polynomial.PolyMatrixIdealLe

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_4778.AuxNs2610

open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_4249.aux_sym_10033 Matrix Polynomial

variable {A : aux_sym_279} {k : ℕ} (F : AuxNs5834 A k)


theorem det_ne_zero_lem_54 (v : Fin k) : (F.E.g v).det ≠ 0 := by
  have h1 := (Int.castRingHom ℚ).map_det (F.E.aux_sym_9587 v)
  rw [RingHom.mapMatrix_apply, F.E.one v] at h1
  rw [F.E.cast v]
  have : (aux_sym_9362 ℚ (F.E.aux_sym_9587 v)).det = 1 := by simpa [aux_sym_9362] using h1.symm
  rw [this]; exact one_ne_zero

theorem poly_eq_lem_99 (b : ℕ) :
    aux_sym_9362 ℚ (polyMatrixCoeffDef_3 (Polynomial.X : ℤ[X]) b b) = polyMatrixCoeffDef_3 (Polynomial.X : ℚ[X]) b b := by
  ext r j
  simp only [aux_sym_9362, Matrix.map_apply, polyMatrixCoeffDef_3, ← pow_succ', Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem aux_sym_2307 (v : Fin k) : F.aux_sym_8326 v ≠ 0 := by
  unfold AuxNs5834.aux_sym_8326 AuxNs5834.polyFinsetProdDef_3
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro w hw
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  exact sub_ne_zero.2 fun h => (Finset.ne_of_mem_erase hw) (F.inj h).symm

theorem aux_eq_lem_2814 (ℓ : Nat.Primes) (d : ℤ) (i : ℕ) :
    padicValInt ℓ (d ^ i) = i * padicValInt ℓ d := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  unfold padicValInt
  rw [Int.natAbs_pow]
  exact padicValNat.pow _ i

theorem poly_coeff_eq_lem_33 (v : Fin k) (i : ℕ) :
    (((F.polyFinsetProdDef_3 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i).coeff 0 = F.aux_sym_8326 v ^ i := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, Polynomial.eval_comp]
  simp [AuxNs5834.aux_sym_8326]

theorem poly_ennreal_lem (ℓ : Nat.Primes) (𝔟 : AuxNs4727 A.M) (b i : ℕ) :
    (A.pl ℓ).T.rel (AuxStruct26.Sub.aux_decl_151 fun v => A.aux_sym_2528 ℓ (𝔟.aux_sym_3864 (F.E.g v) b))
        (AuxStruct26.Sub.aux_decl_151 fun v => (A.aux_sym_2528 ℓ (𝔟.aux_sym_3864 (F.E.g v) b)).map
          (polyMatrixCoeffDef_3 (((F.polyFinsetProdDef_3 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) =
      ENNReal.ofReal (𝔟.aux_sym_332 * (i * b) * ∑ v, (padicValInt ℓ (F.aux_sym_8326 v) : ℝ)) := by
  haveI : Fact (ℓ : ℕ).Prime := ⟨ℓ.2⟩
  rw [AuxStruct318.sum_eq_lem_805]
  have key : ∀ v, (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (𝔟.aux_sym_3864 (F.E.g v) b))
      ((A.aux_sym_2528 ℓ (𝔟.aux_sym_3864 (F.E.g v) b)).map
        (polyMatrixCoeffDef_3 (((F.polyFinsetProdDef_3 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)) =
      ENNReal.ofReal ((i * (padicValInt ℓ (F.aux_sym_8326 v) : ℝ)) * aux_sym_3844.aux_sym_6360 (𝔟.aux_sym_3864 (F.E.g v) b)) := by
    intro v
    have aux_sym_5952 : ((𝔟.aux_sym_3864 (F.E.g v) b).map (aux_sym_9362 ℚ (polyMatrixCoeffDef_3 (Polynomial.X : ℤ[X]) b b)) :
        A.M.Sub (Fin b)) ≤ 𝔟.aux_sym_3864 (F.E.g v) b := by
      rw [poly_eq_lem_99]; exact AuxNs4727.aux_lem_29262 𝔟 (det_ne_zero_lem_54 F v) _ b
    have hf : (((F.polyFinsetProdDef_3 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i).coeff 0 ≠ 0 := by
      rw [poly_coeff_eq_lem_33 F]; exact pow_ne_zero _ (aux_sym_2307 F v)
    rw [ennreal_coeff_of_poly_lem_2 ℓ aux_sym_5952 hf, poly_coeff_eq_lem_33 F, aux_eq_lem_2814 ℓ]
    push_cast; ring_nf
  simp_rw [key]
  rw [← ENNReal.ofReal_sum_of_nonneg fun v _ => mul_nonneg (by positivity) (aux_sym_3844.aux_le_lem_9167 _)]
  congr 1
  simp_rw [AuxNs4727.aux_eq_lem_8157 𝔟 (det_ne_zero_lem_54 F _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end aux_sym_10207.aux_sym_4778.AuxNs2610
