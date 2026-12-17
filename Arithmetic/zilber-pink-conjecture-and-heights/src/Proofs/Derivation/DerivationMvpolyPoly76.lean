import Proofs.Polynomial.PolyMatrixTraceEq5
import Proofs.Matrix.MatrixDetTrace37

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_10769.K
open Matrix Polynomial aux_sym_6671.L
open Lie (aux_sym_1028 AuxNs120)
open NormedSpace (exp)
open aux_sym_6671.aux_sym_10665.G Function
section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {P P' : Matrix ι ι ℂ}
def aux_sym_180 (l : κ) : Matrix ι ι ℂ →ₐ[ℂ] Matrix (κ → ι) (κ → ι) ℂ := .ofLinearMap
  ⟨⟨fun x => aux_sym_358 (update (fun _ => 1) l x), fun x y => by ext; simp only [finset_prod_mem_of_matrix_lem, Matrix.add_apply, mul_add]⟩, fun c x => by
    ext; simp only [finset_prod_mem_of_matrix_lem, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm]⟩
  ((congrArg aux_sym_358 (update_eq_self l _)).trans aux_eq_lem_9635) fun x y => .symm ((aux_lem_18931 _ _).trans (congrArg aux_sym_358 (funext fun j => by
    by_cases h : j = l <;> simp [h])))
theorem aux_lem_17468 {l l' : κ} (h : l ≠ l') (x y : Matrix ι ι ℂ) : Commute (aux_sym_180 l x) (aux_sym_180 l' y) :=
  (aux_lem_18931 _ _).trans (.trans (congrArg aux_sym_358 (funext fun j => by by_cases a : j = l <;> simp [a, h])) (aux_lem_18931 _ _).symm)
theorem eq_of_matrix_lem_740 (x y : Matrix ι ι ℂ) : matrixLinearMapRingHomDef_7 κ (x * y - y * x) = matrixLinearMapRingHomDef_7 κ x * matrixLinearMapRingHomDef_7 κ y - matrixLinearMapRingHomDef_7 κ y * matrixLinearMapRingHomDef_7 κ x := by
  change ∑ l, aux_sym_180 l _ = (∑ l, aux_sym_180 l x) * (∑ l, aux_sym_180 l y) - (∑ l, aux_sym_180 l y) * ∑ l, aux_sym_180 l x
  rw [Finset.sum_mul, Finset.mul_sum _ _ (∑ l, aux_sym_180 l y), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Fintype.sum_eq_single l fun j h => sub_eq_zero.2 (aux_lem_17468 h.symm x y),
    map_sub, map_mul, map_mul]
theorem exp_eq_of_matrix_lem_3 (x : Matrix ι ι ℂ) : exp (matrixLinearMapRingHomDef_7 κ x) = aux_sym_7793 κ (exp x) := by
  have : ∀ s : Finset κ, exp (∑ l ∈ s, aux_sym_180 l x) = aux_sym_358 fun l => if l ∈ s then exp x else 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, NormedSpace.exp_zero, Finset.notMem_empty, if_false]; exact aux_eq_lem_9635.symm
    | insert l s m i =>
      open scoped Matrix.Norms.Operator in
      rw [Finset.sum_insert m, Matrix.exp_add_of_commute _ _ (.sum_right _ _ _ fun j h => aux_lem_17468 (ne_of_mem_of_not_mem h m).symm x x), i,
        show exp (aux_sym_180 l x) = aux_sym_180 l (exp x) from (NormedSpace.map_exp (aux_sym_180 (ι := ι) l) (aux_sym_180 l).toLinearMap.continuous_of_finiteDimensional x).symm]
      exact (aux_lem_18931 _ _).trans (congrArg aux_sym_358 (funext fun j => by by_cases a : j = l <;> simp [a, m]))
  exact (this .univ).trans (congrArg aux_sym_358 (funext fun l => if_pos (Finset.mem_univ l)))
theorem prod_eq_lem_17 (a : κ → ι → ℂ) : (aux_sym_358 fun l => diagonal (a l)) = diagonal fun I => ∏ l, a l (I l) := by
  ext I J
  simp only [aux_sym_358, of_apply, diagonal_apply, Finset.prod_ite_zero, Finset.mem_univ, forall_true_left, funext_iff]
theorem prod_eq_of_complex_lem_29 (a : ι → ℂ) : aux_sym_7793 κ (P * diagonal a * P') = aux_sym_7793 κ P * diagonal (fun I => ∏ l, a (I l)) * aux_sym_7793 κ P' := by
  rw [eq_of_matrix_lem_526, eq_of_matrix_lem_526, ← prod_eq_lem_17 fun _ => a]; rfl
variable (u : P' * P = 1)
include u
theorem aux_eq_lem_6061 : aux_sym_7793 κ P' * aux_sym_7793 κ P = 1 := by rw [← eq_of_matrix_lem_526, u, aux_eq_lem_9635]
theorem sum_eq_lem_865 (a : ι → ℂ) : matrixLinearMapRingHomDef_7 κ (P * diagonal a * P') = aux_sym_7793 κ P * diagonal (fun I => ∑ l, a (I l)) * aux_sym_7793 κ P' := by
  rw [← mul_one (matrixLinearMapRingHomDef_7 κ _), ← aux_eq_lem_6061 (mul_eq_one_comm.1 u), ← mul_assoc, ← eq_of_matrix_lem_244 (x := diagonal a) (by rw [mul_assoc, u, mul_one])]
  congr 2
  refine (Finset.sum_congr rfl fun l _ => (congrArg aux_sym_358 (funext fun j => ?_)).trans (prod_eq_lem_17 (update 1 l a))).trans
    ((map_sum (diagonalAddMonoidHom _ ℂ) _ _).symm.trans (congrArg diagonal (funext fun I => ?_)))
  · by_cases h : j = l <;> simp [h]
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ => (Fintype.prod_eq_single l fun j h => by simp [h]).trans (by simp)
end

variable {D : AuxStruct54} {x : aux_sym_3583 D.n ℂ}
theorem trace_eq_lem_43 (a : aux_sym_8878 D.L x) : ((aux_sym_68 (ad D.L ℂ x)).rank : ℂ) = 2⁻¹ * (ad D.L ℂ x ^ 2).trace := by
  have u := (det_ne_zero_lem_7 (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => (M * (aux_sym_9261 D.L ℂ)⁻¹).trace) (aux_eq_lem_351 (L := D.L) x)
  simp only [mul_nonsing_inv_cancel_right _ _ u, neg_mul, trace_neg, trace_transpose, trace_mul_cycle (aux_sym_9261 D.L ℂ), nonsing_inv_mul _ u,
    one_mul, self_eq_neg] at this
  rw [← trace_eq_lem_60 (aux_eq_lem_1629 a), aux_sym_68, trace_smul, trace_add, this, add_zero, smul_eq_mul]

theorem rep : auxDef_380 := fun D μ a => by
  obtain ⟨G₀, S₀, f1, f2⟩ := aux_sym_111 (aux_eq_lem_1629 a)
  generalize hk : (aux_sym_68 (ad D.L ℂ μ)).rank = k at G₀ S₀ f1 f2
  obtain ⟨d, B, B', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_decl_33 (Submodule.span ℂ {w | ∃ x, ∃ G : Matrix (Fin k) (Fin D.n) ℂ, aux_sym_8668 (aux_sym_1028 D.L ℂ) μ x ∧
    G * ad D.L ℂ x = G ∧ w = aux_sym_4720 G})
  have st : ∀ g ∈ AuxNs2478 D.L, B * aux_sym_7793 (Fin k) g * B' * B = B * aux_sym_7793 (Fin k) g := fun g m => ext_iff_vecMul.2 fun w => by
    obtain ⟨-, ⟨g', m', e⟩, -⟩ := aux_sym_9570 m
    rw [Matrix.mul_assoc, ← vecMul_vecMul w, ← vecMul_vecMul w]
    refine aux_sym_5404 _ ((Submodule.mem_comap (f := (aux_sym_7793 (Fin k) g).vecMulLinear)).1 (Submodule.span_le.2 ?_ (aux_sym_6691 w)))
    rintro _ ⟨x, G, c, f, rfl⟩
    exact Submodule.subset_span ⟨_, G * g, c.trans ((aux_sym_9570 m').2.2 x (aux_sym_4780 c a).1), by
      rw [(aux_sym_9570 m').1.aux_eq_lem_13733 (mul_eq_one_comm.1 e), ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc G, e, Matrix.mul_one, f],
      eq_of_matrix_lem_807 G g⟩
  have sd : ∀ y, B * matrixLinearMapRingHomDef_7 (Fin k) (ad D.L ℂ y) * B' * B = B * matrixLinearMapRingHomDef_7 (Fin k) (ad D.L ℂ y) := fun y => by
    have := eq_zero_of_matrix_complex_lem_22 (G := B) (A := matrixLinearMapRingHomDef_7 (Fin k) (ad D.L ℂ y)) (B := B' * B - 1) fun t => by
      rw [← map_smul, exp_eq_of_matrix_lem_3, ← aux_sym_8511, Matrix.mul_sub, ← Matrix.mul_assoc, st _ (complex_exp_mem_lem_3 _), Matrix.mul_one, sub_self]
    rwa [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at this
  have cn : ∀ {M : aux_sym_5046 d ℂ} {M' : Matrix (Fin k → Fin D.n) (Fin k → Fin D.n) ℂ}, M * B = B * M' → M = B * M' * B' :=
    fun e => by rw [← e, Matrix.mul_assoc, aux_sym_8407, mul_one]
  obtain ⟨R, r⟩ : ∃ R : aux_sym_5046 d (AuxNs2111.aux_sym_7951 D.n ℂ), ∀ g, R.map (aux_sym_4538 · g) = B * aux_sym_7793 (Fin k) g * B' :=
    ⟨B.map (MvPolynomial.C (σ := Fin D.n × Fin D.n)) * aux_sym_7793 (Fin k) (of fun i j => .X (i, j) : aux_sym_5046 D.n (AuxNs2111.aux_sym_7951 D.n ℂ)) *
      B'.map (MvPolynomial.C (σ := Fin D.n × Fin D.n)), fun g => by
      refine (Matrix.map_mul (f := MvPolynomial.eval _)).trans ?_
      rw [Matrix.map_mul, aux_lem_14912]
      congr 3 <;> ext <;> simp⟩
  obtain ⟨aux_sym_2682, r'⟩ : ∃ aux_sym_2682 : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_5046 d ℂ, ∀ y, aux_sym_2682 y = B * matrixLinearMapRingHomDef_7 (Fin k) (ad D.L ℂ y) * B' :=
    ⟨⟨⟨fun y => B * matrixLinearMapRingHomDef_7 (Fin k) (ad D.L ℂ y) * B', fun y z => by rw [aux_sym_5935, map_add, Matrix.mul_add, Matrix.add_mul]⟩, fun c y => by
      simp only [aux_sym_8511, map_smul, Matrix.mul_smul, Matrix.smul_mul]; rfl⟩, fun _ => rfl⟩
  refine ⟨k, d, R, aux_sym_2682, fun g m h => ?_, fun y z => ?_, fun y => ?_, fun P P' b c q h u m e w => ?_, spec.2 ?_, fun y c t s => ?_⟩
  · simp only [r, ← Matrix.mul_assoc, st g m, eq_of_matrix_lem_526]
  · simp only [r', ← Matrix.mul_assoc, sd, aux_sym_1028, aux_eq_lem_5927, eq_of_matrix_lem_740, Matrix.mul_sub, Matrix.sub_mul]
  · rw [r, r', cn (exp_eq_of_matrix_lem_6 (sd y)), exp_eq_of_matrix_lem_3]
  · rw [r, r', cn (aeval_eq_of_poly_matrix_lem (st _ m) q), e, prod_eq_of_complex_lem_29, eq_of_complex_lem_220 (aux_eq_lem_6061 u), sum_eq_lem_865 u, funext w]
  · have g : G₀ * aux_sym_68 (ad D.L ℂ μ) = G₀ := by rw [← f2, ← Matrix.mul_assoc, f1, Matrix.one_mul]
    have e : G₀ * ad D.L ℂ μ = (1 : aux_sym_5046 k ℂ) * G₀ := by rw [Matrix.one_mul, ← g, Matrix.mul_assoc, aux_eq_lem_5803 a]
    have m := aux_sym_5404 (aux_sym_4720 G₀) (Submodule.subset_span ⟨μ, G₀, .refl, e.trans G₀.one_mul, rfl⟩)
    refine ⟨aux_sym_4720 G₀ ᵥ* B', fun z => ?_, ?_⟩
    · have := det_eq_of_matrix_lem_30 G₀ (fun _ => S₀) id
      rw [← m, ← vecMul_vecMul, z, zero_vecMul,    zero_vecMul, f1] at this
      exact zero_ne_one (this.trans det_one)
    rw [r', ← vecMul_vecMul, ← vecMul_vecMul,      vecMul_vecMul _ B', m, trace_eq_of_matrix_lem_3 e, smul_vecMul, trace_one, Fintype.card_fin]
  obtain ⟨w, aux_sym_6643, aux_sym_3055⟩ := spec.1 s
  obtain ⟨P, P', v, u, e, v1⟩ := matrix_complex_eq_zero_lem_17 c
  obtain ⟨I, i⟩ := ne_iff.1 (show w ᵥ* B ᵥ* aux_sym_7793 (Fin k) P ≠ 0 from fun z => aux_sym_6643 (by
    rw [← vecMul_one w, ← aux_sym_8407, ← Matrix.mul_one B, ← aux_eq_lem_6061 (mul_eq_one_comm.1 u), ← vecMul_vecMul, ← vecMul_vecMul, ← vecMul_vecMul, z,
      zero_vecMul, zero_vecMul]))
  have aux_sym_5336 := congrFun (congrArg (· ᵥ* B ᵥ* aux_sym_7793 (Fin k) P) aux_sym_3055) I
  have aux_sym_5270 : ∀ (z f : _ → ℂ), (z ᵥ* (aux_sym_7793 (Fin k) P * diagonal f * aux_sym_7793 (Fin k) P') ᵥ* aux_sym_7793 (Fin k) P) I = (z ᵥ* aux_sym_7793 (Fin k) P) I * f I := fun z f => by
    rw [vecMul_vecMul, mul_assoc, aux_eq_lem_6061 u, mul_one, ← vecMul_vecMul, vecMul_diagonal]
  beta_reduce at aux_sym_5336
  rw [vecMul_vecMul w, r', sd, e, sum_eq_lem_865 u, ← vecMul_vecMul w, aux_sym_5270, smul_vecMul, smul_vecMul, Pi.smul_apply, smul_eq_mul, mul_comm,
    mul_left_inj' i] at aux_sym_5336
  have aux_sym_5555 := (Finset.sum_eq_sum_iff_of_le (s := .univ) (f := fun l => v (I l)) (g := fun _ => 1) fun l _ => by have := v1 (I l); omega).1
    (Int.cast_injective (α := ℂ) (by simpa using aux_sym_5336))
  obtain ⟨_, ⟨x, G, c', f, rfl⟩, z⟩ := Set.not_subset.1 (mt (Submodule.span_le (p := LinearMap.ker
    (aux_sym_7793 (Fin k) (aux_sym_68 (ad D.L ℂ y))).vecMulLinear)).2 fun l => i (by
      have := aux_sym_5270 (w ᵥ* B) fun J => ∏ l, ((2 : ℂ)⁻¹ • ((fun i => (v i : ℂ)) ^ 2 + fun i => (v i : ℂ))) (J l)
      rw [← prod_eq_of_complex_lem_29, show P * _ * P' = aux_sym_68 (ad D.L ℂ y) from (map_smul (aux_sym_92 u) _ _).trans (by rw [map_add, map_pow, e]; rfl),
        show _ ᵥ* _ ᵥ* _ = 0 from l (aux_sym_6691 w), Finset.prod_eq_one fun l m => by norm_num [show v (I l) = 1 from aux_sym_5555 l m],
        mul_one, zero_vecMul] at this
      exact this.symm))
  obtain ⟨J, j⟩ := ne_iff.1 (mt (eq_of_matrix_lem_807 G _).trans z)
  obtain ⟨S, s⟩ := aux_sym_332 (A := aux_sym_68 (ad D.L ℂ x)) (B := aux_sym_68 (ad D.L ℂ y)) (by
    have := eq_of_matrix_complex_lem_237 (G.one_mul.trans f.symm)
    rw [aux_sym_68, one_pow, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, Matrix.one_mul] at this
    rw [Nat.cast_injective ((trace_eq_lem_43 c).trans (t ▸ (trace_eq_lem_43 a).symm)), hk, ← Fintype.card_fin k,
      ← rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 j.isUnit), this, Matrix.mul_assoc]
    generalize aux_sym_68 (ad D.L ℂ x) * aux_sym_68 (ad D.L ℂ y) = X
    rw [show (G * X).submatrix id J = G * (X * (1 : aux_sym_5046 D.n ℂ).submatrix id J) from Matrix.ext fun _ _ => by
      simp [Matrix.mul_apply, one_apply]]
    exact (rank_mul_le_right _ _).trans (rank_mul_le_left _ _))
  exact c'.trans (aux_sym_2786 (aux_sym_4780 c' a).1 c ((aux_sym_4780 c' a).2.trans t.symm) s)

open MvPolynomial in
theorem aux_sym_205 : auxDef_6581 := fun D d R x x' l h => trace_exp_eq_of_complex_lem fun j => by
  let Y : aux_sym_5046 d (MvPolynomial (Fin D.n) ℂ) := of fun a b => ∑ i, R (Pi.single i 1) a b • .X i
  have r : ∀ y a b, ∑ i, R (Pi.single i 1) a b * y i = R y a b := fun y a b => by
    rw [← congrArg (R · a b) (Finset.univ_sum_single y), map_sum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_one (y i), ← smul_eq_mul (y i), Pi.single_smul', map_smul]; simp [mul_comm]
  have e : ∀ y, (MvPolynomial.eval y).mapMatrix Y = R y := fun y => Matrix.ext fun a b => by simp [Y, r]
  obtain ⟨τ, β, s, Q, i, f⟩ := aux_decl_456 ℚ (Y ^ j).trace
  have t : ∀ y, (R y ^ j).trace = ∑ b ∈ s, β b * MvPolynomial.aeval y (Q b) := fun y => by
    rw [← e, ← map_pow, RingHom.mapMatrix_apply, ← AddMonoidHom.map_trace, f]
    simp [MvPolynomial.aeval_def]
  rw [t, t]
  refine Finset.sum_congr rfl fun b m => congrArg _ (h _ fun a => MvPolynomial.ext _ _ fun ν => ?_)
  let v := (ad D.L ℚ a).map MvPolynomial.C *ᵥ (MvPolynomial.X : _ → MvPolynomial _ ℚ)
  let δ := ∑ i, (v i).map (algebraMap ℚ ℂ) • pderiv (R := ℂ) i
  have k : ∀ p, δ p = ∑ i, (v i).map (algebraMap ℚ ℂ) * pderiv i p := fun p =>
    (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℂ) (A := MvPolynomial _ ℂ) (M := MvPolynomial _ ℂ)) _ _) p).trans (Finset.sum_apply _ _ _)
  have := trace_eq_zero_of_derivation_matrix_lem δ (Y := Y) (Z := (R fun i => a i).map MvPolynomial.C) (Matrix.ext fun p q => MvPolynomial.funext fun y => by
    refine .trans ?_ (congrFun₂ (show R (aux_sym_1028 D.L ℂ (fun i => a i) y) = (MvPolynomial.eval y).mapMatrix _ by
      rw [l, map_sub, map_mul, map_mul, e]; congr 2 <;> ext <;> simp) p q)
    rw [← r, map_apply, show Y p q = _ from of_apply _ _ _, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.map_smul, k, Fintype.sum_eq_single i fun _ h => by rw [pderiv_X_of_ne h.symm, mul_zero], pderiv_X_self, mul_one,
      MvPolynomial.smul_eval]
    exact congrArg _ (by simp [v, aux_sym_1028, mulVec, dotProduct, ad, Matrix.sum_apply])) j
  rw [f, map_sum] at this
  refine linearIndependent_iff'.1 i s (fun b => (∑ i, pderiv i (Q b) * v i).coeff ν) (.trans (Finset.sum_congr rfl fun b _ => ?_)
    ((MvPolynomial.coeff_sum s _ ν).symm.trans (congrArg (·.coeff ν) this))) b m
  rw [Derivation.map_smul, k, MvPolynomial.coeff_smul, Algebra.smul_def, mul_comm, ← MvPolynomial.coeff_map, map_sum]
  exact congrArg (fun P : MvPolynomial _ ℂ => β b * P.coeff ν) (Finset.sum_congr rfl fun i _ => by rw [map_mul, pderiv_map, mul_comm])

end aux_sym_6671.aux_sym_10769.K
