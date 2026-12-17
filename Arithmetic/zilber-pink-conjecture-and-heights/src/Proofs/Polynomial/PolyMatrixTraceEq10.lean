import Proofs.Matrix.MatrixTraceSubmoduleEq20
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.aux_sym_5183.S
open Matrix Complex aux_sym_6671.L aux_sym_6671.LT.M
open W (aux_sym_816 aux_sym_1372 auxDef_2239 aux_sym_11009)
open aux_sym_10278 (aux_sym_9701 aux_sym_4416 AuxNs4985)
open LT.A (aux_sym_5908 aux_sym_360)
open Top.U (aux_sym_10744 aux_sym_3042)
variable {D : AuxStruct54} {J : aux_sym_3583 D.n ℝ} {E : aux_sym_6424} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : aux_sym_5908 → ι → ℤ}
  {𝔪 : Submodule ℂ (aux_sym_9930 ι)} {ρ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → aux_sym_5046 m ℚ} {ψ a : aux_sym_5046 m ℚ}
  {z : aux_sym_5046 m ℝ} {n : aux_sym_5908 → ℤ} {K : AuxStruct41 E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : aux_sym_5908 → aux_sym_9930 ι} {c : aux_sym_5046 m ℂ}

open NormedSpace in
theorem exp_eq_lem_24 {k : ℕ} {L : MatrixSumStruct k} {J y : aux_sym_3583 k ℝ} {t : aux_sym_5046 k ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L) (hy : y ∈ aux_sym_94 L J) (b : aux_sym_10576 L t) (s : t * t = 1)
    (u : t *ᵥ J = J) (v : t *ᵥ y = y) : ∃ Y, t *ᵥ Y = Y ∧ y = exp (ad L ℝ Y) *ᵥ J := by
  obtain ⟨Y, p, -, rfl⟩ := (aux_lem_25823 _ L J aux_sym_5952).2.2.2.2.2.1 y hy
  replace p : aux_sym_6671.L.aux_sym_8204 L J Y := by
    replace p : (1 + ad L ℝ J ^ 2) *ᵥ Y = 0 := p
    rw [aux_sym_6671.L.aux_sym_8204, aux_sym_2332, add_mulVec, smul_mulVec, eq_neg_of_add_eq_zero_right ((add_mulVec _ _ _).symm.trans p), one_mulVec]
    module
  obtain ⟨c⟩ := aux_nonempty_lem_25 (aux_lem_13689 aux_sym_5952) (p.sym aux_sym_5952)
  have k : ∀ x, t *ᵥ x = x → Commute t (aux_sym_2332 L x) := fun x e => by
    have := b.aux_sym_2332 s (y := x)
    rw [e] at this
    exact ((congrArg (· * t) this).trans (by rw [mul_assoc, s, mul_one])).symm
  have q := (k _ u).mul_right (k _ v)
  rw [p.aux_sym_273 aux_sym_5952 rfl, (aux_eq_lem_10596 c).2, ← map_mul] at q
  have i : Set.InjOn (Real.exp ∘ Neg.neg * Real.exp ∘ Neg.neg) c.s := fun x _ y _ e =>
    neg_injective (Real.exp_injective ((mul_self_inj (Real.exp_pos _).le (Real.exp_pos _).le).1 e))
  have w : Commute t (ad L ℝ Y) := by
    rw [← c.id, c.ext id (Polynomial.aeval _ (Lagrange.interpolate c.s _ id)) fun x m => by
      rw [Polynomial.aeval_fn_apply, Polynomial.coe_aeval_eq_eval, Lagrange.eval_interpolate_at_node _ i m],
      ← Polynomial.aeval_algHom_apply]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute (Polynomial.aeval_mem_adjoin_singleton ℝ _) q
  exact ⟨Y, aux_injective_lem_139 aux_sym_5952 (by rw [b.aux_eq_lem_13733 s, w.eq, mul_assoc, s, mul_one]), rfl⟩
theorem aux_eq_lem_6662 (R : aux_sym_3135 D J E h ν 𝔪 ρ) {U t} (A : aux_sym_7833 ρ (aux_sym_5955 U) t) : t * t = 1 := ext_iff_mulVec.2 fun x => eq_of_complex_lem_1086 R (by
  rw [← mulVec_mulVec, ← complex_eq_of_matrix_lem_29, ← complex_eq_of_matrix_lem_29, one_mulVec, ← mul_one (ρ _), ← eq_of_finset_lem_432 U, ← mul_assoc, A, mul_assoc, A, ← mul_assoc, eq_of_finset_lem_432,
    one_mul])
theorem aux_eq_lem_3288 {U t x} (A : aux_sym_7833 ρ (aux_sym_5955 U) t) (e : aux_sym_9701 t *ᵥ x = x) (σ : aux_sym_5908) : ρ (σ ∘ x) * aux_decl_188 U = aux_decl_188 U * ρ (σ ∘ x) :=
  aux_iff_lem_1863.1 (by rw [← A, ← eq_of_matrix_lem_363, e])
open NormedSpace in
theorem aux_sym_893 : traceSumDef := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M h_step_6904 U t e N N' lv A iso aux_sym_8307 r cp aux_sym_8248 tr => by
  obtain ⟨K, γ, α, δ, k⟩ := aux_decl_203 M
  have R := M.aux_sym_8374.1
  have q := of_finset_lem_180 r
  have s := aux_eq_lem_6662 R A
  obtain ⟨e1, e2, aux_sym_7858⟩ := k.eq_of_finset_lem_395 r
  have fx : ∀ x, aux_sym_9701 t *ᵥ x = x → aux_sym_4416 ϱ x * aux_sym_9701 e = aux_sym_9701 e * aux_sym_4416 ϱ x := fun x u => k.f.ext ((k.aux_sym_4062 x).mul q) (q.mul (k.aux_sym_4062 x)) fun σ => by
    simpa only [map_mul, eq_of_finset_lem_373] using! congrArg (aux_decl_170 σ) (aux_eq_lem_3288 A u σ.symm)
  refine ⟨⟨e1, e2, aux_sym_7858, fun x => ⟨fun u => aux_lem_16628 ?_, fun u => eq_of_complex_lem_1086 R ?_⟩⟩, fun c u v => aux_lem_16628 ?_, fun y hy ty => ?_⟩
  · rw [aux_eq_lem_11993, aux_eq_lem_11993, complex_sum_eq_lem_19, fx _ (by rw [complex_eq_of_matrix_lem_29, u])]
  · have : ρ (aux_sym_10744 ℂ x) * aux_decl_188 U = aux_decl_188 U * ρ (aux_sym_10744 ℂ x) :=
      k.f.inj ((k.aux_sym_4062 (aux_sym_10744 ℂ x)).mul q) (q.mul (k.aux_sym_4062 (aux_sym_10744 ℂ x))) (by rw [← complex_sum_eq_lem_19, ← aux_eq_lem_11993, u, aux_eq_lem_11993]) (.refl ℂ)
    rw [← complex_eq_of_matrix_lem_29, ← mul_one (ρ _), ← eq_of_finset_lem_432 U, ← mul_assoc, A, ← aux_iff_lem_1863.2 this, mul_assoc, eq_of_finset_lem_432, mul_one]
  · obtain ⟨X, w⟩ := k.aux_sym_8218 (c := aux_sym_9701 c) (by rw [← aux_eq_lem_11993, u, aux_eq_lem_11993])
    have w' := Q.aux_sym_138 (w (.refl ℂ))
    rw [aux_eq_lem_11993, aux_eq_lem_11993]
    refine k.f.ext (w'.mul q) (q.mul w') fun σ => ?_
    rw [← eq_of_finset_lem_373 σ U, aux_eq_lem_2437, ← map_mul, ← map_mul]
    refine congrArg _ (cp _ fun Y y b => smul_right_injective _ (two_ne_zero' ℂ) ?_)
    obtain ⟨x, rfl, -⟩ := R.lift Y y
    have g : (2 : ℂ) • ρ x = ∑ l, x l • ρ (aux_sym_10744 ℂ ((1 + t) *ᵥ Pi.single l 1)) := by
      simp only [← complex_eq_of_matrix_lem_29, complex_eq_lem_153]
      refine Eq.trans ?_ (sum_eq_lem_186 (ρ ∘ₗ (aux_sym_9701 (1 + t)).mulVecLin) x)
      rw [LinearMap.comp_apply, mulVecLin_apply, aux_eq_lem_9344, show aux_sym_9701 (1 : aux_sym_5046 D.n ℚ) = 1 from Top.U.aux_eq_lem_9661, add_mulVec, one_mulVec,
        map_add, ← mul_one (ρ (_ *ᵥ x)), ← eq_of_finset_lem_432 U, ← mul_assoc, A, ← aux_iff_lem_1863.2 b, mul_assoc, eq_of_finset_lem_432, mul_one, two_smul]
    simp only [← mul_smul_comm _ (X _), ← smul_mul_assoc _ (ρ x), g, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    have y := k.aux_sym_4062 (aux_sym_10744 ℂ ((1 + t) *ᵥ Pi.single l 1))
    exact congrArg _ (k.f.inj (w.mul y) (y.mul w) (by
      rw [← complex_sum_eq_lem_19, ← aux_eq_lem_11993, v _ (by rw [mulVec_mulVec, mul_add, s, mul_one, add_comm]), aux_eq_lem_11993]) (.refl ℂ) :)
  have aux_sym_5952 : J ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ R.mem.1
  have ht : aux_sym_10576 D.L (aux_sym_1372 t) := Top.U.aux_sym_10518.aux_decl_221 ℝ iso.2.2.1
  obtain ⟨Y, aux_sym_4655, rfl⟩ := exp_eq_lem_24 aux_sym_5952 ((connectedComponentIn_eq R.mem.1).le hy) ht
    ((Top.U.eq_of_matrix_lem_643 t t).symm.trans (s ▸ Top.U.aux_eq_lem_9661)) aux_sym_8307 ty
  obtain ⟨φ, hφ⟩ : ∃ φ : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_5046 m ℝ, ∀ x, ∑ l, x l • aux_sym_1372 (ϱ l) = φ x :=
    ⟨Fintype.linearCombination ℝ fun l => aux_sym_1372 (ϱ l), fun _ => rfl⟩
  have p : ∀ x, aux_sym_267 (φ x) = aux_sym_4416 ϱ (aux_sym_135 x) := fun x => by rw [← hφ, sum_lem_71]
  have aux_sym_7073 : ∀ x, aux_sym_816 t x = x → φ x * aux_sym_1372 e = aux_sym_1372 e * φ x := fun x u => aux_lem_7522 (by
    rw [map_mul, map_mul, p, aux_eq_lem_13068, fx _ (by rw [← aux_eq_lem_7715, u])])
  have g1 := exp_eq_of_matrix_linear_map_lem φ (A := ad D.L ℝ Y) (δ := φ Y) fun x => aux_lem_7522 (by
    rw [map_sub, map_mul, map_mul, p, p, p, eq_of_matrix_lem_759, ← complex_eq_lem_106, k.aux_decl_27])
  have g2 := exp_eq_of_matrix_lem_4 (aux_sym_7073 Y aux_sym_4655).symm
  obtain ⟨w, aux_sym_6386⟩ := k.aux_sym_6386
  have aux_sym_8244 := exp_eq_of_matrix_lem_4 (aux_lem_7522 (by rw [map_mul, map_mul, p, k.aux_sym_43 aux_sym_6386 (k.aux_sym_4062 _)]) : z * φ Y = φ Y * z)
  have aux_sym_10718 := exp_eq_of_matrix_lem_4 (aux_lem_7522 (by rw [map_mul, map_mul, aux_lem_8939, map_neg, p, aux_eq_lem_13068, transpose_neg, neg_mul,
    eq_neg_of_add_eq_zero_right (k.aux_sym_3752 _)]) : aux_sym_1372 ψ * φ Y = (-φ Y)ᵀ * aux_sym_1372 ψ)
  have aux_sym_1654 := exp_eq_lem_88 (φ Y)
  have aux_sym_4651 := exp_eq_of_matrix_lem_4 ((ht Y).trans (by rw [aux_sym_4655]))
  have aux_sym_421 := exp_eq_lem_88 (ad D.L ℝ Y)
  have aux_sym_9160 := exp_lem_16 (L := D.L) Y
  rw [exp_transpose] at aux_sym_10718
  generalize exp (φ Y) = g, exp (-φ Y) = g', exp (ad D.L ℝ Y) = G, exp (-ad D.L ℝ Y) = G' at g1 g2 aux_sym_8244 aux_sym_10718 aux_sym_1654 aux_sym_4651 aux_sym_421 aux_sym_9160
  have aux_sym_712 := mul_eq_one_comm.1 aux_sym_1654
  replace g1 : ∀ x, φ (G *ᵥ x) = g * φ x * g' := fun x => by
    linear_combination (norm := noncomm_ring) g * g1 x * g' - aux_sym_1654 * φ (G *ᵥ x) * g * g' - φ (G *ᵥ x) * aux_sym_1654
  have ge : aux_sym_1372 e * g' = g' * aux_sym_1372 e := by linear_combination (norm := noncomm_ring) g' * aux_sym_1372 e * aux_sym_1654 - aux_sym_712 * aux_sym_1372 e * g' - g' * g2 * g'
  have j : aux_sym_4731 ϱ z (G *ᵥ J) = g * aux_sym_4731 ϱ z J * g' := by
    rw [aux_sym_4731, aux_sym_4731, hφ, hφ, g1, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← aux_sym_8244, mul_assoc z, aux_sym_1654, mul_one]
  have sq : ∀ Z, (g * Z * g') ^ 2 * aux_sym_1372 e = g * (Z ^ 2 * aux_sym_1372 e) * g' := fun Z => by
    linear_combination (norm := noncomm_ring) g * Z * aux_sym_712 * Z * g' * aux_sym_1372 e - g * Z * Z * ge
  refine ⟨⟨?_, fun v u v0 => ?_⟩, fun v ⟨x, hx⟩ u => ?_⟩
  · rw [j, sq, show aux_sym_4731 ϱ z J ^ 2 * aux_sym_1372 e = -aux_sym_1372 e from aux_lem_7522 (by
      rw [map_mul, map_neg, pow_two, map_mul, aux_eq_lem_13068]
      refine k.f.ext ((k.aux_sym_9685.mul k.aux_sym_9685).mul q) q.aux_sym_191 fun σ => ?_
      simp only [aux_sym_92, aux_decl_188, ← diagonal_smul, diagonal_mul_diagonal, diagonal_neg]
      congr; funext l
      split_ifs with d
      · rcases aux_sym_8248 σ l d with b | b <;> simp [b] <;> linear_combination I_mul_I
      · simp), mul_neg, neg_mul, ← g2, mul_assoc, aux_sym_1654, mul_one]
  · rw [j, ← mul_assoc, ← mul_assoc, aux_sym_10718, mul_assoc, mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mul_assoc,
      ← mulVec_mulVec]
    have b := aux_eq_lem_6940 (K := K) (Y := fun σ => diagonal fun p => σ (δ * h p)) k.aux_sym_9685 .aux_sym_62
    simp only [transpose_one, one_mul, aux_sym_92, ← diagonal_smul, diagonal_mul_diagonal, ← k.aux_sym_6886, ← aux_eq_lem_13068, ← map_mul aux_sym_267] at b
    refine k.f.lt_of_matrix_ring_hom_lem b (fun d => v0 (by rw [← one_mulVec v, ← aux_sym_1654, ← mulVec_mulVec, d, mulVec_zero])) fun σ l d => ?_
    rw [← u, mulVec_mulVec, ← ge, ← mulVec_mulVec, show ofReal ∘ (aux_sym_1372 e *ᵥ g' *ᵥ v) = _ from eq_of_matrix_lem_759 _ _, mulVec_mulVec,
      show (aux_sym_1372 e).map ofReal = _ from aux_eq_lem_13068 e, q, ← mulVec_mulVec, aux_decl_188, mulVec_diagonal] at d
    have := k.sg σ l
    generalize σ (δ * h l) = x at this ⊢
    rcases aux_sym_8248 σ l (by_contra fun o => d (by simp [o])) with b | b
    · rw [b, Even.neg_one_zpow ⟨_, rfl⟩] at this
      simpa [b] using this
    · rw [b, Odd.neg_one_zpow ⟨n σ, by ring⟩] at this
      simpa [b, mul_add, show (1 - 2 : ℝ) = -1 by norm_num] using this
  obtain ⟨v, rfl, v1, v2⟩ : ∃ v₀, G *ᵥ v₀ = v ∧ aux_sym_816 t v₀ = v₀ ∧ ad D.L ℝ J *ᵥ ad D.L ℝ J *ᵥ v₀ = -v₀ := by
    have i := mul_eq_one_comm.1 aux_sym_421
    have b : G *ᵥ ad D.L ℝ J *ᵥ G' *ᵥ x = v := by rw [aux_sym_9160.aux_sym_1028, mulVec_mulVec x G, aux_sym_421, one_mulVec]; exact hx
    refine ⟨_, b, ?_, by rw [mulVec_mulVec (G' *ᵥ x), mulVec_mulVec (G' *ᵥ x), ← pow_three, aux_sym_5952.1, neg_mulVec]⟩
    generalize ad D.L ℝ J *ᵥ G' *ᵥ x = v₀ at b
    have := congrArg (G' *ᵥ ·) (show aux_sym_1372 t *ᵥ v = v from u)
    rwa [← b, mulVec_mulVec v₀ (aux_sym_1372 t), aux_sym_4651, ← mulVec_mulVec, mulVec_mulVec _ G', mulVec_mulVec _ G', i, one_mulVec,
      one_mulVec] at this
  rw [hφ, g1, sq, trace_mul_cycle, aux_sym_712, one_mul, show (g * φ v * g') ^ 2 = g * φ v ^ 2 * g' by
    linear_combination (norm := noncomm_ring) g * φ v * aux_sym_712 * φ v * g', trace_mul_cycle, aux_sym_712, one_mul]
  refine ofReal_injective ?_
  rw [ofReal_mul, ofReal_mul, ← trace_eq_lem_46, ← trace_eq_lem_46, pow_two, map_mul, map_mul, p, aux_eq_lem_13068, k.f.trace (((k.aux_sym_4062 _).mul (k.aux_sym_4062 _)).mul q),
    k.f.trace ((k.aux_sym_4062 _).mul (k.aux_sym_4062 _)), Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  generalize K.s l = σ
  have := congrArg σ (tr _ (lv.aux_sym_5807 σ _ (R.ran (σ.symm ∘ aux_sym_135 v)) (fun p q d => ?_) (aux_eq_lem_3288 A (by rw [← aux_eq_lem_7715, v1]) _).symm))
  · simpa only [map_mul, map_natCast, ← trace_eq_lem_85, eq_of_finset_lem_373] using! this
  have b := congrArg (fun x => ρ (σ.symm ∘ aux_sym_135 x) p q) v2
  rw [show σ.symm ∘ aux_sym_135 (-v) = -(σ.symm ∘ aux_sym_135 v) from funext fun _ => by simp [aux_sym_135]] at b
  simp only [eq_of_matrix_lem_759, ← complex_eq_lem_106, complex_eq_lem_65, R.aux_sym_4448, aux_sym_92, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, smul_eq_mul, map_neg,
    Matrix.neg_apply] at b
  have i : σ.symm I * σ.symm I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  exact Int.cast_injective (α := ℂ) (mul_left_cancel₀ d (by
    push_cast; linear_combination ρ (σ.symm ∘ aux_sym_135 v) p q * (ν σ q - ν σ p) ^ 2 * i - b))
end aux_sym_6671.aux_sym_5183.S
