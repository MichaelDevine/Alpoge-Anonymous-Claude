import Proofs.NumberField.NumberFieldPadicMvpolyLe
import Proofs.Padic.PadicMatrixSubmodule10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.B
open Matrix NumberField Module L aux_sym_6929.AuxNs1318
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_10278 (aux_sym_9701)
open Filter Topology
variable {n l : ℕ} [Fact l.Prime]
theorem aux_decl_148 {f : ℕ → ℚ_[l]} {x : ℚ_[l]} (h : ∀ j, ‖x - f j‖ ≤ ‖(l : ℚ_[l])‖ ^ j) : Tendsto f atTop (𝓝 x) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => (norm_sub_rev _ _).trans_le (h j))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one))
theorem aux_decl_162 {T : ℕ → aux_sym_5046 n ℚ_[l]} {X} (h : ∀ j, aux_sym_8252 (‖(l : ℚ_[l])‖ ^ j) (X - T j)) : Tendsto T atTop (𝓝 X) :=
  tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => aux_decl_148 fun j => h j a b
theorem aux_sym_5861 {T : ℕ → aux_sym_5046 n ℚ_[l]} (h : ∀ i j, i ≤ j → aux_sym_8252 (‖(l : ℚ_[l])‖ ^ i) (T i - T j)) : ∃ W, ∀ i, aux_sym_8252 (‖(l : ℚ_[l])‖ ^ i) (W - T i) := by
  choose W t using fun a b => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (f := fun i => T i a b) _ 1 Padic.norm_p_lt_one
    fun i => by rw [dist_eq_norm, one_mul]; exact h i _ i.le_succ a b)
  exact ⟨W, fun i a b => le_of_tendsto ((t a b).sub_const _).norm (eventually_atTop.2 ⟨i, fun j e => (norm_sub_rev _ _).trans_le (h i j e a b)⟩)⟩
theorem aux_sym_7536 : primeDef_80 := fun D C k y R σ p v r₀ γ c E e x w 𝔱 δ₀ δ aux_sym_838 mk aux_sym_3262 l _ o => by
  have co := (Nat.coprime_primes Fact.out v.hp.1).2 o
  have lv : ∀ j, AuxNs34 p (3 * l ^ j) := fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
    ((Nat.coprime_primes Nat.prime_three v.hp.1).2 aux_sym_838.ne).mul_left (co.pow_left j)⟩
  have aux_sym_1545 : ∀ j, ‖((3 * l ^ j : ℕ) : ℚ_[l])‖ ≤ ‖(l : ℚ_[l])‖ ^ j := fun j => (norm_le_lem_221 (dvd_mul_left _ _)).trans_eq (by simp)
  let φ : aux_sym_5046 D.n ℤ →+* aux_sym_5046 D.n ℚ_[l] := (Rat.castHom _).mapMatrix.comp (Int.castRingHom ℚ).mapMatrix
  have bi : ∀ A, aux_sym_8736 (aux_sym_10744 l) 1 (φ A) := fun A i j => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
  have cg : ∀ M M', AuxNs34 p M → AuxNs34 p M' → M ∣ M' → aux_sym_8736 (aux_sym_10744 l) ‖(M : ℚ_[l])‖ (φ (w M).1 - φ (w M').1) := fun M M' a b d =>
    (aux_iff_lem_1224 a.1).1 ((aux_sym_3262.aux_sym_6375 M a).2 M' b d) l
  have c1 := fun i j (h : i ≤ j) => of_matrix_lem_337 (cg _ _ (lv i) (lv j) (mul_dvd_mul_left 3 (pow_dvd_pow l h))) (aux_sym_1545 i)
  obtain ⟨W, hW⟩ := aux_sym_5861 c1
  obtain ⟨W', hW'⟩ := aux_sym_5861 (T := fun j => φ (w (3 * l ^ j))⁻¹.1) fun i j h => by
    have := ((bi (w (3 * l ^ i))⁻¹.1).mul (of_matrix_lem_243 (c1 i j h)) one_pos.le (by positivity)).mul (bi (w (3 * l ^ j))⁻¹.1) (by positivity) one_pos.le
    rwa [one_mul, mul_one, neg_sub, mul_sub, sub_mul, mul_assoc, ← map_mul, ← map_mul φ _ (w _).1, Units.mul_inv, Units.inv_mul, map_one,
      mul_one, one_mul] at this
  have a := aux_decl_162 hW
  have g : Tendsto (fun j => φ (γ (3 * l ^ j))) atTop (𝓝 (R.ϱ l σ)) := aux_decl_162 fun j => of_matrix_lem_337 (v := aux_sym_10744 l) ((R.lim σ γ mk l).2 _ (lv j).1) (aux_sym_1545 j)
  have i : W * W' = 1 := tendsto_nhds_unique (a.mul (aux_decl_162 hW')) (tendsto_const_nhds.congr fun j => by rw [← map_mul, Units.mul_inv, map_one])
  have b : ∀ {W : aux_sym_5046 D.n ℚ_[l]} {A}, aux_sym_8252 (‖(l : ℚ_[l])‖ ^ 0) (W - φ A) → aux_sym_8252 1 W := fun {W A} h =>
    sub_add_cancel W (φ A) ▸ aux_sym_8736.add (v := aux_sym_10744 l) h (bi A)
  have q := fun j => aux_iff_lem_718.1 (mem_of_prime_lem_57 ((aux_iff_lem_611 three_pos dvd_rfl).1 ⟨_, (aux_sym_3262.aux_sym_6375 _ (lv j)).1, rfl⟩).1 l)
  have mv : ∀ {T : ℕ → aux_sym_5046 D.n ℚ_[l]} {X} (z : aux_sym_3583 D.n ℚ_[l]), Tendsto T atTop (𝓝 X) → Tendsto (fun j => T j *ᵥ z) atTop (𝓝 (X *ᵥ z)) :=
    fun z h => ((continuous_id.matrix_mulVec continuous_const).tendsto _).comp h
  refine ⟨W, fun M m => ?_, ⟨⟨.of_mul_eq_one _ i, fun z => tendsto_nhds_unique (a.mul_const _) (((((aux_sym_5248 D.L ℚ_[l]).continuous_of_finiteDimensional.tendsto
    _).comp (mv z a)).mul a).congr fun j => ((q j).1 z).symm)⟩, b (hW 0), inv_eq_right_inv i ▸ b (hW' 0)⟩, fun ω h => tendsto_nhds_unique
      (a.mul_const _) ((a.const_mul _).congr fun j => (q j).2 _ (aux_lem_21788 (Rat.castHom ℚ_[l]) h)), sub_eq_zero.1 (tendsto_nhds_unique
        ((a.mul_const _).sub ((g.pow _).mul a)) (aux_decl_162 fun j => ?_)), fun z h => aux_sym_6929.AuxNs6770.submodule_le_lem_33 (K := ℚ_[l]) (P := ((R.ϱ l σ).mulVecLin ∘ₗ
          W.mulVecLin).eqLocus W.mulVecLin) (fun z h => ?_) (Submodule.subset_span ⟨z, h, rfl⟩)⟩
  · have u := lv (M.factorization l)
    have u' : AuxNs34 p (3 * l ^ M.factorization l * M) := ⟨mul_pos u.1 m.1, m.2.1.mul_left _, u.2.2.mul_left m.2.2⟩
    have s : ‖(l : ℚ_[l])‖ ^ M.factorization l = ‖(M : ℚ_[l])‖ := by rw [aux_eq_lem_14612 m.1, Padic.norm_p, inv_pow]
    have := (aux_sym_8736.add (v := aux_sym_10744 l) (s ▸ hW _) (of_matrix_lem_337 (cg _ _ u u' (dvd_mul_right _ _)) ((aux_sym_1545 _).trans_eq s))).add
      (of_matrix_lem_243 (cg _ _ m u' (dvd_mul_left _ _)))
    rwa [sub_add_sub_cancel, neg_sub, sub_add_sub_cancel] at this
  · obtain ⟨s, A, h⟩ := aux_sym_3262.frob.2.2.2.2.2.2.2 _ (lv j)
    have := of_matrix_lem_243 (of_matrix_lem_337 (norm_of_prime_coprime_lem ⟨s, A, (congrArg _ (add_sub_cancel_right _ 1)).trans h⟩ co) (aux_sym_1545 j))
    rw [aux_eq_lem_4123, add_sub_cancel_right, ← RingHom.mapMatrix_apply, map_sub, map_mul, map_pow] at this
    rw [zero_sub, ← map_pow φ, ← map_mul φ]
    exact this
  · refine (mulVec_mulVec _ _ _).trans (sub_eq_zero.1 (tendsto_nhds_unique ((mv _ (g.mul a)).sub (mv _ a))
      (tendsto_pi_nhds.2 fun s => aux_decl_148 fun j => le_trans (le_of_eq ?_) ((aux_sym_6929.AuxNs6770.aux_sym_115 (aux_sym_3262.fix _ (lv j) z h s)).trans (aux_sym_1545 j)))))
    rw [Pi.zero_apply, zero_sub, norm_neg, ← map_mul, mulVec_mulVec]
    simp [φ, mulVec, dotProduct, aux_sym_6929.AuxNs6770.aux_sym_529]
end aux_sym_6671.aux_sym_3065.B
