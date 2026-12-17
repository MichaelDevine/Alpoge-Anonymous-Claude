module

public import Proofs.Measure.MeasureGaloisNumberField138
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Measure.MeasureGaloisNumberFieldLe295
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureGaloisNumberFieldEq60

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs5298

theorem aux_eq_lem_13940 {K s : ℕ} {ψ : ℕ → ℕ} {η β₀ t : ℝ} (hη : 0 < η)
    (hs : (s : ℝ) * η + β₀ ≤ K * η) (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) :
    aux_sym_7892 η (fun j => (ψ j : ℝ)) s (((K : ℝ) - t) * η) = (auxDef_8130 K s ψ (⌈t⌉ - 1) : ℝ) := by
  have aux_sym_6640 : ((⌈t⌉ - 1 : ℤ) : ℝ) < t := by
    have := Int.ceil_lt_add_one t
    push_cast
    linarith
  have aux_sym_969 : t ≤ ((⌈t⌉ - 1 : ℤ) : ℝ) + 1 := by
    have := Int.le_ceil t
    push_cast
    linarith
  set k : ℤ := ⌈t⌉ - 1 with hk
  have h_step_21392 : (((K : ℝ) - t) * η - s * η) / η = (K : ℝ) - t - s := by
    rw [← sub_mul, mul_div_cancel_right₀ _ hη.ne']
  unfold aux_sym_7892 auxDef_8130
  split_ifs with h1 h2 h2
  · rw [h_step_21392]
    have hm0 : 0 ≤ (K : ℤ) - 1 - s - k := by omega
    have h_step_53201 : ((((K : ℤ) - 1 - s - k).toNat : ℕ) : ℝ) = (K : ℝ) - 1 - s - k := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hm0]
      push_cast
      ring
    have hfl : ⌊(K : ℝ) - t - s⌋₊ = ((K : ℤ) - 1 - s - k).toNat := by
      have h_step_55619 : (0 : ℝ) ≤ (K : ℝ) - 1 - s - k := by
        have := (Int.cast_le (R := ℝ)).mpr hm0
        push_cast at this
        linarith
      rw [Nat.floor_eq_iff (by linarith)]
      rw [h_step_53201]
      constructor <;> linarith
    rw [hfl]
  · have aux_sym_1270 : t ≤ (K : ℝ) - s := by
      have := (mul_le_mul_iff_of_pos_right hη).mp (by linarith [h1] : (s : ℝ) * η ≤ ((K : ℝ) - t) * η)
      linarith
    have h_step_53081 : (k : ℝ) < (K : ℝ) - s := by linarith
    have h_step_42868 : k < (K : ℤ) - s := by exact_mod_cast h_step_53081
    have h_step_39720 : k < 0 := by omega
    have h_step_25013 : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have hpos : 0 ≤ (K : ℝ) - t - s := by linarith
    have hψ : ψ ⌊(((K : ℝ) - t) * η - s * η) / η⌋₊ = 0 := by
      apply hz
      rw [h_step_21392]
      have hlt := Nat.lt_floor_add_one ((K : ℝ) - t - s)
      have : ((K : ℝ) - s) * η < ((⌊(K : ℝ) - t - s⌋₊ : ℝ) + 1) * η :=
        (mul_lt_mul_iff_of_pos_right hη).mpr (by linarith)
      nlinarith
    simp [hψ]
  · exfalso
    apply h1
    have h_step_42868 : k + 1 ≤ (K : ℤ) - s := by omega
    have h_step_53081 : (k : ℝ) + 1 ≤ (K : ℝ) - s := by exact_mod_cast h_step_42868
    nlinarith
  · simp

theorem eq_of_log_lem {K s : ℕ} {ψ : ℕ → ℕ} {h η x β₀ : ℝ} (hh : 0 < h) (hx : 0 < x) (hη : 0 < η)
    (hK : (K : ℝ) * η = Real.log x) (hs : (s : ℝ) * η + β₀ ≤ Real.log x)
    (hz : ∀ j : ℕ, β₀ < ((j : ℝ) + 1) * η → ψ j = 0) :
    aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (auxDef_8130 K s ψ)) h η = aux_sym_2208 (h * x) (aux_sym_7892 η (fun j => (ψ j : ℝ)) s) := by
  funext j μ
  unfold aux_sym_2427.aux_sym_3831 aux_sym_2208 aux_sym_2427.aux_decl_583
  by_cases hμ : 0 < μ
  · have hu : Real.log (h * x / μ) = ((K : ℝ) - Real.log (μ / h) / η) * η := by
      have e : h * x / μ = x / (μ / h) := by field_simp
      rw [e, Real.log_div hx.ne' (div_pos hμ hh).ne', sub_mul, hK, div_mul_cancel₀ _ hη.ne']
    rw [hu, aux_eq_lem_13940 hη (by rw [hK]; exact hs) hz]
    simp only [hμ, true_and, if_true, Nat.cast_lt]
  · simp [hμ]

theorem eq_of_alg_hom_nnreal_lem_8 {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {q : ℕ} [NeZero q]
    {a b : (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (e : a = b) (J : w.AuxNs3532 sc q a) (X : aux_sym_1797 → aux_sym_8728 w.D q) :
    w.aux_sym_8035 (e ▸ J : w.AuxNs3532 sc q b) X = w.aux_sym_8035 J X := by
  subst e
  rfl

theorem aux_lem_25377 {N D : Type} [Fintype N] [DecidableEq N] [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q]
    (X : N → aux_sym_1797 → aux_sym_8728 D q) (hX : AuxNs2909 fun o ν => X ν o) (ν : N) : AuxNs2909 (X ν) := by
  have h₁ := aux_sym_10207.AuxNs207.aux_lem_24513
    (aux_sym_10207.AuxNs207.aux_lem_18682 (Equiv.piSplitAt ν (fun _ => aux_sym_8728 D q))) _ hX
  exact aux_sym_10207.AuxNs207.aux_lem_24513 aux_sym_10207.AuxNs207.aux_lem_22755 _ h₁

theorem aux_le_lem_7783 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    haveI := AuxStruct101.fld_337
    ∀ X : Fin AuxStruct101.N → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q, AuxNs2909 (fun o ν => X ν o) → ∀ ν : Fin AuxStruct101.N,
      dist (AuxStruct101.w.aux_sym_8035 (AuxStruct101.J ν) (X ν)) (R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S (.inl ν))) AuxStruct101.q (X ν)) ≤
        R.sc'.e * R.sc'.T ^ 2 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hF h_step_22687 hc aux_sym_10075 aux_sym_1105 c B
  refine ⟨max x₁ 3, fun AuxStruct101 R hx => ?_⟩
  haveI := AuxStruct101.fld_337
  intro X hX ν
  obtain ⟨-, -, -, h_step_32598, h_step_12497, -⟩ := hx₁ AuxStruct101 R (le_trans (le_max_left _ _) hx)
  have hx3 : 3 ≤ AuxStruct101.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < AuxStruct101.x := by linarith
  have h_step_49552 := AuxStruct101.sc.aux_sym_5686
  have hc1 : 1 ≤ c := le_trans R.fld_471 R.fld_2797
  have h_step_13241 : 1 ≤ AuxStruct101.sc.T ^ c := one_le_pow₀ (by linarith)
  have h_step_23650 : 1 ≤ AuxStruct101.h := le_trans h_step_13241 AuxStruct101.aux_sym_4392.fld_2143
  have hη : 0 < AuxStruct101.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) AuxStruct101.fld_2507
  have h_step_3006 : (fun τ' => aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 (auxDef_8130 AuxStruct101.K (AuxStruct101.start ν) (AuxStruct101.ψ ν τ'))) AuxStruct101.h AuxStruct101.η) =
      algHomDef_93 AuxStruct101.a₀ (R.S (.inl ν)) := by
    funext τ
    exact eq_of_log_lem (by linarith) hx0 hη AuxStruct101.aux_sym_8422 (AuxStruct101.aux_sym_10469 ν) (fun j hj => AuxStruct101.ψ_zero ν τ j hj)
  have aux_sym_5417 : 1 ≤ Real.log AuxStruct101.x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hm : AuxStruct101.sc.n ≤ AuxStruct101.aux_sym_3042 := by
    rw [AuxStruct101.aux_sym_4392.n_eq]
    unfold aux_sym_2318.aux_sym_3042
    exact Nat.ceil_mono (le_mul_of_one_le_right hx0.le (one_le_pow₀ aux_sym_5417))
  have hd : (Fintype.card AuxStruct101.w.D : ℝ) ≤ AuxStruct101.sc.τ * R.sc'.lo := by
    rw [R.fld_2492]
    have hD := AuxStruct101.w.card_le_lem_138
    have hD1 : (1 : ℝ) ≤ Fintype.card AuxStruct101.w.D := by exact_mod_cast AuxStruct101.w.card_lem_2
    have aux_sym_10160 : AuxStruct101.w.aux_sym_9065 ≤ AuxStruct101.w.aux_sym_9065 ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    have h_step_13788 := Real.log_le_sub_one_of_pos hx0
    have h_step_14262 : AuxStruct101.x ≤ AuxStruct101.sc.T :=
      le_trans (le_self_pow₀ (by linarith) (by omega)) AuxStruct101.aux_sym_4392.aux_sym_5686
    have h_step_36435 : 1 ≤ AuxStruct101.h * AuxStruct101.sc.T := by nlinarith
    have hlo : AuxStruct101.h * AuxStruct101.sc.T ≤ AuxStruct101.sc.lo :=
      le_trans (le_self_pow₀ h_step_36435 (by omega)) AuxStruct101.aux_sym_4392.aux_sym_4805
    have hτ := AuxStruct101.aux_sym_4392.fld_1323
    have aux_sym_8200 : 100 * AuxStruct101.sc.T ^ 2 ≤ AuxStruct101.sc.τ * AuxStruct101.sc.lo := by
      have e : 100 * AuxStruct101.sc.T ^ 2 = 100 * AuxStruct101.sc.T * AuxStruct101.h⁻¹ * (AuxStruct101.h * AuxStruct101.sc.T) := by
        field_simp
      rw [e]
      exact mul_le_mul hτ hlo (by linarith) AuxStruct101.sc.aux_sym_3445.le
    nlinarith [AuxStruct101.aux_sym_4392.aux_sym_5715]
  have key := aux_sym_10207.AuxNs205.dist_le_of_card_lem R.ℛ (aux_sym_7801 := AuxStruct101.sc) R.fld_1394.symm R.fld_2492.symm R.Y'_eq.symm hm R.aux_sym_2272 hd
    (h_step_3006 ▸ AuxStruct101.J ν : AuxStruct101.w.AuxNs3532 AuxStruct101.sc AuxStruct101.q (algHomDef_93 AuxStruct101.a₀ (R.S (.inl ν)))) (by have := R.fld_1098; omega)
    (h_step_32598 (.inl ν)) h_step_12497 (aux_lem_25377 X hX ν)
  rwa [eq_of_alg_hom_nnreal_lem_8] at key

end AuxNs5298

end aux_sym_10207
