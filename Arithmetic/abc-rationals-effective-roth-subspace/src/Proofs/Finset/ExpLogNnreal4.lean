import Proofs.Finset.NnrealFinsetCardLe16
import Proofs.Metric.DistExpLog3
import Proofs.Measure.MeasurableMeasureSubgroup

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788)

variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem aux_sym_5486 {β : Type} [Fintype β] {V : β → auxDef_3536} {w : β → ℝ}
    {I : Finset aux_sym_247} (h : measureFinsetDef V w I) : measureDef_6 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, eq_zero_of_measure_lem_2])⟩

private theorem AuxNs3387.AuxNs6394.aux_le_lem_5667 (hK : K.AuxNs6394) :
    K.aux_sym_6269 + K.level.fld_2324 ≤ K.auxDef_12364 := by
  have h1 := hK.aux_sym_2227.2.2.1
  have h2 := hK.aux_le_lem_4366 hK.aux_lt_lem_956.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.aux_lt_lem_956.le (hK.aux_lt_lem_170 60).le
  unfold AuxNs3387.auxDef_12364
  linarith

theorem AuxNs3387.AuxNs1447.aux_nonempty_lem_92 (h : K.AuxNs1447)
    (hs : NnrealCardStruct K dep τ) : Nonempty (aux_sym_4113 K dep τ) := by
  have hN := h.aux_sym_3841
  obtain ⟨h_step_27968, I₁, -, h_step_5869⟩ := aux_lem_26734 (∅ : Finset aux_sym_247) (auxDef_10393 K dep ∘ Sum.inl)
  obtain ⟨h_step_39115, I₂, hdisj, h_step_45425⟩ := aux_lem_26734 I₁ (auxDef_10393 K dep ∘ Sum.inr)
  have h_step_8158 := aux_lem_21710 h_step_27968 (auxDef_10393 K dep ∘ Sum.inl) 0 0 h_step_39115
      (fun _ _ => 0)
    (auxDef_10393 K dep ∘ Sum.inr) (fun _ => 0) I₁ I₂ h_step_45425 hdisj (by intro b x y h; rfl) h_step_5869.1
    (aux_sym_5486 h_step_5869) (fun _ => le_rfl) (by simp [aux_sym_297])
  have h_step_36678 : measureDef_6 (Sum.elim h_step_27968 h_step_39115) (auxDef_10393 K dep) 0 := by
    convert h_step_8158 using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have h_step_2228 := aux_lem_13364 _ _ _ h_step_36678 ⟨_, aux_injective_lem_316 hs⟩
  obtain ⟨y₀, -, hy₀, -⟩ := h.aux_sym_6509 (Sum.elim h_step_27968 h_step_39115 ∘ Sum.inl)
    (auxDef_10393 K dep ∘ Sum.inl) (nnrealDef_134 K dep τ)
    (fun x => ⟨(aux_le_lem_213 hN _).1,
      aux_lem_21675 _ _ _ (aux_lem_13364 _ _ _ h_step_36678 ⟨Sum.inl,
          Sum.inl_injective⟩) x⟩)
    (card_le_lem_233 hN hs).2.1 (sum_le_lem_192 hN hs).1
  obtain ⟨yp, h_step_10209, hyp, -⟩ := h.aux_sym_6509 (Sum.elim h_step_27968 h_step_39115) (auxDef_10393 K dep)
    (nnrealDef_167 K dep τ)
        (fun x => ⟨(aux_le_lem_213 hN x).1, aux_lem_21675 _ _ _ h_step_36678 x⟩)
    (card_le_lem_233 hN hs).1 (sum_le_lem_192 hN hs).2.1
  choose Θ hΘ using fun ω => h.aux_sym_6509 (Sum.elim h_step_27968 h_step_39115 ∘ auxDef_11022 K dep τ)
    (auxDef_10393 K dep ∘ auxDef_11022 K dep τ) (nnrealDef_117 K dep τ ω)
    (fun x => ⟨(aux_le_lem_213 hN _).1, aux_lem_21675 _ _ _ h_step_2228 x⟩)
    (card_le_lem_233 hN hs).2.2 ((sum_le_lem_192 hN hs).2.2 ω)
  have hw : ∀ x : auxDef_689 K dep × Fin n, x.1 ∉ Set.range Sum.inl →
      nnrealDef_115 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ hx
    · exact absurd ⟨x, rfl⟩ hx
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim h_step_27968 h_step_39115
    y₀ := y₀
    yp := yp
    Θ := Θ
    aux_sym_9193 := hdisj
    fld_878 := fun x => h_step_5869.1 x
    fld_2982 := fun x => h_step_45425.1 x
    aux_sym_662 := h_step_36678
    fld_1525 := h_step_2228
    aux_sym_4390 := hy₀
    fld_1797 := hy₀.aux_lem_181 hN Sum.inl_injective (fun _ _ => rfl) hw
    aux_sym_4476 := ⟨h_step_10209, hyp⟩
    fld_2 := fun ω => (hΘ ω).2.1
    fld_2411 := fun ω => (hΘ ω).2.1.aux_lem_181 hN (aux_injective_lem_316 hs)
      (eq_zero_of_nnreal_lem_18 ω).1 (eq_zero_of_nnreal_lem_18 ω).2 }⟩

private theorem aux_sym_4113.aux_lem_10253 (hK : K.AuxNs6394) (hs : NnrealCardStruct K dep τ)
    (R : aux_sym_4113 K dep τ) (β : aux_sym_788 dep) (i : ℕ) (hi : i + 1 ≤ auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 β)) :
    K.NnrealCardSumStruct R.Z (auxDef_10393 K dep) (aux_decl_713 K dep β (i + 1)) (aux_decl_713 K dep β i)
      (nnrealDef_167 K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (aux_le_lem_6698 hs _).2.1
  have aux_sym_8999 : i ≤ K.Q ^ 13 + 1 := i.le_succ.trans hi1
  refine ⟨R.aux_sym_662, fun δ => (aux_le_lem_213 hK δ).2, (card_le_lem_233 hK hs).1, ?_, ?_,
    R.aux_sym_4476.1, R.aux_sym_4476.2, ?_, (sum_le_lem_192 hK hs).2.1⟩
  · intro he
    have := (aux_sym_10164 hi1 aux_sym_8999 he).2
    omega
  · rw [aux_eq_lem_3610 β aux_sym_8999, aux_eq_lem_3610 β hi1]
    have h1 := hK.aux_le_lem_5667
    have h2 := hK.aux_sym_2227.2.1
    push_cast
    linarith
  · have e1 : (fun j => nnrealDef_167 K dep τ (aux_decl_713 K dep β (i + 1), j)) =
        nnrealDef_150 (G.aux_sym_788.aux_decl_404 β) (i + 1) := funext (aux_eq_lem_15191 hs β hi)
    have e0 : (fun j => nnrealDef_167 K dep τ (aux_decl_713 K dep β i, j)) =
        nnrealDef_150 (G.aux_sym_788.aux_decl_404 β) i := funext (aux_eq_lem_15191 hs β (i.le_succ.trans hi))
    rw [e1, e0]
    exact aux_lem_1594 hs β i

theorem AuxNs3387.AuxNs1447.mem_of_exp_nnreal_lem (h : K.AuxNs1447) (hs : NnrealCardStruct K dep τ)
    (R : aux_sym_4113 K dep τ) (aux_sym_9663 : List (ι → ℝ≥0)) (M : ℤ) (h_step_54306 : aux_sym_9663.length ≤ K.Q)
    (hM : M ≠ 0) (h_step_35219 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ (q : Nat.Primes) (m : ℕ), AuxNs2605 R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ aux_sym_9663, R.nnrealDef_107 q ω := by
  obtain ⟨-, -, -, transfer, -⟩ := AuxNs6801.aux_lem_16667
  have hN := h.aux_sym_3841
  have hμ := hN.aux_le_lem_9047
  have h_step_49494 := aux_lem_1506 K.level (Finset.univ : Finset (auxDef_7075 K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + auxDef_10393 K dep (aux_decl_713 K dep x.1 x.2) + K.aux_sym_6269 ≤
        auxDef_10393 K dep (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → AuxNs1235 (A := A) (q := P) R.Z
        ((A.pl P).aux_sym_344 ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1))
          (v (aux_decl_713 K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (aux_decl_713 K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.auxDef_10380 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ auxDef_2913 K τ (G.aux_sym_788.aux_sym_73 x.1)
      · exact aux_lem_28398 K.level _ _ _ _
          (h.log_nnreal_le_lem_31 (R.aux_lem_10253 hN hs x.1 x.2 hx)) le_rfl
          fun P _ hP _ => hP
      · exact aux_lem_28398 K.level 0 _ _ _
          (aux_lem_2846 K.level _ fun P _ hP => absurd hP hx) hμ fun P _ hP => hP
  have hy₀ : K.level.AuxNs4488 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) :=
    (R.fld_1797.1.aux_lem_143 hN (K.Q ^ 24)).low hN
      (by rw [mul_one]; exact Nat.pow_le_pow_right (by have := hN.fld_374; omega) (by norm_num))
  have h_step_5210 := aux_lem_1506 K.level aux_sym_9663.toFinset K.level.auxDef_1307
    (fun ω P => A.aux_sym_139 P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η)
    fun ω _ => aux_lem_28398 K.level _ _ _ _
      (transfer K.level _ _ hy₀ ((R.fld_2 ω).1.low hN (hN.aux_le_lem_542 60))) le_rfl
      fun P _ hP => hP.1
  have h_step_47231 := aux_lem_5664 K.level M (K.Q * K.J) hM (by simpa [Int.cast_abs] using h_step_35219)
  have aux_sym_6767 := aux_lem_5786 K.level _ _ _ _ (aux_lem_5786 K.level _ _ _ _ h_step_49494 h_step_5210) h_step_47231
  have hU : ((Finset.univ : Finset (auxDef_7075 K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast (card_le_lem_233 hN hs).2.1
  have h_step_4224 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.aux_le_lem_3917 (show 1 ≤ 15 by norm_num)
  have hC : (aux_sym_9663.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le aux_sym_9663).trans h_step_54306) h_step_4224
  have h_step_38694 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.aux_le_lem_3917 (show 1 ≤ 20 by norm_num))
      hN.aux_lt_lem_956.le).trans hN.aux_le_lem_2877
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.aux_le_lem_8344]) hμ
  have h_step_32040 := mul_le_mul_of_nonneg_right hU hμ
  have h_step_8071 := mul_le_mul hC hN.aux_sym_5341.2.1 hN.aux_sym_5341.1 (hN.aux_lt_lem_170 15).le
  have h_step_40367 := mul_le_mul_of_nonneg_right (hN.aux_le_lem_5181 (show 15 < 60 by norm_num)) hμ
  have h_step_11976 : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.aux_lt_lem_170 15).le hμ
  obtain ⟨q, hq, ⟨h_step_32101, h_step_4248⟩, h_step_44009, -⟩ :=
    aux_lem_20892 K.level _ _ aux_sym_6767 (hN.card_lt_lem_20 (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.level.fld_2324 := (K.level.log_fld_30 q hq).2
  have h_step_49658 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have h_step_45742 := hN.aux_le_lem_5667
  have h_step_21020 := hN.aux_sym_2227.2.1
  have hzJ := hN.aux_sym_2227.2.2.1
  have h_step_3617 : K.auxDef_12364 ≤ K.J := div_le_self hN.aux_lt_lem_956.le (hN.aux_le_lem_4665 13)
  set m := ⌊(K.auxDef_12364 - K.aux_sym_6269) / Real.log (q : ℕ)⌋₊
  have hpos : 0 ≤ (K.auxDef_12364 - K.aux_sym_6269) / Real.log (q : ℕ) :=
    div_nonneg (by linarith) h_step_49658.le
  have hhi : (m : ℝ) * Real.log (q : ℕ) ≤ K.auxDef_12364 - K.aux_sym_6269 :=
    (le_div_iff₀ h_step_49658).1 (Nat.floor_le hpos)
  have hlo : K.auxDef_12364 - K.aux_sym_6269 < ((m : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ h_step_49658).1 (Nat.lt_floor_add_one _)
  have h_step_8699 : 0 < m := Nat.floor_pos.2 ((one_le_div h_step_49658).2 (by linarith))
  refine ⟨q, m, ⟨hq, h_step_8699, by linarith, hhi, fun β i hi => ?_⟩, h_step_44009,
    fun ω hω => h_step_4248 ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (aux_le_lem_6698 hs _).2.1)
  have aux_sym_3898 : (m : ℝ) * Real.log (q : ℕ) + auxDef_10393 K dep (aux_decl_713 K dep β i) + K.aux_sym_6269 ≤
      auxDef_10393 K dep (aux_decl_713 K dep β (i + 1)) := by
    rw [aux_eq_lem_3610 β hi1.le, aux_eq_lem_3610 β hi1]
    push_cast
    linarith
  exact h_step_32101 ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ aux_sym_3898 (by linarith [hN.aux_sym_2227.1])

end aux_sym_4781.AuxStruct286
