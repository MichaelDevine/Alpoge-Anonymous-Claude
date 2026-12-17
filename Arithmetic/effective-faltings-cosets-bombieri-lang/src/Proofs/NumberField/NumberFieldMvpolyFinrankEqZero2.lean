module
public import Proofs.WittVector.WittNumberFieldMvpoly4

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField

namespace NumberFieldMvpolyNs5

theorem aux_eq_zero_lem_2157 : aux_sym_17 0 = 0 := by simp [aux_sym_17]

theorem aux_le_lem_3195 (x y : ℤ) : aux_sym_17 (x * y) ≤ aux_sym_17 x + aux_sym_17 y := by
  unfold aux_sym_17
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · rw [Int.cast_mul, abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)

theorem aux_le_lem_5449 {x y : ℤ} (h : |x| ≤ |y|) : aux_sym_17 x ≤ aux_sym_17 y := by
  unfold aux_sym_17
  refine Real.log_le_log (by positivity) (max_le_max le_rfl ?_)
  exact_mod_cast h

theorem aux_eq_lem_8314 (x : ℤ) : aux_sym_17 |x| = aux_sym_17 x := by
  unfold aux_sym_17
  rw [Int.cast_abs, abs_abs]

theorem aux_le_lem_3017 (x : ℤ) (n : ℕ) : aux_sym_17 (x ^ n) ≤ n * aux_sym_17 x := by
  induction n with
  | zero => simp [aux_sym_17]
  | succ n ih =>
    rw [pow_succ]
    have := aux_le_lem_3195 (x ^ n) x
    push_cast
    linarith

theorem aux_eq_lem_2184 (b : Prop) [Decidable b] (r : ℤ) : aux_sym_17 ((if b then 1 else -1) * r) = aux_sym_17 r := by
  split_ifs
  · rw [one_mul]
  · unfold aux_sym_17
    rw [neg_one_mul, Int.cast_neg, abs_neg]

theorem aux_le_lem_1924 (k : ℕ) : 1 ≤ aux_sym_1105 k := Nat.succ_le_of_lt (by unfold aux_sym_1105; positivity)

theorem aux_le_lem_3882 {d k : ℕ} (h : d ≤ k) : aux_sym_1105 d ≤ aux_sym_1105 k := by
  unfold aux_sym_1105
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem aux_le_lem_7195 {d k : ℕ} (h : d ≤ k) : aux_decl_541 d ≤ aux_decl_541 k := by
  unfold aux_decl_541
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem aux_le_lem_8975 {d k : ℕ} (h : d ≤ k) : auxDef_4974 d k ≤ auxDef_4974 k k := by
  unfold auxDef_4974
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem aux_le_lem_1053 (k : ℕ) : 32 * (k + 1) ^ 2 * aux_sym_1105 k ≤ aux_sym_10515 k := by
  unfold aux_sym_10515
  exact Nat.mul_le_mul_left _ (by omega)

theorem aux_le_lem_3505 (k : ℕ) : auxDef_4974 k k + aux_sym_1105 k ≤ aux_sym_10515 k := by
  unfold aux_sym_10515
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc auxDef_4974 k k + aux_sym_1105 k ≤ 1 * (auxDef_4974 k k + aux_decl_541 k + aux_sym_1105 k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (auxDef_4974 k k + aux_decl_541 k + aux_sym_1105 k) := Nat.mul_le_mul_right _ h1

theorem aux_le_lem_7316 (k : ℕ) : aux_decl_541 k ≤ aux_sym_10515 k := by
  unfold aux_sym_10515
  have h1 : 1 ≤ 32 * (k + 1) ^ 2 := Nat.succ_le_of_lt (by positivity)
  calc aux_decl_541 k ≤ 1 * (auxDef_4974 k k + aux_decl_541 k + aux_sym_1105 k) := by omega
    _ ≤ 32 * (k + 1) ^ 2 * (auxDef_4974 k k + aux_decl_541 k + aux_sym_1105 k)    := Nat.mul_le_mul_right _ h1

theorem aux_le_lem_6132 {d k : ℕ} (hdk : d ≤ k) (hk : 1 ≤ k) :
    20 * k ^ 2 * aux_sym_1105 d ≤ aux_sym_10515 k ∧ auxDef_4974 d k + 1 ≤ aux_sym_10515 k ∧ aux_decl_541 d ≤ aux_sym_10515 k ∧ 20 * d * aux_sym_1105 d ≤ aux_sym_10515 k ∧
      2 * k + 2 ≤ aux_sym_10515 k ∧ aux_sym_1105 d ≤ aux_sym_10515 k := by
  have b := aux_le_lem_1053 k
  have c1 := aux_le_lem_3882 hdk
  have t1 := aux_le_lem_1924 k
  have aux_sym_2730 : k ≤ k ^ 2 := Nat.le_self_pow (by norm_num) k
  have e1 : 20 * k ^ 2 * aux_sym_1105 d ≤ 32 * (k + 1) ^ 2 * aux_sym_1105 k :=
    Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 2)) c1
  refine ⟨e1.trans b, ?_, (aux_le_lem_7195 hdk).trans (aux_le_lem_7316 k), ?_, ?_, ?_⟩
  · have := aux_le_lem_8975 (k := k) hdk
    have := aux_le_lem_3505 k
    omega
  · exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 20 (hdk.trans aux_sym_2730))) (e1.trans b)
  · have e2 : 32 * (k + 1) ^ 2 * 1 ≤ 32 * (k + 1) ^ 2 * aux_sym_1105 k := Nat.mul_le_mul_left _ t1
    have aux_sym_7858 : 2 * k + 2 ≤ 32 * (k + 1) ^ 2 := by nlinarith
    omega
  · have : aux_sym_1105 d ≤ 20 * k ^ 2 * aux_sym_1105 d := Nat.le_mul_of_pos_left _ (by positivity)
    exact this.trans (e1.trans b)

theorem eval_eq_lem_100 {σ R : Type} [CommRing R] (g : σ → ℤ) (P : MvPolynomial σ ℤ) :
    ((eval g P : ℤ) : R) = eval (fun s => (g s : R)) (map (Int.castRingHom R) P) := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem aeval_eval_eq_of_mvpoly_lem_47 {σ τ R : Type} [CommRing R] (g : τ → R) (h : σ → MvPolynomial τ R)
    (P : MvPolynomial σ R) : eval g (aeval h P) = eval (fun l => eval g (h l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all

theorem eval_eq_lem_131 {σ R : Type} [CommRing R] (Δ : R) (e : ℕ) (P : MvPolynomial σ R) (x : σ → R)
    (hP : P.totalDegree ≤ e) : eval (fun l => Δ * x l) (aux_sym_5556 Δ e P) = Δ ^ e * eval x P := by
  unfold aux_sym_5556
  rw [map_sum, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [eval_monomial]
  have aux_sym_8921 : ∑ i ∈ m.support, m i ≤ e := (le_totalDegree hm).trans hP
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : Δ ^ e = Δ ^ (e - ∑ i ∈ m.support, m i) * Δ ^ (∑ i ∈ m.support, m i) := by
    rw [← pow_add, Nat.sub_add_cancel aux_sym_8921]
  rw [this]
  ring

theorem finrank_norm_eq_of_number_field_lem_3 {F : Type} [Field F] [NumberField F] (Δ : ℤ) :
    Algebra.norm ℤ ((Δ : 𝓞 F)) = Δ ^ Module.finrank ℚ F := by
  have h1 := Algebra.coe_norm_int ((Δ : 𝓞 F))
  have h2 : (((Δ : 𝓞 F)) : F) = algebraMap ℚ F (Δ : ℚ) := by simp
  rw [h2, Algebra.norm_algebraMap] at h1
  exact_mod_cast h1

end NumberFieldMvpolyNs5

open NumberFieldMvpolyNs5 in
theorem aux_lem_18896 : numberFieldMvpolyPolyDef_15 := by
  intro F _ _ d ι κ _ _ _ n s k J₀ Q θ f Δ co Nf ρ' J z ρ u g τ γ M
    hT _ _ hdk aux_sym_1930 hnk _ h_step_52726 h_step_4108 h_step_53245 h_step_46014 h_step_39983 h_step_30409 hC hJ₀ aux_sym_5952 hz hρ hst hM h_step_19980
  have hk : 1 ≤ k := by omega
  obtain ⟨f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362⟩ := aux_le_lem_6132 hdk hk
  have hD : 1 ≤ numberFieldLogDef_31 F := le_of_number_field_lem_57 F
  have hD0 : 0 ≤ numberFieldLogDef_31 F := by linarith only [hD]
  have h_step_53081 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hS1 : (1 : ℝ) ≤ (aux_sym_10515 k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (aux_lt_lem_759 k)
  have h_step_33335 : (((Q + 1) * aux_sym_10515 k : ℕ) : ℝ) = ((Q : ℝ) + 1) * (aux_sym_10515 k : ℝ) := by push_cast; ring
  have h_step_17208 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_step_15989 : (((Q + 1) * aux_sym_10515 k : ℕ) : ℝ) * numberFieldLogDef_31 F ≤ J := aux_sym_5952
  have h_step_49945 : (aux_sym_10515 k : ℝ) * numberFieldLogDef_31 F ≤ J := by
    have : (aux_sym_10515 k : ℝ) ≤ (((Q + 1) * aux_sym_10515 k : ℕ) : ℝ) := by
      rw [h_step_33335]
      exact le_mul_of_one_le_left (by linarith only [hS1]) (by linarith only [h_step_17208])
    exact (mul_le_mul_of_nonneg_right this hD0).trans h_step_15989
  have h_step_35628 : 0 < J := by nlinarith only [h_step_49945, hS1, hD]
  have hA : ∀ c : ℕ, c ≤ aux_sym_10515 k → (c : ℝ) * numberFieldLogDef_31 F ≤ J := fun c hc =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hD0).trans h_step_49945
  have hQ : ∀ y : ℝ, y ≤ (aux_sym_10515 k : ℝ) * numberFieldLogDef_31 F → (Q : ℝ) * y ≤ J := by
    intro y hy
    have h1 : (Q : ℝ) * y ≤ Q * ((aux_sym_10515 k : ℝ) * numberFieldLogDef_31 F) := mul_le_mul_of_nonneg_left hy h_step_17208
    have h2 : 0 ≤ (aux_sym_10515 k : ℝ) * numberFieldLogDef_31 F := mul_nonneg (by positivity) hD0
    rw [h_step_33335] at h_step_15989
    linarith only [h1, h2, h_step_15989]
  generalize h_step_53399 : (((Q + 1) * aux_sym_10515 k : ℕ) : ℝ) = W at h_step_33335 h_step_15989 h_step_39983
  have h_step_52063 : auxDef_4297 k * J = J / (20 * (k : ℝ) ^ 2) := by unfold auxDef_4297; ring
  have h_step_4410 : auxDef_4297 k ≤ 1 / 20 := by
    unfold auxDef_4297
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [h_step_53081]
  have h_step_13485 : 0 ≤ auxDef_4297 k := by unfold auxDef_4297; positivity
  have hzC : ∀ q : ι × Fin d, aux_sym_17 (co (z q.1) q.2) ≤ (τ q.1 + auxDef_4297 k) * J ∧ τ q.1 + auxDef_4297 k ≤ 1 / 4 := by
    intro q
    have h1 := hT.log_fld_19 (z q.1) q.2
    have h2 := (hz q.1).1
    have h3 : (aux_sym_1105 d : ℝ) * numberFieldLogDef_31 F ≤ auxDef_4297 k * J := by
      rw [h_step_52063, le_div_iff₀ (by positivity)]
      have := hA _ f1
      push_cast at this
      linarith only [this]
    exact ⟨by linarith only [h1, h2, h3], by linarith only [(hz q.1).2, h_step_4410]⟩
  have h_step_42259 : ∀ q : κ × Fin d, AuxNs296 (aux_sym_10515 k) Q J (ρ' q) := by
    intro q
    refine ⟨(h_step_46014 q).trans (by omega), fun m => ?_⟩
    have h1 := h_step_39983 q m
    have h_step_30767 : 0 < W := by rw [h_step_33335]; exact mul_pos (by positivity) (by linarith only [hS1])
    have hx0 : 0 ≤ J / W := div_nonneg h_step_35628.le h_step_30767.le
    have hxW : W * (J / W) = J := mul_div_cancel₀ J h_step_30767.ne'
    have h_step_14152 : numberFieldLogDef_31 F ≤ J / W := by rw [le_div_iff₀ h_step_30767]; linarith only [h_step_15989]
    have c2 : (1 : ℝ) + auxDef_4974 d k ≤ aux_sym_10515 k := by exact_mod_cast (by omega : 1 + auxDef_4974 d k ≤ aux_sym_10515 k)
    have h2 : (auxDef_4974 d k : ℝ) * numberFieldLogDef_31 F ≤ auxDef_4974 d k * (J / W) :=
      mul_le_mul_of_nonneg_left h_step_14152 (Nat.cast_nonneg _)
    have h3 : ((1 : ℝ) + auxDef_4974 d k) * (J / W) ≤ aux_sym_10515 k * (J / W) := mul_le_mul_of_nonneg_right c2 hx0
    have h4 : aux_sym_17 ((ρ' q).coeff m) ≤ aux_sym_10515 k * (J / W) := by linarith only [h1, h2, h3]
    have h5 : (Q : ℝ) * aux_sym_17 ((ρ' q).coeff m) ≤ Q * (aux_sym_10515 k * (J / W)) := mul_le_mul_of_nonneg_left h4 h_step_17208
    have h_step_18875 : ((Q : ℝ) + 1) * aux_sym_10515 k * (J / W) = J := by rw [← h_step_33335]; exact hxW
    have aux_sym_10106 : 0 ≤ (aux_sym_10515 k : ℝ) * (J / W) := mul_nonneg (Nat.cast_nonneg _) hx0
    linarith only [h5, h_step_18875, aux_sym_10106]
  have aux_sym_6647 : ∀ q : κ × Fin d, eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' q) = 0 := by
    rintro ⟨i, b⟩
    have H := congrArg (eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))) (h_step_30409 i)
    rw [aeval_eval_eq_of_mvpoly_lem_47] at H
    have hl : (fun l : ι => eval (fun q : ι × Fin d => ((co (z q.1) q.2 : ℤ) : 𝓞 F))
        (∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a))) = fun l => (Δ : 𝓞 F) * z l := by
      funext l
      rw [hT.coord (z l), map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, eval_C, eval_X, zsmul_eq_mul]
      exact mul_comm _ _
    rw [hl, eval_eq_lem_131 _ _ _ _ (by have := (hρ i).1; omega), (hρ i).2.2, mul_zero, map_sum] at H
    have H' : ∑ c : Fin d, (eval (fun q : ι × Fin d => co (z q.1) q.2) (ρ' (i, c))) • θ ^ (c : ℕ) = 0 := by
      refine Eq.trans ?_ H
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, eval_C, zsmul_eq_mul, eval_eq_lem_100]
      exact mul_comm _ _
    exact Fintype.linearIndependent_iff.1 hT.indep _ H' b
  have hnorm : ∀ x : 𝓞 F, eval (co x) Nf = Δ ^ d * Algebra.norm ℤ x := by
    intro x
    rw [h_step_53245, ← hT.coord x, map_mul, finrank_norm_eq_of_number_field_lem_3, hT.rank]
  have h_step_11422 : ∀ j, eval (fun q : ι × Fin d => co (z q.1) q.2) (numberFieldMvpolyEvalDef_11 co Nf z u j) =
      |Δ ^ d * Algebra.norm ℤ (z (u j))| := by
    intro j
    unfold numberFieldMvpolyEvalDef_11
    rw [map_mul, eval_C, eval_rename]
    have : (fun q : ι × Fin d => co (z q.1) q.2) ∘ (fun a => (u j, a)) = co (z (u j)) := by
      funext a
      rfl
    rw [this, hnorm]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [abs_of_neg (not_le.1 h)]
      ring
  have h_step_33980 : ∀ j < s, (∀ _f : Unit, AuxNs296 (aux_sym_10515 k) Q J (numberFieldMvpolyEvalDef_11 co Nf z u j) ∧ g j ≤ aux_sym_10515 k ∧
        0 < eval (fun q : ι × Fin d => co (z q.1) q.2) (numberFieldMvpolyEvalDef_11 co Nf z u j) ∧
        aux_sym_17 (eval (fun q : ι × Fin d => co (z q.1) q.2) (numberFieldMvpolyEvalDef_11 co Nf z u j)) ≤ J / 4) ∧
      Pairwise (fun _f _f' : Unit => IsCoprime (eval (fun q : ι × Fin d => co (z q.1) q.2) (numberFieldMvpolyEvalDef_11 co Nf z u j))
        (eval (fun q : ι × Fin d => co (z q.1) q.2) (numberFieldMvpolyEvalDef_11 co Nf z u j))) ∧
      0 ≤ γ j + auxDef_4297 k * k ∧
      γ j + auxDef_4297 k * k + 1 / (aux_sym_10515 k : ℝ) ≤ ∑ _f : Unit, (g j : ℝ) *
        (aux_sym_17 (eval (fun q : ι × Fin d => co (z q.1) q.2) (numberFieldMvpolyEvalDef_11 co Nf z u j)) / J) := by
    intro j hj
    obtain ⟨hgk, h_step_18732, h_step_29846, aux_sym_3898⟩ := hst j hj
    have aux_sym_6804 : Algebra.norm ℤ (z (u j)) ≠ 0 := by
      intro h0
      rw [h0, aux_eq_zero_lem_2157, zero_div, mul_zero] at aux_sym_3898
      have : (0 : ℝ) < 1 / k := by positivity
      linarith only [aux_sym_3898, h_step_29846, this]
    have aux_sym_10642 : Δ ^ d * Algebra.norm ℤ (z (u j)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hT.ne) aux_sym_6804
    have aux_sym_8976 : aux_sym_17 (Algebra.norm ℤ (z (u j))) ≤ aux_sym_17 (Δ ^ d * Algebra.norm ℤ (z (u j))) := by
      apply aux_le_lem_5449
      rw [abs_mul, abs_pow]
      exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (Int.one_le_abs hT.ne))
    have aux_sym_10764 : aux_sym_17 (Δ ^ d * Algebra.norm ℤ (z (u j))) ≤ J / 4 := by
      have e1 := aux_le_lem_3195 (Δ ^ d) (Algebra.norm ℤ (z (u j)))
      have e2 := aux_le_lem_3017 Δ d
      have aux_sym_7858 : (d : ℝ) * aux_sym_17 Δ ≤ d * (aux_sym_1105 d * numberFieldLogDef_31 F) :=
        mul_le_mul_of_nonneg_left hT.fld_2610 (Nat.cast_nonneg _)
      have aux_sym_755 := hA _ aux_sym_9157
      push_cast at aux_sym_755
      linarith only [e1, e2, aux_sym_7858, aux_sym_755, h_step_18732]
    refine ⟨fun _ => ⟨⟨?_, fun m => ?_⟩, by omega, ?_, ?_⟩, fun a b h => (h (Subsingleton.elim a b)).elim,
      add_nonneg h_step_29846 (mul_nonneg h_step_13485 (Nat.cast_nonneg _)), ?_⟩
    · unfold numberFieldMvpolyEvalDef_11
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact (totalDegree_rename_le _ _).trans (by omega)
    · apply hQ
      unfold numberFieldMvpolyEvalDef_11
      rw [coeff_C_mul, aux_eq_lem_2184]
      have hinj : Function.Injective (fun a : Fin d => (u j, a)) := fun a b h => congrArg Prod.snd h
      have hb : aux_sym_17 ((rename (fun a : Fin d => (u j, a)) Nf).coeff m) ≤ aux_decl_541 d * numberFieldLogDef_31 F := by
        by_cases h : ∃ b : Fin d →₀ ℕ, b.mapDomain (fun a : Fin d => (u j, a)) = m
        · obtain ⟨b, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          exact h_step_4108 b
        · rw [coeff_rename_eq_zero _ Nf m (fun b hb => (h ⟨b, hb⟩).elim), aux_eq_zero_lem_2157]
          exact mul_nonneg (Nat.cast_nonneg _) hD0
      have : (aux_decl_541 d : ℝ) ≤ aux_sym_10515 k := by exact_mod_cast aux_sym_2616
      exact hb.trans (mul_le_mul_of_nonneg_right this hD0)
    · rw [h_step_11422]
      exact abs_pos.mpr aux_sym_10642
    · rw [h_step_11422, aux_eq_lem_8314]
      exact aux_sym_10764
    · rw [Fintype.sum_unique, h_step_11422, aux_eq_lem_8314]
      have aux_sym_6142 : (k : ℝ) ≠ 0 := by positivity
      have e1 : auxDef_4297 k * k = 1 / 20 * (1 / k) := by
        unfold auxDef_4297
        field_simp
      have h_step_10441 : (2 * k : ℝ) ≤ aux_sym_10515 k := by exact_mod_cast (by omega : 2 * k ≤ aux_sym_10515 k)
      have e2 : 1 / (aux_sym_10515 k : ℝ) ≤ 1 / (2 * k) := one_div_le_one_div_of_le (by positivity) h_step_10441
      have aux_sym_7858 : 1 / (2 * (k : ℝ)) = 1 / 2 * (1 / k) := by ring
      have hmono : (g j : ℝ) * (aux_sym_17 (Algebra.norm ℤ (z (u j))) / J) ≤
          (g j : ℝ) * (aux_sym_17 (Δ ^ d * Algebra.norm ℤ (z (u j))) / J) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right aux_sym_8976 h_step_35628.le) (Nat.cast_nonneg _)
      have aux_sym_6640 : (0 : ℝ) < 1 / k := by positivity
      linarith only [aux_sym_3898, e1, e2, aux_sym_7858, hmono, aux_sym_6640]
  have h_step_366 : aux_sym_17 (M * Δ) ≤ (aux_sym_10515 k : ℝ) * J := by
    have e1 := aux_le_lem_3195 M Δ
    have e2 := hT.fld_2610
    have aux_sym_7858 := hA _ aux_sym_2362
    have aux_sym_755 : ((k : ℝ) + 1) * J ≤ aux_sym_10515 k * J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ aux_sym_10515 k)) h_step_35628.le
    linarith only [e1, e2, aux_sym_7858, aux_sym_755, h_step_19980]
  obtain ⟨p, hp, h_step_41104, hpk, aux_sym_6589⟩ := hC J (fun q => co (z q.1) q.2) ρ' (fun j _ => numberFieldMvpolyEvalDef_11 co Nf z u j)
    (fun j _ => g j) (fun q => τ q.1 + auxDef_4297 k) (fun j => γ j + auxDef_4297 k * k) (M * Δ) hJ₀ hzC
    (fun q => ⟨h_step_42259 q, aux_sym_6647 q⟩) h_step_33980 (mul_ne_zero hM hT.ne) h_step_366
  exact ⟨p, hp, h_step_41104, hpk, fun G hG => aux_sym_6589 G hG⟩

end aux_sym_5167
