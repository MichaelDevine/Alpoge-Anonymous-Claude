module

public import Proofs.Measure.MeasureMatrixPrimeMem
public import Proofs.Measure.MeasureMatrixTendsto

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2512
open AuxStruct26 AuxStruct26.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def aux_sym_376 (x : ρ → aux_sym_1917 aux_sym_247) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) : aux_sym_10109 aux_sym_247 ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).aux_sym_226 ξ) fun _ => aux_sym_1917.aux_sym_256, aux_sym_6661 n b ξ ϑ⟩

def expNnrealDef_6 (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem aux_ne_zero_lem_282 (t : ℝ) : expNnrealDef_6 t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

variable {Z : aux_sym_142} {x : ρ → aux_sym_1917 aux_sym_247} (hx : ∀ j, (x j).AuxNs392) {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → Z.M.Sub ρ} (h : AuxNs3880 (fun j => Z.F (x j)) b v S) {ϑ : ℝ} (aux_sym_4395 : 0 < ϑ)

omit [Fintype ρ] in
include hx in
theorem exp_lem_70 (t : ℝ) : (aux_sym_376 x b v (Real.exp t) ϑ).AuxNs91 aux_sym_1917.AuxNs392 := by
  refine ⟨?_, matrix_lem_11 v⟩
  rintro (j | i)
  · exact aux_sym_10855.scale (hx j) (Real.exp_pos t)
  · exact aux_sym_10855.zero

omit [Fintype ρ] in
include hx in
theorem exp_eq_lem_16 (t : ℝ) :
    (fun i => Z.F ((aux_sym_376 x b v (Real.exp t) ϑ).x i)) = nnrealDef_195 n (fun j => Z.F (x j)) (expNnrealDef_6 t) := by
  funext i
  rcases i with j | i
  · exact Z.rep.aux_sym_4900 aux_sym_10855 Z.model (hx j) (aux_ne_zero_lem_282 t)
  · exact Z.rep.zero

section Local
variable {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.aux_sym_141 ℓ)

def matrixEnnrealNnrealDef (D : Z.aux_sym_141 ℓ) (v : Matrix ρ (Fin n) ℤ) (S : ℕ → Z.M.Sub ρ) (ϑ : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin n, D.R.T.rel (D.aux_sym_6286.aux_sym_2528 (S (i + 1)))
    (D.R.T.aux_sym_3054 ϑ (D.aux_sym_6286.aux_sym_2528 (S i) ⊔ aux_sym_139 (fun j => v j i) D.R.T.o))

def ennrealNnrealSumDef_2 (D : Z.aux_sym_141 ℓ) (x : ρ → aux_sym_1917 aux_sym_247) (b : ρ → ℝ) (φ t : ℝ) : ℝ≥0∞ :=
  ∑ j, D.R.T.rel (D.R.expDef_6 (x j) (b j) t) (D.R.T.aux_sym_3054 φ (D.R.aux_sym_7026 (x j) (b j)))

omit [DecidableEq ρ] in
include hx hℓ in
theorem tendsto_nhds_lem_182 (φ : ℝ) : Tendsto (ennrealNnrealSumDef_2 D x b φ) atTop (𝓝 0) := by
  have one : ∀ j, Tendsto (fun t => D.R.T.rel (D.R.expDef_6 (x j) (b j) t) (D.R.T.aux_sym_3054 φ (D.R.aux_sym_7026 (x j) (b j))))
      atTop (𝓝 0) := fun j =>
    (aux_sym_223.tendsto_nhds_lem_95 (fun t => (D.R.T.C Unit).inf_mem aux_mem_lem_2553 (D.R.T.aux_sym_7336 _ _
      (D.R.T.fld_1412 _ (D.R.aux_mem_lem_628 (aux_sym_10855.scale (hx j) (Real.exp_pos t))))))
      (D.R.aux_lem_3740 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 (Z.of_prime_lem_61 hℓ D.R) (hx j) (b j))).2 φ
  have lim := tendsto_finsetSum Finset.univ fun j _ => one j
  rwa [Finset.sum_const_zero] at lim

omit [DecidableEq ρ] in
theorem tendsto_nhds_lem_118 : Tendsto (matrixEnnrealNnrealDef D v S) atTop (𝓝 (∑ i : Fin n, D.R.T.rel (D.aux_sym_6286.aux_sym_2528 (S (i + 1)))
    (D.aux_sym_6286.aux_sym_2528 (S i) ⊔ aux_sym_139 (fun j => v j i) D.R.T.o))) := by
  refine tendsto_finsetSum _ fun i _ => ?_
  refine (aux_sym_223.tendsto_nhds_lem_281 (D.aux_sym_6286.pure (S (i + 1))).1.1
    ((D.R.T.C ρ).sup_mem (D.aux_sym_6286.pure (S i)).1.1 (aux_mem_lem_2031 _ aux_mem_lem_2553))).congr fun φ => ?_
  rw [aux_sym_223.aux_sym_3054, sup_comm]
  exact D.R.T.toAuxStruct318.aux_eq_lem_8750 le_sup_right _

include hx h in
theorem exp_le_lem_56 (aux_sym_4395 : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((aux_decl_369 (aux_sym_376 x b v (Real.exp t) ϑ).v fun i => D.R.T.aux_sym_9569 (-(aux_sym_376 x b v (Real.exp t) ϑ).β i)
        (D.R.U ((aux_sym_376 x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.aux_sym_6286.aux_sym_2528 (S 0)) (fun i : Fin n => aux_sym_139 (fun j => v j i) D.R.T.o) ϑ) ≤ ennrealNnrealSumDef_2 D x b (ϑ * (n + 1)) t := by
  set Y : D.R.T.Sub ρ := Finset.univ.sup fun i : Fin n =>
    D.R.T.aux_sym_9569 (ϑ * ((i : ℕ) + 1)) (aux_sym_139 (fun j => v j i) D.R.T.o) with hY
  have h_step_21084 : Y ≤ D.R.T.o.pow ρ := Finset.sup_le fun i _ =>
    (D.R.T.aux_sym_2354 _ (by positivity) _ (aux_mem_lem_2031 _ aux_mem_lem_2553)).trans (aux_le_lem_1026 _ _)
  have e : (aux_decl_369 (aux_sym_376 x b v (Real.exp t) ϑ).v fun i => D.R.T.aux_sym_9569 (-(aux_sym_376 x b v (Real.exp t) ϑ).β i)
      (D.R.U ((aux_sym_376 x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ =
      Y ⊔ aux_decl_369 1 fun j => D.R.expDef_6 (x j) (b j) t := by
    simp only [aux_sym_376, eq_of_matrix_lem_54, aux_sym_6661, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    have aux_sym_7699 : (aux_decl_369 v fun i : Fin n => D.R.T.aux_sym_9569 (ϑ * ((i : ℕ) + 1)) D.R.T.o) = Y := by
      simp only [hY, aux_eq_lem_12808 _ _ aux_mem_lem_2553, aux_decl_369]
    rw [aux_sym_7699, sup_comm, sup_inf_assoc_of_le _ h_step_21084, matrix_eq_lem_182]
    rfl
  have h_step_11863 : Y ≤ low (D.aux_sym_6286.aux_sym_2528 (S 0)) (fun i : Fin n => aux_sym_139 (fun j => v j i) D.R.T.o) ϑ :=
    le_sup_of_le_left le_sup_right
  rw [e, D.R.T.toAuxStruct318.aux_eq_lem_8750 h_step_11863]
  refine (sum_le_of_matrix_lem_10 _ _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine le_trans (D.R.T.toAuxStruct318.aux_le_lem_9646 _ ?_) (D.R.T.toAuxStruct318.aux_le_lem_1306 _ _ _)
  rw [aux_sym_223.aux_sym_3054, AuxStruct26.Sub.of_matrix_lem_4, aux_eq_lem_16223]
  refine sup_le_sup (le_sup_of_le_left ?_) ?_
  · rw [← D.fld_2462 _ _ (hx j)]
    refine (aux_le_lem_2350 D.aux_sym_6286 _ _).trans (D.aux_sym_6286.aux_sym_2528.monotone ?_)
    rw [h.zero]
    refine le_trans (le_of_eq ?_) (le_of_matrix_lem_119 (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j)
    exact congrArg (aux_sym_139 · _) (matrix_lem_23 v j)
  · rw [aux_sym_223.aux_lem_31648 _ aux_mem_lem_2553]
    exact aux_le_lem_1026 _ _

include hx h aux_sym_4395 hℓ in
theorem exp_ennreal_le_lem_5 (t : ℝ) : matrixEnnrealNnrealDef D v S ϑ ≤
    ENNReal.ofReal (Z.J (aux_sym_376 x b v (Real.exp t) ϑ) - Z.Δ ℓ (aux_sym_376 x b v (Real.exp t) ϑ)) +
      ennrealNnrealSumDef_2 D x b (ϑ * (n + 1)) t := by
  obtain ⟨B, hB, hrel⟩ := aux_lem_32668 hℓ D (exp_lem_70 hx (b := b) (v := v) (ϑ := ϑ) t)
  rw [exp_eq_lem_16 hx] at hB
  have hpure := fun k => (D.aux_sym_6286.pure (S k)).1
  have h₁ := sum_le_lem_252 (P := fun k => D.aux_sym_6286.aux_sym_2528 (S k))
    (V := fun i : Fin n => aux_sym_139 (fun j => v j i) D.R.T.o) hpure
    (fun i k hik hk => D.aux_sym_6286.aux_sym_2528.monotone (h.mono hik hk)) (fun i => aux_mem_lem_2031 _ aux_mem_lem_2553) (fun i => ?_) aux_sym_4395.le
    (B := B ⊓ D.R.T.o.pow ρ) fun k hk => le_inf ?_ ?_
  · refine h₁.trans ((D.R.T.toAuxStruct318.aux_le_lem_7259 _ _ _).trans (add_le_add ?_ (exp_le_lem_56 hx h D aux_sym_4395.le t)))
    exact (D.R.T.toAuxStruct318.aux_le_lem_8682 _ _ _).trans hrel.le
  · have ho : D.aux_sym_6286.aux_sym_2528 (⊤ : Z.M.Sub Unit) = D.R.T.o := (D.aux_sym_6286.aux_eq_lem_9487 Z.rep.mass).trans (aux_eq_lem_16223 _)
    rw [← ho]
    exact (aux_le_lem_2350 D.aux_sym_6286 _ _).trans (D.aux_sym_6286.aux_sym_2528.monotone (h.aux_le_lem_4524 i))
  · have h₂ := hB (-(ϑ * k))
    rw [neg_neg] at h₂
    exact ((aux_sym_223.aux_sym_4375 _ (hpure k).1 (D.aux_sym_6286.pure _).1.1).2
      (D.aux_sym_6286.aux_sym_2528.monotone (h.matrix_le_lem_14 (aux_ne_zero_lem_282 t) aux_sym_4395 hk le_rfl))).trans h₂
  · exact (D.R.T.aux_sym_2354 _ (by positivity) _ (hpure k).1).trans (hpure k).2.1
end Local

include hx h aux_sym_4395 in
theorem matrix_log_le_of_finset_lem (D : ∀ ℓ : Nat.Primes, Z.aux_sym_141 ℓ) (P : Finset Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ matrixSumDef_4 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => aux_sym_3844.aux_sym_6360 ((Z.F (x j)).step (b j)))
        (fun i : Fin n => aux_sym_3844.aux_sym_6360 (S (i + 1)) - aux_sym_3844.aux_sym_6360 (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * matrixEnnrealNnrealDef (D ℓ) v S ϑ ≤
        ENNReal.ofReal (matrixLogSumDef (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε' := half_pos hε
  have h_step_44703 : ∀ᶠ t in atTop, ∀ j, aux_sym_3844.aux_sym_6360 ((Z.F (x j)).step (b j - (ϑ * n + 1) / Real.exp t)) ≤
      aux_sym_3844.aux_sym_6360 ((Z.F (x j)).step (b j)) + ε := eventually_all.2 fun j =>
    (tendsto_nhds_lem_296 _ _ (by positivity)).eventually (eventually_le_nhds (lt_add_of_pos_right _ hε))
  have h_step_48971 : ∀ᶠ t in atTop, ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * ennrealNnrealSumDef_2 (D ℓ) x b (ϑ * (n + 1)) t ≤
      ENNReal.ofReal (ε / 2) := by
    have lim := tendsto_finsetSum P fun ℓ _ => ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (Real.log ℓ))
      (tendsto_nhds_lem_182 hx (b := b) ℓ.2 (D ℓ) (ϑ * (n + 1))) (.inr ENNReal.ofReal_ne_top)
    simp only [mul_zero, Finset.sum_const_zero] at lim
    exact lim.eventually (eventually_le_nhds (ENNReal.ofReal_pos.2 hε'))
  obtain ⟨t, h₁, h₂⟩ := (h_step_44703.and h_step_48971).exists
  have hs := exp_lem_70 hx (b := b) (v := v) (ϑ := ϑ) t
  set s := aux_sym_376 x b v (Real.exp t) ϑ with h_step_2211
  obtain ⟨sh, w, h_step_45126, hw, hle⟩ := Z.model.aux_sym_1155.star s hs
    (P.map ⟨fun ℓ : Nat.Primes => (ℓ : ℕ), Nat.Primes.coe_nat_injective⟩)
    (fun ℓ hℓ => by obtain ⟨p, -, rfl⟩ := Finset.mem_map.1 hℓ; exact p.2) _ hε'
  have h_step_46906 : ∀ β', aux_sym_1282 (Matrix.fromCols 1 v) (nnrealDef_195 n (fun j => Z.F (x j)) (expNnrealDef_6 t)) (aux_sym_6661 n b (expNnrealDef_6 t) ϑ) +
      ∑ i, sh i * (β' i - aux_sym_6661 n b (expNnrealDef_6 t) ϑ i) ≤
      aux_sym_1282 (Matrix.fromCols 1 v) (nnrealDef_195 n (fun j => Z.F (x j)) (expNnrealDef_6 t)) β' := fun β' => by
    have : Z.J s + ∑ i, sh i * (β' i - s.β i) ≤ Z.J (s.aux_sym_2890 β') := h_step_45126 β'
    rw [aux_eq_lem_6827 hs, aux_eq_lem_6827 (s := s.aux_sym_2890 β') hs] at this
    rw [← exp_eq_lem_16 hx (b := b) (v := v) (ϑ := ϑ) t]
    exact this
  refine ⟨w, mem_of_matrix_lem_50 hw ?_, ?_⟩
  · rintro (j | i)
    · exact (h.aux_le_lem_4324 (aux_ne_zero_lem_282 t) aux_sym_4395 Z.rep.mass h_step_46906 j).trans (h₁ j)
    · exact (h.aux_le_lem_9688 (aux_ne_zero_lem_282 t) aux_sym_4395 Z.rep.mass h_step_46906 i).trans (le_add_of_nonneg_right hε.le)
  · have aux_sym_5417 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ => Real.log_natCast_nonneg _
    have aux_sym_5952 : ∀ ℓ : Nat.Primes, 0 ≤ Z.J s - Z.Δ ℓ s := fun ℓ => sub_nonneg.2 (Z.model.aux_sym_1155.le ℓ ℓ.2 s hs)
    rw [Finset.sum_map] at hle
    calc _ ≤ ∑ ℓ ∈ P, (ENNReal.ofReal (Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
          ENNReal.ofReal (Real.log ℓ) * ennrealNnrealSumDef_2 (D ℓ) x b (ϑ * (n + 1)) t) := Finset.sum_le_sum fun ℓ _ => by
          rw [ENNReal.ofReal_mul (aux_sym_5417 ℓ), ← mul_add]
          exact mul_le_mul_right (exp_ennreal_le_lem_5 hx h aux_sym_4395 ℓ.2 (D ℓ) t) _
      _ ≤ ENNReal.ofReal (matrixLogSumDef s.v w + ε / 2) + ENNReal.ofReal (ε / 2) := by
          rw [Finset.sum_add_distrib, ← ENNReal.ofReal_sum_of_nonneg fun ℓ _ => mul_nonneg (aux_sym_5417 ℓ) (aux_sym_5952 ℓ)]
          exact add_le_add (ENNReal.ofReal_le_ofReal hle) h₂
      _ ≤ _ := by
          refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
          rw [add_assoc, ← ENNReal.ofReal_add hε'.le hε'.le, add_halves]
          rfl

end AuxNs2512
end aux_sym_4249
