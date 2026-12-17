module

public import Proofs.Measure.MeasureIntegrableMatrixMem
public import Proofs.Measure.MeasureMatrixFilter13

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace AuxNs2512
open AuxStruct26 AuxStruct26.Sub

variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] {n : ℕ}

def aux_sym_376 (x : ρ → aux_sym_1917 aux_sym_247) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ) (ξ ϑ : ℝ) :
    aux_sym_10109 aux_sym_247 ρ (ρ ⊕ Fin n) :=
  ⟨Matrix.fromCols 1 v, Sum.elim (fun j => (x j).aux_sym_226 ξ) fun _ => aux_sym_1917.aux_sym_256, aux_sym_6661 n b ξ ϑ⟩

def expNnrealDef_6 (t : ℝ) : ℝ≥0 := ⟨Real.exp t, (Real.exp_pos t).le⟩

theorem aux_ne_zero_lem_282 (t : ℝ) : expNnrealDef_6 t ≠ 0 := NNReal.coe_ne_zero.1 (Real.exp_pos t).ne'

private theorem aux_le_lem_8041 {T : aux_sym_223} {ι : Type} [Fintype ι] (A B C : T.Sub ι) :
    T.rel (A ⊓ C) (B ⊓ C) ≤ T.rel A B := by
  refine le_of_eq_of_le (T.toAuxStruct318.aux_eq_lem_146 ?_) (T.toAuxStruct318.aux_le_lem_5168 inf_le_left B)
  rw [inf_comm B C, ← inf_assoc, inf_right_idem]

private theorem aux_eq_lem_14618 {T : aux_sym_223} {ι : Type} [Fintype ι] (φ : ℝ) (A B : T.Sub ι) :
    T.rel (T.aux_sym_3054 φ A) (T.aux_sym_3054 φ B) = T.rel A (T.aux_sym_3054 φ B) := by
  rw [aux_sym_223.aux_sym_3054, sup_comm]
  exact T.toAuxStruct318.aux_eq_lem_8750 (le_sup_right : _ ≤ B ⊔ _) A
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
  unfold ennrealNnrealSumDef_2
  have hj := tendsto_finset_sum Finset.univ fun j _ =>
    (aux_sym_223.tendsto_nhds_lem_95 (fun t => (D.R.T.C Unit).inf_mem aux_mem_lem_2553
      (D.R.T.aux_sym_7336 _ _ (D.R.mem _ (aux_sym_10855.scale (hx j) (Real.exp_pos t)))))
      (D.R.aux_lem_3740 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 (Z.of_prime_lem_61 hℓ D.R)
        (hx j) (b j))).2 φ
  rw [Finset.sum_const_zero] at hj
  exact hj
omit [DecidableEq ρ] in
theorem tendsto_nhds_lem_118 : Tendsto (matrixEnnrealNnrealDef D v S) atTop
    (𝓝 (∑ i : Fin n, D.R.T.rel (D.aux_sym_6286.aux_sym_2528 (S (i + 1)))
    (D.aux_sym_6286.aux_sym_2528 (S i) ⊔ aux_sym_139 (fun j => v j i) D.R.T.o))) := by
  unfold matrixEnnrealNnrealDef
  refine tendsto_finset_sum _ fun i _ => ?_
  refine (aux_sym_223.tendsto_nhds_lem_281 (D.aux_sym_6286.pure _).1.1 ((D.R.T.C ρ).sup_mem (D.aux_sym_6286.pure _).1.1
    (aux_mem_lem_2031 _ aux_mem_lem_2553))).congr fun φ => aux_eq_lem_14618 φ _ _
include hx h in
theorem exp_le_lem_56 (aux_sym_4395 : 0 ≤ ϑ) (t : ℝ) :
    D.R.T.rel ((aux_decl_369 (aux_sym_376 x b v (Real.exp t) ϑ).v fun i =>
        D.R.T.aux_sym_9569 (-(aux_sym_376 x b v (Real.exp t) ϑ).β i)
        (D.R.U ((aux_sym_376 x b v (Real.exp t) ϑ).x i))) ⊓ D.R.T.o.pow ρ)
      (low (D.aux_sym_6286.aux_sym_2528 (S 0)) (fun i : Fin n => aux_sym_139 (fun j => v j i) D.R.T.o) ϑ) ≤
        ennrealNnrealSumDef_2 D x b (ϑ * (n + 1)) t := by
  have ho : D.R.T.o ∈ D.R.T.C Unit := aux_mem_lem_2553
  set A₁ := aux_decl_369 (1 : Matrix ρ ρ ℤ) fun j =>
    D.R.T.aux_sym_9569 (Real.exp t * b j) (D.R.U ((x j).aux_sym_226 (Real.exp t))) with hA₁
  set A₂ := aux_decl_369 v fun i : Fin n => D.R.T.aux_sym_9569 (ϑ * ((i : ℕ) + 1)) D.R.T.o with hA₂
  set L := low (D.aux_sym_6286.aux_sym_2528 (S 0)) (fun i : Fin n => aux_sym_139 (fun j => v j i) D.R.T.o) ϑ
  have h_step_567 : A₂ ≤ D.R.T.o.pow ρ := aux_le_lem fun i => (aux_le_lem_1026 _ _).trans
    ((aux_sym_223.aux_lem_31648 _ ho).symm.le.trans (D.R.T.aux_sym_2354 _ (by positivity) _ aux_sym_223.aux_mem_lem_2553))
  have h_step_13151 : A₂ ≤ L := aux_le_lem fun i => by
    rw [← aux_eq_lem_12808 _ _ ho]
    exact le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ i) le_rfl))
  calc _ = D.R.T.rel ((A₁ ⊔ A₂) ⊓ D.R.T.o.pow ρ) L := by
        congr 2
        refine (eq_of_matrix_lem_54 _ _ _).trans ?_
        simp only [hA₁, hA₂, aux_sym_376, aux_sym_6661, Sum.elim_inl, Sum.elim_inr, neg_neg, D.R.U_zero]
    _ ≤ D.R.T.rel (A₁ ⊓ D.R.T.o.pow ρ) L + D.R.T.rel A₂ L :=
        (D.R.T.toAuxStruct318.aux_le_lem_5168 (le_of_eq (by
          rw [sup_comm A₁ A₂, sup_inf_assoc_of_le A₁ h_step_567, sup_comm])) _).trans
          (aux_le_lem_7190 _ _ _ _)
    _ = D.R.T.rel (aux_decl_369 1 fun j => D.R.expDef_6 (x j) (b j) t) L := by
        rw [D.R.T.aux_sym_7315 h_step_13151, add_zero, hA₁, matrix_eq_lem_182]
        rfl
    _ ≤ _ := (sum_le_of_matrix_lem_10 _ _ _ _).trans (Finset.sum_le_sum fun j _ => by
        refine (D.R.T.toAuxStruct318.aux_le_lem_9646 _ ?_).trans
          ((D.R.T.toAuxStruct318.eq_of_matrix_lem_384 _ _ _).trans_le
            (D.R.T.toAuxStruct318.aux_le_lem_9646 _ le_sup_left))
        rw [aux_sym_223.aux_sym_3054, AuxStruct26.Sub.of_matrix_lem_4]
        refine sup_le (le_sup_of_le_left (le_sup_of_le_left ?_)) (le_sup_of_le_right ?_)
        · rw [← D.fld_2462 _ _ (hx j)]
          refine (aux_le_lem_2350 D.aux_sym_6286 (fun j' => (1 : Matrix ρ ρ ℤ) j' j) _).trans
            (D.aux_sym_6286.aux_sym_2528.monotone ?_)
          rw [h.zero]
          simpa [Matrix.one_apply] using
            le_of_matrix_lem_119 (1 : Matrix ρ ρ ℚ) (fun j => (Z.F (x j)).step (b j)) j
        · rw [aux_sym_223.aux_eq_lem_16223, aux_sym_223.aux_lem_31648 _ ho]
          exact aux_le_lem_1026 _ _)
include hx h aux_sym_4395 hℓ in
theorem exp_ennreal_le_lem_5 (t : ℝ) : matrixEnnrealNnrealDef D v S ϑ ≤
    ENNReal.ofReal (Z.J (aux_sym_376 x b v (Real.exp t) ϑ) - Z.Δ ℓ (aux_sym_376 x b v (Real.exp t) ϑ)) +
      ennrealNnrealSumDef_2 D x b (ϑ * (n + 1)) t := by
  have hs : (aux_sym_376 x b v (Real.exp t) ϑ).AuxNs91 aux_sym_1917.AuxNs392 := exp_lem_70 hx t
  obtain ⟨B, aux_sym_10764, hB⟩ := aux_lem_32668 hℓ D hs
  rw [exp_eq_lem_16 hx t] at aux_sym_10764
  have h_step_36098 : ∀ k, D.R.T.AuxNs94 (D.aux_sym_6286.aux_sym_2528 (S k)) := fun k => (D.aux_sym_6286.pure _).1
  have h_step_38647 : ∀ i : Fin n, aux_sym_139 (fun j => v j i) D.R.T.o ≤ D.aux_sym_6286.aux_sym_2528 (S (i + 1)) := fun i => by
    rw [← aux_eq_lem_16223 D.R.T.o, ← D.aux_sym_6286.aux_eq_lem_9487 Z.rep.mass]
    exact (aux_le_lem_2350 D.aux_sym_6286 _ _).trans (D.aux_sym_6286.aux_sym_2528.monotone (h.aux_le_lem_4524 i))
  have hB' : ∀ k ≤ n, D.R.T.aux_sym_9569 (ϑ * k) (D.aux_sym_6286.aux_sym_2528 (S k)) ≤ B ⊓ D.R.T.o.pow ρ := fun k hk => by
    have hk₀ : (0 : ℝ) ≤ ϑ * k := by positivity
    refine le_inf ?_ ((D.R.T.aux_sym_2354 _ hk₀ _ (h_step_36098 k).1).trans (h_step_36098 k).2.1)
    have hk₁ := aux_sym_10764 (-(ϑ * k))
    rw [neg_neg] at hk₁
    refine le_trans ((aux_sym_223.aux_sym_4375 _ (h_step_36098 k).1 (D.aux_sym_6286.pure _).1.1).2
      (D.aux_sym_6286.aux_sym_2528.monotone (h.matrix_le_lem_14 (aux_ne_zero_lem_282 t) aux_sym_4395 hk le_rfl))) hk₁
  have hle := sum_le_lem_252 h_step_36098 (fun i k hik hk => D.aux_sym_6286.aux_sym_2528.monotone (h.mono hik hk))
    (fun _ => aux_mem_lem_2031 _ aux_mem_lem_2553) h_step_38647 aux_sym_4395.le hB'
  exact hle.trans ((D.R.T.toAuxStruct318.aux_le_lem_7259 _ _ _).trans
    (add_le_add ((aux_le_lem_8041 _ _ _).trans hB.le) (exp_le_lem_56 (D := D) hx h aux_sym_4395.le t)))
end Local

include hx h aux_sym_4395 in
theorem matrix_log_le_of_finset_lem (D : ∀ ℓ : Nat.Primes, Z.aux_sym_141 ℓ) (P : Finset Nat.Primes) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ w ∈ matrixSumDef_4 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) fun k =>
      Sum.elim (fun j => aux_sym_3844.aux_sym_6360 ((Z.F (x j)).step (b j)))
        (fun i : Fin n => aux_sym_3844.aux_sym_6360 (S (i + 1)) - aux_sym_3844.aux_sym_6360 (S i)) k + ε,
      ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * matrixEnnrealNnrealDef (D ℓ) v S ϑ ≤
        ENNReal.ofReal (matrixLogSumDef (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) w) + ENNReal.ofReal ε := by
  have hε₂ : 0 < ε / 2 := half_pos hε
  have h_step_44703 := (tendsto_order.1 (tendsto_finset_sum P fun ℓ _ => ENNReal.Tendsto.const_mul
    (a := .ofReal (Real.log ℓ)) (tendsto_nhds_lem_182 (D := D ℓ) (b := b) hx ℓ.2 (ϑ * (n + 1)))
      (Or.inr ENNReal.ofReal_ne_top))).2
      (ENNReal.ofReal (ε / 2)) (by simpa using hε₂)
  obtain ⟨t, ht₁, ht₂⟩ := (h_step_44703.and (Filter.eventually_all.2 fun j => (tendsto_order.1
    (tendsto_nhds_lem_296 (Z.F (x j)) (b j) (c := ϑ * n + 1) (by positivity))).2 _
      (lt_add_of_pos_right _ hε))).exists
  set s := aux_sym_376 x b v (Real.exp t) ϑ
  have hs : s.AuxNs91 aux_sym_1917.AuxNs392 := exp_lem_70 hx t
  obtain ⟨sh, w, h_step_45126, hw, h_step_7159⟩ := Z.model.aux_sym_1155.star s hs (P.map (.subtype _))
    (fun _ hℓ => (Finset.mem_map.1 hℓ).elim fun p hp => hp.2 ▸ p.2) (ε / 2) hε₂
  have h_step_46906 : ∀ β', aux_sym_1282 (Matrix.fromCols 1 v) (nnrealDef_195 n (fun j => Z.F (x j)) (expNnrealDef_6 t))
      (aux_sym_6661 n b (expNnrealDef_6 t) ϑ) + ∑ i, sh i * (β' i - aux_sym_6661 n b (expNnrealDef_6 t) ϑ i) ≤
        aux_sym_1282 (Matrix.fromCols 1 v) (nnrealDef_195 n (fun j => Z.F (x j)) (expNnrealDef_6 t)) β' := fun β' => by
    have e := h_step_45126 β'
    dsimp only at e
    rw [aux_eq_lem_6827 hs, aux_eq_lem_6827 (s := s.aux_sym_2890 β') hs] at e
    rw [← exp_eq_lem_16 hx t]
    exact e
  refine ⟨w, mem_of_matrix_lem_50 hw fun k => ?_, ?_⟩
  · rcases k with j | i
    · exact (h.aux_le_lem_4324 (aux_ne_zero_lem_282 t) aux_sym_4395 Z.rep.mass h_step_46906 j).trans (ht₂ j).le
    · exact (h.aux_le_lem_9688 (aux_ne_zero_lem_282 t) aux_sym_4395 Z.rep.mass h_step_46906 i).trans (le_add_of_nonneg_right hε.le)
  calc _ ≤ ENNReal.ofReal (∑ ℓ ∈ P, Real.log ℓ * (Z.J s - Z.Δ ℓ s)) +
        ∑ ℓ ∈ P, ENNReal.ofReal (Real.log ℓ) * ennrealNnrealSumDef_2 (D ℓ) x b (ϑ * (n + 1)) t := by
        rw [ENNReal.ofReal_sum_of_nonneg fun (ℓ : Nat.Primes) _ => mul_nonneg
          (Real.log_natCast_nonneg _) (sub_nonneg.2 (Z.model.aux_sym_1155.le ℓ ℓ.2 _ hs)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ℓ _ => ?_
        rw [ENNReal.ofReal_mul (Real.log_natCast_nonneg _), ← mul_add]
        gcongr
        exact exp_ennreal_le_lem_5 (D := D ℓ) hx h aux_sym_4395 ℓ.2 t
    _ ≤ ENNReal.ofReal (matrixLogSumDef _ w + ε / 2) +
        ENNReal.ofReal (ε / 2) := add_le_add (ENNReal.ofReal_le_ofReal
          ((Finset.sum_map P (.subtype _) fun ℓ : ℕ => Real.log ℓ * (Z.J s - Z.Δ ℓ s)).symm.trans_le
            h_step_7159)) ht₁.le
    _ ≤ _ := by
        refine (add_le_add ENNReal.ofReal_add_le le_rfl).trans_eq ?_
        rw [add_assoc, ← ENNReal.ofReal_add hε₂.le hε₂.le, add_halves]
        rfl
end AuxNs2512
end aux_sym_4249
