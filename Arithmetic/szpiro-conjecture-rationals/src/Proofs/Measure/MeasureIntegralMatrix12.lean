module

public import Proofs.Measure.MeasureIntegrableIntegral7
public import Proofs.Matrix.MatrixSubmoduleTendstoLe

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs1079

variable (Z : aux_sym_142) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : AuxNs5217 aux_sym_1917.AuxNs392 (Z.Δ ℓ)) (hp : finsetDef_222 aux_sym_1917.AuxNs392 (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem aux_lem_23654 {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (β : ℝ) : R.T.AuxNs94 (R.aux_sym_7026 x β) :=
  (R.aux_lem_23654 aux_sym_10855 (Z.model.aux_sym_1155.aux_sym_8186 ℓ hℓ) hp hx β).1

theorem le_of_matrix_lem_121 (v : Matrix ρ κ ℤ) {x : κ → aux_sym_1917 aux_sym_247} (hx : ∀ i, (x i).AuxNs392) (b : κ → ℝ) :
    AuxStruct26.Sub.aux_decl_369 v (fun i => R.aux_sym_7026 (x i) (b i)) ∈ R.T.C ρ ∧
      AuxStruct26.Sub.aux_decl_369 v (fun i => R.aux_sym_7026 (x i) (b i)) ≤ R.T.o.pow ρ :=
  ⟨aux_sym_223.mem_of_matrix_lem_32 v fun i => (aux_lem_23654 Z hℓ R hp (hx i) _).1,
    le_of_matrix_lem_72 v fun i => (aux_lem_23654 Z hℓ R hp (hx i) _).2.1.trans (AuxStruct26.Sub.aux_eq_lem_16223 _).le⟩

theorem integral_card_lt_lem_2 [DecidableEq ρ] {s : aux_sym_10109 aux_sym_247 ρ κ} (hs : s.AuxNs91 aux_sym_1917.AuxNs392) :
    ∫ b, (R.T.aux_sym_332 (R.T.aux_decl_279 (R.aux_sym_8456 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  obtain ⟨int, aux_sym_5639⟩ := R.integrable_integral_le_lem_5 aux_sym_10855 (Z.model.aux_sym_1155.aux_sym_8186 ℓ hℓ) hp s hs
  have valid : ∀ {ξ : ℝ}, 0 < ξ → (s.aux_sym_226 ξ).AuxNs91 aux_sym_1917.AuxNs392 :=
    fun hξ => ⟨fun i => aux_sym_10855.scale (hs.1 i) hξ, hs.2⟩
  refine le_antisymm ?_ ?_
  ·
    have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => n.cast_add_one_pos
    have mem := fun b => le_of_matrix_lem_121 Z hℓ R hp s.v hs.1 fun i => b - s.β i
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone (fun n : ℕ => (aux_sym_5639 _ 1 (pos n) one_pos).1) int
      (.of_forall fun b n n' h => ?_) (.of_forall fun b => ?_)) fun n => aux_le_lem_7346 fun ξ hξ =>
        (aux_sym_5639 _ ξ (pos n) hξ).2.1.trans ((Z.model.aux_sym_1155.le ℓ hℓ _ (valid hξ)).trans (Z.model.scale s ξ hξ hs).le)
    · exact sub_le_sub_right (aux_lem_25172 (mem b).1 (mem b).2 (pos n) (pos n') (by simpa using h)) _
    · exact ((aux_sym_223.tendsto_nhds_le_lem_5 (mem b).1 (mem b).2).2.2.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub_const _
  ·
    obtain ⟨C, hC⟩ := aux_le_lem_6962 s.v
    refine aux_le_lem_7346 (C := C / Real.log ℓ) fun ξ hξ => le_trans ?_ (aux_sym_5639 1 ξ one_pos hξ).2.2
    rw [← Z.model.scale s ξ hξ hs, sub_le_comm, le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))]
    exact log_le_lem_814 Z hℓ (valid hξ) hC

variable (v : Matrix ρ κ ℤ) {x : κ → aux_sym_1917 aux_sym_247} (hx : ∀ i, (x i).AuxNs392) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def auxDef_12970 (t : ℝ) : ℝ := R.T.aux_sym_332 (R.T.aux_decl_279 (AuxStruct26.Sub.aux_decl_369 v fun i => R.aux_sym_7026 (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def auxDef_13151 (t : ℝ) : ℝ := aux_sym_3844.aux_sym_6360 (M := Z.M) (AuxStruct26.Sub.aux_decl_369 (aux_sym_9362 ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem aux_lem_4745 : Antitone (auxDef_12970 Z R v x b) := fun _ _ h =>
  aux_le_lem_9402 (le_of_matrix_lem_121 Z hℓ R hp v hx _).1 (le_of_matrix_lem_121 Z hℓ R hp v hx _).1 (le_of_matrix_lem_121 Z hℓ R hp v hx _).2
    (aux_le_lem_24 v fun i => R.aux_lem_6630 aux_sym_10855 (Z.model.aux_sym_1155.aux_sym_8186 ℓ hℓ) hp (hx i) (add_le_add h le_rfl))

omit hℓ hp hx in
theorem aux_lem_6063 : Antitone (auxDef_13151 Z v x b) := fun _ _ h =>
  aux_sym_3844.aux_le_lem_1915 (aux_le_lem_24 _ fun i => (Z.F (x i)).anti (add_le_add h le_rfl))

theorem norm_sum_le_lem_25 {ε : ℝ} (hε : 0 < ε) : auxDef_12970 Z R v x b (-ε) - auxDef_12970 Z R v x b 0 ≤
    ∑ i, (auxDef_3573 (x i).norm (b i - ε) - auxDef_3573 (x i).norm (b i)) := by
  have hf := Z.model.aux_sym_1155.aux_sym_8186 ℓ hℓ
  refine (sum_le_of_matrix_lem_7 v (fun i => aux_lem_23654 Z hℓ R hp (hx i) _) (fun i => aux_lem_23654 Z hℓ R hp (hx i) _)
    fun i => R.aux_lem_6630 aux_sym_10855 hf hp (hx i) (by linarith)).trans_eq ?_
  simp only [(R.aux_lem_23654 aux_sym_10855 hf hp (hx _) _).2, zero_add, neg_add_eq_sub]

omit hℓ hp in
theorem norm_sum_le_lem_7 {ε : ℝ} (hε : 0 < ε) : auxDef_13151 Z v x b (-ε) - auxDef_13151 Z v x b 0 ≤
    ∑ i, (auxDef_3573 (x i).norm (b i - ε) - auxDef_3573 (x i).norm (b i)) := by
  refine (sum_le_of_matrix_lem_11 _ fun i => (Z.F (x i)).anti (by linarith)).trans_eq ?_
  simp only [Z.rep.aux_eq_lem_13720 aux_sym_10855 Z.model (hx _), zero_add, neg_add_eq_sub]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def aux_sym_23 (δ : ℝ) : aux_sym_10109 aux_sym_247 ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => aux_sym_1917.aux_sym_256, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem aux_lem_7207 (δ : ℝ) : (aux_sym_23 v x b δ).AuxNs91 aux_sym_1917.AuxNs392 :=
  ⟨by rintro (i | j); exacts [hx i, aux_sym_10855.zero], fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩⟩

theorem card_le_lem_190 (δ t : ℝ) : R.T.aux_sym_332 (R.T.aux_decl_279 (R.aux_sym_8456 (aux_sym_23 v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else auxDef_12970 Z R v x b t := by
  rw [AuxNs5217.aux_sym_8456, aux_sym_23, matrix_eq_lem_248 v fun _ => R.aux_lem_24775 aux_sym_10855 (Z.model.aux_sym_1155.aux_sym_8186 ℓ hℓ) hp (t - δ)]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  split_ifs
  · rw [sup_eq_right.2 (le_of_matrix_lem_121 Z hℓ R hp v hx _).2, card_eq_lem_189]
  · rw [AuxStruct26.Sub.aux_eq_lem_4696, sup_bot_eq, auxDef_12970]

omit hℓ hp hx in
theorem card_le_lem_429 (δ t : ℝ) : matrixCardDef_6 (aux_sym_23 v x b δ).v (fun i => Z.F ((aux_sym_23 v x b δ).x i)) (aux_sym_23 v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else auxDef_13151 Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  have e : aux_sym_9362 ℚ (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) = Matrix.fromCols (aux_sym_9362 ℚ v) 1 := by
    rw [aux_sym_9362, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [matrixCardDef_6, eq_of_matrix_lem_784, aux_sym_23, e, matrix_eq_lem_248 (V := (Z.F aux_sym_1917.aux_sym_256).step (t - δ)) _ fun _ => rfl,
    Z.rep.zero, aux_sym_6440.aux_sym_8603]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  congr 1
  split_ifs
  · rw [AuxStruct26.Sub.aux_eq_lem_10144, sup_top_eq, aux_sym_3844.aux_eq_lem_930, Z.rep.mass, mul_one]
  · rw [AuxStruct26.Sub.aux_eq_lem_4696, sup_bot_eq, auxDef_13151]

theorem integral_eq_lem_79 {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, auxDef_12970 Z R v x b r = ∫ r in s..t, auxDef_13151 Z v x b r := by
  refine integral_eq_of_integrable_lem_2 (e := fun t => if t < 0 then (Fintype.card ρ : ℝ) else 0) (m := Fintype.card ρ)
    (aux_lem_4745 Z hℓ R hp v hx b) (aux_lem_6063 Z v b) (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h
  · simpa only [card_le_lem_190 Z hℓ R hp v hx] using
      (R.integrable_integral_le_lem_5 aux_sym_10855 (Z.model.aux_sym_1155.aux_sym_8186 ℓ hℓ) hp _ (aux_lem_7207 v hx b δ)).1
  · simp only [← card_le_lem_429]
    exact integrable_lem_32 Z.rep.mass (aux_lem_7207 v hx b δ).2 _ _
  · simp only [← card_le_lem_429, ← card_le_lem_190 Z hℓ R hp v hx]
    rw [integral_card_lt_lem_2 Z hℓ R hp (aux_lem_7207 v hx b δ), ← Z.rep.deg _ (aux_lem_7207 v hx b δ), aux_eq_lem_11755, aux_sym_1282]
end Cut

theorem aux_eq_lem_10711 : auxDef_12970 Z R v x b 0 = auxDef_13151 Z v x b 0 := by
  classical
  have tail := tendsto_finsetSum Finset.univ fun i _ =>
    (tendsto_nhds_lem_257 (x i).norm (b i)).sub_const (auxDef_3573 (x i).norm (b i))
  simp only [sub_self, Finset.sum_const_zero] at tail
  exact le_antisymm
    (le_of_integral_tendsto_lem_2 (aux_lem_4745 Z hℓ R hp v hx b) (aux_lem_6063 Z v b)
      (integral_eq_lem_79 Z hℓ R hp v hx b) tail fun _ => norm_sum_le_lem_7 Z v hx b)
    (le_of_integral_tendsto_lem_2 (aux_lem_6063 Z v b) (aux_lem_4745 Z hℓ R hp v hx b)
      (fun h => (integral_eq_lem_79 Z hℓ R hp v hx b h).symm) tail fun _ => norm_sum_le_lem_25 Z hℓ R hp v hx b)

end aux_sym_4249.AuxNs1079
