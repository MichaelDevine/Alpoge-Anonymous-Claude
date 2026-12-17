module
public import Proofs.Measure.MeasureIntegrableIntegral63
public import Proofs.Matrix.MatrixSubmoduleFilterLe

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs1079

variable (Z : aux_sym_142) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : AuxNs5217 aux_sym_1917.AuxNs392 (Z.Δ ℓ)) (hp : finsetDef_222 aux_sym_1917.AuxNs392 (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem aux_lem_23654 {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs392) (β : ℝ) : R.T.AuxNs94 (R.aux_sym_7026 x β) :=
  (R.aux_lem_23654 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 hp hx β).1

theorem le_of_matrix_lem_121 (v : Matrix ρ κ ℤ) {x : κ → aux_sym_1917 aux_sym_247} (hx : ∀ i, (x i).AuxNs392) (b : κ → ℝ) :
    AuxStruct26.Sub.aux_decl_369 v (fun i => R.aux_sym_7026 (x i) (b i)) ∈ R.T.C ρ ∧
      AuxStruct26.Sub.aux_decl_369 v (fun i => R.aux_sym_7026 (x i) (b i)) ≤ R.T.o.pow ρ := by
  have hr := fun i => aux_lem_23654 Z hℓ R hp (hx i) (b i)
  refine ⟨?_, le_of_matrix_lem_72 v fun i => by simpa only [AuxStruct26.Sub.aux_eq_lem_16223] using (hr i).2.1⟩
  exact Finset.sup_induction (R.T.bot_mem' ρ) (fun _ h _ h' => (R.T.C ρ).supClosed h h')
    fun i _ => R.T.matrix_fld_28 _ _ (hr i).1

theorem integral_card_lt_lem_2 [DecidableEq ρ] {s : aux_sym_10109 aux_sym_247 ρ κ} (hs : s.AuxNs91 aux_sym_1917.AuxNs392) :
    ∫ b, (R.T.aux_sym_332 (R.T.aux_decl_279 (R.aux_sym_8456 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  have hΔ := Z.model.of_prime_lem_7 hℓ
  have hB := R.integrable_integral_le_lem_5 aux_sym_10855 hΔ.aux_sym_8186 hp s hs
  have aux_sym_9897 : ∀ ξ, 0 < ξ → (s.aux_sym_226 ξ).AuxNs91 aux_sym_1917.AuxNs392 := fun ξ hξ =>
    ⟨fun i => aux_sym_10855.scale (hs.1 i) hξ, hs.2⟩
  have hm := fun r : ℝ => le_of_matrix_lem_121 Z hℓ R hp s.v hs.1 fun i => r - s.β i
  apply le_antisymm
  ·
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone
      (fun n : ℕ => (hB.2 (n + 1) 1 (by positivity) one_pos).1) hB.1
      (.of_forall fun r n m hnm => sub_le_sub_right (aux_lem_25172 (hm r).1 (hm r).2
        (Nat.cast_add_one_pos n) (Nat.cast_add_one_pos m) (by simpa)) _)
      (.of_forall fun r => ((aux_sym_223.tendsto_nhds_le_lem_5 (hm r).1 (hm r).2).2.2.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).sub_const _)) fun n =>
      aux_le_lem_7346 fun ξ hξ => (hB.2 _ ξ (by positivity) hξ).2.1.trans
        ((hΔ.le _ (aux_sym_9897 ξ hξ)).trans_eq (Z.model.scale s ξ hξ hs))
  ·
    obtain ⟨C, hC⟩ := aux_le_lem_6962 s.v
    refine aux_le_lem_7346 (C := C / Real.log ℓ) fun ξ hξ => ?_
    have h := log_le_lem_814 Z hℓ (aux_sym_9897 ξ hξ) hC
    rw [Z.model.scale s ξ hξ hs, ← le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))] at h
    linarith [(hB.2 1 ξ one_pos hξ).2.2]

variable (v : Matrix ρ κ ℤ) {x : κ → aux_sym_1917 aux_sym_247} (hx : ∀ i, (x i).AuxNs392) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def auxDef_12970 (t : ℝ) : ℝ := R.T.aux_sym_332 (R.T.aux_decl_279 (AuxStruct26.Sub.aux_decl_369 v fun i => R.aux_sym_7026 (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def auxDef_13151 (t : ℝ) : ℝ := aux_sym_3844.aux_sym_6360 (M := Z.M) (AuxStruct26.Sub.aux_decl_369 (aux_sym_9362 ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem aux_lem_4745 : Antitone (auxDef_12970 Z R v x b) := fun t t' h => by
  have m := fun t : ℝ => le_of_matrix_lem_121 Z hℓ R hp v hx fun i => t + b i
  exact aux_le_lem_9402 (m t').1 (m t).1 (m t).2 (aux_le_lem_24 v fun i =>
    R.aux_lem_6630 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 hp (hx i) (by linarith))

omit hℓ hp hx in
theorem aux_lem_6063 : Antitone (auxDef_13151 Z v x b) := fun t t' h =>
  aux_sym_3844.aux_le_lem_1915 (aux_le_lem_24 _ fun i => (Z.F (x i)).anti (by linarith))

theorem norm_sum_le_lem_25 {ε : ℝ} (hε : 0 < ε) : auxDef_12970 Z R v x b (-ε) - auxDef_12970 Z R v x b 0 ≤
    ∑ i, (auxDef_3573 (x i).norm (b i - ε) - auxDef_3573 (x i).norm (b i)) := by
  have hr := fun i t => R.aux_lem_23654 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 hp (hx i) t
  refine (sum_le_of_matrix_lem_7 v (fun i => (hr i _).1) (fun i => (hr i _).1) fun i =>
    R.aux_lem_6630 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 hp (hx i) (by linarith)).trans_eq
      (Finset.sum_congr rfl fun i _ => ?_)
  rw [(hr i _).2, (hr i _).2, neg_add_eq_sub, zero_add]

omit hℓ hp in
theorem norm_sum_le_lem_7 {ε : ℝ} (hε : 0 < ε) : auxDef_13151 Z v x b (-ε) - auxDef_13151 Z v x b 0 ≤
    ∑ i, (auxDef_3573 (x i).norm (b i - ε) - auxDef_3573 (x i).norm (b i)) := by
  refine (sum_le_of_matrix_lem_11 (M := Z.M) (aux_sym_9362 ℚ v) fun i => (Z.F (x i)).anti (by linarith)).trans_eq
    (Finset.sum_congr rfl fun i _ => ?_)
  simp only [Z.rep.aux_eq_lem_13720 aux_sym_10855 Z.model (hx i), neg_add_eq_sub, zero_add]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def aux_sym_23 (δ : ℝ) : aux_sym_10109 aux_sym_247 ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => aux_sym_1917.aux_sym_256, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem aux_lem_7207 (δ : ℝ) : (aux_sym_23 v x b δ).AuxNs91 aux_sym_1917.AuxNs392 :=
  ⟨fun | .inl i => hx i | .inr _ => aux_sym_10855.zero,
    fun j => ⟨.inr j, fun j' => by simp [aux_sym_23, Matrix.one_apply]⟩⟩

theorem card_le_lem_190 (δ t : ℝ) : R.T.aux_sym_332 (R.T.aux_decl_279 (R.aux_sym_8456 (aux_sym_23 v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else auxDef_12970 Z R v x b t := by
  simp only [AuxNs5217.aux_sym_8456, aux_sym_23]
  rw [matrix_eq_lem_248 (V := R.aux_sym_7026 aux_sym_1917.aux_sym_256 (t - δ)) v fun _ => rfl,
    R.aux_lem_24775 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 hp]
  by_cases h : t ≤ δ
  · simp [h, sup_eq_right.2 (le_of_matrix_lem_121 Z hℓ R hp v hx _).2, card_eq_lem_189]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

omit hℓ hp hx in
theorem card_le_lem_429 (δ t : ℝ) : matrixCardDef_6 (aux_sym_23 v x b δ).v (fun i => Z.F ((aux_sym_23 v x b δ).x i)) (aux_sym_23 v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else auxDef_13151 Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  simp only [matrixCardDef_6, eq_of_matrix_lem_784, aux_sym_23, aux_sym_9362, Matrix.fromCols_map,
    Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [matrix_eq_lem_248 (V := (Z.F aux_sym_1917.aux_sym_256).step (t - δ)) _ fun _ => rfl, Z.rep.zero,
    aux_sym_6440.aux_sym_8603]
  by_cases h : t ≤ δ
  · simp [h, aux_sym_3844.aux_eq_lem_930, Z.rep.mass]
  · simp [h, show ¬t - δ ≤ 0 by linarith]
    rfl

theorem integral_eq_lem_79 {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, auxDef_12970 Z R v x b r = ∫ r in s..t, auxDef_13151 Z v x b r := by
  have aux_sym_6589 := aux_lem_7207 v hx b
  refine integral_eq_of_integrable_lem_2 (m := Fintype.card ρ)
    (e := fun r => if r < 0 then (Fintype.card ρ : ℝ) else 0)
    (aux_lem_4745 Z hℓ R hp v hx b) (aux_lem_6063 Z v b)
    (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h <;>
    simp only [← card_le_lem_190 Z hℓ R hp v hx b, ← card_le_lem_429 Z v b]
  · exact (R.integrable_integral_le_lem_5 aux_sym_10855 (Z.model.of_prime_lem_7 hℓ).aux_sym_8186 hp _ (aux_sym_6589 δ)).1
  · exact integrable_lem_32 Z.rep.mass (aux_sym_6589 δ).2 _ _
  · rw [integral_card_lt_lem_2 Z hℓ R hp (aux_sym_6589 δ), ← Z.rep.deg _ (aux_sym_6589 δ), integralCardDef]
    simp only [Finite.of_fintype, ↓reduceDIte, matrixCardDef_6]
    convert rfl
end Cut

theorem aux_eq_lem_10711 : auxDef_12970 Z R v x b 0 = auxDef_13151 Z v x b 0 := by
  classical
  have hu : Tendsto (fun ε => ∑ i, (auxDef_3573 (x i).norm (b i - ε) - auxDef_3573 (x i).norm (b i)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      (tendsto_nhds_lem_257 (x i).norm (b i)).sub_const (auxDef_3573 (x i).norm (b i))
  have hf := aux_lem_4745 Z hℓ R hp v hx b
  have hg := aux_lem_6063 Z v (x := x) b
  exact le_antisymm (le_of_integral_tendsto_lem_2 hf hg (integral_eq_lem_79 Z hℓ R hp v hx b) hu
      fun _ => norm_sum_le_lem_7 Z v hx b)
    (le_of_integral_tendsto_lem_2 hg hf (fun h => (integral_eq_lem_79 Z hℓ R hp v hx b h).symm) hu
      fun _ => norm_sum_le_lem_25 Z hℓ R hp v hx b)

end aux_sym_4249.AuxNs1079
