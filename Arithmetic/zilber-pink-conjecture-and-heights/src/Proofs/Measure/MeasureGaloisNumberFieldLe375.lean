module
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.Measure.MeasureZmodDist67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs216
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_sum_le_of_finset_lem_10 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} (s : Finset σ)
    (u v : σ → X) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ k ∈ s, dist (u k) (v k) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

theorem sum_le_lem_402 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {σ : Type} (s : Finset σ)
    (u : σ → X) : aux_sym_2804 (aux_sym_4518 s u) ≤ ∑ k ∈ s, aux_sym_2804 (u k) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have hb := dist_lem_19 (u i) (List.foldr (· ⊞₂ ·) 0 (List.map u l)) (0 : X) 0
    rw [show (0 : X) ⊞₂ 0 = 0 from aux_sym_10020.aux_sym_4274 0] at hb
    exact hb.trans (add_le_add le_rfl ih)

theorem log_le_lem_523 {Γ : Type} {Z : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z) {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H Z ≤ Real.log N := by
  haveI : Fintype (Set.range Z) := aux_sym_5944.aux_lem_204.fintype
  obtain ⟨I, hI⟩ := aux_sym_5944
  let Z₁ : aux_sym_1797 → Set.range Z := fun o => ⟨Z o, o, rfl⟩
  have hI₁ : DependsOn Z₁ (I : Set aux_sym_247) := fun x y hxy => Subtype.ext (hI hxy)
  have hmono : H Z ≤ H Z₁ := aux_le_lem_9674 ⟨I, hI₁⟩ fun ω ω' h => congrArg Subtype.val h
  have hcard : H Z₁ ≤ Real.log (Fintype.card (Set.range Z)) := by
    rw [aux_sym_1069.eq_of_finset_lem_220 hI₁]
    exact aux_sym_10343.log_card_le_lem_38 _
  have hc : Fintype.card (Set.range Z) = (Set.range Z).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  rw [hc] at hcard
  refine hmono.trans (hcard.trans ?_)
  rcases Nat.eq_zero_or_pos (Set.range Z).ncard with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hN)

theorem dist_le_of_nnreal_lem_32 {h : AuxStruct6 L} {κ : Type} [Fintype κ] {Γ : Type} (Z Z' : κ → aux_sym_1797 → Γ) (aux_sym_5944 : ∀ α, Loc (Z α))
    (hZ' : ∀ α, Loc (Z' α)) {N : ℕ} (hN : ∀ α, (Set.range (Z α)).ncard ≤ N)
    (hN' : ∀ α, (Set.range (Z' α)).ncard ≤ N) {τ' : ℝ} (h0 : 0 ≤ τ') (h1 : τ' ≤ 1)
    (hτ : ∀ α, aux_sym_297 (fun o => Z α o ≠ Z' α o) ≤ τ') (t : κ → ℝ≥0) :
    dist (aux_sym_4646 h.W Z t) (aux_sym_4646 h.W Z' t) ≤ ∑ α, (t α : ℝ) * (2 * aux_sym_406 τ' (Real.log N)) := by
  unfold aux_sym_4646
  refine (dist_sum_le_of_finset_lem_10 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [aux_sym_10020.dist_eq_of_nnreal_lem]
  exact mul_le_mul_of_nonneg_left (dist_log_le_lem_18 h.W (aux_sym_5944 α) (hZ' α) (hN α) (hN' α) h0 h1 (hτ α))
    (NNReal.coe_nonneg _)

theorem log_sqrt_le_of_nnreal_lem_2 {h : AuxStruct6 L} {κ : Type} [Fintype κ] {Γ : Type} (Z : κ → aux_sym_1797 → Γ) (aux_sym_5944 : ∀ α, Loc (Z α)) {N : ℕ}
    (hN1 : 1 ≤ N) (hN : ∀ α, (Set.range (Z α)).ncard ≤ N) (t : κ → ℝ≥0) :
    aux_sym_2804 (aux_sym_4646 h.W Z t) ≤ ∑ α, (t α : ℝ) * Real.sqrt (Real.log N) := by
  unfold aux_sym_4646
  refine (sum_le_lem_402 _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [aux_eq_lem_14871]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  have h2 := aux_eq_lem_12804 (W := h.W) (aux_sym_5944 α)
  calc aux_sym_2804 (aux_sym_9505 h.W (Z α)) = Real.sqrt (H (Z α)) := by rw [← h2, Real.sqrt_sq (aux_sym_6881 _)]
    _ ≤ Real.sqrt (Real.log N) := Real.sqrt_le_sqrt (log_le_lem_523    (aux_sym_5944 α) (hN α))

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs216
