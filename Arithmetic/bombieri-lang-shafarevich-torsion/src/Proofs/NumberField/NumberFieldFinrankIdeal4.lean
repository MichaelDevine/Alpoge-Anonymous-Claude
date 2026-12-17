import Proofs.General.AuxLemmas146
import Proofs.Galois.GaloisIntermediateFieldNumberField10
import Proofs.NumberField.NumberFieldMvpolyPolyDefs3
import Proofs.NumberField.NumberFieldMatrixFinrankEq
import Proofs.General.AuxLemmas

namespace aux_sym_5167.AuxNs2305.AuxNs705
open aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs4886 aux_sym_5167.aux_sym_6953.AuxNs108 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2305.AuxNs6858 aux_sym_5167.AuxNs2305.AuxNs3864 aux_sym_5167.AuxNs2305.AuxNs2522
open AuxNs4304 AuxNs4304.AuxNs108 NumberField Module
open scoped Nat

open AuxNs1936 in
theorem aux_sym_6007 : AuxNs108.AuxStruct341 := ⟨aux_lem_53, aux_sym_6231, aux_sym_8998, aux_sym_7636, aux_sym_2087, aux_lem_547,
  aux_sym_6201, aux_sym_1397, aux_sym_10266, aux_sym_4346, aux_sym_683, aux_sym_6453, _, _, AuxNs3063.aux_sym_11008⟩

private theorem log_le_lem_509 (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| := by
  rw [Real.log_abs]
  exact Real.log_intCast_nonneg _

theorem aux_lem_31198 (G M : ℕ) (M₀ : M ≠ 0) (hM : (ack 9 (G + 5))! ∣ M) : AuxNs1855 G M fun d => ack 23 (G + M + d + 5) := by
  intro L _ _ z
  obtain ⟨y, hy, e⟩ := z.aux_eq_lem_3504 M₀
  have h := (aux_lem_8926 G 0).2 M (Nat.pos_of_ne_zero M₀) hM z.Ω z.aux_sym_5808 L z.i y hy
  have le : ((G + 2 : ℕ) : ℝ) ≤ ack 23 (G + M + finrank ℚ L + 5) :=
    Nat.cast_le.2 (le_trans (by omega) (lt_ack_right _ _).le)
  have D₀ := log_le_lem_509 L
  simp only [add_zero, Nat.cast_zero, zero_add, div_one, e] at h
  push_cast at le
  nlinarith [mul_le_mul_of_nonneg_right le D₀, Height.logHeight_nonneg z.y, mul_nonneg G.cast_nonneg D₀]

private theorem aux_le_lem_2545 {H M₀ C : ℕ → ℕ} (h : aux_sym_8606 H) (hM : ∀ t, M₀ t ≤ H t) (hC : ∀ t, C t ≤ H t) (g d : ℕ) :
    g * ((auxDef_11822 (fun G => (M₀ G)!) C g d + 7) * auxDef_11822 (fun G => (M₀ G)!) C g d) ≤ H^[200] (g + d) := by
  have hg : g ≤ H^[0] (g + d) := show g ≤ g + d by omega
  have hd : d ≤ H^[0] (g + d) := show d ≤ g + d by omega
  have hδ : auxDef_1742 (8 * g) 4 ≤ H^[20] (g + d) := by
    unfold auxDef_1742
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351
      | apply h.aux_sym_32
  have hc : auxDef_11822 (fun G => (M₀ G)!) C g d ≤ H^[190] (g + d) := by
    have hL : auxDef_3105 (fun G => (M₀ G)!) (8 * g) ≤ H^[40] (g + d) := by
      unfold auxDef_3105
      repeat' with_reducible first
        | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_lem_2614 h hM
        | apply h.aux_sym_351 | apply h.aux_le_lem_55
    unfold auxDef_11822
    generalize auxDef_3105 _ _ = M at hL
    have hD : d * auxDef_13393 (8 * g) 1 M ≤ H^[80] (g + d) := by
      unfold auxDef_13393
      repeat' with_reducible first
        | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_351 | apply h.aux_sym_32
        | apply h.aux_le_lem_55
    unfold auxDef_6927 AuxNs5712.auxDef_7910
    generalize d * auxDef_13393 (8 * g) 1 M = D at hD
    generalize auxDef_1742 (8 * g) 4 = δ at hδ
    dsimp only
    repeat' with_reducible first
      | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply aux_lem_2614 h hC
      | apply h.aux_sym_266 | apply h.aux_sym_351 | apply h.aux_sym_32 | apply h.aux_le_lem_55
  generalize auxDef_11822 _ C g d = c at hc
  repeat' with_reducible first
    | exact h.up ‹_› (by omega) | exact aux_le_lem_6237 h (by decide) (by omega) | apply h.aux_sym_266 | apply h.aux_sym_351

theorem of_number_field_lem {K : Type} [Field K] [NumberField K] {A : aux_sym_6953.AuxNs6036 K} {m H H'}
    (h : AuxNs5120 K A m H) (le : H ≤ H') : AuxNs5120 K A m H' :=
  ⟨h.1.imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans le⟩, fun 𝒩 n => (h.2 𝒩 n).imp fun _ k => ⟨k.1, k.2.1, k.2.2.trans le⟩⟩

theorem aux_lem_13519 (aux_sym_3679 : auxDef_1886) (cover : auxDef_10510) : auxDef_1150 fun g d => ack 26 (g + d + 5) := by
  intro K _ A S good m hm H aux_sym_940
  refine of_number_field_lem (aux_sym_3679 _ (cover aux_sym_6007.aux_sym_2087 _ (fun t => ack 23 (t + 5))
    (fun _ _ k => ack_mono_right 23 (Nat.add_le_add_right k 5)) (fun _ => Nat.factorial_ne_zero _) aux_lem_31198)
      K A S good m hm H aux_sym_940) (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) ?_))
  · exact ((aux_le_lem_10349 (m := 24) (by omega) (aux_le_lem_2545 (M₀ := fun G => ack 9 (G + 5)) (aux_lem_22480 (by omega))
      (fun t => (ack_mono_left _ (by omega)).trans (aux_le_lem_4464 (m := 23) (by omega) t))
      (aux_le_lem_4464 (m := 23) (by omega)) _ _) (by omega)).trans (aux_le_lem_1409 25 5 _)).trans_eq
        (congrArg _ (add_comm _ _))
  · exact add_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _))
      (log_le_lem_509 K)

theorem aux_lem_11851 (aux_sym_3679 : auxDef_1150 fun g d => ack 26 (g + d + 5)) :
    auxDef_12117 fun g d => 3 * ack 28 (g + d + 5) := by
  intro K _ A S good m hm
  refine of_number_field_lem (aux_sym_3679 K A S good m hm _ (AuxNs3063.aux_lem_21726 0 K A S good m hm)) ?_
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| :=
    add_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) (log_le_lem_509 K)
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have le := div_le_self s₀ d₁
  have low := div_nonneg s₀ (zero_le_one.trans d₁)
  have c₁ : ((A.dim + 2 : ℕ) : ℝ) ≤ ack 28 (A.dim + finrank ℚ K + 5) :=
    Nat.cast_le.2 (le_trans (by omega) (lt_ack_right _ _).le)
  have c₂ : (ack 26 (A.dim + finrank ℚ K + 5) : ℝ) ≤ ack 28 (A.dim + finrank ℚ K + 5) :=
    Nat.cast_le.2 (ack_mono_left _ (by omega))
  simp only [add_zero, Nat.cast_zero, zero_add, div_one, add_assoc (1 : ℝ)]
  push_cast at c₁ ⊢
  generalize (_ + Real.log _) / (finrank ℚ K : ℝ) = t at le low
  generalize _ + Real.log _ = s at s₀ le
  nlinarith [mul_le_mul c₁ le low (by positivity), mul_le_mul_of_nonneg_right c₂ s₀, Nat.cast_nonneg (α := ℝ) A.dim,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) A.dim) low]

end aux_sym_5167.AuxNs2305.AuxNs705

namespace AuxNs4536
open NumberField Module AuxNs6036 aux_sym_5167.aux_sym_6953.AuxNs108 aux_sym_5167.AuxNs2305.AuxNs705

def logDef_19 (c : ℕ → ℕ → ℕ) : Prop := auxDef_14159 c fun {K _ A} P q C => A.aux_decl_432 ≠ 0 → IsDense (aux_sym_3863 P) →
  1 ≤ C * q ∧ ∀ m, m.AuxNs315 → AuxNs5120 K A.aux_decl_971 m (C * (1 + Real.log |(discr K : ℝ)|) * q)

theorem aux_lem_17337 {c C : ℕ → ℕ → ℕ} (aux_sym_8494 : idealLogFinsetDef_3 c) (h : auxDef_12117 C) :
    logDef_19 fun g d => (C g d + 1) * c g d := by
  intro K _ A m X P q hq g₀ dense
  obtain ⟨S, good, sum⟩ := aux_sym_8494 K A m X P q hq g₀ dense
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  have C₀ := Nat.cast_nonneg (α := ℝ) (C A.aux_decl_432 (finrank ℚ K))
  refine ⟨?_, fun f hf => of_number_field_lem (h K A.aux_decl_971 S (fun w hw => (good w hw).aux_decl_971) f hf) ?_⟩
  · push_cast
    nlinarith
  · change (C A.aux_decl_432 _ : ℝ) * _ ≤ _
    push_cast
    generalize ∑ w ∈ S, Real.log _ = s at s₀ sum
    generalize Real.log _ = D at D₀
    have key : 1 + s + D ≤ (1 + D) * (c A.aux_decl_432 (finrank ℚ K) * q) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key C₀]

end AuxNs4536
