module
public import Proofs.Measure.MeasurableMeasureIntegralEqZero7
public import Proofs.Measure.MeasurableMeasurePrime11
public import Proofs.Measure.MeasureMatrixZmodEq21
public import Proofs.Measure.MeasurableMeasureIntegrableNe4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 AuxNs2022

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0} {F : aux_sym_1797 → σ → ZMod (p ^ n)}

theorem aux_lem_26495 (ha : AuxNs5949 n a) (hE : AuxNs2909 E) :
    aux_sym_1256.aux_sym_7087 (aux_sym_6141 W n E) (zmodPrimeNnrealDef_6 S n a E) (nnreal_aux_3 D n (fun i => aux_sym_9833.aux_sym_23 p (a i)) E) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, aux_sym_6647⟩ := ha
  have hp : 3 ≤ p := by have := S.aux_sym_9678; omega
  have hγ : ∀ m, aux_sym_8188 p (nnrealDef_93 p a m) := fun m =>
    AuxNs2022.of_measurable_nnreal_lem_3 ((hm m).sub (hm (m + 1))) fun μ => tsub_le_self.trans (hB m μ)
  have aux_sym_8976 : ∀ m i, aux_sym_5666 p (low p a m i) := fun m i => by
    unfold low
    split_ifs
    · exact (hγ m).1
    · exact aux_sym_5666.const (p := p) 0
  obtain ⟨aux_sym_8534, h_step_23733, -⟩ := AuxNs2909.aux_lem_17258 hE (AuxNs325.aux_lem_29309 hE.1)
  obtain ⟨h_step_19063, -, -, h_step_1592, -⟩ := nnreal_of_zmod_lem_9 (D := D) hE h_step_23733
  have h_step_16155 := (S.aux_lem_5543 hE).1
  have h_step_13652 := AuxNs4970.aux_lem_26008 (D := D) hE
  have h_step_18349 : ∀ m, m < n → S.G (nnrealDef_93 p a m) n (m + 1) E ∈ {x | Cone (S.aux_sym_1281 n E) x} := fun m hmn =>
    Cone.gen (Or.inl ⟨_, _, hγ m, hmn, rfl⟩)
  have aux_sym_4457 : ∀ m, nnreal_aux_3 D n (low p a m) E ∈ AuxNs4970.zmodDef_190 D E := fun m => ⟨_, aux_sym_8976 m, rfl⟩
  have h_step_24777 : ∀ k m, m < k → k < n → aux_sym_6129 (S.G (nnrealDef_93 p a k) n (k + 1) E) (S.G (nnrealDef_93 p a m) n (m + 1) E) =
      ((m + 1 : ℕ) : ℝ) * integralPrimeNnrealDef p (nnrealDef_93 p a k) (nnrealDef_93 p a m) := by
    intro k m aux_sym_1068 aux_sym_11025
    rw [S.gram _ _ n (k + 1) (m + 1) E (hγ k) (hγ m) (by omega) (by omega) hE, Nat.min_eq_right (by omega)]
  have h_step_39307 : ∀ k m, m < k → k < n → aux_sym_6129 (nnreal_aux_3 D n (low p a k) E) (nnreal_aux_3 D n (low p a m) E) =
      ((m + 1 : ℕ) : ℝ) * integralPrimeNnrealDef p (nnrealDef_93 p a k) (nnrealDef_93 p a m) := by
    intro k m aux_sym_1068 aux_sym_11025
    rw [(integral_finset_eq_of_zmod_lem (D := D) (aux_sym_8976 k) (aux_sym_8976 m) 1 hE).2.2]
    have h_step_12338 : ∀ i ∈ Finset.range n, (∫ μ, ((low p a k i μ : ℝ) * low p a m i μ) ∂D.m) =
        if i < m + 1 then integralPrimeNnrealDef p (nnrealDef_93 p a k) (nnrealDef_93 p a m) else 0 := by
      intro i _
      unfold low
      split_ifs <;> first | omega | simp [integralPrimeNnrealDef, AuxNs413.aux_sym_3515 D hp]
    rw [Finset.sum_congr rfl h_step_12338, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul]
    congr 1
    rw [show (Finset.range n).filter (· < m + 1) = Finset.range (m + 1) from by ext i; simp; omega,
      Finset.card_range]
  have key : ∀ k, k ≤ n → aux_sym_1256.aux_sym_7087 (aux_sym_6141 W n E)
      (aux_sym_4518 (Finset.range k) fun m => S.G (nnrealDef_93 p a m) n (m + 1) E)
      (aux_sym_4518 (Finset.range k) fun m => nnreal_aux_3 D n (low p a m) E) := by
    intro k
    induction k with
    | zero => intro _; simp only [Finset.range_zero, aux_sym_4366.aux_sym_8059]; exact aux_sym_7087.aux_sym_169 _ _
    | succ k ih =>
      intro hk
      have hY : ∀ j, aux_sym_6440.AuxNs5301 (aux_sym_6141 W n E) (finsetDef_338 W n aux_sym_8534 E)
          (aux_sym_4518 (Finset.range j) fun m => nnreal_aux_3 D n (low p a m) E) := fun j => by
        rw [AuxNs4970.sum_eq_of_nnreal_finset_lem_5 (D := D) hE _ fun q i => aux_sym_8976 q i]
        exact h_step_1592 _ fun i => by rw [Finset.sum_apply]; exact sum_mem_of_nnreal_finset_lem_2 _ fun q => aux_sym_8976 q i
      have h_step_27607 : aux_sym_6129 (aux_sym_4518 (Finset.range k) fun m => nnreal_aux_3 D n (low p a m) E) (nnreal_aux_3 D n (low p a k) E) ≤
          aux_sym_6129 (aux_sym_4518 (Finset.range k) fun m => S.G (nnrealDef_93 p a m) n (m + 1) E) (S.G (nnrealDef_93 p a k) n (k + 1) E) := by
        rw [aux_sym_876, aux_sym_876 (aux_sym_4518 _ _), (finset_sum_lt_lem_9 h_step_13652 (aux_sym_4457 k) k fun i _ => aux_sym_4457 i).2,
          (finset_sum_lt_lem_9 h_step_16155 (h_step_18349 k (by omega)) k fun i hi => h_step_18349 i (by omega)).2]
        exact le_of_eq (Finset.sum_congr rfl fun m hm => by
          rw [Finset.mem_range] at hm
          rw [h_step_39307 k m hm (by omega), h_step_24777 k m hm (by omega)])
      rw [aux_sym_4366.finset_eq_lem_73 h_step_16155 fun i hi => h_step_18349 i (by omega),
        aux_sym_4366.finset_eq_lem_73 h_step_13652 fun i _ => aux_sym_4457 i]
      have hk' : aux_sym_1256.aux_sym_7087 (aux_sym_6141 W n E) (S.G (nnrealDef_93 p a k) n (k + 1) E) (nnreal_aux_3 D n (low p a k) E) :=
        S.aux_sym_8155 (hγ k) (by omega) hE
      exact (aux_le_lem_9550 h_step_19063 (hY k) (h_step_1592 _ (aux_sym_8976 k)) (ih (by omega)) hk').2 h_step_27607
  have hsum : (aux_sym_4518 (Finset.range n) fun m => nnreal_aux_3 D n (low p a m) E) =
      nnreal_aux_3 D n (fun i => aux_sym_9833.aux_sym_23 p (a i)) E := by
    rw [AuxNs4970.sum_eq_of_nnreal_finset_lem_5 (D := D) hE _ fun q i => aux_sym_8976 q i]
    refine AuxNs4970.aux_eq_lem_1282 (fun i hi => ?_) E
    funext μ
    rw [Finset.sum_apply, Finset.sum_apply]
    exact finset_sum_lem_10 hanti aux_sym_6647 hi μ
  rw [← hsum]
  exact key n le_rfl

theorem aux_lem_18253 (hA : ∀ α, AuxNs5949 n (A α)) (hF : AuxNs2909 F) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ (2 * k)) (aux_decl_413 S n A F).aux_decl_3 ∧
      ∫ t, t ^ (2 * k) ∂(aux_decl_413 S n A F).aux_decl_3 ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * aux_sym_2804 (aux_decl_413 S n A F) ^ (2 * k) := by
  have hp : 3 ≤ p := by have := S.aux_sym_9678; omega
  let E : σ → aux_sym_1797 → ZMod (p ^ n) := fun α ω => F ω α
  have hE : AuxNs2909 fun ω α => E α ω := hF
  obtain ⟨h_step_23314, hind⟩ := aux_iff_lem_1763.1 hE
  have h_step_26491 : ∀ α i, aux_sym_5666 p (aux_sym_9833.aux_sym_23 p (A α i)) := fun α i =>
    (AuxNs2022.of_measurable_nnreal_lem_3 ((hA α).1 i) ((hA α).2.1.choose_spec i)).1
  have h_step_42453 : ∀ α, aux_sym_1256.aux_sym_7087 (aux_sym_6141 W n (E α)) (zmodPrimeNnrealDef_6 S n (A α) (E α))
      (nnreal_aux_3 D n (fun i => aux_sym_9833.aux_sym_23 p (A α i)) (E α)) := fun α => aux_lem_26495 S (hA α) (h_step_23314 α)
  have hdx := fun α => aux_sym_7087.aux_sym_1611 (D := D) (h_step_23314 α) hp (h_step_26491 α) (h_step_42453 α)
  have hdy := fun α => aux_sym_7087.aux_sym_1611 (D := D) (h_step_23314 α) hp (h_step_26491 α)
    (aux_sym_7087.aux_sym_169 (aux_sym_6141 W n (E α)) (nnreal_aux_3 D n (fun i => aux_sym_9833.aux_sym_23 p (A α i)) (E α)))
  have hN := aux_lem_32133 (x := fun α => zmodPrimeNnrealDef_6 S n (A α) (E α))
    (y := fun α => nnreal_aux_3 D n (fun i => aux_sym_9833.aux_sym_23 p (A α i)) (E α)) (V := fun α => aux_sym_6141 W n (E α)) hind
    (fun α => ⟨by simpa using (hdx α).1 0, (aux_sym_460 S (hA α)).eqv.aux_sym_35 (h_step_23314 α)⟩)
    (fun α => ⟨(of_nnreal_lem_153 (D := D) (j := n) (h_step_26491 α)).aux_sym_3123 _ (h_step_23314 α),
      (of_nnreal_lem_153 (D := D) (j := n) (h_step_26491 α)).eqv.aux_sym_35 (h_step_23314 α)⟩)
    (fun α => of_zmod_lem_9 (W := W) (h_step_23314 α))
    (fun α => by simpa using (hdx α).1 1) (fun α => by simpa using (hdy α).1 1) h_step_42453
  obtain ⟨𝒦, h_step_11735⟩ := aux_exists_lem_532 D hE
  have hb : ∀ α, ∀ i < n, D.aux_sym_2265 (aux_sym_9833.aux_sym_23 p (A α i)) (aux_sym_1611 p i ∘ E α) ∈ 𝒦 := fun α i hi =>
    h_step_11735.aux_sym_2265 (h_step_26491 α i) α i hi
  have hY : (aux_sym_4518 Finset.univ fun α => nnreal_aux_3 D n (fun i => aux_sym_9833.aux_sym_23 p (A α i)) (E α)) =
      D.aux_sym_2836 (fun q : σ × Fin n => aux_sym_9833.aux_sym_23 p (A q.1 q.2)) (fun q : σ × Fin n => aux_sym_1611 p q.2 ∘ E q.1) := by
    have aux_sym_8200 := eq_of_finset_lem_400 h_step_11735.flat (Finset.univ : Finset σ) (Finset.univ : Finset (Fin n))
      (u := fun q : σ × Fin n => D.aux_sym_2265 (aux_sym_9833.aux_sym_23 p (A q.1 q.2)) (aux_sym_1611 p q.2 ∘ E q.1))
      (fun q : σ × Fin n => hb q.1 q.2 q.2.isLt)
    rw [Finset.univ_product_univ] at aux_sym_8200
    unfold AuxNs413.aux_sym_2836
    rw [aux_sym_8200]
    refine aux_sym_4366.aux_eq_lem_11186 fun α _ => ?_
    exact aux_sym_4366.finset_eq_lem_106 h_step_11735.flat (hb α)
  have hU : AuxNs2909 fun ω (q : σ × Fin n) => (aux_sym_1611 p q.2 ∘ E q.1) ω := AuxNs4970.aux_sym_8692 hE
  have hsub : AuxNs3858 (aux_sym_4518 Finset.univ fun α => nnreal_aux_3 D n (fun i => aux_sym_9833.aux_sym_23 p (A α i)) (E α)) := by
    rw [hY]
    exact AuxNs413.aux_lem_9637 D (γ := fun q : σ × Fin n => aux_sym_9833.aux_sym_23 p (A q.1 q.2)) (fun q => h_step_26491 q.1 q.2)
      (E := fun q : σ × Fin n => aux_sym_1611 p q.2 ∘ E q.1) hU hp
  obtain ⟨h_step_25479, h_step_14260, -⟩ := hN.aux_decl_3
  have hk := hsub k
  rw [← h_step_25479, ← h_step_14260] at hk
  exact hk

end aux_sym_9833.Cone
