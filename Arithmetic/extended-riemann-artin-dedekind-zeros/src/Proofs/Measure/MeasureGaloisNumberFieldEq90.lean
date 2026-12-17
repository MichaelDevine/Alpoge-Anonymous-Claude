module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberFieldEq2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs6
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

theorem aux_eq_lem_15562 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (a b : X) :
    aux_sym_6129 a (a ⊞₂ b) + aux_sym_6129 b (a ⊞₂ b) = aux_sym_2804 (a ⊞₂ b) ^ 2 := by
  have h1 : dist a (a ⊞₂ b) = aux_sym_2804 b := aux_sym_10020.dist_eq_lem_127 a b
  have h2 : dist b (a ⊞₂ b) = aux_sym_2804 a := by
    rw [aux_sym_10020.aux_sym_7494 a b]
    exact aux_sym_10020.dist_eq_lem_127 b a
  unfold aux_sym_10020.aux_sym_6129
  rw [h1, h2]
  ring

theorem le_of_dist_lem_21 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (a b c : X) (K ε : ℝ)
    (ha : aux_sym_2804 a ≤ K) (hb : aux_sym_2804 b ≤ K) (hc : aux_sym_2804 c ≤ K) (hd : dist (a ⊞₂ b) c ≤ ε) :
    aux_sym_6129 a a + aux_sym_6129 b b + 2 * aux_sym_6129 a b + aux_sym_6129 c c - 2 * aux_sym_6129 c a - 2 * aux_sym_6129 c b ≤ 8 * K * ε := by
  have aux_sym_8526 := aux_eq_lem_15562 a b
  have hsq := aux_sym_10020.aux_eq_lem_15214 a b
  have e1 := abs_le.mp (aux_sym_10020.aux_le_lem_3977 a (a ⊞₂ b) c)
  have e2 := abs_le.mp (aux_sym_10020.aux_le_lem_3977 b (a ⊞₂ b) c)
  have hca := aux_sym_10020.aux_sym_876 c a
  have hcb := aux_sym_10020.aux_sym_876 c b
  have hsa := aux_sym_10020.aux_sym_2604 a
  have aux_sym_8090 := aux_sym_10020.aux_sym_2604 b
  have aux_sym_9897 := aux_sym_10020.aux_sym_2604 c
  have aux_sym_2268 := aux_sym_10020.aux_sym_6881 a
  have nb := aux_sym_10020.aux_sym_6881 b
  have aux_sym_6833 := aux_sym_10020.aux_sym_6881 c
  have aux_sym_1793 := aux_sym_10020.aux_sym_6881 (a ⊞₂ b)
  have hε : 0 ≤ ε := le_trans dist_nonneg hd
  have hK : 0 ≤ K := le_trans aux_sym_2268 ha
  have hs : aux_sym_2804 (a ⊞₂ b) ≤ aux_sym_2804 a + aux_sym_2804 b := by
    show dist (a ⊞₂ b) 0 ≤ dist a 0 + dist b 0
    have h := aux_sym_10020.dist_lem_19 a b 0 0
    rw [aux_sym_10020.aux_sym_4274] at h
    exact h
  have hcs : aux_sym_2804 c ≤ aux_sym_2804 (a ⊞₂ b) + ε := by
    show dist c 0 ≤ dist (a ⊞₂ b) 0 + ε
    have h := dist_triangle c (a ⊞₂ b) 0
    rw [dist_comm c (a ⊞₂ b)] at h
    linarith
  have m1 : aux_sym_2804 a * dist (a ⊞₂ b) c ≤ K * ε := mul_le_mul ha hd dist_nonneg hK
  have aux_sym_1112 : aux_sym_2804 b * dist (a ⊞₂ b) c ≤ K * ε := mul_le_mul hb hd dist_nonneg hK
  have p1 : 0 ≤ (ε - (aux_sym_2804 c - aux_sym_2804 (a ⊞₂ b))) * (aux_sym_2804 c + aux_sym_2804 (a ⊞₂ b)) :=
    mul_nonneg (by linarith) (by linarith)
  have p2 : 0 ≤ ε * (3 * K - (aux_sym_2804 c + aux_sym_2804 (a ⊞₂ b))) := mul_nonneg hε (by linarith)
  have aux_sym_838 : 0 ≤ K * ε := mul_nonneg hK hε
  nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_finset_le_lem_8 (w : AuxNs305.AuxNs1686 L) {ν : Type} [Fintype ν] [DecidableEq ν] {Γ : ν → Type}
    [∀ i, Fintype (Γ i)] [∀ i, DecidableEq (Γ i)] (X : ∀ i, aux_sym_1797 → Γ i) (hX : AuxNs2909 (fun o i => X i o))
    (a b c : ν → w.W.M.F) (K ε : ℝ) (ha : ∀ i, AuxNs3846 (a i)) (hb : ∀ i, AuxNs3846 (b i)) (hc : ∀ i, AuxNs3846 (c i))
    (aux_sym_8343 : ∀ i, aux_sym_34 (X i) (a i)) (hfb : ∀ i, aux_sym_34 (X i) (b i)) (hfc : ∀ i, aux_sym_34 (X i) (c i))
    (hna : ∀ i, aux_sym_2804 (a i) ≤ K) (hnb : ∀ i, aux_sym_2804 (b i) ≤ K) (hnc : ∀ i, aux_sym_2804 (c i) ≤ K)
    (hd : ∀ i, dist (a i ⊞₂ b i) (c i) ≤ ε) :
    dist (aux_sym_4518 Finset.univ a ⊞₂ aux_sym_4518 Finset.univ b) (aux_sym_4518 Finset.univ c) ^ 2 ≤
      8 * Fintype.card ν * K * ε := by
  have h_step_41257 := aux_sym_10207.AuxNs205.sum_eq_lem_800 hX a a ha ha aux_sym_8343 aux_sym_8343
  have h_step_45557 := aux_sym_10207.AuxNs205.sum_eq_lem_800 hX b b hb hb hfb hfb
  have h_step_27643 := aux_sym_10207.AuxNs205.sum_eq_lem_800 hX c c hc hc hfc hfc
  have hAB := aux_sym_10207.AuxNs205.sum_eq_lem_800 hX a b ha hb aux_sym_8343 hfb
  have hCA := aux_sym_10207.AuxNs205.sum_eq_lem_800 hX c a hc ha hfc aux_sym_8343
  have hCB := aux_sym_10207.AuxNs205.sum_eq_lem_800 hX c b hc hb hfc hfb
  have aux_sym_903 := aux_sym_10020.aux_lem_27896 (aux_sym_4518 Finset.univ c) (aux_sym_4518 Finset.univ a) (aux_sym_4518 Finset.univ b)
  have hsplit := aux_sym_10020.dist_lem (aux_sym_4518 Finset.univ a ⊞₂ aux_sym_4518 Finset.univ b) (aux_sym_4518 Finset.univ c)
  have hn := aux_sym_10020.aux_eq_lem_15214 (aux_sym_4518 Finset.univ a) (aux_sym_4518 Finset.univ b)
  have hsA := aux_sym_10020.aux_sym_2604 (aux_sym_4518 Finset.univ a)
  have hsB := aux_sym_10020.aux_sym_2604 (aux_sym_4518 Finset.univ b)
  have hsC := aux_sym_10020.aux_sym_2604 (aux_sym_4518 Finset.univ c)
  have aux_sym_7610 := aux_sym_10020.aux_sym_876 (aux_sym_4518 Finset.univ a ⊞₂ aux_sym_4518 Finset.univ b) (aux_sym_4518 Finset.univ c)
  have h_step_12338 : ∑ i, (aux_sym_6129 (a i) (a i) + aux_sym_6129 (b i) (b i) + 2 * aux_sym_6129 (a i) (b i) + aux_sym_6129 (c i) (c i) -
      2 * aux_sym_6129 (c i) (a i) - 2 * aux_sym_6129 (c i) (b i)) ≤ ∑ _i : ν, 8 * K * ε :=
    Finset.sum_le_sum fun i _ => le_of_dist_lem_21 (a i) (b i) (c i) K ε (hna i) (hnb i) (hnc i) (hd i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h_step_12338
  rw [← h_step_41257, ← h_step_45557, ← h_step_27643, ← hAB, ← hCA, ← hCB] at h_step_12338
  nlinarith

end aux_sym_10207.AuxNs3964.MeasureGaloisNs6

end
