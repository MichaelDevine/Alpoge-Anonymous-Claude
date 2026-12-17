module

public import Proofs.Measure.MeasurePolyZmodEq2
public import Proofs.Measure.MeasurePolyFilter3
import Proofs.Topology.PrimeTendstoNhdsEq2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355 aux_sym_10033 AuxNs3021
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → aux_sym_6424 M) (s : OnePoint K)
theorem aux_le_lem_10288 {M' : aux_sym_3844.{0} K} (d : aux_sym_3844.AuxStruct334 M M') (s') :
    aux_sym_2804 (aux_sym_10283 p N z s) ≤ aux_sym_2804 (aux_sym_10283 p N (fun v => d.aux_sym_4638 (z v)) s') := by
  have smul : ∀ (c : ℝ≥0) x, d.aux_sym_4638 (c • x) = c • d.aux_sym_4638 x := aux_sym_6440.eq_of_nnreal_lem_495 _ _ _
  have cont : Continuous d.aux_sym_4638 := (aux_sym_6440.aux_lem_22837 _ (d.aux_sym_6370 Unit) (d.aux_sym_6579 Unit)).continuous
  have lim := tendsto_nhds_lem_46 p N (fun v _ => (cont.tendsto _).comp (tendsto_nhds_lem_99 p (z v))) s'
  refine le_of_tendsto_of_tendsto' ((tendsto_nhds_lem_216 p N z s).dist tendsto_const_nhds)
    (lim.dist tendsto_const_nhds) fun f => ?_
  obtain ⟨D, hD⟩ := aux_exists_lem_113 p N f z
  obtain ⟨D', hD'⟩ := aux_lem_28359 p N f (y := fun v => d.aux_sym_4638 (aux_sym_5829 p f (z v))) fun v _ =>
    ⟨_, smul _ _ ▸ aux_lem_12947 d (nnreal_lem_24 p f (z v))⟩
  have level := aux_le_lem_8271 d D D' (hD'.g.trans hD.g.symm) (fun v => by rw [hD'.z, hD.z, smul]) _ _
    (aux_ne_zero_lem_515 (aux_sym_196 p f s)) (aux_ne_zero_lem_515 (aux_sym_196 p f s'))
  rw [hD.fib, hD'.fib, aux_eq_lem_14871, aux_eq_lem_14871] at level
  exact le_of_mul_le_mul_left level (NNReal.coe_pos.2 (aux_ne_zero_lem_371 p f).bot_lt)
theorem aux_lem_9654 {n n' : aux_sym_6424 M} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) :
    aux_sym_6440.AuxNs5301 n n' (aux_sym_10283 p N z s) :=
  have aux_sym_4773 := hn.aux_subset_lem_98
  mem_of_card_lem_13 p N (𝒟 := {S | aux_sym_6440.AuxNs6352 n n' S}) aux_sym_4773.2.1 aux_sym_4773.1 aux_sym_4773.2.2.2.2 (aux_lem_4136 n n' hn) hk s
private theorem nnreal_sum_mem_lem {n n' : aux_sym_6424 M} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (f : ℕ)
    (m : OnePoint K → ℕ) :
    aux_sym_10283 p N (fun v => aux_sym_5829 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • aux_sym_5829 p f n) s =
      aux_sym_10283 p N (fun v => aux_sym_5829 p f (z v)) s ⊞₂ (∑ v ∈ N, m v / p ^ f : ℝ≥0) • aux_sym_5829 p f n := by
  obtain ⟨c, -, hc, aux_sym_10934⟩ := aux_lem_32137 hn (inv_ne_zero (aux_ne_zero_lem_371 p f)) 0 (p ^ f * f)
  rw [inv_inv, aux_sym_6440.aux_eq_lem_6083, ← aux_eq_lem_14205] at hc
  have aux_sym_4773 := hn.aux_subset_lem_98
  have mult : ∀ t : ℝ≥0, (p : ℝ≥0) ^ (f + f) • (t / p ^ f) • aux_sym_5829 p f n = t • c.z := fun t => by
    rw [hc, smul_smul, smul_smul, pow_add, mul_assoc, mul_div_cancel₀ _ (aux_ne_zero_lem_371 p f), mul_comm]
  have int : ∀ v, AuxNs2652 ((p : ℝ≥0) ^ (f + f) • aux_sym_5829 p f (z v)) (p ^ f * (p ^ f * f)) := fun v => by
    simpa only [pow_add, mul_smul, Nat.cast_pow] using (nnreal_lem_24 p f (z v)).smul (p ^ f)
  obtain ⟨D, hD⟩ := aux_lem_28359 p N (f + f) (y := fun v => aux_sym_5829 p f (z v)) fun v _ => ⟨_, int v⟩
  obtain ⟨D', hD'⟩ := aux_lem_28359 p N (f + f)
    (y := fun v => aux_sym_5829 p f (z v) ⊞₂ (m v / p ^ f : ℝ≥0) • aux_sym_5829 p f n) fun v _ =>
      ⟨_, by rw [aux_sym_7451, mult]; exact (int v).box (c.int.smul _)⟩
  have aux_sym_4169 : ∀ v, aux_sym_6440.AuxNs5301 c.z c.z' (D.z v) := fun v a => by
    rw [hD.z, aux_sym_6440.aux_sym_10291 (aux_ne_zero_lem_371 p _)]
    exact aux_sym_10934 _ (aux_mem_lem_2610 p (𝒟 := {S | aux_sym_6440.AuxNs6352 n n' S}) aux_sym_4773.2.1 aux_sym_4773.1 (hk _ (aux_lem_22181 N v)) f _)
  have level := nnreal_sum_eq_lem_3 c D D' (hD'.g.trans hD.g.symm) aux_sym_4169 (fun v => m (aux_sym_118 N v))
    (fun v => by rw [hD'.z, hD.z, aux_sym_7451, mult]) _ (aux_ne_zero_lem_515 (aux_sym_196 p (f + f) s))
  rw [hD.fib, hD'.fib, sum_eq_of_finset_lem_102 N m, ← mult, ← aux_sym_7451, Nat.cast_sum, Finset.sum_div] at level
  exact aux_eq_lem_13820 (aux_ne_zero_lem_371 p _) level
theorem sum_eq_of_nnreal_lem_13 {n n' : aux_sym_6424 M} (hn : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ v ∈ N, aux_sym_6440.AuxNs5301 n n' (z v)) (a : OnePoint K → ℝ≥0) :
    aux_sym_10283 p N (fun v => z v ⊞₂ a v • n) s = aux_sym_10283 p N z s ⊞₂ (∑ v ∈ N, a v) • n := by
  have left := tendsto_nhds_lem_46 p N
    (fun v _ => tendsto_nhds_lem_123 (tendsto_nhds_lem_99 p (z v)) (tendsto_nhds_of_nnreal_lem_4 (tendsto_nhds_of_prime_lem p (a v)) (tendsto_nhds_lem_99 p n))) s
  have right := tendsto_nhds_lem_123 (tendsto_nhds_lem_216 p N z s)
    (tendsto_nhds_of_nnreal_lem_4 (tendsto_finsetSum N fun v _ => tendsto_nhds_of_prime_lem p (a v)) (tendsto_nhds_lem_99 p n))
  exact tendsto_nhds_unique left (right.congr fun f => (nnreal_sum_mem_lem p N z s hn hk f _).symm)
theorem aux_eq_lem_2309 {𝒰 𝒰' : Set (AuxNs420 M)} (h : Indep 𝒰 𝒰') (hz : ∀ v ∈ N, ∀ a, AuxStruct26.AuxNs457 𝒰 Unit ((z v).step a))
    (hz' : ∀ v ∈ N, ∀ a, AuxStruct26.AuxNs457 𝒰' Unit ((z' v).step a)) :
    aux_sym_10283 p N (fun v => z v ⊞₂ z' v) s = aux_sym_10283 p N z s ⊞₂ aux_sym_10283 p N z' s := by
  refine tendsto_nhds_unique
    (tendsto_nhds_lem_46 p N (fun v _ => tendsto_nhds_lem_123 (tendsto_nhds_lem_99 p (z v)) (tendsto_nhds_lem_99 p (z' v))) s)
    ((tendsto_nhds_lem_123 (tendsto_nhds_lem_216 p N z s) (tendsto_nhds_lem_216 p N z' s)).congr fun f => ?_)
  obtain ⟨E, hE⟩ := aux_exists_lem_113 p N f z
  obtain ⟨E', h_step_42058⟩ := aux_exists_lem_113 p N f z'
  obtain ⟨E'', h_step_311⟩ := aux_lem_28359 p N f (y := fun v => aux_sym_5829 p f (z v) ⊞₂ aux_sym_5829 p f (z' v)) fun v _ =>
    ⟨_, by rw [aux_sym_7451]; exact (nnreal_lem_24 p f _).box (nnreal_lem_24 p f _)⟩
  have aux_sym_4681 : ∀ {𝒱 : Set (AuxNs420 M)} {y : aux_sym_6424 M}, (∀ a, AuxStruct26.AuxNs457 𝒱 Unit (y.step a)) →
      ∀ a, AuxStruct26.AuxNs457 𝒱 Unit (((p : ℝ≥0) ^ f • aux_sym_5829 p f y).step a) := fun hy a => by
    rw [aux_sym_6440.aux_sym_10291 (aux_ne_zero_lem_371 p _)]
    exact aux_mem_lem_2610 p (𝒟 := {A | AuxStruct26.AuxNs457 _ Unit A}) (AuxStruct26.AuxNs457.top _) (.bot _) hy f _
  have level := aux_sym_10033.add h E E' E'' (fun v => hE.z v ▸ aux_sym_4681 (hz _ (aux_lem_22181 N v)))
    (fun v => h_step_42058.z v ▸ aux_sym_4681 (hz' _ (aux_lem_22181 N v))) ⟨h_step_42058.g.trans hE.g.symm, h_step_311.g.trans hE.g.symm⟩
    (fun v => by rw [h_step_311.z, hE.z, h_step_42058.z, aux_sym_7451]) _ (aux_ne_zero_lem_515 (aux_sym_196 p f s))
  rw [hE.fib, h_step_42058.fib, h_step_311.fib, ← aux_sym_7451] at level
  exact (aux_eq_lem_13820 (aux_ne_zero_lem_371 p _) level).symm
end aux_sym_4249.aux_sym_1256
