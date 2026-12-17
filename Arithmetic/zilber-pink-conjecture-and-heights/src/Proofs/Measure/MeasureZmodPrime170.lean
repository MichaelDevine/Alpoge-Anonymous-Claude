module
public import Proofs.Measure.MeasureDistNnreal22
public import Proofs.Measure.MeasureZmodDist67
import Proofs.Measure.MeasureZmodPrime178
import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasureLogFinsetEq2
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasurableMeasureEnnreal3
import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Finset.SubgroupFinsetIff
import Proofs.Topology.SubgroupFilterDistLe
import Proofs.Measure.MeasureLinIndepZmodEq3
import Proofs.Measure.MeasureMatrixRingHom5
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureFilterDistLe

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

def zmodNnrealFinsetDef_9 (S : aux_sym_10109 D) (n : ℕ) (I₀ : Finset aux_sym_247) (E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)) (η ϱ : ℝ) : Prop :=
  ∀ a c : ℕ → ℝ → ℝ≥0, AuxNs5949 n a → AuxNs5949 n c → (∀ i μ, (a i μ : ℝ) ≤ ϱ) → (∀ i μ, (c i μ : ℝ) ≤ ϱ) →
    ∀ v : ℤ, AuxNs3398 I₀ η (zmodPrimeNnrealDef_6 S n a (fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o) ⊞₂ zmodPrimeNnrealDef_6 S n c (E 1))

theorem dist_lem_4 {X : Type*} [MetricSpace X] [AuxNs355 X] (x : X) {r : ℝ} (hr : 0 ≤ r) :
    AuxNs355.AuxNs2133 (Metric.closedBall x r) := by
  refine ⟨Metric.isClosed_closedBall, ?_, ⟨x, Metric.mem_closedBall_self hr⟩⟩
  intro y hy z hz t ht
  rw [Metric.mem_closedBall] at hy hz ⊢
  have h := AuxNs355.dist_le_lem_306 y z x ht
  have hy2 : dist x y ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hy 2
  have hz2 : dist x z ^ 2 ≤ r ^ 2 := by
    rw [dist_comm]; exact pow_le_pow_left₀ dist_nonneg hz 2
  have aux_sym_9449 : 0 ≤ t := ht.1
  have aux_sym_799 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have hm : 0 ≤ t * (1 - t) * dist y z ^ 2 := mul_nonneg (mul_nonneg aux_sym_9449 aux_sym_799) (sq_nonneg _)
  have hsq : dist x (AuxNs355.aux_sym_3431 y z t) ^ 2 ≤ r ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hy2 aux_sym_799, mul_le_mul_of_nonneg_left hz2 aux_sym_9449]
  rw [dist_comm]
  exact (pow_le_pow_iff_left₀ dist_nonneg hr two_ne_zero).1 hsq

theorem log_le_of_zmod_lem_2 {n : ℕ} {aux_sym_4569 : aux_sym_1797 → ZMod (p ^ n)} (hD : Loc aux_sym_4569) {τ : ℝ} (hτ : τ ≤ 1 / 8)
    (hq : aux_sym_297 (fun o => aux_sym_4569 o ≠ 0) ≤ 4 * τ) :
    H aux_sym_4569 ≤ Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p) := by
  have h := log_card_le_lem_33 hD (0 : ZMod (p ^ n))
  have aux_sym_2439 : 0 ≤ aux_sym_297 (fun o => aux_sym_4569 o ≠ 0) := AuxNs325.aux_sym_9130 _
  have hcard : Real.log (Fintype.card (ZMod (p ^ n)) : ℝ) = n * Real.log p := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have hmono : Real.binEntropy (aux_sym_297 fun o => aux_sym_4569 o ≠ 0) ≤ Real.binEntropy (4 * τ) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨aux_sym_2439, by norm_num; linarith⟩ ⟨by linarith, by norm_num; linarith⟩ hq
  have aux_sym_5417 : 0 ≤ (n : ℝ) * Real.log p :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
  rw [hcard] at h
  nlinarith [mul_le_mul_of_nonneg_right hq aux_sym_5417]

theorem log_sqrt_of_zmod_lem_2 (S : aux_sym_10109 D) {n : ℕ} {I₀ : Finset aux_sym_247} {V : Fin 2 → aux_sym_1797 → ℤ}
    (hV : ∀ i, DependsOn (V i) (I₀ : Set aux_sym_247)) {E : Fin 2 → aux_sym_1797 → ZMod (p ^ n)} {τ : ℝ} (hE : AuxNs1163 τ E V)
    (hτ : τ ≤ 1 / 8) {ϱ : ℝ} (h_step_2350 : 0 ≤ ϱ) :
    zmodNnrealFinsetDef_9 S n I₀ E (8 * ϱ * Real.sqrt (Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p))) ϱ := by
  unfold zmodNnrealFinsetDef_9
  intro a c ha hc hab hcb v
  have h_step_1991 : (fun o α => E α o) = fun o α => ![E 0, E 1] α o := by
    funext o α; fin_cases α <;> rfl
  have hP : AuxNs2909 (aux_sym_352 (E 0) (E 1)) := aux_lem_21941.1 (h_step_1991 ▸ hE.1)
  set L : aux_sym_1797 → ZMod (p ^ n) := fun o => E 0 o + (v : ZMod (p ^ n)) * E 1 o with h_step_47527
  have hL : AuxNs2909 L := (hP.aux_lem_5600 fun y => (v : ZMod (p ^ n)) * y).aux_decl_90
  have aux_sym_4735 : AuxNs2909 (E 1) := hP.snd
  set B := Real.binEntropy (4 * τ) + 4 * τ * (n * Real.log p)
  have h_step_11919 : ((ϱ.toNNReal : ℝ≥0) : ℝ) = ϱ := Real.coe_toNNReal _ h_step_2350
  have h_step_31128 : 0 ≤ τ := le_trans (AuxNs325.aux_sym_9130 _) (hE.2 0)
  have h_step_16804 : ∀ α, Loc (E α) := fun α => Loc.comp hE.1.1 (fun e : Fin 2 → ZMod (p ^ n) => e α)
  have aux_sym_4717 : ∀ g : auxDef_4947, aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀ → ∀ α,
      aux_sym_297 (fun o => E α o ≠ aux_decl_574 g (E α) o) ≤ 2 * τ := by
    intro g hg α
    have h_step_7513 : aux_decl_574 g (V α) = V α := AuxNs811.aux_eq_lem_15845 (AuxNs811.aux_lem_31701 (hV α)) hg
    have hV' : ∀ o, V α (g.1.symm o) = V α o := fun o => congrFun h_step_7513 o
    have hloc : Loc (fun o => E α o ≠ aux_sym_4713 (p ^ n) (V α) o) :=
      AuxNs325.aux_sym_9630 (h_step_16804 α) ⟨I₀, hV α⟩ (fun x y => x ≠ (y : ZMod (p ^ n)))
    have hC : aux_sym_297 (fun o => aux_decl_574 g (E α) o ≠ aux_sym_4713 (p ^ n) (V α) o) =
        aux_sym_297 (fun o => E α o ≠ aux_sym_4713 (p ^ n) (V α) o) := by
      rw [← aux_eq_lem_7317 g hloc]
      congr 1
      funext o
      simp only [aux_decl_574, Function.comp_apply, aux_sym_4713, hV']
    calc aux_sym_297 (fun o => E α o ≠ aux_decl_574 g (E α) o)
        ≤ aux_sym_297 (fun o => E α o ≠ aux_sym_4713 (p ^ n) (V α) o) + aux_sym_297 (fun o => aux_decl_574 g (E α) o ≠ aux_sym_4713 (p ^ n) (V α) o) :=
          AuxNs325.aux_le_lem_2945 fun o h1 h2 h3 => h3 ((not_not.1 h1).trans (not_not.1 h2).symm)
      _ ≤ 2 * τ := by rw [hC]; linarith [hE.2 α]
  have aux_sym_3024 : ∀ {b : ℕ → ℝ → ℝ≥0}, AuxNs5949 n b → (∀ i μ, (b i μ : ℝ) ≤ ϱ) →
      ∀ {F F' : aux_sym_1797 → ZMod (p ^ n)}, AuxNs2909 F → AuxNs2909 F' → aux_sym_297 (fun o => F o - F' o ≠ 0) ≤ 4 * τ →
      dist (zmodPrimeNnrealDef_6 S n b F) (zmodPrimeNnrealDef_6 S n b F') ≤ 4 * ϱ * √B := by
    intro b hb h_step_31610 F F' hF hF' hq
    have hle : Le (zmodPrimeNnrealDef_6 S n b) fun E => ϱ.toNNReal • aux_sym_9505 W E :=
      Cone.of_nnreal_lem_111 S hb fun μ _ => by
        rw [← NNReal.coe_le_coe, h_step_11919]; exact h_step_31610 0 μ
    have h := AuxNs462 (Cone.aux_sym_460 S hb).eqv (aux_sym_85.1 hle) hF hF'
    have hloc : Loc (fun o => F o - F' o) := AuxNs325.aux_sym_9630 hF.1 hF'.1 (fun x y => x - y)
    have hH : √(H fun o => F o - F' o) ≤ √B := Real.sqrt_le_sqrt (log_le_of_zmod_lem_2 hloc hτ hq)
    rw [h_step_11919] at h
    have := mul_le_mul_of_nonneg_left hH (by linarith : (0 : ℝ) ≤ 4 * ϱ)
    linarith
  have h_step_2030 : ∀ g : auxDef_4947, aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀ →
      dist (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c (E 1)) (g • (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c (E 1))) ≤
        8 * ϱ * √B := by
    intro g hg
    have h0 := aux_sym_4717 g hg 0
    have h1 := aux_sym_4717 g hg 1
    rw [aux_sym_5795, (Cone.aux_sym_460 S ha).eqv g L hL, (Cone.aux_sym_460 S hc).eqv g (E 1) aux_sym_4735]
    have h_step_960 : aux_sym_297 (fun o => L o - aux_decl_574 g L o ≠ 0) ≤ 4 * τ := by
      calc aux_sym_297 (fun o => L o - aux_decl_574 g L o ≠ 0)
          ≤ aux_sym_297 (fun o => E 0 o ≠ aux_decl_574 g (E 0) o) + aux_sym_297 (fun o => E 1 o ≠ aux_decl_574 g (E 1) o) :=
            AuxNs325.aux_le_lem_2945 fun o h_step_51736 h_step_48525 h => h (by
              have e0 := not_not.1 h_step_51736
              have e1 := not_not.1 h_step_48525
              simp only [h_step_47527, aux_decl_574, Function.comp_apply] at e0 e1 ⊢
              rw [← e0, ← e1, sub_self])
        _ ≤ 4 * τ := by linarith
    have aux_sym_1386 : aux_sym_297 (fun o => E 1 o - aux_decl_574 g (E 1) o ≠ 0) ≤ 4 * τ := by
      have e : aux_sym_297 (fun o => E 1 o - aux_decl_574 g (E 1) o ≠ 0) = aux_sym_297 (fun o => E 1 o ≠ aux_decl_574 g (E 1) o) := by
        congr 1; funext o; simp only [ne_eq, sub_eq_zero]
      rw [e]; linarith
    calc dist (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c (E 1))
          (zmodPrimeNnrealDef_6 S n a (aux_decl_574 g L) ⊞₂ zmodPrimeNnrealDef_6 S n c (aux_decl_574 g (E 1)))
        ≤ dist (zmodPrimeNnrealDef_6 S n a L) (zmodPrimeNnrealDef_6 S n a (aux_decl_574 g L)) +
            dist (zmodPrimeNnrealDef_6 S n c (E 1)) (zmodPrimeNnrealDef_6 S n c (aux_decl_574 g (E 1))) := dist_lem_19 _ _ _ _
      _ ≤ 4 * ϱ * √B + 4 * ϱ * √B :=
          add_le_add (aux_sym_3024 ha hab hL (hL.aux_decl_574 g) h_step_960) (aux_sym_3024 hc hcb aux_sym_4735 (aux_sym_4735.aux_decl_574 g) aux_sym_1386)
      _ = 8 * ϱ * √B := by ring
  have h_step_25833 : 0 ≤ 8 * ϱ * √B := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  obtain ⟨J, aux_sym_5952⟩ := hE.1.1
  have hJ' : DependsOn (fun o α => E α o) ((I₀ ∪ J : Finset aux_sym_247) : Set aux_sym_247) :=
    aux_sym_5952.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have h_step_40507 : DependsOn L ((I₀ ∪ J : Finset aux_sym_247) : Set aux_sym_247) := fun x y hxy => by
    have h := congrArg (fun e : Fin 2 → ZMod (p ^ n) => e 0 + (v : ZMod (p ^ n)) * e 1) (hJ' hxy)
    simpa [h_step_47527] using h
  have h_step_50602 : DependsOn (E 1) ((I₀ ∪ J : Finset aux_sym_247) : Set aux_sym_247) := fun x y hxy =>
    congrFun (hJ' hxy) 1
  have h_step_53920 : DependsOn (aux_sym_9859 I₀) ((I₀ ∪ J : Finset aux_sym_247) : Set aux_sym_247) :=
    (AuxNs811.of_finset_lem_354 I₀).mono (Finset.coe_subset.2 Finset.subset_union_left)
  have h_step_21010 : AuxNs6681 (I₀ ∪ J) (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c (E 1)) :=
    (of_finset_lem_31 (X := W.M.F) (I₀ ∪ J)).1.box _ (((Cone.aux_sym_460 S ha).eqv.aux_sym_35 hL).aux_sym_7447 h_step_40507) _
      (((Cone.aux_sym_460 S hc).eqv.aux_sym_35 aux_sym_4735).aux_sym_7447 h_step_50602)
  have hmem := AuxNs6234.mem_of_finset_lem_66 (I₀ := ∅) (Finset.disjoint_empty_right _) h_step_53920 h_step_21010
    (dist_lem_4 _ h_step_25833) (fun g _ hg _ _ => by
      rw [Metric.mem_closedBall, dist_comm]; exact h_step_2030 g hg)
  rw [Metric.mem_closedBall] at hmem
  show dist _ _ ≤ _
  rw [dist_comm]
  exact hmem

end aux_sym_9833
