module
public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.Measure.MeasurableMeasureIntegral124
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasurableMeasureIntegrableEq41
public import Proofs.Measure.MeasureDistLogEqZero2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

theorem AuxNs5949.add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) : AuxNs5949 n (a + b) := by
  unfold AuxNs5949 at *
  obtain ⟨aux_sym_9440, ⟨aux_sym_7615, h_step_37978⟩, aux_sym_1895, aux_sym_3384⟩ := ha
  obtain ⟨aux_sym_9404, ⟨aux_sym_9057, h_step_16121⟩, aux_sym_1303, aux_sym_10669⟩ := hb
  refine ⟨fun m => (aux_sym_9440 m).add (aux_sym_9404 m), ⟨aux_sym_7615 + aux_sym_9057, fun m μ => add_le_add (h_step_37978 m μ) (h_step_16121 m μ)⟩,
    fun m μ => add_le_add (aux_sym_1895 m μ) (aux_sym_1303 m μ), fun m hm => ?_⟩
  show a m + b m = 0
  rw [aux_sym_3384 m hm, aux_sym_10669 m hm, add_zero]

theorem AuxNs5949.smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) : AuxNs5949 n (t • a) := by
  unfold AuxNs5949 at *
  obtain ⟨aux_sym_9440, ⟨aux_sym_7615, h_step_37978⟩, aux_sym_1895, aux_sym_3384⟩ := ha
  refine ⟨fun m => (aux_sym_9440 m).const_smul t, ⟨t * aux_sym_7615, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show t * a m μ ≤ t * aux_sym_7615
    exact mul_le_mul_of_nonneg_left (h_step_37978 m μ) (by positivity)
  · show t * a (m + 1) μ ≤ t * a m μ
    exact mul_le_mul_of_nonneg_left (aux_sym_1895 m μ) (by positivity)
  · show t • a m = 0
    rw [aux_sym_3384 m hm, _root_.smul_zero]

private theorem aux_lem_26925 (n : ℕ) : AuxNs5949 n 0 := by
  unfold AuxNs5949
  exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem sum_of_nnreal_list_lem {n : ℕ} {ι : Type} (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, AuxNs5949 n (f i)) :
    AuxNs5949 n (l.map f).sum := by
  induction l with
  | nil => exact aux_lem_26925 n
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (hl i List.mem_cons_self).add (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))

theorem eq_zero_of_list_lem_3 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type} (l : List ι) :
    (l.map fun _ => (0 : X)).foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.foldr_cons, ih, aux_sym_4249.aux_sym_10020.aux_sym_4274]

theorem Core.eq_of_list_lem_14 {K : Type} [Field K] {W : AuxStruct53 K} (c : Core W) {ι : Type} (g : ι → c.W'.M.F)
    (l : List ι) : c.aux_decl_62 ((l.map g).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.aux_decl_62 (g i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.aux_eq_zero_lem_633
  | cons i l ih => rw [List.map_cons, List.foldr_cons, c.aux_eq_lem_1073, ih, List.map_cons, List.foldr_cons]

theorem sum_eq_of_zmod_prime_lem_2 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}
    (S : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ} {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) {ι : Type}
    (f : ι → ℕ → ℝ → ℝ≥0) (l : List ι) (hl : ∀ i ∈ l, AuxNs5949 n (f i)) :
    zmodPrimeNnrealDef_6 S n (l.map f).sum E = (l.map fun i => zmodPrimeNnrealDef_6 S n (f i) E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact Cone.aux_eq_zero_lem_1251 S hE
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, Cone.aux_eq_lem_14879 S (hl i List.mem_cons_self)
      (sum_of_nnreal_list_lem f l fun j hj => hl j (List.mem_cons_of_mem _ hj)) hE,
      ih fun j hj => hl j (List.mem_cons_of_mem _ hj), List.map_cons, List.foldr_cons]

variable (w : AuxNs1686)

theorem AuxNs1686.sum_of_finset_lem_3 (P : Nat.Primes) {n : ℕ} {ι : Type} (s : Finset ι) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0)
    (ha : ∀ i ∈ s, AuxNs5949 n (a i)) {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) :
    w.aux_decl_194 P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E = aux_sym_4518 s fun i => c i • w.aux_decl_194 P n (a i) E := by
  have h_step_55675 : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  unfold AuxNs1686.aux_decl_194
  by_cases h7 : 7 ≤ (P : ℕ)
  · simp only [dif_pos h7]
    rw [h_step_55675, sum_eq_of_zmod_prime_lem_2 (w.sys P h7) hE _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)]
    show _ = (s.toList.map _).foldr (· ⊞₂ ·) 0
    rw [Core.eq_of_list_lem_14]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [Cone.aux_lem_17964 (w.sys P h7) (ha i (Finset.mem_toList.1 hi)) (c i) hE, Core.eq_of_nnreal_lem_250]
  · simp only [dif_neg h7, aux_sym_4249.aux_sym_10020.eq_zero_of_nnreal_lem]
    exact (eq_zero_of_list_lem_3 s.toList).symm

theorem AuxNs1686.of_finset_lem_230 {ι : Type} (s : Finset ι) (c : ι → ℝ≥0) (y : ι → w.A.M.F) (hy : ∀ i ∈ s, (y i).aux_sym_181 = 0) :
    (aux_sym_4518 s fun i => c i • y i).aux_sym_181 = 0 := by
  show ((s.toList.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).aux_sym_181 = 0
  have key : ∀ l : List ι, (∀ i ∈ l, (y i).aux_sym_181 = 0) → ((l.map fun i => c i • y i).foldr (· ⊞₂ ·) 0).aux_sym_181 = 0 := by
    intro l
    induction l with
    | nil => intro _; exact aux_sym_4081
    | cons i l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons, aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, hl i List.mem_cons_self,
        ih fun j hj => hl j (List.mem_cons_of_mem _ hj)]
      simp
  exact key _ fun i hi => hy i (Finset.mem_toList.1 hi)

end aux_sym_9833
