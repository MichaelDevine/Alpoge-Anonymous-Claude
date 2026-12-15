import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open Arithmetic2.E.CoreArithmeticNs3364 (CoreArithmeticNs82)
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

namespace CombinatoricsGraphNs776
variable {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n)

theorem combinatorics_graph_lt_lem_620 (b : Bool) : K.row b ∅ = 1 := by
  cases b <;> simp [CoreArithmeticNs104.row, K.prop_fld_1396]

theorem combinatorics_graph_eq_lem_2924 {σ : Type} [DecidableEq σ] [WittSubspaceNs18 σ] (α γ : σ) :
    K.polynomial_rings_eq_lem_4394 σ α (γ, ∅) = if γ = α then 1 else 0 := by
  simp only [CoreArithmeticNs104.polynomial_rings_eq_lem_4394]
  split_ifs <;> simp [combinatorics_graph_lt_lem_620]

theorem sum_eq_lem_1720 {σ : Type} [Fintype σ] [DecidableEq σ] [WittSubspaceNs18 σ] (α : σ) (v : σ × K.C → ℤ) :
    sum_eq_lem_32 (K.polynomial_rings_eq_lem_4394 σ) α v = ∑ I, K.row (WittSubspaceNs18.int α) I * (v (α, I) : A.CoreArithmeticNs16) := by
  simp only [sum_eq_lem_32, CoreArithmeticNs104.polynomial_rings_eq_lem_4394, Fintype.sum_prod_type, ite_mul, zero_mul]
  rw [Finset.sum_eq_single α (fun γ _ h => by simp [h]) (by simp)]
  simp

theorem combinatorics_graph_eq_lem_212 {σ : Type} [Fintype σ] [DecidableEq σ] [WittSubspaceNs18 σ] {α : σ}
    (h : WittSubspaceNs18.int α = true) (v : σ × K.C → ℤ) : sum_eq_lem_32 (K.polynomial_rings_eq_lem_4394 σ) α v = v (α, ∅) := by
  simp [sum_eq_lem_1720, CoreArithmeticNs104.row, h]

theorem sum_eq_lem_2594 {R 𝒜 σ B : Type} [CommRing R] [Fintype 𝒜] [Fintype B] [DecidableEq σ]
    (top bot : B → σ) (e : B → R) (w : σ → 𝒜 → R) (α : σ) (v : 𝒜 → ℤ) :
    sum_eq_lem_32 (coreArithmeticDef_198 top bot e w) α v = sum_eq_lem_32 w α v + ∑ β with top β = α, e β * sum_eq_lem_32 w (bot β) v := by
  simp only [sum_eq_lem_32, coreArithmeticDef_198, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem combinatorics_graph_eq_lem_2522 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (c : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) {l : σ × Finset (Fin r)}
    (h : ∀ β, top β ≠ l.1) : coreArithmeticDef_2272 top bot c v l = v l := by
  simp [coreArithmeticDef_2272, h]

theorem combinatorics_graph_eq_lem_2472 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c c' : B → Finset (Fin r) → ℤ) (v : σ × Finset (Fin r) → ℤ) :
    coreArithmeticDef_2272 top bot c' (coreArithmeticDef_2272 top bot c v) = coreArithmeticDef_2272 top bot (c + c') v := by
  funext l
  simp only [coreArithmeticDef_2272, h, ite_false, Finset.sum_const_zero, add_zero]
  simp only [← Finset.sum_filter, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem combinatorics_graph_eq_lem_334 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ)
    (v : σ × Finset (Fin r) → ℤ) : coreArithmeticDef_2272 top bot 0 v = v := by
  funext l
  simp [coreArithmeticDef_2272]

theorem combinatorics_graph_prop_lem_1628 {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (h : ∀ β β', top β ≠ bot β') (c : B → Finset (Fin r) → ℤ) : CoreArithmeticEvalNs (coreArithmeticDef_2272 top bot c) := by
  refine ⟨fun v v' => ?_, fun u => ⟨coreArithmeticDef_2272 top bot (-c) u, ?_⟩⟩
  · funext l
    simp only [coreArithmeticDef_2272, ← Finset.sum_filter, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  · rw [combinatorics_graph_eq_lem_2472 h, neg_add_cancel, combinatorics_graph_eq_lem_334]

theorem combinatorics_graph_ne_lem {σ B : Type} [WittSubspaceNs18 σ] {top bot : B → σ}
    (hk : ∀ β, WittSubspaceNs18.int (top β) = false ∧ WittSubspaceNs18.int (bot β) = true)
    (β β' : B) : top β ≠ bot β' := fun e => by
  have h := (hk β).1
  rw [e, (hk β').2] at h
  exact Bool.noConfusion h

variable {σ : Type} [Fintype σ] [DecidableEq σ] [WittSubspaceNs18 σ] {B : Type} [Fintype B]

theorem sum_eq_lem_1072 {top bot : B → σ}
    (hk : ∀ β, WittSubspaceNs18.int (top β) = false ∧ WittSubspaceNs18.int (bot β) = true) (c : B → K.C → ℤ) (α : σ)
    (v : σ × K.C → ℤ) : sum_eq_lem_32 (K.polynomial_rings_eq_lem_4394 σ) α (coreArithmeticDef_2272 top bot c v) =
      sum_eq_lem_32 (K.polynomial_rings_eq_lem_4394 σ) α v + ∑ β with top β = α, K.val (c β) * (v (bot β, ∅) : A.CoreArithmeticNs16) := by
  rw [sum_eq_lem_1720, sum_eq_lem_1720]
  simp only [coreArithmeticDef_2272, ← Finset.sum_filter, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ => ?_
  obtain rfl := (Finset.mem_filter.1 hβ).2
  simp only [CoreArithmeticNs104.val, Finset.sum_mul, CoreArithmeticNs104.row, (hk β).1]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  ring

theorem combinatorics_graph_eq_lem_3298 {top bot : B → σ}
    (hk : ∀ β, WittSubspaceNs18.int (top β) = false ∧ WittSubspaceNs18.int (bot β) = true) (c : B → K.C → ℤ)
    (e : B → A.CoreArithmeticNs16) : IsCoreArithmeticPropPred62 (coreArithmeticDef_2272 top bot c) (coreArithmeticDef_198 top bot e (K.polynomial_rings_eq_lem_4394 σ))
      (coreArithmeticDef_198 top bot (fun β => e β + K.val (c β)) (K.polynomial_rings_eq_lem_4394 σ)) := by
  refine ⟨combinatorics_graph_prop_lem_1628 (combinatorics_graph_ne_lem hk) c, fun α v => ?_⟩
  have hb : ∀ (β : B) (u : σ × K.C → ℤ), sum_eq_lem_32 (K.polynomial_rings_eq_lem_4394 σ) (bot β) u = u (bot β, ∅) :=
    fun β u => combinatorics_graph_eq_lem_212 K (hk β).2 u
  have hs : ∀ β, coreArithmeticDef_2272 top bot c v (bot β, ∅) = v (bot β, ∅) := fun β =>
    combinatorics_graph_eq_lem_2522 top bot c v fun β' => combinatorics_graph_ne_lem hk β' β
  rw [sum_eq_lem_2594, sum_eq_lem_2594, sum_eq_lem_1072 K hk]
  simp only [hb, hs, add_mul, Finset.sum_add_distrib]
  ring

omit [DecidableEq σ] [WittSubspaceNs18 σ] in
theorem combinatorics_graph_prop_of_coeff_sum_lem {𝒜 : Type} (P : A.CoreArithmeticInjNs2) (w : σ → 𝒜 → A.CoreArithmeticNs16)
    (h : ∀ g : σ → PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 P.1,
      (∀ l, ∑ α, g α * (P.2 (w α l)).coeff 0 = 0) → ∀ α, g α = 0) :
    ConvexMeasureNs2250 P w := by
  refine Fintype.linearIndependent_iff.2 fun g hg => h g fun l => ?_
  simpa using congrFun hg l

theorem witt_subspace_prop_lem_896 {σ : Type} [Finite σ] [DecidableEq σ] [WittSubspaceNs18 σ] {top bot : B → σ}
    (hk : ∀ β, WittSubspaceNs18.int (top β) = false ∧ WittSubspaceNs18.int (bot β) = true) (e : B → A.CoreArithmeticNs16) (P : A.CoreArithmeticInjNs2) :
    ConvexMeasureNs2250 P (coreArithmeticDef_198 top bot e (K.polynomial_rings_eq_lem_4394 σ)) := by
  have hbot : ∀ (β : B) (γ : σ), WittSubspaceNs18.int γ = false → bot β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).2
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have htop : ∀ (β : B) (γ : σ), WittSubspaceNs18.int γ = true → top β ≠ γ := fun β γ hγ e' => by
    have h := (hk β).1
    rw [e', hγ] at h
    exact Bool.noConfusion h
  have := Fintype.ofFinite σ
  refine combinatorics_graph_prop_of_coeff_sum_lem P _ fun g hg => ?_
  have h1 : ∀ γ, WittSubspaceNs18.int γ = false → g γ = 0 := by
    intro γ hγ
    have := hg (γ, ∅)
    simp only [coreArithmeticDef_198, combinatorics_graph_eq_lem_2924, fun β => (hbot β γ hγ).symm, ite_false,
      mul_zero] at this
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [Ne.symm hα]) (by simp)] at this
    simpa using this
  intro γ
  cases hγ : WittSubspaceNs18.int γ
  · exact h1 γ hγ
  have := hg (γ, ∅)
  rw [Finset.sum_eq_single γ] at this
  · simpa [coreArithmeticDef_198, combinatorics_graph_eq_lem_2924, htop _ γ hγ] using this
  · intro α _ hα
    cases hα' : WittSubspaceNs18.int α
    · simp [h1 α hα']
    · simp [coreArithmeticDef_198, combinatorics_graph_eq_lem_2924, Ne.symm hα, htop _ α hα']
  · simp

theorem combinatorics_graph_prop_lem_22 : InjStruct58 K σ where
  frame P := by
    refine combinatorics_graph_prop_of_coeff_sum_lem P _ fun g hg γ => ?_
    have := hg (γ, ∅)
    rw [Finset.sum_eq_single γ (fun α _ hα => by simp [combinatorics_graph_eq_lem_2924, Ne.symm hα]) (by simp)] at this
    simpa [combinatorics_graph_eq_lem_2924] using this
  comp {τ} _ _ _ f hf hk := by
    refine ⟨⟨fun _ _ => rfl, fun u => ⟨Function.extend (Prod.map f id) u 0,
      Function.extend_comp (hf.prodMap Function.injective_id) u 0⟩⟩, fun β v => ?_⟩
    change sum_eq_lem_32 (K.polynomial_rings_eq_lem_4394 σ) (f β) v = _
    rw [sum_eq_lem_1720, sum_eq_lem_1720, hk]
    rfl
  add α γ u coeff_ne_zero_of_val_lem hk := by
    refine ⟨⟨fun v v' => ?_, fun w => ⟨artin_galois_eq_lem_548 (coreArithmeticDef_478 α γ (-u)) w, ?_⟩⟩, fun β v => ?_⟩
    · funext l
      simp only [artin_galois_eq_lem_548, coreArithmeticDef_478, Function.update_apply, Pi.add_apply]
      split_ifs <;> ring
    · funext ⟨a, I⟩
      by_cases h1 : a = α
      · subst h1
        simp [artin_galois_eq_lem_548, coreArithmeticDef_478, Function.update_apply, coeff_ne_zero_of_val_lem.symm]
      · simp [artin_galois_eq_lem_548, coreArithmeticDef_478, Function.update_apply, h1]
    · simp only [sum_eq_lem_2594, sum_eq_lem_1720]
      by_cases hβ : β = α
      · subst hβ
        simp only [hk, Finset.filter_true, Finset.univ_unique, PUnit.default_eq_unit,
          Finset.mul_sum, Finset.sum_const, Finset.card_singleton, one_smul, artin_galois_eq_lem_548, coreArithmeticDef_478,
          Function.update_self, Int.cast_add, Int.cast_mul, mul_add, Finset.sum_add_distrib,
          add_right_inj]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
      · simp [artin_galois_eq_lem_548, coreArithmeticDef_478, hβ, Ne.symm hβ]
  wittSubspaceDef_454 top bot c hsep := by
    refine ⟨fun v => ?_, combinatorics_graph_prop_lem_1628 (fun β β' => hsep.2 β β') c, fun hk e => combinatorics_graph_eq_lem_3298 K hk c e⟩
    rw [combinatorics_graph_eq_lem_2472 (fun β β' => hsep.2 β β'), add_neg_cancel, combinatorics_graph_eq_lem_334]

variable {ι : Type} [Finite ι] [DecidableEq ι] (dep : ι → ℕ)

theorem combinatorics_graph_eq_lem_2712 (z : ι → K.C → ℤ) : coreArithmeticDef_1100 K dep z = coreArithmeticDef_198 (fun β : WittSubspaceNs122 dep => ((β, false) : MatrixLinearNs1586 dep))
    (fun β => (β, true)) (fun β => K.val (z (Arithmetic2.G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β))) (K.polynomial_rings_eq_lem_4394 (MatrixLinearNs1586 dep)) := by
  funext x l
  rcases x with ⟨β, b⟩
  cases b <;> simp [coreArithmeticDef_1100, Arithmetic2.G.matrix_linear_exists_lem, coreArithmeticDef_198]

theorem artin_galois_mem_lem_22 (c c' : K.C → ℤ) : K.val (c + c') = K.val c + K.val c' := by
  simp [CoreArithmeticNs104.val, add_mul, Finset.sum_add_distrib]

end CombinatoricsGraphNs776

open CombinatoricsGraphNs776 in
theorem combinatorics_graph_eq_lem_5338 : IsCoreArithmeticEqPred2426 := by
  intro A n K
  refine ⟨fun σ _ _ _ => combinatorics_graph_prop_lem_22 K, fun {ι} _ _ dep z z' => ?_⟩
  have hk : ∀ β : WittSubspaceNs122 dep, WittSubspaceNs18.int (((β, false) : MatrixLinearNs1586 dep)) = false ∧
      WittSubspaceNs18.int (((β, true) : MatrixLinearNs1586 dep)) = true := fun _ => ⟨rfl, rfl⟩
  have hsep := combinatorics_graph_ne_lem hk
  refine ⟨?_, ?_, fun v => ?_, ?_, fun P => ?_, combinatorics_graph_eq_lem_2712 K dep z⟩
  · funext x l
    rcases x with ⟨β, b⟩
    cases b <;> simp [coreArithmeticDef_1100, Arithmetic2.G.matrix_linear_exists_lem, CoreArithmeticNs104.val]
  · funext v l
    simp [coreArithmeticDef_356, coreArithmeticDef_2272]
  · simp only [coreArithmeticDef_356]
    rw [combinatorics_graph_eq_lem_2472 hsep]
    have h0 : ((fun β : WittSubspaceNs122 dep => z (Arithmetic2.G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) + fun β => (-z) (Arithmetic2.G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) = 0 := by
      funext β I
      simp
    rw [h0, combinatorics_graph_eq_lem_334]
  · have he : (fun β : WittSubspaceNs122 dep => K.val ((z' + z) (Arithmetic2.G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β))) =
        fun β => K.val (z' (Arithmetic2.G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) + K.val (z (Arithmetic2.G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)) := by
      funext β
      rw [Pi.add_apply, artin_galois_mem_lem_22]
    rw [combinatorics_graph_eq_lem_2712, combinatorics_graph_eq_lem_2712, he]
    exact combinatorics_graph_eq_lem_3298 K hk _ _
  · rw [combinatorics_graph_eq_lem_2712]
    exact witt_subspace_prop_lem_896 K hk _ P

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
