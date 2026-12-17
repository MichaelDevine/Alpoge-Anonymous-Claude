module

public import Proofs.Measure.MeasureEventuallyFilter6
import Proofs.Topology.FilterDistNnrealEq
import Proofs.Measure.MeasureTendstoNhdsEq2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844
variable {R : Type} [CommRing R]
open aux_sym_10020
theorem filter_le_lem_3 (M : aux_sym_3844.{u} R) (V : M.F) {G : Type} [Group G] (a : AuxStruct247 G M)
    (hV : ∀ g, a.aux_sym_4638 g V = V) : ∃ (C : ℕ → M.AuxNs3039) (𝒰 : Ultrafilter ℕ) (N : aux_sym_3844.{u} R)
      (U : AuxNs398 𝒰 (fun i => (C i).aux_sym_8744) N) (V' : N.F) (b : AuxStruct247 G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      AuxNs2751 (U.aux_sym_10573 fun i => (C i).aux_sym_10573) V V' ∧ (U.aux_sym_10573 fun i => (C i).aux_sym_10573).auxDef_12249 a b ∧
      (∀ g, b.aux_sym_4638 g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), aux_sym_6440.AuxNs6352 (auxDef_12351 ι ((U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_4638 V)) (auxDef_12351 ι V')
        ((U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_8744 ι S) := filter_le_lem_5 M V a hV
theorem AuxNs398.aux_lem_2215 {M N : aux_sym_3844.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → aux_sym_3844.{u} R}
    (U : AuxNs398 𝒰 P N) (d : ∀ i, AuxStruct334 M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), aux_sym_6440.aux_sym_9799 ((d i).aux_sym_4638 n) ((d i).aux_sym_4638 n')) :
    aux_sym_6440.aux_sym_9799 ((U.aux_sym_10573 d).aux_sym_4638 n) ((U.aux_sym_10573 d).aux_sym_4638 n') := by
  rw [aux_sym_6440.aux_sym_9799, U.aux_eq_lem_12887, U.aux_eq_lem_12887, ← ((U.auxDef_7650 Unit).aux_eq_lem_11431 (AuxNs398.aux_lem_33129 d n) (AuxNs398.aux_lem_33129 d n')).2,
    (U.auxDef_7650 Unit).eq_of_eventually_lem_4 (y := fun _ => aux_sym_6440.const 0) h, ((U.auxDef_7650 Unit).aux_lem_315 0).2, aux_sym_6440.aux_eq_lem_274]
theorem aux_eq_lem_1427 (M : aux_sym_3844.{u} R) (V : M.F) {G : Type} [Group G] (a : AuxStruct247 G M)
    (hV : ∀ g, a.aux_sym_4638 g V = V) : ∃ (N : aux_sym_3844.{u} R) (d : AuxStruct334 M N) (V' : N.F) (b : AuxStruct247 G N),
      AuxNs2751 d V V' ∧ d.auxDef_12249 a b ∧ (∀ g, b.aux_sym_4638 g V' = V') ∧
      (∀ n n' : M.F, aux_sym_6440.aux_sym_9799 n n' → aux_sym_6440.AuxNs5301 n n' V → aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 n) (d.aux_sym_4638 n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), aux_sym_6440.AuxNs6352 (auxDef_12351 ι (d.aux_sym_4638 V)) (auxDef_12351 ι V') (d.aux_sym_8744 ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, h₁, h₂, h₃, h₄⟩ := filter_le_lem_3 M V a hV
  refine ⟨N, _, V', b, h₁, h₂, h₃, fun n n' h hk => U.aux_lem_2215 _ (.of_forall fun i => ?_), h₄⟩
  refine (C i).aux_lem_19743 h fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [h.aux_subset_lem_98.2.1, h.aux_subset_lem_98.1, hk t]
def AuxStruct247.triv (G : Type) [Group G] (M : aux_sym_3844.{u} R) : AuxStruct247 G M :=
  ⟨⟨fun _ => AuxStruct26.Hom.aux_decl_6 _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
theorem aux_exists_lem_313 (M : aux_sym_3844.{u} R) (V : M.F) :
    ∃ (N : aux_sym_3844.{u} R) (d : AuxStruct334 M N) (V' : N.F), AuxNs2751 d V V' :=
  let ⟨N, d, V', _, h, _⟩ := aux_eq_lem_1427 M V (AuxStruct247.triv Unit M) fun _ => rfl
  ⟨N, d, V', h⟩
namespace AuxNs2751
variable {M N : aux_sym_3844.{u} R} {d : AuxStruct334 M N} {V : M.F} {V' : N.F} (h : AuxNs2751 d V V')
include h
theorem eq_of_nnreal_lem_201 (x : M.F) (t : ℝ≥0) : d.aux_sym_4638 (x ⊞₂ t • V) = d.aux_sym_4638 x ⊞₂ t • d.aux_sym_4638 V := by
  rw [d.aux_eq_lem_15705, d.eq_of_nnreal_lem_300]
  rw [d.eq_of_nnreal_lem_300, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, h.aux_sym_4277]
theorem dist_nnreal_eq_lem_3 (x y : M.F) : dist (d.aux_sym_4638 x) (d.aux_sym_4638 y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (tendsto_nhds_lem_86 V x y)
theorem aux_sym_6944 {x y : M.F} (e : aux_sym_6129 V (x ⊞₂ y) = aux_sym_6129 V x + aux_sym_6129 V y) : dist (d.aux_sym_4638 x) (d.aux_sym_4638 y) = dist x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    dist_eq_lem_133 (by simp only [aux_sym_1725, e, mul_add])
  simp only [h.dist_nnreal_eq_lem_3, flat, ciInf_const]
end AuxNs2751
theorem AuxNs3039.aux_sym_6944 {M : aux_sym_3844.{u} R} (C : M.AuxNs3039) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) (e : aux_sym_6129 V (x ⊞₂ y) = aux_sym_6129 V x + aux_sym_6129 V y) :
    aux_sym_6129 (C.aux_decl_612 x) (C.aux_decl_612 y) = aux_sym_6129 x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    dist_eq_lem_133 (by simp only [aux_sym_1725, e, mul_add])
  have ge := C.dist_nnreal_le_lem_7 hC x y
  simp only [flat, ciInf_const] at ge
  have eq : dist (C.aux_sym_10573.aux_sym_4638 x) (C.aux_sym_10573.aux_sym_4638 y) = dist x y :=
    le_antisymm (by simpa using C.aux_sym_10573.aux_lem_6366.dist_le_mul x y) ge
  rw [← C.aux_eq_lem_12887, ← C.aux_eq_lem_12887, aux_sym_6129, aux_sym_6129, eq, C.aux_sym_10573.aux_eq_lem_13179, C.aux_sym_10573.aux_eq_lem_13179]
theorem dist_eq_of_nnreal_lem_2 {M : aux_sym_3844.{u} R} {V x y : M.F} (e : aux_sym_6129 V (x ⊞₂ y) = aux_sym_6129 V x + aux_sym_6129 V y) (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y :=
  dist_eq_lem_133 (by simp only [aux_sym_1725, e, mul_add])
end aux_sym_3844

end aux_sym_4249
