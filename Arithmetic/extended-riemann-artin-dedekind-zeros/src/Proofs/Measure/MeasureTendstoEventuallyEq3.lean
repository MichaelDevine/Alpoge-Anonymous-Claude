module

public import Proofs.Measure.MeasureEventuallyFilter26
import Proofs.Topology.FilterDistNnrealEq3
import Proofs.Measure.MeasureIntegralTendstoEq4

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_3844
variable {R : Type} [CommRing R]
open aux_sym_10020

theorem dist_eq_of_nnreal_lem_2 {M : aux_sym_3844.{u} R} {V x y : M.F} (e : aux_sym_6129 V (x ⊞₂ y) = aux_sym_6129 V x + aux_sym_6129 V y)
    (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := by
  exact dist_eq_lem_133 (by simp only [aux_sym_1725, e, mul_add])

private theorem of_eventually_filter_lem_8 {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, aux_sym_7861 (L i)]
    {N : Type u} [aux_sym_7861 N] (U : aux_sym_7861.AuxNs398 𝒰 L N) {x x' : ∀ i, aux_sym_6440 (L i)} (hx : aux_sym_6440.AuxNs2532 𝒰 x)
    (hx' : aux_sym_6440.AuxNs2532 𝒰 x') (h : ∀ᶠ i in (𝒰 : Filter I), aux_sym_6440.aux_sym_9799 (x i) (x' i)) :
    aux_sym_6440.aux_sym_9799 (U.aux_decl_25 x) (U.aux_decl_25 x') := by
  classical
  let y : ∀ i, aux_sym_6440 (L i) := fun i => if aux_sym_6440.aux_sym_9799 (x i) (x' i) then x i else 0
  let y' : ∀ i, aux_sym_6440 (L i) := fun i => if aux_sym_6440.aux_sym_9799 (x i) (x' i) then x' i else 0
  have t : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [y, hi])
  have t' : Tendsto (fun i => dist (x' i) (y' i)) 𝒰 (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [y', hi])
  rw [U.eq_of_tendsto_nhds_lem_2 hx t, U.eq_of_tendsto_nhds_lem_2 hx' t']
  refine U.aux_lem_33044 (hx.of_tendsto_nhds_lem_7 t) fun i => ?_
  dsimp only [y, y']
  split_ifs with hi
  exacts [hi, aux_sym_10020.aux_sym_4274 0]

theorem filter_le_lem_3 (M : aux_sym_3844.{u} R) (V : M.F) {G : Type} [Group G] (a : AuxStruct247 G M)
    (hV : ∀ g, a.aux_sym_4638 g V = V) : ∃ (C : ℕ → M.AuxNs3039) (𝒰 : Ultrafilter ℕ) (N : aux_sym_3844.{u} R)
      (U : AuxNs398 𝒰 (fun i => (C i).aux_sym_8744) N) (V' : N.F) (b : AuxStruct247 G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      AuxNs2751 (U.aux_sym_10573 fun i => (C i).aux_sym_10573) V V' ∧ (U.aux_sym_10573 fun i => (C i).aux_sym_10573).auxDef_12249 a b ∧
      (∀ g, b.aux_sym_4638 g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι),
        aux_sym_6440.AuxNs6352 (auxDef_12351 ι ((U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_4638 V)) (auxDef_12351 ι V')
        ((U.aux_sym_10573 fun i => (C i).aux_sym_10573).aux_sym_8744 ι S) :=
  filter_le_lem_5 M V a hV

theorem AuxNs398.aux_lem_2215 {M N : aux_sym_3844.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → aux_sym_3844.{u} R}
    (U : AuxNs398 𝒰 P N) (d : ∀ i, AuxStruct334 M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), aux_sym_6440.aux_sym_9799 ((d i).aux_sym_4638 n) ((d i).aux_sym_4638 n')) :
    aux_sym_6440.aux_sym_9799 ((U.aux_sym_10573 d).aux_sym_4638 n) ((U.aux_sym_10573 d).aux_sym_4638 n') := by
  rw [U.aux_eq_lem_12887, U.aux_eq_lem_12887]
  exact of_eventually_filter_lem_8 (U.auxDef_7650 Unit) (AuxNs398.aux_lem_33129 (𝒰 := 𝒰) d n)
    (AuxNs398.aux_lem_33129 (𝒰 := 𝒰) d n') h

theorem aux_eq_lem_1427 (M : aux_sym_3844.{u} R) (V : M.F) {G : Type} [Group G] (a : AuxStruct247 G M)
    (hV : ∀ g, a.aux_sym_4638 g V = V) : ∃ (N : aux_sym_3844.{u} R) (d : AuxStruct334 M N) (V' : N.F) (b : AuxStruct247 G N),
      AuxNs2751 d V V' ∧ d.auxDef_12249 a b ∧ (∀ g, b.aux_sym_4638 g V' = V') ∧
      (∀ n n' : M.F, aux_sym_6440.aux_sym_9799 n n' → aux_sym_6440.AuxNs5301 n n' V → aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 n) (d.aux_sym_4638 n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), aux_sym_6440.AuxNs6352 (auxDef_12351 ι (d.aux_sym_4638 V)) (auxDef_12351 ι V') (d.aux_sym_8744 ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, hg, he, hb, hk⟩ := filter_le_lem_3 M V a hV
  refine ⟨N, U.aux_sym_10573 fun i => (C i).aux_sym_10573, V', b, hg, he, hb, fun n n' hn hn' => ?_, hk⟩
  refine U.aux_lem_2215 _ (Filter.Eventually.of_forall fun i => ?_)
  rw [AuxNs3039.aux_eq_lem_12887, AuxNs3039.aux_eq_lem_12887]
  refine (C i).aux_lem_19743 hn fun j => ?_
  rcases hC i j with h | h | ⟨t, h⟩ <;> rw [h]
  exacts [hn.aux_subset_lem_98.2.1, hn.aux_subset_lem_98.1, hn' t]

def AuxStruct247.triv (G : Type) [Group G] (M : aux_sym_3844.{u} R) : AuxStruct247 G M :=
  ⟨⟨fun _ => AuxStruct26.Hom.aux_decl_6 _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

theorem aux_exists_lem_313 (M : aux_sym_3844.{u} R) (V : M.F) :
    ∃ (N : aux_sym_3844.{u} R) (d : AuxStruct334 M N) (V' : N.F), AuxNs2751 d V V' := by
  obtain ⟨N, d, V', -, h, -⟩ := aux_eq_lem_1427 M V (AuxStruct247.triv Unit M) fun _ => rfl
  exact ⟨N, d, V', h⟩

namespace AuxNs2751
variable {M N : aux_sym_3844.{u} R} {d : AuxStruct334 M N} {V : M.F} {V' : N.F} (h : AuxNs2751 d V V')
include h

theorem eq_of_nnreal_lem_201 (x : M.F) (t : ℝ≥0) : d.aux_sym_4638 (x ⊞₂ t • V) = d.aux_sym_4638 x ⊞₂ t • d.aux_sym_4638 V := by
  have hs : aux_sym_6129 (d.aux_sym_4638 x) (d.aux_sym_4638 (t • V)) = aux_sym_6129 x (t • V) := by
    rw [d.eq_of_nnreal_lem_300, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, h.aux_sym_4277]
  rw [d.aux_eq_lem_15705 hs, d.eq_of_nnreal_lem_300]

theorem dist_nnreal_eq_lem_3 (x y : M.F) :
    dist (d.aux_sym_4638 x) (d.aux_sym_4638 y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (tendsto_nhds_lem_86 V x y)

theorem aux_sym_6944 {x y : M.F} (e : aux_sym_6129 V (x ⊞₂ y) = aux_sym_6129 V x + aux_sym_6129 V y) :
    dist (d.aux_sym_4638 x) (d.aux_sym_4638 y) = dist x y := by
  rw [h.dist_nnreal_eq_lem_3]
  simp only [dist_eq_of_nnreal_lem_2 e, ciInf_const]
end AuxNs2751

theorem AuxNs3039.aux_sym_6944 {M : aux_sym_3844.{u} R} (C : M.AuxNs3039) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
    (e : aux_sym_6129 V (x ⊞₂ y) = aux_sym_6129 V x + aux_sym_6129 V y) :
    aux_sym_6129 (C.aux_decl_612 x) (C.aux_decl_612 y) = aux_sym_6129 x y := by
  have h1 := C.dist_nnreal_le_lem_7 hC x y
  simp only [dist_eq_of_nnreal_lem_2 e, ciInf_const] at h1
  have h2 := C.aux_sym_10573.aux_lem_6366.dist_le_mul x y
  have n1 := C.aux_sym_10573.aux_eq_lem_13179 x
  have aux_sym_6544 := C.aux_sym_10573.aux_eq_lem_13179 y
  simp only [AuxNs3039.aux_eq_lem_12887, NNReal.coe_one, one_mul] at h2 n1 aux_sym_6544
  simp only [aux_sym_6129, n1, aux_sym_6544, le_antisymm h2 h1]
end aux_sym_3844

end aux_sym_4249
