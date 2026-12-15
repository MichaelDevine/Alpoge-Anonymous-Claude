module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure470Part3

import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (combinatorics_graph_prop_lem_314 core_arithmetic_eq_lem_17486)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (matrix_linear_prop_of_supp_zmod_lem_2 convexMeasureDef_94 convexMeasureDef_264 supp_eq_of_zmod_lem)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter

open scoped BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

variable {q : ℕ} {Γ Δ : Type}

private theorem combinatorics_graph_iff_lem_426 {hq : 2 ≤ q} {l : ℕ} {ω ω' : towerBound} :
    artinGaloisDef_50 q l ω = artinGaloisDef_50 q l ω' ↔ ω (val_iff_lem_8 q l) = ω' (val_iff_lem_8 q l) := by
  have lt : ∀ ω : towerBound, (ω (val_iff_lem_8 q l) : ℕ) < q := fun ω =>
    (ω (val_iff_lem_8 q l)).2.trans_eq (Nat.sub_add_cancel hq)
  rw [artinGaloisDef_50, artinGaloisDef_50, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt
      (lt ω'), Fin.val_inj]

theorem witt_subspace_eq_lem_1874 (g g' : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 (g * g') Z = convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g' Z) := rfl

theorem core_arithmetic_iff_lem_1022 {a b : ℕ} : val_iff_lem_8 q a = val_iff_lem_8 q b ↔ a = b := ⟨congrArg Prod.snd, congrArg _⟩

theorem core_arithmetic_iff_lem_1036 (a b : ℕ) : convexMeasureDef_470 a ≠ convexMeasureDef_400 b := by change 2 * a ≠ 2 * b + 1; omega

theorem core_arithmetic_iff_lem_872 {ι : ℕ ↪ ℕ} {d : ℕ} {n : CombinatoricsGraphNs16} :
    n ∈ IsZmodLePred12 q ι d ↔ ∃ l < d, val_iff_lem_8 q (ι l) = n := by
  simp [IsZmodLePred12, Finset.mem_image, Finset.mem_range]

theorem core_arithmetic_eq_lem_4026 (d l : ℕ) : val_iff_lem_8 q (convexMeasureDef_400 l) ∉ IsZmodLePred12 q convexMeasureDef_470 d := fun h => by
  obtain ⟨m, -, e⟩ := core_arithmetic_iff_lem_872.1 h; exact core_arithmetic_iff_lem_1036 m l (core_arithmetic_iff_lem_1022.1 e)

private theorem combinatorics_graph_eq_lem_4558 (d l : ℕ) : val_iff_lem_8 q (convexMeasureDef_470 l) ∉ IsZmodLePred12 q convexMeasureDef_400 d := fun h => by
  obtain ⟨m, -, e⟩ := core_arithmetic_iff_lem_872.1 h; exact core_arithmetic_iff_lem_1036 l m (core_arithmetic_iff_lem_1022.1 e).symm

theorem disjoint_eq_lem_44 {ι : ℕ ↪ ℕ} {I : Finset CombinatoricsGraphNs16} (h : ∀ l, val_iff_lem_8 q (ι l) ∉ I) (d : ℕ) :
    Disjoint I (IsZmodLePred12 q ι d) :=
  Finset.disjoint_right.2 fun _ hn => by obtain ⟨l, -, rfl⟩ := core_arithmetic_iff_lem_872.1 hn; exact h l

theorem disjoint_mem_lem_2 (d d' : ℕ) : Disjoint (IsZmodLePred12 q convexMeasureDef_470 d) (IsZmodLePred12 q convexMeasureDef_400 d') :=
  disjoint_eq_lem_44 (fun l => core_arithmetic_eq_lem_4026 d l) d'

theorem core_arithmetic_exists_lem_612 {I : Finset CombinatoricsGraphNs16} {l : ℕ} (h : val_iff_lem_8 q l ∈ I) : DependsOn (artinGaloisDef_50 q l)
    (I : Set CombinatoricsGraphNs16) :=
  fun _ _ e => by simp only [artinGaloisDef_50, e _ h]

theorem core_arithmetic_eq_lem_17138 (hq : 2 ≤ q) {g g' : convexMeasureDef_312} {I : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I)
    (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, val_iff_lem_8 q l = n ∧ convex_measure_eq_lem_1760 g (artinGaloisDef_50 q l) = convex_measure_eq_lem_1760 g' (artinGaloisDef_50 q l)) : g = g' := by
  have off : ∀ {k : convexMeasureDef_312}, Renaming k.1 I → ∀ ω, ∀ n ∉ I, k.1.symm ω n = ω n :=
    fun {k} hk ω n hn =>
    congrFun (Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hk (Finset.disjoint_singleton_right.2 hn) (Z := fun ω : towerBound => ω n)
      (fun x y hxy => hxy n (by simp))) ω
  have e : g.1.symm = g'.1.symm := by
    refine Equiv.ext fun ω => funext fun n => ?_
    by_cases hn : n ∈ I
    · obtain ⟨l, rfl, hl⟩ := h n hn
      exact (combinatorics_graph_iff_lem_426 (hq := hq)).1 (congrFun hl ω)
    · rw [off hg ω n hn, off hg' ω n hn]
  exact Subtype.ext (by simpa using congrArg Equiv.symm e)

theorem core_arithmetic_eq_of_supp_zmod_lem_2 {ι : ℕ ↪ ℕ} {g : convexMeasureDef_312} {a : ℕ →₀ ZMod q} {f : ℕ → towerBound → ZMod q}
    (h : ∀ l ∈ a.support, convex_measure_eq_lem_1760 g (artinGaloisDef_50 q (ι l)) = f l) :
    convex_measure_eq_lem_1760 g (sum_eq_lem_32 q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => show (a.sum fun l c => c * artinGaloisDef_50 q (ι l) (g.1.symm ω)) = _ from
    Finsupp.sum_congr fun l hl => by rw [← h l hl]; rfl

theorem core_arithmetic_eq_lem_4472 [Fintype Γ] [Fintype Δ] {A : towerBound → Γ} {B : towerBound → Δ}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B A) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (Equiv.prodComm Γ Δ)

theorem core_arithmetic_eq_lem_11714 [Fintype Γ] [AddCommGroup Γ] {A B : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) B) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
    ⟨fun x => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩

theorem core_arithmetic_eq_lem_17486 [Fintype Γ] {A B : towerBound → Γ} (hA : MatrixLinearNs1134 A) (hB : MatrixLinearNs1134 B) : ConvexMeasureNs752 A B :=
  CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 hA hB

def both (q : ℕ) (s : Finset ℕ) : Finset CombinatoricsGraphNs16 :=
  (s.image fun l => val_iff_lem_8 q (convexMeasureDef_470 l)) ∪ s.image fun l => val_iff_lem_8 q (convexMeasureDef_400 l)

theorem core_arithmetic_iff_lem_1056 {s : Finset ℕ} {n : CombinatoricsGraphNs16} :
    n ∈ both q s ↔ ∃ l ∈ s, val_iff_lem_8 q (convexMeasureDef_470 l) = n ∨ val_iff_lem_8 q (convexMeasureDef_400 l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]

theorem core_arithmetic_eq_lem_9308 {g : convexMeasureDef_312} {I : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I) {l : ℕ}
    (h : val_iff_lem_8 q l ∉ I) :
    convex_measure_eq_lem_1760 g (artinGaloisDef_50 q l) = artinGaloisDef_50 q l :=
  Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hg (Finset.disjoint_singleton_right.2 h)
      (core_arithmetic_exists_lem_612 (Finset.mem_singleton_self _))

private theorem combinatorics_graph_subset_lem_20 (d : ℕ) :
    IsZmodLePred12 q convexMeasureDef_470 d ⊆ both q (Finset.range d) ∧ IsZmodLePred12 q convexMeasureDef_400 d ⊆ both q (Finset.range d) := by
  constructor <;> intro _ hn <;> obtain ⟨l, hl, rfl⟩ := core_arithmetic_iff_lem_872.1 hn <;>
    exact core_arithmetic_iff_lem_1056.2 ⟨l, by simpa using hl, by simp⟩

def CombinatoricsGraphNs130 (q : ℕ) (s : Finset ℕ) (σ : convexMeasureDef_312) : Prop :=
  Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  convex_measure_eq_lem_1760 σ (artinGaloisDef_50 q (convexMeasureDef_470 l)) = (fun ω => artinGaloisDef_50 q (convexMeasureDef_470 l) ω + artinGaloisDef_50 q (convexMeasureDef_400 l) ω) ∧
    convex_measure_eq_lem_1760 σ (artinGaloisDef_50 q (convexMeasureDef_400 l)) = artinGaloisDef_50 q (convexMeasureDef_400 l)

theorem core_arithmetic_iff_lem_784 {p j d : ℕ} {σ : convexMeasureDef_312} :
    IsConvexMeasureLtPred28 p j d σ ↔ CombinatoricsGraphNs130 (p ^ (j + 1)) (Finset.range d) σ := by
  have e : IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d ∪ IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_400 d =
      both (p ^ (j + 1)) (Finset.range d) := by
    ext n; simp only [Finset.mem_union, core_arithmetic_iff_lem_872, core_arithmetic_iff_lem_1056, Finset.mem_range]; grind
  simp only [IsConvexMeasureLtPred28, CombinatoricsGraphNs130, e, Finset.mem_range]

theorem core_arithmetic_eq_lem_3092 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (l : s) => artinGaloisDef_50 q (convexMeasureDef_470 l) ω) fun ω (l : s) => artinGaloisDef_50 q (convexMeasureDef_400 l) ω) := by
  let i : s ⊕ s ↪ ℕ := ⟨Sum.elim (fun l => convexMeasureDef_470 l) fun l => convexMeasureDef_400 l,
    (convexMeasureDef_470.injective.comp Subtype.val_injective).sumElim (convexMeasureDef_400.injective.comp Subtype.val_injective)
      fun a b => core_arithmetic_iff_lem_1036 a b⟩
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (convex_measure_eq_lem_5760 hq i) (Equiv.sumArrowEquivProdArrow _ _ _)

private def sumZmodDef_10 (q : ℕ) (s : Finset ℕ) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ℕ →₀ ZMod q :=
  ∑ l ∈ s, (Finsupp.lapply (2 * l)).smulRight (Finsupp.single (2 * l + 1) 1)

private theorem sum_zmod_mem_lem_16 {s : Finset ℕ} (x : ℕ →₀ ZMod q) :
    sumZmodDef_10 q s x = ∑ l ∈ s, x (2 * l) • Finsupp.single (2 * l + 1) (1 : ZMod q) := by
  simp [sumZmodDef_10]

private theorem combinatorics_graph_iff_of_zmod_lem_2 {s : Finset ℕ} (x : ℕ →₀ ZMod q) : sumZmodDef_10 q s (sumZmodDef_10 q s x) = 0 := by
  have h : ∀ a b : ℕ, (2 * a + 1 = 2 * b) ↔ False := fun a b => iff_false_intro (by omega)
  simp [sum_zmod_mem_lem_16, h]

private theorem combinatorics_graph_eq_zero_lem_330 {s : Finset ℕ} {m : ℕ} (h : ∀ l ∈ s, m ≠ 2 * l) :
    sumZmodDef_10 q s (Finsupp.single m 1) = 0 := by
  rw [sum_zmod_mem_lem_16]; exact Finset.sum_eq_zero fun l hl => by simp [h l hl]

private theorem combinatorics_graph_eq_lem_1646 {s : Finset ℕ} {l : ℕ} (hl : l ∈ s) :
    sumZmodDef_10 q s (Finsupp.single (2 * l) 1) = Finsupp.single (2 * l + 1) 1 := by
  rw [sum_zmod_mem_lem_16,
    Finset.sum_eq_single l (fun b _ hb => by simp [Finsupp.single_apply]; omega) (absurd hl)]
  simp

private def IsZmodNePred4 (q : ℕ) (s : Finset ℕ) : MatrixLinearDigitsNs (ZMod q) :=
  ⟨LinearEquiv.ofLinearMap (1 + sumZmodDef_10 q s) (1 - sumZmodDef_10 q s)
    (LinearMap.ext fun x => by simp [combinatorics_graph_iff_of_zmod_lem_2]) (LinearMap.ext fun x => by simp [combinatorics_graph_iff_of_zmod_lem_2]),
    Filter.eventually_atTop.2 ⟨2 * s.sup id + 1, fun n hn => by
      have h : ∀ l ∈ s, n ≠ 2 * l := fun l hl => by
        have := Finset.le_sup (f := id) hl; simp only [id] at this; omega
      simp [combinatorics_graph_eq_zero_lem_330 h]⟩⟩

private theorem combinatorics_graph_eq_of_zmod_lem_30 {s : Finset ℕ} (x : ℕ →₀ ZMod q) :
    (IsZmodNePred4 q s).1 x = x + sumZmodDef_10 q s x := rfl

theorem core_arithmetic_exists_lem_902 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, CombinatoricsGraphNs130 q s σ := by
  let ι := Function.Embedding.refl ℕ
  let g := IsZmodNePred4 q s
  let T := s.image (fun l => 2 * l) ∪ s.image (fun l => 2 * l + 1)
  have hc : ∀ m, artinGaloisDef_50 q m = sum_eq_lem_32 q ι (Finsupp.single m 1) := fun m => (matrix_linear_eq_lem_716 ι m).symm
  have hfix : ∀ m ∉ T, g.1 (Finsupp.single m 1) = Finsupp.single m 1 := fun m hm => by
    rw [combinatorics_graph_eq_of_zmod_lem_30, combinatorics_graph_eq_zero_lem_330 fun l hl e => hm (by simp [T, e, hl]), add_zero]
  have hsupp : ∀ m ∈ T, (g.1 (Finsupp.single m 1)).support ⊆ T := fun m hm => by
    rcases Finset.mem_union.1 hm with h | h <;> obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
    · rw [combinatorics_graph_eq_of_zmod_lem_30, combinatorics_graph_eq_lem_1646 hl]
      refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_) <;>
        refine Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 ?_)
      all_goals simp [T, hl]
    · rw [combinatorics_graph_eq_of_zmod_lem_30, combinatorics_graph_eq_zero_lem_330 (m := 2 * l + 1) fun l' _ => by omega, add_zero]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hm)
  have hT : T.image (fun m => val_iff_lem_8 q (ι m)) ⊆ both q s := by
    simp only [T, Finset.image_union, Finset.image_image]; exact subset_rfl
  refine ⟨rho q ι g, Renaming.mono (supp_eq_of_zmod_lem ι hq hfix) (Finset.union_subset hT
    ((Finset.image_subset_image (Finset.biUnion_subset.2 hsupp)).trans hT)),
    fun l hl => ⟨?_, ?_⟩⟩
  · rw [hc (convexMeasureDef_470 l), zmod_le_lem_22 ι hq, show convexMeasureDef_470 l = 2 * l from rfl, combinatorics_graph_eq_of_zmod_lem_30,
      combinatorics_graph_eq_lem_1646 hl, zmod_eq_lem_1160,
      matrix_linear_eq_lem_716, matrix_linear_eq_lem_716]
    rfl
  · rw [hc (convexMeasureDef_400 l), zmod_le_lem_22 ι hq, show convexMeasureDef_400 l = 2 * l + 1 from rfl, combinatorics_graph_eq_of_zmod_lem_30,
      combinatorics_graph_eq_zero_lem_330 (m := 2 * l + 1) fun l' _ => by omega, add_zero, matrix_linear_eq_lem_716]

namespace CombinatoricsGraphNs130

variable {s t : Finset ℕ} {σ σ' : convexMeasureDef_312}

theorem core_arithmetic_eq_of_supp_zmod_lem (h : CombinatoricsGraphNs130 q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    convex_measure_eq_lem_1760 σ (sum_eq_lem_32 q convexMeasureDef_470 a) = fun ω => sum_eq_lem_32 q convexMeasureDef_470 a ω + sum_eq_lem_32 q convexMeasureDef_400 a ω := by
  funext ω
  simp only [convex_measure_eq_lem_1760, Function.comp, sum_eq_lem_32, Finsupp.sum, ← Finset.sum_add_distrib, ← mul_add]
  exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h.2 l (ha hl)).1 ω)

theorem zmod_le_of_supp_lem (h : CombinatoricsGraphNs130 q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    convex_measure_eq_lem_1760 σ (sum_eq_lem_32 q convexMeasureDef_400 a) = sum_eq_lem_32 q convexMeasureDef_400 a := by
  funext ω
  simp only [convex_measure_eq_lem_1760, Function.comp, sum_eq_lem_32, Finsupp.sum]
  exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h.2 l (ha hl)).2 ω)

end CombinatoricsGraphNs130

theorem core_arithmetic_eq_of_zmod_lem_76 (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : MatrixLinearDigitsNs (ZMod q)) (l : ℕ) :
    convex_measure_eq_lem_1760 (rho q ι g) (artinGaloisDef_50 q (ι l)) = sum_eq_lem_32 q ι (g.1 (Finsupp.single l 1)) := by
  rw [← matrix_linear_eq_lem_716 ι l, zmod_le_lem_22 ι hq]

theorem CombinatoricsGraphNs130.matrix_linear_mem_lem_14 (hq : 2 ≤ q) {d : ℕ} {σ : convexMeasureDef_312} (h : CombinatoricsGraphNs130 q (Finset.range d) σ)
    {g : MatrixLinearDigitsNs (ZMod q)}
    (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : σ * (rho q convexMeasureDef_470 g * rho q convexMeasureDef_400 g) = rho q convexMeasureDef_470 g * rho q convexMeasureDef_400 g * σ := by
  have hE := matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 hq hg
  have hO := matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_400 hq hg
  have h_step_hyp_34668 : ∀ l, convex_measure_eq_lem_1760 (rho q convexMeasureDef_400 g) (artinGaloisDef_50 q (convexMeasureDef_470 l)) = artinGaloisDef_50 q (convexMeasureDef_470 l) :=
    fun l => core_arithmetic_eq_lem_9308 hO (combinatorics_graph_eq_lem_4558 d l)
  have h_step_hyp_36776 : ∀ l, convex_measure_eq_lem_1760 (rho q convexMeasureDef_470 g) (artinGaloisDef_50 q (convexMeasureDef_400 l)) = artinGaloisDef_50 q (convexMeasureDef_400 l) :=
    fun l => core_arithmetic_eq_lem_9308 hE (core_arithmetic_eq_lem_4026 d l)
  have h_lt_hyp_338 : ∀ l < d, convex_measure_eq_lem_1760 (rho q convexMeasureDef_470 g) (sum_eq_lem_32 q convexMeasureDef_400 (g.1 (Finsupp.single l 1))) =
      sum_eq_lem_32 q convexMeasureDef_400 (g.1 (Finsupp.single l 1)) := fun l hl =>
    Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hE (disjoint_mem_lem_2 d d) (matrix_linear_prop_of_supp_zmod_lem_2 convexMeasureDef_400 (hg.2 l hl))
  have sub := combinatorics_graph_subset_lem_20 (q := q) d
  have h_eq_hyp_1822 := Renaming.mul (hE.mono sub.1) (hO.mono sub.2)
  refine core_arithmetic_eq_lem_17138 hq (Renaming.mul h.1 h_eq_hyp_1822) (Renaming.mul h_eq_hyp_1822 h.1) fun n hn => ?_
  obtain ⟨l, hl, rfl | rfl⟩ := core_arithmetic_iff_lem_1056.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
    simp only [witt_subspace_eq_lem_1874] <;>
    have hl' := Finset.mem_range.1 hl
  · have vadd : ∀ (k : convexMeasureDef_312) (Z Z' : towerBound → ZMod q),
        convex_measure_eq_lem_1760 k (fun ω => Z ω + Z' ω) = fun ω => convex_measure_eq_lem_1760 k Z ω + convex_measure_eq_lem_1760 k Z' ω :=
      fun _ _ _ => rfl
    rw [h_step_hyp_34668, core_arithmetic_eq_of_zmod_lem_76 hq, h.core_arithmetic_eq_of_supp_zmod_lem (hg.2 l hl'), (h.2 l hl).1, vadd, vadd, h_step_hyp_34668, core_arithmetic_eq_of_zmod_lem_76
        hq, core_arithmetic_eq_of_zmod_lem_76 hq,
      h_lt_hyp_338 l hl']
  · rw [core_arithmetic_eq_of_zmod_lem_76 hq, h_lt_hyp_338 l hl', h.zmod_le_of_supp_lem (hg.2 l hl'), (h.2 l hl).2, core_arithmetic_eq_of_zmod_lem_76 hq,
      h_lt_hyp_338 l hl']

def matrix_lt_lem (q d : ℕ) (n : CombinatoricsGraphNs16) : CombinatoricsGraphNs16 :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n

theorem core_arithmetic_lt_lem_634 {d l : ℕ} (h : l < d) : matrix_lt_lem q d (val_iff_lem_8 q (convexMeasureDef_470 l)) = val_iff_lem_8 q (convexMeasureDef_400 l) := by
  simp only [matrix_lt_lem, val_iff_lem_8, show convexMeasureDef_470 l = 2 * l from rfl, show convexMeasureDef_400 l = 2 * l + 1 from rfl]
  simp [show 2 * l < 2 * d by omega]; rfl

theorem core_arithmetic_eq_zero_lem_958 {d l : ℕ} (h : l < d) : matrix_lt_lem q d (val_iff_lem_8 q (convexMeasureDef_400 l)) = val_iff_lem_8 q (convexMeasureDef_470 l) := by
  simp only [matrix_lt_lem, val_iff_lem_8, show convexMeasureDef_470 l = 2 * l from rfl, show convexMeasureDef_400 l = 2 * l + 1 from rfl]
  simp [show 2 * l + 1 < 2 * d by omega, show (2 * l + 1) % 2 = 1 by omega]; rfl

theorem core_arithmetic_lt_lem_34 (d : ℕ) (n : CombinatoricsGraphNs16) : (matrix_lt_lem q d n).1 = n.1 := by
  unfold matrix_lt_lem
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d <;> simp [h]

theorem abs_eq_lem_554 {d : ℕ} {n : CombinatoricsGraphNs16} (h : n ∉ both q (Finset.range d)) :
    matrix_lt_lem q d n = n := by
  obtain ⟨a, b⟩ := n
  refine if_neg fun hab => h (core_arithmetic_iff_lem_1056.2 ?_)
  obtain ⟨ha, hb⟩ : a = q - 2 ∧ b < 2 * d := hab
  subst ha
  refine ⟨b / 2, Finset.mem_range.2 (by omega), ?_⟩
  rcases Nat.mod_two_eq_zero_or_one b with e | e
  exacts [.inl (Prod.ext rfl (show 2 * (b / 2) = b by omega)),
    .inr (Prod.ext rfl (show 2 * (b / 2) + 1 = b by omega))]

theorem abs_mem_lem_116 (q d : ℕ) : Function.Involutive (matrix_lt_lem q d) := by
  rintro ⟨a, b⟩
  by_cases h1 : a = q - 2
  · by_cases h2 : b < 2 * d
    · rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      · have : b + 1 < 2 * d := by omega
        have : (b + 1) % 2 = 1 := by omega
        simp [matrix_lt_lem, h1, h2, hb, *]; rfl
      · have : b - 1 < 2 * d := by omega
        have : (b - 1) % 2 = 0 := by omega
        have : b - 1 + 1 = b := by omega
        simp [matrix_lt_lem, h1, h2, hb, *]; rfl
    · simp [matrix_lt_lem, h2]; rfl
  · simp [matrix_lt_lem, h1]; rfl

theorem zmod_lt_lem_24 (hq : 2 ≤ q) (d : ℕ) : ∃ τ : convexMeasureDef_312,
    (∀ g : MatrixLinearDigitsNs (ZMod q), MatrixLinearDigitsNs.ArtinGaloisNs846 g d → τ * rho q convexMeasureDef_470 g = rho q convexMeasureDef_400 g * τ) ∧ ∀ l < d,
      (coreArithmeticDef_826 {val_iff_lem_8 q (convexMeasureDef_470 l)}).move τ.1 = coreArithmeticDef_826 {val_iff_lem_8 q (convexMeasureDef_400 l)} ∧
        (IsTensorLiouvilleLtPred {val_iff_lem_8 q (convexMeasureDef_470 l)}).move τ.1 = IsTensorLiouvilleLtPred {val_iff_lem_8 q (convexMeasureDef_400 l)} := by
  let t : ℕ → Equiv.Perm ℕ := fun k =>
    Function.Involutive.toPerm (fun m => (matrix_lt_lem q d (k, m)).2) fun m => by
    change (matrix_lt_lem q d (k, (matrix_lt_lem q d (k, m)).2)).2 = m
    rw [show ((k, (matrix_lt_lem q d (k, m)).2) : CombinatoricsGraphNs16) = matrix_lt_lem q d (k, m) from Prod.ext
        (core_arithmetic_lt_lem_34 (q := q) d (k, m)).symm rfl]
    exact congrArg Prod.snd (abs_mem_lem_116 q d ((k, m) : CombinatoricsGraphNs16))
  have ht : convexMeasureDef_94 t = matrix_lt_lem q d := funext fun n => Prod.ext (core_arithmetic_lt_lem_34 (q := q) d n).symm rfl
  have inv : ∀ n, convexMeasureDef_94 t (convexMeasureDef_94 t n) = n := fun n => by rw [ht]; exact abs_mem_lem_116 q d n
  have hτ : Renaming (convexMeasureDef_264 t) (both q (Finset.range d)) :=
    CombinatoricsGraphNs104.combinatorics_graph_prop_lem_314 inv fun n hn => ht ▸ abs_eq_lem_554 hn
  let τ : convexMeasureDef_312 := ⟨convexMeasureDef_264 t, _, hτ⟩
  have hc : ∀ m, convex_measure_eq_lem_1760 τ (artinGaloisDef_50 q m) = artinGaloisDef_50 q (matrix_lt_lem q d (val_iff_lem_8 q m)).2 := fun m => rfl
  have IsSumEqPred54 : ∀ l < d, convex_measure_eq_lem_1760 τ (artinGaloisDef_50 q (convexMeasureDef_470 l)) = artinGaloisDef_50 q (convexMeasureDef_400 l) := fun l hl => by
    rw [hc, core_arithmetic_lt_lem_634 hl]; rfl
  have h_mem_hyp_3274 : ∀ l < d, convex_measure_eq_lem_1760 τ (artinGaloisDef_50 q (convexMeasureDef_400 l)) = artinGaloisDef_50 q (convexMeasureDef_470 l) := fun l hl => by
    rw [hc, core_arithmetic_eq_zero_lem_958 hl]; rfl
  refine ⟨τ, fun g hg => ?_, fun l hl => ⟨?_, ?_⟩⟩
  · have hE := matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 hq hg
    have hO := matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_400 hq hg
    have sub := combinatorics_graph_subset_lem_20 (q := q) d
    refine core_arithmetic_eq_lem_17138 hq (Renaming.mul hτ (hE.mono sub.1)) (Renaming.mul (hO.mono sub.2) hτ)
      fun n hn => ?_
    obtain ⟨l, hl, rfl | rfl⟩ := core_arithmetic_iff_lem_1056.1 hn <;> refine ⟨_, rfl, ?_⟩ <;>
      simp only [witt_subspace_eq_lem_1874] <;>
      have hl' := Finset.mem_range.1 hl
    · rw [IsSumEqPred54 l hl', core_arithmetic_eq_of_zmod_lem_76 hq, core_arithmetic_eq_of_zmod_lem_76 hq,
        core_arithmetic_eq_of_supp_zmod_lem_2 fun m hm => IsSumEqPred54 m (Finset.mem_range.1 (hg.2 l hl' hm))]
      rfl
    · rw [h_mem_hyp_3274 l hl', core_arithmetic_eq_lem_9308 hE (core_arithmetic_eq_lem_4026 d l), h_mem_hyp_3274 l hl',
        core_arithmetic_eq_lem_9308 hO (combinatorics_graph_eq_lem_4558 d l)]
  · ext a b
    simp only [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_436, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488, Finset.mem_singleton, forall_eq]
    have key : ∀ {x y : CombinatoricsGraphNs16}, x = y → (a x = b x ↔ a y = b y) := by rintro x y rfl; rfl
    exact key (show convexMeasureDef_94 t (val_iff_lem_8 q (convexMeasureDef_470 l)) = val_iff_lem_8 q (convexMeasureDef_400 l) by rw [ht, core_arithmetic_lt_lem_634 hl])
  · ext a b
    simp only [CombinatoricsGraphNs422.combinatorics_graph_iff_lem_436, CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384, Finset.mem_singleton]
    have e : ∀ n, convexMeasureDef_94 t n = val_iff_lem_8 q (convexMeasureDef_470 l) ↔ n = val_iff_lem_8 q (convexMeasureDef_400 l) := fun n =>
      ⟨fun h' => (inv n).symm.trans (by rw [show convexMeasureDef_94 t n = _ from h', ht, core_arithmetic_lt_lem_634 hl]),
        fun h' => by rw [show n = _ from h', ht, core_arithmetic_eq_zero_lem_958 hl]⟩
    constructor
    · intro H n hn
      have := H (convexMeasureDef_94 t n) fun h' => hn ((e n).1 h')
      have key : ∀ {x y : CombinatoricsGraphNs16}, x = y → (a x = b x → a y = b y) := by
        rintro x y rfl; exact id
      exact key (inv n) this
    · intro H n hn
      exact H _ fun h' =>
        hn ((inv n).symm.trans (by rw [show convexMeasureDef_94 t n = _ from h', ht, core_arithmetic_eq_zero_lem_958 hl]))

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
