module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure470
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

open Filter
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
variable {q : ℕ} {Γ Δ : Type}

theorem witt_subspace_eq_lem_1874 (g g' : convexMeasureDef_312) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 (g * g') Z = convex_measure_eq_lem_1760 g (convex_measure_eq_lem_1760 g' Z) := rfl

theorem core_arithmetic_iff_lem_1022 {a b : ℕ} : val_iff_lem_8 q a = val_iff_lem_8 q b ↔ a = b := ⟨fun e => congrArg Prod.snd e, fun e => e ▸ rfl⟩
theorem core_arithmetic_iff_lem_1036 (a b : ℕ) : convexMeasureDef_470 a ≠ convexMeasureDef_400 b := by
  change 2 * a ≠ 2 * b + 1
  omega

theorem core_arithmetic_iff_lem_872 {ι : ℕ ↪ ℕ} {d : ℕ} {n : CombinatoricsGraphNs16} : n ∈ IsZmodLePred12 q ι d ↔ ∃ l < d, val_iff_lem_8 q (ι l) = n := by
  simp [IsZmodLePred12]
theorem core_arithmetic_eq_lem_4026 (d l : ℕ) : val_iff_lem_8 q (convexMeasureDef_400 l) ∉ IsZmodLePred12 q convexMeasureDef_470 d := fun h =>
  let ⟨m, _, e⟩ := core_arithmetic_iff_lem_872.1 h
  core_arithmetic_iff_lem_1036 m l (core_arithmetic_iff_lem_1022.1 e)
theorem disjoint_eq_lem_44 {ι : ℕ ↪ ℕ} {I : Finset CombinatoricsGraphNs16} (h : ∀ l, val_iff_lem_8 q (ι l) ∉ I) (d : ℕ) : Disjoint I (IsZmodLePred12 q ι d) :=
  Finset.disjoint_right.2 fun _ hn => let ⟨l, _, e⟩ := core_arithmetic_iff_lem_872.1 hn; e ▸ h l
theorem disjoint_mem_lem_2 (d d' : ℕ) : Disjoint (IsZmodLePred12 q convexMeasureDef_470 d) (IsZmodLePred12 q convexMeasureDef_400 d') := disjoint_eq_lem_44 (core_arithmetic_eq_lem_4026 d) d'

theorem core_arithmetic_exists_lem_612 {I : Finset CombinatoricsGraphNs16} {l : ℕ} (h : val_iff_lem_8 q l ∈ I) : DependsOn (artinGaloisDef_50 q l) (I : Set CombinatoricsGraphNs16) :=
  fun _ _ e => by rw [artinGaloisDef_50, artinGaloisDef_50, e _ h]

theorem core_arithmetic_eq_lem_17138 (hq : 2 ≤ q) {g g' : convexMeasureDef_312} {I : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I) (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, val_iff_lem_8 q l = n ∧ convex_measure_eq_lem_1760 g (artinGaloisDef_50 q l) = convex_measure_eq_lem_1760 g' (artinGaloisDef_50 q l)) : g = g' := by
  refine inv_injective (Subtype.ext (Equiv.ext fun ω => funext fun n => ?_))
  by_cases hn : n ∈ I
  · obtain ⟨l, rfl, e⟩ := h n hn
    have statement_type_bridge : Setoid.ker (artinGaloisDef_50 q l) (g.1.symm ω) (g'.1.symm ω) := congrFun e ω
    rw [convex_measure_lt_lem_230 hq l] at statement_type_bridge
    exact CombinatoricsGraphNs422.combinatorics_graph_iff_lem_488.1 statement_type_bridge _ (Finset.mem_singleton_self _)
  · exact (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 (hg.core_arithmetic_eq_lem_90.1 ω) n hn).trans (CombinatoricsGraphNs422.combinatorics_graph_iff_lem_384.1 (hg'.core_arithmetic_eq_lem_90.1 ω) n hn).symm

theorem core_arithmetic_eq_of_supp_zmod_lem_2 {ι : ℕ ↪ ℕ} {g : convexMeasureDef_312} {a : ℕ →₀ ZMod q} {f : ℕ → towerBound → ZMod q}
    (h : ∀ l ∈ a.support, convex_measure_eq_lem_1760 g (artinGaloisDef_50 q (ι l)) = f l) :
    convex_measure_eq_lem_1760 g (sum_eq_lem_32 q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h l hl) ω)

theorem core_arithmetic_eq_lem_4472 [Fintype Γ] [Fintype Δ] {A : towerBound → Γ} {B : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B A) :=
  let ⟨hA, hB, hi⟩ := convex_measure_iff_lem_102.1 h
  convex_measure_iff_lem_102.2 ⟨hB, hA, hi.symm⟩
theorem core_arithmetic_eq_lem_11714 [Fintype Γ] [AddCommGroup Γ] {A B : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => A ω + B ω) B) :=
  let ⟨hA, hB, hi⟩ := convex_measure_iff_lem_102.1 h
  let ⟨hA', hi'⟩ := hi.wittSubspaceDef_454 hA Equiv.addRight
  convex_measure_iff_lem_102.2 ⟨hA', hB, hi'⟩
theorem core_arithmetic_eq_lem_17486 [Fintype Γ] {A B : towerBound → Γ} (hA : MatrixLinearNs1134 A) (hB : MatrixLinearNs1134 B) : ConvexMeasureNs752 A B :=
  fun c => (hA.2 c).trans (hB.2 c).symm

def both (q : ℕ) (s : Finset ℕ) : Finset CombinatoricsGraphNs16 := (s.image fun l => val_iff_lem_8 q (convexMeasureDef_470 l)) ∪ s.image fun l => val_iff_lem_8 q (convexMeasureDef_400 l)
theorem core_arithmetic_iff_lem_1056 {s : Finset ℕ} {n : CombinatoricsGraphNs16} : n ∈ both q s ↔ ∃ l ∈ s, val_iff_lem_8 q (convexMeasureDef_470 l) = n ∨ val_iff_lem_8 q (convexMeasureDef_400 l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]
theorem core_arithmetic_eq_lem_9308 {g : convexMeasureDef_312} {I : Finset CombinatoricsGraphNs16} (hg : Renaming g.1 I) {l : ℕ} (h : val_iff_lem_8 q l ∉ I) :
    convex_measure_eq_lem_1760 g (artinGaloisDef_50 q l) = artinGaloisDef_50 q l :=
  Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hg (Finset.disjoint_singleton_right.2 h) (core_arithmetic_exists_lem_612 (Finset.mem_singleton_self _))

def CombinatoricsGraphNs130 (q : ℕ) (s : Finset ℕ) (σ : convexMeasureDef_312) : Prop := Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  convex_measure_eq_lem_1760 σ (artinGaloisDef_50 q (convexMeasureDef_470 l)) = (fun ω => artinGaloisDef_50 q (convexMeasureDef_470 l) ω + artinGaloisDef_50 q (convexMeasureDef_400 l) ω) ∧ convex_measure_eq_lem_1760 σ (artinGaloisDef_50 q (convexMeasureDef_400 l)) = artinGaloisDef_50 q (convexMeasureDef_400 l)
theorem core_arithmetic_iff_lem_784 {p j d : ℕ} {σ : convexMeasureDef_312} : IsConvexMeasureLtPred28 p j d σ ↔ CombinatoricsGraphNs130 (p ^ (j + 1)) (Finset.range d) σ := by
  simp only [IsConvexMeasureLtPred28, CombinatoricsGraphNs130, Finset.mem_range]
  rfl

theorem core_arithmetic_eq_lem_3092 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (l : s) => artinGaloisDef_50 q (convexMeasureDef_470 l) ω) fun ω (l : s) => artinGaloisDef_50 q (convexMeasureDef_400 l) ω) := by
  have dep : ∀ ι : ℕ ↪ ℕ, DependsOn (fun ω (l : s) => artinGaloisDef_50 q (ι l) ω)
      ((s.image fun l => val_iff_lem_8 q (ι l) : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := fun ι _ _ e =>
    funext fun l => core_arithmetic_exists_lem_612 (Finset.mem_image_of_mem (fun l => val_iff_lem_8 q (ι l)) l.2) e
  refine convex_measure_iff_lem_102.2 ⟨convex_measure_eq_lem_5760 hq ((Function.Embedding.subtype _).trans convexMeasureDef_470),
    convex_measure_eq_lem_5760 hq ((Function.Embedding.subtype _).trans convexMeasureDef_400), convex_measure_prop_of_disjoint_lem_2 (dep convexMeasureDef_470) (dep convexMeasureDef_400) ?_⟩
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact core_arithmetic_iff_lem_1036 a b (core_arithmetic_iff_lem_1022.1 e).symm

theorem core_arithmetic_exists_lem_902 [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, CombinatoricsGraphNs130 q s σ := by
  have E : ∀ l : s, DependsOn (artinGaloisDef_50 q (convexMeasureDef_470 l)) (both q s : Set CombinatoricsGraphNs16) := fun l =>
    core_arithmetic_exists_lem_612 (core_arithmetic_iff_lem_1056.2 ⟨l, l.2, .inl rfl⟩)
  have O : ∀ l : s, DependsOn (artinGaloisDef_50 q (convexMeasureDef_400 l)) (both q s : Set CombinatoricsGraphNs16) := fun l =>
    core_arithmetic_exists_lem_612 (core_arithmetic_iff_lem_1056.2 ⟨l, l.2, .inr rfl⟩)
  obtain ⟨σ, hσ, e⟩ := conj (I := both q s)
    (fun _ _ e => Prod.ext (funext fun l => E l e) (funext fun l => O l e))
    (fun _ _ e => Prod.ext (funext fun l => congrArg₂ (· + ·) (E l e) (O l e)) (funext fun l => O l e))
    (core_arithmetic_eq_lem_17486 (core_arithmetic_eq_lem_3092 hq s) (core_arithmetic_eq_lem_11714 (core_arithmetic_eq_lem_3092 hq s)))
  exact ⟨σ, hσ, fun l hl => ⟨funext fun ω => congrFun (congrArg Prod.fst (congrFun e ω)) ⟨l, hl⟩,
    funext fun ω => congrFun (congrArg Prod.snd (congrFun e ω)) ⟨l, hl⟩⟩⟩

namespace CombinatoricsGraphNs130
variable {s t : Finset ℕ} {σ σ' : convexMeasureDef_312}

theorem core_arithmetic_eq_of_supp_zmod_lem (h : CombinatoricsGraphNs130 q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    convex_measure_eq_lem_1760 σ (sum_eq_lem_32 q convexMeasureDef_470 a) = fun ω => sum_eq_lem_32 q convexMeasureDef_470 a ω + sum_eq_lem_32 q convexMeasureDef_400 a ω := by
  rw [core_arithmetic_eq_of_supp_zmod_lem_2 fun l hl => (h.2 l (ha hl)).1]
  simp only [sum_eq_lem_32, Finsupp.sum, mul_add, Finset.sum_add_distrib]
theorem zmod_le_of_supp_lem (h : CombinatoricsGraphNs130 q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) : convex_measure_eq_lem_1760 σ (sum_eq_lem_32 q convexMeasureDef_400 a) = sum_eq_lem_32 q convexMeasureDef_400 a :=
  core_arithmetic_eq_of_supp_zmod_lem_2 fun l hl => (h.2 l (ha hl)).2
end CombinatoricsGraphNs130

theorem core_arithmetic_eq_of_zmod_lem_76 (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : MatrixLinearDigitsNs (ZMod q)) (l : ℕ) :
    convex_measure_eq_lem_1760 (rho q ι g) (artinGaloisDef_50 q (ι l)) = sum_eq_lem_32 q ι (g.1 (Finsupp.single l 1)) := by
  rw [← matrix_linear_eq_lem_716, zmod_le_lem_22 ι hq]

theorem CombinatoricsGraphNs130.matrix_linear_mem_lem_14 (hq : 2 ≤ q) {d : ℕ} {σ : convexMeasureDef_312} (h : CombinatoricsGraphNs130 q (Finset.range d) σ) {g : MatrixLinearDigitsNs (ZMod q)}
    (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : σ * (rho q convexMeasureDef_470 g * rho q convexMeasureDef_400 g) = rho q convexMeasureDef_470 g * rho q convexMeasureDef_400 g * σ := by
  have prod_eq_lem_152 := matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 hq hg
  have h_eq_hyp_3834 := matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_400 hq hg
  have r : Renaming (rho q convexMeasureDef_470 g * rho q convexMeasureDef_400 g).1 (both q (Finset.range d)) :=
    (prod_eq_lem_152.mono Finset.subset_union_left).mul (h_eq_hyp_3834.mono Finset.subset_union_right)
  have h_lt_hyp_2242 : ∀ l < d, convex_measure_eq_lem_1760 (rho q convexMeasureDef_470 g * rho q convexMeasureDef_400 g) (artinGaloisDef_50 q (convexMeasureDef_470 l)) = sum_eq_lem_32 q convexMeasureDef_470 (g.1 (Finsupp.single l 1)) :=
    fun l hl => by
      rw [witt_subspace_eq_lem_1874, Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_eq_hyp_3834 (disjoint_mem_lem_2 d d).symm (core_arithmetic_exists_lem_612 (core_arithmetic_iff_lem_872.2 ⟨l, hl, rfl⟩)),
        core_arithmetic_eq_of_zmod_lem_76 hq]
  have h_lt_hyp_1730 : ∀ l < d, convex_measure_eq_lem_1760 (rho q convexMeasureDef_470 g * rho q convexMeasureDef_400 g) (artinGaloisDef_50 q (convexMeasureDef_400 l)) = sum_eq_lem_32 q convexMeasureDef_400 (g.1 (Finsupp.single l 1)) :=
    fun l hl => by rw [witt_subspace_eq_lem_1874, core_arithmetic_eq_of_zmod_lem_76 hq, Renaming.combinatorics_graph_eq_of_disjoint_lem_20 prod_eq_lem_152 (disjoint_mem_lem_2 d d) (matrix_linear_prop_of_supp_zmod_lem_2 convexMeasureDef_400 (hg.2 l hl))]
  refine core_arithmetic_eq_lem_17138 hq (h.1.mul r) (r.mul h.1) fun n hn => ?_
  obtain ⟨l, hl, e | e⟩ := core_arithmetic_iff_lem_1056.1 hn <;> refine ⟨_, e, ?_⟩ <;> have hl' := Finset.mem_range.1 hl
  · rw [witt_subspace_eq_lem_1874, h_lt_hyp_2242 l hl', h.core_arithmetic_eq_of_supp_zmod_lem (hg.2 l hl'), witt_subspace_eq_lem_1874 _ σ, (h.2 l hl).1, ← h_lt_hyp_2242 l hl', ← h_lt_hyp_1730 l hl']
    rfl
  · rw [witt_subspace_eq_lem_1874, h_lt_hyp_1730 l hl', h.zmod_le_of_supp_lem (hg.2 l hl'), witt_subspace_eq_lem_1874 _ σ, (h.2 l hl).2, h_lt_hyp_1730 l hl']

def matrix_lt_lem (q d : ℕ) (n : CombinatoricsGraphNs16) : CombinatoricsGraphNs16 :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n
theorem core_arithmetic_lt_lem_634 {d l : ℕ} (h : l < d) : matrix_lt_lem q d (val_iff_lem_8 q (convexMeasureDef_470 l)) = val_iff_lem_8 q (convexMeasureDef_400 l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_left ?_))
  exact Nat.mul_mod_right 2 l
theorem core_arithmetic_eq_zero_lem_958 {d l : ℕ} (h : l < d) : matrix_lt_lem q d (val_iff_lem_8 q (convexMeasureDef_400 l)) = val_iff_lem_8 q (convexMeasureDef_470 l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l + 1 < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_right ?_))
  change ¬(2 * l + 1) % 2 = 0
  omega
theorem core_arithmetic_lt_lem_34 (d : ℕ) (n : CombinatoricsGraphNs16) : (matrix_lt_lem q d n).1 = n.1 := by
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d
  · rw [show matrix_lt_lem q d n = _ from ite_eq_left h]
  · rw [show matrix_lt_lem q d n = _ from ite_eq_right h]
theorem abs_eq_lem_554 {d : ℕ} {n : CombinatoricsGraphNs16} (h : n ∉ both q (Finset.range d)) : matrix_lt_lem q d n = n := by
  refine ite_eq_right fun hn => h (core_arithmetic_iff_lem_1056.2 ⟨n.2 / 2, Finset.mem_range.2 (by omega), ?_⟩)
  rcases Nat.mod_two_eq_zero_or_one n.2 with e | e
  · exact .inl (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) = n.2; omega))
  · exact .inr (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) + 1 = n.2; omega))
theorem abs_mem_lem_116 (q d : ℕ) : Function.Involutive (matrix_lt_lem q d) := fun n => by
  by_cases hn : n ∈ both q (Finset.range d)
  · obtain ⟨l, hl, rfl | rfl⟩ := core_arithmetic_iff_lem_1056.1 hn <;> rw [Finset.mem_range] at hl
    · rw [core_arithmetic_lt_lem_634 hl, core_arithmetic_eq_zero_lem_958 hl]
    · rw [core_arithmetic_eq_zero_lem_958 hl, core_arithmetic_lt_lem_634 hl]
  · rw [abs_eq_lem_554 hn, abs_eq_lem_554 hn]

theorem zmod_lt_lem_24 (hq : 2 ≤ q) (d : ℕ) : ∃ τ : convexMeasureDef_312,
    (∀ g : MatrixLinearDigitsNs (ZMod q), MatrixLinearDigitsNs.ArtinGaloisNs846 g d → τ * rho q convexMeasureDef_470 g = rho q convexMeasureDef_400 g * τ) ∧ ∀ l < d,
      (coreArithmeticDef_826 {val_iff_lem_8 q (convexMeasureDef_470 l)}).move τ.1 = coreArithmeticDef_826 {val_iff_lem_8 q (convexMeasureDef_400 l)} ∧ (IsTensorLiouvilleLtPred {val_iff_lem_8 q (convexMeasureDef_470 l)}).move τ.1 = IsTensorLiouvilleLtPred {val_iff_lem_8 q (convexMeasureDef_400 l)} := by
  obtain ⟨t, ht, coreArithmeticDef_646, move⟩ := convex_measure_eq_lem_6346 (abs_mem_lem_116 q d).toPerm
    (fun n => congrArg (· + 2) (core_arithmetic_lt_lem_34 d n)) _ fun _ => abs_eq_lem_554
  let τ : convexMeasureDef_312 := ⟨t, _, ht⟩
  have co : ∀ {a b}, matrix_lt_lem q d (val_iff_lem_8 q a) = val_iff_lem_8 q b → convex_measure_eq_lem_1760 τ (artinGaloisDef_50 q a) = artinGaloisDef_50 q b := fun {a b} e => funext fun ω => by
    have := coreArithmeticDef_646 (t.symm ω) (val_iff_lem_8 q a)
    rw [t.apply_symm_apply] at this
    exact congrArg Nat.cast (this.symm.trans (congrArg (fun n => (ω n : ℕ)) e))
  refine ⟨τ, fun g hg => ?_, fun l hl => ?_⟩
  · have prod_eq_lem_152 := matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 hq hg
    have h_eq_hyp_3834 := matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_400 hq hg
    refine core_arithmetic_eq_lem_17138 hq (ht.mul (prod_eq_lem_152.mono Finset.subset_union_left)) ((h_eq_hyp_3834.mono Finset.subset_union_right).mul ht)
      fun n hn => ?_
    obtain ⟨l, hl, e | e⟩ := core_arithmetic_iff_lem_1056.1 hn <;> refine ⟨_, e, ?_⟩ <;> rw [Finset.mem_range] at hl
    · rw [witt_subspace_eq_lem_1874, witt_subspace_eq_lem_1874, co (core_arithmetic_lt_lem_634 hl), core_arithmetic_eq_of_zmod_lem_76 hq, core_arithmetic_eq_of_zmod_lem_76 hq]
      exact core_arithmetic_eq_of_supp_zmod_lem_2 fun m hm => co (core_arithmetic_lt_lem_634 (Finset.mem_range.1 (hg.2 l hl hm)))
    · rw [witt_subspace_eq_lem_1874, witt_subspace_eq_lem_1874, core_arithmetic_eq_lem_9308 prod_eq_lem_152 (core_arithmetic_eq_lem_4026 d l), co (core_arithmetic_eq_zero_lem_958 hl),
        Renaming.combinatorics_graph_eq_of_disjoint_lem_20 h_eq_hyp_3834 (disjoint_mem_lem_2 d d).symm (core_arithmetic_exists_lem_612 (core_arithmetic_iff_lem_872.2 ⟨l, hl, rfl⟩))]
  · have := move {val_iff_lem_8 q (convexMeasureDef_470 l)}
    rwa [Finset.image_singleton, Function.Involutive.coe_toPerm, core_arithmetic_lt_lem_634 hl] at this

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
