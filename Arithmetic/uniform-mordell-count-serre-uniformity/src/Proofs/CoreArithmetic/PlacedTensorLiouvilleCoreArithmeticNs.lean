module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinear2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs1812

@[expose] public section

open Filter Topology
open scoped ENNReal PlacedTensorLiouville.CoreArithmeticTendstoNs
noncomputable section
namespace PlacedTensorLiouville
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub CoreArithmeticNs3316

structure CoreArithmeticNs {R : Type} [CommRing R] (M : CoreArithmeticNs3872.{u} R) (A : Type) where
  U : A → M.toCoreArithmeticNs170.Sub Unit
  o : A
  σ : ℝ → A → A
  isom : ∀ s, CoreArithmeticNs1370 U (U ∘ σ s)
  prop_fld_10 : ∀ s t a, U (σ (s + t) a) = U (σ s (σ t a))
  prop_fld_2094 : ∀ a, U (σ 0 a) = U a
  fin : ∀ a, M.rel (U a) (U o) ≠ ∞ ∧ M.rel (U o) (U a) ≠ ∞
  chain : ∀ s, 0 ≤ s → ∀ a, U a ≤ U (σ s a)
  prop_fld_1616 : ∀ s, 0 ≤ s → M.rel (U (σ s o)) (U o) = ENNReal.ofReal s

namespace CoreArithmeticNs
variable {R : Type} [CommRing R] {M : CoreArithmeticNs3872.{u} R} {A : Type} (X : CoreArithmeticNs M A) {ι κ : Type} [Fintype ι] [Fintype κ]

def L (ι : Type) [Fintype ι] : Sublattice (M.toCoreArithmeticNs170.Sub ι) where
  carrier := core_arithmetic_eq_lem_154 X.U ι
  supClosed' _ h _ h' := core_arithmetic_mem_lem_952 h h'
  infClosed' _ h _ h' := core_arithmetic_mem_lem_1018 h h'

def combinatoricsGraphDef_10 (s : ℝ) (S : X.L ι) : X.L ι :=
  ⟨((X.isom s).core_arithmetic_exists_lem_1040 S.2).choose, core_arithmetic_mem_lem_740 ((X.isom s).core_arithmetic_exists_lem_1040 S.2).choose_spec⟩

theorem core_arithmetic_mem_lem_1182 (s : ℝ) (S : X.L ι) : (S.1, (X.combinatoricsGraphDef_10 s S).1) ∈ matrix_linear_prop_lem_2 X.U (X.U ∘ X.σ s) ι :=
  ((X.isom s).core_arithmetic_exists_lem_1040 S.2).choose_spec

theorem core_arithmetic_eq_lem_16436 {s : ℝ} {S : X.L ι} {S' : M.toCoreArithmeticNs170.Sub ι} (h : (S.1, S') ∈ matrix_linear_prop_lem_2 X.U (X.U ∘ X.σ s) ι) :
    (X.combinatoricsGraphDef_10 s S).1 = S' := (X.isom s).convex_measure_mem_lem_14 (X.core_arithmetic_mem_lem_1182 s S) h

theorem combinatorics_graph_eq_lem_2780 (s t : ℝ) (S : X.L ι) : X.combinatoricsGraphDef_10 (s + t) S = X.combinatoricsGraphDef_10 s (X.combinatoricsGraphDef_10 t S) := by
  refine Subtype.ext (X.core_arithmetic_eq_lem_16436 ?_)
  rw [show X.U ∘ X.σ (s + t) = (X.U ∘ X.σ s) ∘ X.σ t from funext (X.prop_fld_10 s t)]
  exact (X.isom s).core_arithmetic_mem_lem_264 (X.core_arithmetic_mem_lem_1182 t S) (X.core_arithmetic_mem_lem_1182 s _)

theorem combinatorics_graph_ne_lem_62 (S : X.L ι) : X.combinatoricsGraphDef_10 0 S = S := by
  refine Subtype.ext (X.core_arithmetic_eq_lem_16436 ?_)
  rw [show X.U ∘ X.σ 0 = X.U from funext X.prop_fld_2094]
  exact S.2

def shift (s : ℝ) (ι : Type) [Fintype ι] : X.L ι ≃o X.L ι where
  toFun := X.combinatoricsGraphDef_10 s
  invFun := X.combinatoricsGraphDef_10 (-s)
  left_inv S := by rw [← combinatorics_graph_eq_lem_2780, neg_add_cancel, combinatorics_graph_ne_lem_62]
  right_inv S := by rw [← combinatorics_graph_eq_lem_2780, add_neg_cancel, combinatorics_graph_ne_lem_62]
  map_rel_iff' := (X.isom s).val_iff_lem (X.core_arithmetic_mem_lem_1182 s _) (X.core_arithmetic_mem_lem_1182 s _)

theorem core_arithmetic_eq_lem_22712 (s : ℝ) (a : A) :
    (X.combinatoricsGraphDef_10 s ⟨(X.U a).pow ι, core_arithmetic_mem_lem_1162 a⟩).1 = (X.U (X.σ s a)).pow ι := X.core_arithmetic_eq_lem_16436 (core_arithmetic_mem_lem_1162 a)

theorem core_arithmetic_ne_lem_14 {S : M.toCoreArithmeticNs170.Sub ι} (hS : S ∈ X.L ι) :
    M.rel S ((X.U X.o).pow ι) ≠ ∞ ∧ M.rel ((X.U X.o).pow ι) S ≠ ∞ := by
  obtain ⟨e, he⟩ := core_arithmetic_lt_lem_722 hS zero_lt_one
  have matrix_linear_eq_zero_lem_1192 : edist S (e.eval X.U) ≠ ∞ := (he.trans ENNReal.one_lt_top).ne
  rw [← e.abs_eq_lem_16]
  constructor
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top matrix_linear_eq_zero_lem_1192 (CoreArithmeticTendstoNs.core_arithmetic_le_lem_2024 _ _),
      e.core_arithmetic_ne_lem_80 fun a => (X.fin a).1⟩) (M.convex_measure_le_lem_2974 _ _ _)
  · exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨e.core_arithmetic_ne_lem_80 fun a => (X.fin a).2,
      ne_top_of_le_ne_top matrix_linear_eq_zero_lem_1192 (CoreArithmeticTendstoNs.tendsto_iff_lem_12 _ _)⟩) (M.convex_measure_le_lem_2974 _ _ _)

theorem card_eq_lem_614 {s : ℝ} (hs : 0 ≤ s) :
    M.rel ((X.U (X.σ s X.o)).pow ι) ((X.U X.o).pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  rw [M.card_eq_lem_648, X.prop_fld_1616 s hs, ENNReal.ofReal_mul hs, ENNReal.ofReal_natCast, mul_comm]

def coreArithmeticDef_1058 : ConvexMeasureNs1682.{u} R where
  toCoreArithmeticNs3872 := M
  o := X.U X.o
  L := X.L
  matrix_mem_lem_52 _ _ := core_arithmetic_mem_lem_1162 X.o
  fin _ h := X.core_arithmetic_ne_lem_14 h
  core_arithmetic_prop_of_matrix_lem_134 t _ h _ h' := core_arithmetic_mem_of_matrix_lem_24 t h h'
  matrix_mem_fld t _ h _ h' := core_arithmetic_mem_of_matrix_lem_22 t h h'
  map_mem' _ s primeSpectrumIdealPrimeDef :=
    ⟨fun _ h => core_arithmetic_mem_of_matrix_lem_6 (matrix_inj_eq_lem_28.2 ⟨s, primeSpectrumIdealPrimeDef⟩) h, fun _ h => core_arithmetic_mem_of_matrix_lem_52 primeSpectrumIdealPrimeDef h⟩
  prop_fld_1266 _ h _ h' := core_arithmetic_mem_lem_726 h h'
  closed _ _ h hlim := closed_mem_lem_4.mem_of_tendsto (CoreArithmeticTendstoNs.tendsto_iff_lem_6.2 hlim) (.of_forall h)
  shift := X.shift
  shift_add s t _ _ := X.combinatorics_graph_eq_lem_2780 s t
  prop_fld_192 s _ _ S T := (X.isom s).tensor_liouville_eq_of_matrix_lem_4 (X.core_arithmetic_mem_lem_1182 s S) (X.core_arithmetic_mem_lem_1182 s T)
  prop_fld_1018 s _ _ hs :=
    ⟨tendsto_iff_lem_2 (X.chain s hs) (X.core_arithmetic_mem_lem_1182 s ⟨_, core_arithmetic_mem_lem_1162 X.o⟩),
      (congrArg (M.rel · _) (X.core_arithmetic_eq_lem_22712 s X.o)).trans (X.card_eq_lem_614 hs)⟩
  linear_recurrence_eq_lem_956 s _ _ _ _ t S B := X.core_arithmetic_eq_lem_16436 (core_arithmetic_mem_of_matrix_lem_22 t (X.core_arithmetic_mem_lem_1182 s S) (X.core_arithmetic_mem_lem_1182 s B))
  matrix_fld_4 s _ _ _ _ t S B := X.core_arithmetic_eq_lem_16436 (core_arithmetic_mem_of_matrix_lem_24 t (X.core_arithmetic_mem_lem_1182 s S) (X.core_arithmetic_mem_lem_1182 s B))
  matrix_fld r _ _ _ _ _ _ s primeSpectrumIdealPrimeDef S :=
    ⟨X.core_arithmetic_eq_lem_16436 (core_arithmetic_mem_of_matrix_lem_6 (matrix_inj_eq_lem_28.2 ⟨s, primeSpectrumIdealPrimeDef⟩) (X.core_arithmetic_mem_lem_1182 r S)),
      X.core_arithmetic_eq_lem_16436 (core_arithmetic_mem_of_matrix_lem_52 primeSpectrumIdealPrimeDef (X.core_arithmetic_mem_lem_1182 r S))⟩
  prop_fld_314 r _ _ _ _ S B := X.core_arithmetic_eq_lem_16436 (core_arithmetic_mem_lem_726 (X.core_arithmetic_mem_lem_1182 r S) (X.core_arithmetic_mem_lem_1182 r B))

theorem matrix_card_eq_lem (φ : ℝ) (ι : Type) [Fintype ι] : X.coreArithmeticDef_1058.convexMeasureDef_204 φ ι = (X.U (X.σ (-φ) X.o)).pow ι :=
  X.core_arithmetic_eq_lem_22712 (-φ) X.o

theorem gen : X.coreArithmeticDef_1058.GeneralPosition X.U :=
  ⟨fun a => core_arithmetic_mem_lem_324 (.gen a), fun _ _ _ hS _ hε => core_arithmetic_lt_lem_722 hS hε⟩

theorem core_arithmetic_eq_lem_15964 (s : ℝ) (a : A) (h : X.U a ∈ X.coreArithmeticDef_1058.L Unit) :
    (X.coreArithmeticDef_1058.shift s Unit ⟨_, h⟩).1 = X.U (X.σ s a) := X.core_arithmetic_eq_lem_16436 (core_arithmetic_mem_lem_324 (.gen a))

theorem tendsto_eq_lem_228 {α : Type} {l : Filter α} {V V' : α → M.toCoreArithmeticNs170.Sub Unit}
    (h : ∀ a, M.MatrixLinearExpansionNs l (fun _ => X.U a) V) (h' : ∀ a, M.MatrixLinearExpansionNs l V' fun _ => X.U a) {S : M.toCoreArithmeticNs170.Sub ι}
    (hS : S ∈ X.L ι) : Tendsto (fun x => M.rel S ((V x).pow ι) + M.rel ((V' x).pow ι) S) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e, he⟩ := core_arithmetic_lt_lem_722 hS (ENNReal.half_pos hε.ne')
  have hlim : Tendsto (fun x => M.rel (e.eval X.U) ((V x).pow ι) + M.rel ((V' x).pow ι) (e.eval X.U)) l (𝓝 0) := by
    simpa only [abs_eq_lem_16, add_zero] using Tendsto.add (e.core_arithmetic_eq_lem_22860 (V := fun x _ => V x) h)
      (e.core_arithmetic_eq_lem_22860 (U := fun x _ => V' x) h')
  refine (ENNReal.tendsto_nhds_zero.1 hlim _ (ENNReal.half_pos hε.ne')).mono fun x hx => ?_
  calc _ ≤ M.rel S (e.eval X.U) + M.rel (e.eval X.U) ((V x).pow ι) +
        (M.rel ((V' x).pow ι) (e.eval X.U) + M.rel (e.eval X.U) S) :=
        add_le_add (M.convex_measure_le_lem_2974 _ _ _) (M.convex_measure_le_lem_2974 _ _ _)
    _ = edist S (e.eval X.U) + (M.rel (e.eval X.U) ((V x).pow ι) + M.rel ((V' x).pow ι) (e.eval X.U)) := by
        rw [CoreArithmeticTendstoNs.core_arithmetic_le_lem_1270]; ring
    _ ≤ ε / 2 + ε / 2 := add_le_add he.le hx
    _ = ε := ENNReal.add_halves ε

theorem core_arithmetic_prop_of_prime_lem_8 (h : ∀ a, M.MatrixLinearExpansionNs atTop (fun _ => X.U a) fun φ : ℝ => X.U (X.σ φ X.o))
    (h' : ∀ a, M.MatrixLinearExpansionNs atTop (fun φ : ℝ => X.U (X.σ (-φ) X.o)) fun _ => X.U a) : X.coreArithmeticDef_1058.ArtinGaloisNs2378 where
  chain s hs _ _ S := tendsto_iff_lem_2 (X.chain s hs) (X.core_arithmetic_mem_lem_1182 s S)
  tails S hS := by
    simp only [matrix_card_eq_lem, neg_neg]
    exact X.tendsto_eq_lem_228 h h' hS
end CoreArithmeticNs

end PlacedTensorLiouville
