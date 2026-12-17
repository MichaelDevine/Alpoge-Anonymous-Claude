module

public import Proofs.Convex.ConvexMeasurableMeasureEq2
import Proofs.Measure.MeasureIntegrableMatrixLe
import Proofs.Measure.MeasureIntegralTendsto4

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : aux_sym_3844.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.aux_sym_127 = 1) (aux_sym_6589 : matrixDef_298 v)
include hm aux_sym_6589
theorem card_le_lem_114 (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    aux_sym_1282 v (fun i => z ⊞₂ y i) β ≤ aux_sym_1282 v y β + Fintype.card ρ * z.aux_sym_181 := by
  rw [aux_eq_lem_1602 hm aux_sym_6589, aux_eq_lem_1602 hm aux_sym_6589, ← AuxNs2672.card_eq_lem_96, add_comm, ← aux_sym_6440.aux_eq_lem_2289]
  exact aux_sym_6440.aux_le_lem_7189 (AuxNs2672.aux_le_lem_3989 aux_sym_6589 z y β)
theorem aux_le_lem_7751 {M' : aux_sym_3844.{u} K} (d : aux_sym_3844.AuxStruct334 M M') (y : κ → M.F) (β : κ → ℝ) :
    aux_sym_1282 v (fun i => d.aux_sym_4638 (y i)) β ≤ aux_sym_1282 v y β :=
  integral_mono (integrable_lem_32 (d.aux_sym_127.trans hm) aux_sym_6589 _ β) (integrable_lem_32 hm aux_sym_6589 y β)
    fun _ => sub_le_sub_right (AuxNs2672.aux_le_lem_6535 d _) _
theorem nnreal_lem_50 {z : M.F} (hz : z.aux_sym_181 = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => aux_sym_1282 v (fun i => ϱ • z ⊞₂ y i) β := by
  intro ϱ h_step_25787 h
  obtain ⟨η, rfl⟩ := exists_add_of_le h
  have split : ∀ i, (ϱ + η) • z ⊞₂ y i = η • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [aux_sym_7494, ← aux_sym_6440.eq_of_nnreal_lem_367, aux_sym_7494, aux_sym_7494 (y i)]
  simp only [split]
  simpa [aux_sym_6440.aux_sym_1080, hz] using card_le_lem_114 hm aux_sym_6589 (η • z) (fun i => ϱ • z ⊞₂ y i) β
private theorem le_of_nnreal_lem_53 {z : M.F} (hz : z.aux_sym_181 = 0) (C : M.AuxNs3039)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    aux_sym_1282 v (fun i => C.aux_decl_612 (ϱ • z ⊞₂ y i)) β ≤ aux_sym_1282 v (fun i => C.aux_decl_612 (y i)) β := by
  have aux_sym_4773 : ∀ x, aux_sym_6129 (C.aux_sym_10573.aux_sym_4638 z) (C.aux_sym_10573.aux_sym_4638 x) = aux_sym_6129 z x := fun x => C.aux_sym_6944 hC (by
    rw [aux_sym_6129, dist_eq_lem_127, aux_eq_lem_15214, aux_sym_2604]
    ring)
  have box : ∀ i, C.aux_decl_612 (ϱ • z ⊞₂ y i) = C.aux_sym_10573.aux_sym_4638 (ϱ • z) ⊞₂ C.aux_decl_612 (y i) := fun i =>
    C.aux_sym_10573.aux_eq_lem_15705 (by rw [C.aux_sym_10573.eq_of_nnreal_lem_300, aux_sym_1725, aux_sym_1725, aux_sym_4773])
  simp only [box]
  simpa [C.aux_sym_10573.aux_eq_lem_485, aux_sym_6440.aux_sym_1080, hz] using
    card_le_lem_114 (C.aux_sym_10573.aux_sym_127.trans hm) aux_sym_6589 (C.aux_sym_10573.aux_sym_4638 (ϱ • z)) (fun i => C.aux_decl_612 (y i)) β
private theorem eventually_filter_le_lem_11 {z : M.F} (hz : z.aux_sym_181 = 0) (aux_sym_2268 : ∀ a, z.aux_decl_3 {a} = 0) (C : M.AuxNs3039)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) {y : κ → M.F} {ξ : ℝ≥0} (hy : ∀ i, (y i).AuxNs381 ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ϱ : ℝ≥0 in atTop, aux_sym_1282 v (fun i => ϱ • z ⊞₂ y i) 0 ≤ aux_sym_1282 v (fun i => C.aux_decl_612 (y i)) 0 + ε := by
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a by
    simpa only [exists_or, exists_const] using hC j
  filter_upwards [(AuxNs2672.tendsto_nhds_lem_51 (κ := κ) (g := g) (ξ := ξ) C aux_sym_2268).eventually_lt_const hε, eventually_ne_atTop 0]
    with ϱ small h_step_2350
  linarith [AuxNs2672.card_sum_le_lem_59 C hg hy h_step_2350 hm aux_sym_6589 ξ.2, le_of_nnreal_lem_53 hm aux_sym_6589 hz C hC y 0 ϱ]
theorem eventually_filter_le_lem_93 {z : M.F} (hz : z.aux_sym_181 = 0) (aux_sym_2268 : ∀ a, z.aux_decl_3 {a} = 0) (C : M.AuxNs3039)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      aux_sym_1282 v (fun i => ϱ • z ⊞₂ y i) β ≤ aux_sym_1282 v (fun i => C.aux_decl_612 (y i)) β + ε := by
  intro ε hε
  let x : κ → M.F := fun i => (y i).aux_sym_366 (β i)
  have clip : Tendsto (fun n : ℕ => ∑ i, dist (x i) ((x i).aux_decl_133 n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => aux_sym_6440.tendsto_nhds_lem_263 (x i)
  obtain ⟨n, hn⟩ := (clip.eventually_lt_const (show 0 < ε / 3 by positivity)).exists
  have hm' : C.aux_sym_8744.aux_sym_127 = 1 := C.aux_sym_10573.aux_sym_127.trans hm
  have h_step_11778 : aux_sym_1282 v (fun i => C.aux_decl_612 ((x i).aux_decl_133 n)) 0 - aux_sym_1282 v (fun i => C.aux_decl_612 (x i)) 0 ≤
      ∑ i, dist (x i) ((x i).aux_decl_133 n) := by
    refine (le_abs_self _).trans ((dist_sum_le_lem_12 hm' aux_sym_6589 _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa [aux_sym_3844.AuxNs3039.aux_eq_lem_12887, dist_comm] using C.aux_sym_10573.aux_lem_6366.dist_le_mul (x i) ((x i).aux_decl_133 n)
  filter_upwards [eventually_filter_le_lem_11 hm aux_sym_6589 hz aux_sym_2268 C hC (fun i => aux_sym_6440.of_nnreal_lem_371 (x i) n)
    (show 0 < ε / 3 by positivity)] with ϱ bounded
  have aux_sym_3679 : aux_sym_1282 v (fun i => ϱ • z ⊞₂ x i) 0 - aux_sym_1282 v (fun i => ϱ • z ⊞₂ (x i).aux_decl_133 n) 0 ≤
      ∑ i, dist (x i) ((x i).aux_decl_133 n) := by
    refine (le_abs_self _).trans ((dist_sum_le_lem_12 hm aux_sym_6589 _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa using dist_lem_19 (ϱ • z) (x i) (ϱ • z) ((x i).aux_decl_133 n)
  have raise : aux_sym_1282 v (fun i => ϱ • z ⊞₂ y i) β = aux_sym_1282 v (fun i => ϱ • z ⊞₂ x i) 0 := by
    simp only [aux_eq_lem_12683 hm aux_sym_6589 _ β, x, aux_sym_7494 (ϱ • z), aux_sym_6440.aux_eq_lem_14433]
  have h_step_49077 : aux_sym_1282 v (fun i => C.aux_decl_612 (y i)) β = aux_sym_1282 v (fun i => C.aux_decl_612 (x i)) 0 := aux_eq_lem_12683 hm' aux_sym_6589 _ β
  linarith
end

end aux_sym_4249
