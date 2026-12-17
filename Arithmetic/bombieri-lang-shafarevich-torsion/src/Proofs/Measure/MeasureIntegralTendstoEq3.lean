module

public import Proofs.Measure.MeasureFilterDist6
import Proofs.Measure.MeasureIntegrableIntegral34
import Proofs.Measure.MeasurableMeasureIntegral2
import Proofs.Measure.MeasureFilterEnnrealLt

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]
open aux_sym_10020
theorem aux_eq_lem_9201 (x y : aux_sym_6440 L) : x ⊞₂ y = aux_sym_39 x y := by
  have left : dist x (aux_sym_226 (1 / 2) (aux_sym_39 x y)) ≤ 1 / 2 * dist x y := (AuxNs6457.dist_eq_lem_28 x y).le
  have right : dist (aux_sym_226 (1 / 2) (aux_sym_39 x y)) y ≤ (1 - 1 / 2) * dist x y := by
    rw [dist_comm, aux_eq_lem_129, AuxNs6457.dist_eq_lem_28, dist_comm]; linarith
  rw [box, AuxNs355.mid, ← AuxNs355.eq_of_dist_lem_12 (by norm_num) left right, ← aux_eq_lem_22, ← mul_smul]
  norm_num
theorem aux_lem_27740 (x y : aux_sym_6440 L) (c : ℝ) : (x ⊞₂ y).step c =
    ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by rw [aux_eq_lem_9201, aux_eq_lem_6176]
theorem aux_sym_4277 (x y : aux_sym_6440 L) : aux_sym_6129 x y = ∫ p, p.1 * p.2 ∂aux_decl_825 x y := by
  rw [aux_sym_6129, aux_sym_2804, aux_sym_2804, aux_eq_lem_274, AuxNs6457.dist_eq_lem_105, AuxNs6457.dist_eq_lem_105, AuxNs6457.dist_eq_lem_85, ← aux_sym_7623]
  ring
theorem aux_eq_lem_12986 (x y : aux_sym_6440 L) : (x ⊞₂ y).aux_decl_3 = (aux_decl_825 x y).map fun p => p.1 + p.2 := by
  rw [aux_eq_lem_9201, aux_lem_28969]
theorem aux_le_lem_9966 (deg : L → ℝ) (h0 : deg ⊥ = 0) (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : aux_sym_6440 L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    integralDef_6 deg x + integralDef_6 deg y ≤ integralDef_6 deg (x ⊞₂ y) := by
  rw [aux_eq_lem_9201]
  exact aux_le_lem_6268 deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) fun _ => trivial
theorem of_nnreal_lem_366 (A : ℝ≥0) : LipschitzWith 1 (aux_decl_133 A : aux_sym_6440 L → aux_sym_6440 L) := AuxNs6457.of_nnreal_lem_366 A
theorem integral_dist_eq_of_nnreal_lem (A : ℝ≥0) (x : aux_sym_6440 L) : dist x (x.aux_decl_133 A) ^ 2 = ∫ a, (max (|a| - A) 0) ^ 2 ∂x.aux_decl_3 :=
  AuxNs6457.integral_dist_eq_of_nnreal_lem A x
theorem dist_le_lem_299 {δ θ : ℝ} (hδ : 0 < δ) (x : aux_sym_6440 L) : dist x (x.aux_decl_82 δ θ hδ) ≤ δ * √(aux_sym_127 L) :=
  AuxNs6457.dist_le_lem_299 hδ x
theorem aux_le_lem_3885 (deg : L → ℝ) (P : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ P, ∀ b ∈ P, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : aux_sym_6440 L}
    (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) (hx' : ∀ a, x.step a ∈ P)
    (hy' : ∀ a, y.step a ∈ P) :
    integralDef_6 deg x + integralDef_6 deg y ≤ integralDef_6 deg (x ⊞₂ y) ∧ ∀ a, (x ⊞₂ y).step a ∈ P := by
  rw [aux_eq_lem_9201]
  exact ⟨aux_le_lem_6268 deg P h0 sup hx hy hx' hy', aux_mem_lem_1750 hx hx' hy'⟩
theorem aux_lem_19508 {x x' y y' : aux_sym_6440 L} (h : x ≤ x') (h' : y ≤ y') : x ⊞₂ y ≤ x' ⊞₂ y' := by
  rw [aux_eq_lem_9201, aux_eq_lem_9201]; exact AuxNs6457.aux_le_lem_80 h h'
theorem aux_eq_lem_11724 (x y : aux_sym_6440 L) : aux_decl_825 x (x ⊞₂ y) = (aux_decl_825 x y).map fun p => (p.1, p.1 + p.2) := by
  rw [aux_eq_lem_9201, aux_lem_26793]
theorem aux_eq_lem_10516 (x : aux_sym_6440 L) (c : ℝ) : x ⊞₂ const c = x.aux_sym_366 c := by rw [aux_eq_lem_9201, AuxNs6457.aux_eq_lem_208]
theorem aux_eq_lem_14433 (x y : aux_sym_6440 L) (c : ℝ) : x.aux_sym_366 c ⊞₂ y = (x ⊞₂ y).aux_sym_366 c := by
  rw [aux_eq_lem_9201, aux_eq_lem_9201, AuxNs6457.aux_eq_lem_13379]
theorem aux_eq_lem_10158 (φ ψ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (h : AuxNs1460 (φ + ψ)) (x : aux_sym_6440 L) :
    comp φ hφ x ⊞₂ comp ψ hψ x = comp (φ + ψ) h x := by rw [aux_eq_lem_9201, AuxNs6457.aux_eq_lem_883]
theorem aux_eq_lem_9626 (φ ψ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (h : AuxNs1460 (φ + ψ)) (V x : aux_sym_6440 L) :
    comp φ hφ V ⊞₂ (comp ψ hψ V ⊞₂ x) = comp (φ + ψ) h V ⊞₂ x := by
  rw [aux_eq_lem_9201, aux_eq_lem_9201, aux_eq_lem_9201, AuxNs6457.aux_eq_lem_5947]
theorem aux_eq_lem_174 (h : AuxNs1460 id) (x : aux_sym_6440 L) : comp id h x = x := AuxNs6457.aux_eq_lem_174 h x
theorem eq_of_nnreal_lem_81 (t : ℝ≥0) (h : AuxNs1460 fun a => t * a) (x : aux_sym_6440 L) : t • x = comp _ h x := AuxNs6457.eq_of_nnreal_lem_535 t h x
theorem eq_of_nnreal_lem_430 (A : ℝ≥0) (h : AuxNs1460 fun a => max (-A) (min A a)) (x : aux_sym_6440 L) : aux_decl_133 A x = comp _ h x :=
  AuxNs6457.eq_of_nnreal_lem_430 A h x
theorem integral_dist_eq_lem_7 (φ ψ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (x : aux_sym_6440 L) :
    dist (comp φ hφ x) (comp ψ hψ x) ^ 2 = ∫ a, (φ a - ψ a) ^ 2 ∂x.aux_decl_3 := AuxNs6457.integral_dist_eq_lem_7 φ ψ hφ hψ x
theorem of_nnreal_lem_489 {φ : ℝ → ℝ} (h : AuxNs1460 φ) {K : ℝ≥0} (hK : LipschitzWith K φ) :
    LipschitzWith K (comp φ h : aux_sym_6440 L → aux_sym_6440 L) := AuxNs6457.of_nnreal_lem_489 h hK
theorem tendsto_nhds_lem_256 (x : aux_sym_6440 L) : Tendsto (fun A : ℝ≥0 => aux_decl_133 A x) atTop (𝓝 x) := AuxNs6457.tendsto_nhds_lem_256 x
theorem dist_le_lem_143 {x y : aux_sym_6440 L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : x ≤ y.aux_sym_366 δ) (h₂ : y ≤ x.aux_sym_366 δ) :
    dist x y ≤ δ * √(aux_sym_127 L) := AuxNs6457.dist_le_lem_143 hδ h₁ h₂
theorem aux_sym_320 : IsClosed {p : aux_sym_6440 L × aux_sym_6440 L | p.1 ≤ p.2} := AuxNs6457.aux_sym_320
theorem aux_mem_lem_1457 {S : Set L} (hS : AuxStruct315.aux_decl_224 S ⊆ S) : IsClosed {x : aux_sym_6440 L | ∀ a, x.step a ∈ S} :=
  AuxNs6457.aux_mem_lem_1457 hS
end aux_sym_6440

end aux_sym_4249
