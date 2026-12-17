module

public import Proofs.Measure.MeasureFilterDistLe
import Proofs.Topology.TendstoNhdsFilter23
import Proofs.Topology.InnerProdTendstoEventually

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxNs355
variable {X : Type*} [MetricSpace X] [AuxNs355 X]

theorem dist_le_lem_92 (x y x' y' : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (aux_sym_3431 x y t) (aux_sym_3431 x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' :=
  AuxNs2922.dist_le_lem_92 x y x' y' ht
theorem aux_sym_1413 (x x' y y' : X) :
    dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' :=
  AuxNs2922.aux_sym_1413 x x' y y'
theorem eq_of_dist_lem_13 {Y : Type*} [MetricSpace Y] [AuxNs355 Y] {f : X → Y} (hf : LipschitzWith 1 f)
    {x y : X} (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    f (aux_sym_3431 x y t) = aux_sym_3431 (f x) (f y) t :=
  AuxNs2922.eq_of_dist_lem_13 hf h ht
theorem dist_eq_lem_81 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist x (aux_sym_3431 x y t) = t * dist x y :=
  AuxNs2922.dist_eq_lem_81 x y ht
theorem dist_eq_lem_7 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (aux_sym_3431 x y t) y = (1 - t) * dist x y :=
  AuxNs2922.dist_eq_lem_7 x y ht
theorem eq_of_dist_lem_12 {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = aux_sym_3431 x y t :=
  AuxNs2922.eq_of_dist_lem_12 ht h₁ h₂
theorem aux_eq_lem_957 (x y : X) : mid x y = mid y x :=
  AuxNs2922.aux_eq_lem_957 x y
theorem dist_le_lem_113 (x y z : X) :
    dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  AuxNs2922.dist_le_lem_113 x y z
theorem tendsto_nhds_of_filter_lem_2 {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ))
    (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Tendsto (fun i => aux_sym_3431 (x i) (y i) (t i)) l (𝓝 (aux_sym_3431 a b τ)) :=
  AuxNs2922.tendsto_nhds_of_filter_lem_2 hx hy ht h hτ
theorem aux_sym_3439 (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  AuxNs2922.aux_sym_3439 a b c d
theorem dist_lem_14 {x y z : X} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (h : dist z (aux_sym_3431 x y τ) ^ 2 =
    (1 - τ) * dist z x ^ 2 + τ * dist z y ^ 2 - τ * (1 - τ) * dist x y ^ 2) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (aux_sym_3431 z x s) (aux_sym_3431 z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2
        - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) :=
  AuxNs2922.dist_lem_14 hτ h hs ht
theorem aux_eq_lem_5521 {Y : Type*} [MetricSpace Y] [AuxNs355 Y] {f : X → Y} (hf : Isometry f)
    (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (aux_sym_3431 x y t) = aux_sym_3431 (f x) (f y) t :=
  eq_of_dist_lem_13 hf.lipschitzWith (hf.dist_eq x y) ht
theorem aux_eq_lem_12994 {G : Type*} [SMul G X] [IsIsometricSMul G X] (g : G) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : g • aux_sym_3431 x y t = aux_sym_3431 (g • x) (g • y) t :=
  aux_eq_lem_5521 (isometry_smul X g) x y ht
theorem AuxNs2188.aux_sym_354 {K : Set X} (h : AuxNs2188 K) : AuxNs2188 (closure K) :=
  AuxNs2922.aux_lem_10037 h
theorem AuxNs2188.i_inter_lem {ι : Sort*} {K : ι → Set X} (h : ∀ i, AuxNs2188 (K i)) :
    AuxNs2188 (⋂ i, K i) := fun x hx y hy t ht =>
  Set.mem_iInter.2 fun i => h i x (Set.mem_iInter.1 hx i) y (Set.mem_iInter.1 hy i) t ht
theorem AuxNs2188.aux_lem_4 {K K' : Set X} (h : AuxNs2188 K) (h' : AuxNs2188 K') : AuxNs2188 (K ∩ K') :=
  fun x hx y hy t ht => ⟨h x hx.1 y hy.1 t ht, h' x hx.2 y hy.2 t ht⟩
theorem AuxNs2133.aux_decl [Nonempty X] : AuxNs2133 (Set.univ : Set X) :=
  ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, Set.univ_nonempty⟩
theorem AuxNs2133.aux_lem_4 {K K' : Set X} (h : AuxNs2133 K) (h' : AuxNs2133 K') (ne : (K ∩ K').Nonempty) :
    AuxNs2133 (K ∩ K') :=
  ⟨h.closed.inter h'.closed, h.convex.aux_lem_4 h'.convex, ne⟩
theorem AuxNs2133.i_inter_lem {ι : Sort*} {K : ι → Set X} (h : ∀ i, AuxNs2133 (K i)) (ne : (⋂ i, K i).Nonempty) :
    AuxNs2133 (⋂ i, K i) :=
  ⟨isClosed_iInter fun i => (h i).closed, AuxNs2188.i_inter_lem fun i => (h i).convex, ne⟩
theorem aux_eq_lem_14951 {Y : Type*} [MetricSpace Y] [AuxNs355 Y] {f g : X → Y} (hf : Isometry f)
    (hg : Isometry g) : AuxNs2188 {x | f x = g x} := fun x hx y hy t ht => by
  simp only [Set.mem_ofPred_eq, aux_eq_lem_5521 hf x y ht, aux_eq_lem_5521 hg x y ht, hx.out, hy.out]
theorem aux_lem_21583 {Y : Type*} [MetricSpace Y] [AuxNs355 Y] [Nonempty X] {f : X → Y}
    (hf : Isometry f) : AuxNs2133 (Set.range f) :=
  AuxNs2922.aux_lem_21583 hf
theorem AuxNs2133.aux_lem_152 {K : Set X} (h : AuxNs2133 K) : AuxNs355 K :=
  AuxNs2922.aux_lem_24302 h
theorem AuxNs2133.aux_eq_lem_4594 {K : Set X} (h : AuxNs2133 K) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((haveI := h.aux_lem_152; aux_sym_3431 x y t : K) : X) = aux_sym_3431 (x : X) y t :=
  have := h.aux_lem_152; aux_eq_lem_5521 isometry_subtype_coe x y ht
omit [AuxNs355 X] in
theorem of_dist_lem_16 [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : AuxNs355 X :=
  AuxNs2922.of_dist_lem_16 hD h
instance (priority := 100) of_inner_prod_norm_lem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : AuxNs355 E :=
  AuxNs2922.of_inner_prod_norm_lem
end AuxNs355

end aux_sym_4249
