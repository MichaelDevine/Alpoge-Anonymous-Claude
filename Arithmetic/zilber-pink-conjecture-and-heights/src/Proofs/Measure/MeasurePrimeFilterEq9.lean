module

public import Proofs.Measure.MeasurePrimeFilterNeZero4
import Proofs.Measure.MeasurePrimeFilterEq12

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
open aux_sym_10033
variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime]
variable {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (j : ℕ) (θ : ℝ) (ϱ : ℕ)
theorem nnreal_eq_lem_67 :
    (auxDef_3599 p h j θ ϱ).z = aux_decl_664 (ϱ * p ^ j) ((((p : ℝ≥0) ^ j) • n).aux_sym_366 θ) :=
  (nnreal_of_prime_lem p h j θ ϱ).z
theorem aux_lem_16353 {x} (hx : aux_sym_6440.AuxNs5301 n n' x) :
    aux_sym_6440.AuxNs5301 (auxDef_3599 p h j θ ϱ).z (auxDef_3599 p h j θ ϱ).z' x :=
  (nnreal_of_prime_lem p h j θ ϱ).aux_sym_10934 hx
theorem aux_lem_24413 : aux_sym_6440.AuxNs5301 n n' (auxDef_3599 p h j θ ϱ).z ∧ aux_sym_6440.AuxNs5301 n n' (auxDef_3599 p h j θ ϱ).z' :=
  (nnreal_of_prime_lem p h j θ ϱ).aux_sym_4773
theorem aux_lem_14803 {u u'} (hu : aux_sym_6440.aux_sym_9799 u u') (h₁ : aux_sym_6440.AuxNs5301 u u' n)
    (h₂ : aux_sym_6440.AuxNs5301 u u' n') :
    aux_sym_6440.AuxNs5301 u u' (auxDef_3599 p h j θ ϱ).z ∧ aux_sym_6440.AuxNs5301 u u' (auxDef_3599 p h j θ ϱ).z' :=
  (nnreal_of_prime_lem p h j θ ϱ).aux_lem_12337 hu h₁ h₂
theorem aux_eq_lem_1752 (φ : M.toAuxStruct26.Hom N.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := N) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A)
    (h' : aux_sym_6440.aux_sym_9799 (aux_sym_3844.aux_decl_926 φ hφ n) (aux_sym_3844.aux_decl_926 φ hφ n')) :
    (auxDef_3599 p h' j θ ϱ).z = aux_sym_3844.aux_decl_926 φ hφ (auxDef_3599 p h j θ ϱ).z ∧
      (auxDef_3599 p h' j θ ϱ).z' = aux_sym_3844.aux_decl_926 φ hφ (auxDef_3599 p h j θ ϱ).z' := by
  have hz : (auxDef_3599 p h' j θ ϱ).z = aux_sym_3844.aux_decl_926 φ hφ (auxDef_3599 p h j θ ϱ).z := by
    rw [nnreal_eq_lem_67, nnreal_eq_lem_67]
    exact (of_nnreal_lem_96 _ hφ _ _ _ _ _).symm
  refine ⟨hz, (nnreal_of_prime_lem p h' j θ ϱ).aux_eq_lem_4332 ?_ ((aux_lem_13510 φ hφ).2 (aux_lem_24413 h j θ ϱ).2)⟩
  exact hz ▸ (aux_lem_8935 φ hφ).2 (AuxNs66.aux_sym_2786 _)
theorem dist_nnreal_le_lem_12 (hM : M.aux_sym_127 = 1) (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    dist (((p : ℝ≥0) ^ j)⁻¹ • (auxDef_3599 p h j θ ϱ).z) n ≤ dist n (n.aux_decl_133 ϱ) + 2 / p ^ j ∧
      dist (((p : ℝ≥0) ^ j)⁻¹ • (auxDef_3599 p h j θ ϱ).z') n' ≤ dist n (n.aux_decl_133 ϱ) + 2 / p ^ j := by
  simpa only [NNReal.coe_pow, NNReal.coe_natCast] using (nnreal_of_prime_lem p h j θ ϱ).aux_le_lem_87 hM
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
    ((abs_of_nonneg hθ.1).trans_le hθ.2.le) (ϱ := ϱ) (by push_cast; ring)
theorem dist_le_of_nnreal_lem_52 (h_step_27293 : M.aux_sym_127 = 1) {x y : M.F} {η : ℝ}
    (hxy : ∀ t, AuxStruct315.aux_decl_247 (x.step t) (y.step t) ≤ η)
    (A : ℝ≥0) : dist x y ≤ dist x (x.aux_decl_133 A) + dist y (y.aux_decl_133 A) + 2 * A * √η :=
  aux_sym_6440.dist_le_of_nnreal_lem_8 hxy A
variable [Infinite K] [CharP K p] [PerfectRing K p]
variable {α α' β β' : M.F}
theorem dist_nnreal_le_lem_14 (hM : M.aux_sym_127 = 1) (H : AuxNs6433 α α' β β') (hβ : aux_sym_6440.aux_sym_9799 β' β)
    (ξ : aux_sym_3096 p M) (hξ : ∀ t, aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') (ξ.aux_sym_347 t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ h_step_8403 J : ℕ, 0 < J ∧ ∀ ϱ ≥ h_step_8403, ∀ j, ∃ (e : aux_sym_10033.AuxNs66 M) (c : Fin J → aux_sym_10033.AuxNs66 M),
      (∀ S, aux_sym_6440.AuxNs6352 (α ⊞₂ β) (α' ⊞₂ β') S → aux_sym_6440.AuxNs6352 e.z e.z' S) ∧
      (∃ (κ : ℝ≥0) (R : ℕ), e.z = aux_decl_664 R (κ • (α ⊞₂ β))) ∧
      (∀ i, AuxNs2794 e (c i) fun m => auxDef_3599 p H.aux_sym_6252 j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.auxDef_6872 j s (c i)) (ξ.auxDef_6872 j s (auxDef_3599 p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  obtain ⟨h_step_8403, J, aux_sym_5952, main⟩ := dist_nnreal_ne_zero_lem (p := p) hM H hβ ξ hξ s hε
  exact ⟨h_step_8403, J, aux_sym_5952, fun ϱ h_step_2350 j => let ⟨e, c, κ, R, _, he, hc, aux_sym_3679⟩ := main ϱ h_step_2350 j
    ⟨e, c, he.aux_sym_7104, ⟨κ, R, by rw [he.z, aux_sym_6440.aux_eq_lem_6083]⟩, hc, aux_sym_3679⟩⟩
theorem aux_le_lem_4437 (hM : M.aux_sym_127 = 1) (H : AuxNs6433 α α' β β') (hβ : aux_sym_6440.aux_sym_9799 β' β)
    (ξ : aux_sym_3096 p M) (hξ : ∀ t, aux_sym_6440.AuxNs5301 (α ⊞₂ β) (α' ⊞₂ β') (ξ.aux_sym_347 t)) (s : OnePoint K)
    (d : aux_sym_3844.AuxStruct334 M N) (hd : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 (α ⊞₂ β)) (d.aux_sym_4638 (α' ⊞₂ β'))) (z : N.F)
    (hz : aux_sym_6440.AuxNs5301 (d.aux_sym_4638 (α ⊞₂ β)) (d.aux_sym_4638 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ h_step_8403 : ℕ, ∀ ϱ ≥ h_step_8403, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      aux_sym_6129 (d.aux_sym_4638 (ξ.auxDef_6872 j s (auxDef_3599 p hβ j θ' ϱ))) z - ε ≤
        aux_sym_6129 (d.aux_sym_4638 (ξ.auxDef_6872 j s (auxDef_3599 p H.aux_sym_6252 j θ ϱ))) z := by
  obtain ⟨h_step_8403, main⟩ := aux_le_lem_7246 (p := p) hM H hβ ξ hξ s d hd z hz hε
  exact ⟨h_step_8403, fun ϱ h_step_2350 j => (main ϱ h_step_2350 j).imp fun θ ⟨hθ, le⟩ => ⟨hθ, θ, hθ, le⟩⟩
end aux_sym_4249.aux_sym_1256
