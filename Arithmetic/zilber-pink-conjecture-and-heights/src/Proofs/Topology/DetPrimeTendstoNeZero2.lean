module
public import Proofs.Measure.MeasureIntegralPolyEq3
import Proofs.Measure.MeasureIntegrableIntegralEq60
import Proofs.Measure.MeasureIntegrableIntegralLe42

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs3021
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

section aux_sym_6093
variable (p : ℕ) [Fact p.Prime]

theorem aux_ne_zero_lem_371 (f : ℕ) : (p : ℝ≥0) ^ f ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem tendsto_lem : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt)

def aux_sym_5829 (f : ℕ) (z : M.F) : M.F := ((p : ℝ≥0) ^ f)⁻¹ • aux_decl_664 (p ^ f * f) ((p : ℝ≥0) ^ f • z)

theorem aux_eq_lem_14205 (f : ℕ) (z : M.F) : (p : ℝ≥0) ^ f • aux_sym_5829 p f z = aux_decl_664 (p ^ f * f) ((p : ℝ≥0) ^ f • z) :=
  smul_inv_smul₀ (aux_ne_zero_lem_371 p f) _

theorem nnreal_lem_24 (f : ℕ) (z : M.F) : AuxNs2652 ((p : ℝ≥0) ^ f • aux_sym_5829 p f z) (p ^ f * f) :=
  aux_eq_lem_14205 p f z ▸ aux_lem_6400 _ _

theorem dist_le_lem_128 (f : ℕ) (z : M.F) : dist (aux_sym_5829 p f z) z ≤ √M.aux_sym_127 / p ^ f + dist z (z.aux_decl_133 f) := by
  have hc := aux_ne_zero_lem_371 p f
  refine (dist_triangle_right _ _ (z.aux_decl_133 f)).trans (add_le_add ?_ le_rfl)
  rw [aux_sym_5829, aux_decl_664, Nat.cast_mul, Nat.cast_pow, aux_sym_6440.eq_of_nnreal_lem_516 hc]
  nth_rw 2 [← inv_smul_smul₀ hc (z.aux_decl_133 f)]
  grw [aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm, aux_sym_6440.dist_le_lem_299]
  simp [aux_sym_3844.aux_sym_10508, div_eq_inv_mul]

theorem tendsto_nhds_lem_99 (z : M.F) : Tendsto (fun f => aux_sym_5829 p f z) atTop (𝓝 z) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (dist_le_lem_128 p · z) ?_
  simpa using ((tendsto_const_nhds (x := √M.aux_sym_127)).div_atTop (tendsto_lem p)).add
    (aux_sym_6440.tendsto_nhds_lem_263 z)

theorem aux_mem_lem_2610 {𝒟 : Set (AuxNs420 M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) {z : M.F} (hz : ∀ a, z.step a ∈ 𝒟) (f : ℕ)
    (a : ℝ) : (aux_sym_5829 p f z).step a ∈ 𝒟 := by
  rw [aux_sym_5829, aux_sym_6440.aux_sym_10291 (inv_ne_zero (aux_ne_zero_lem_371 p f)), aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525]
  split_ifs <;> simp_all [aux_sym_6440.aux_sym_10291 (aux_ne_zero_lem_371 p f)]
end aux_sym_6093

section Node
omit [Field K]
def aux_sym_118 (N : Finset (OnePoint K)) (v : Fin N.card) : OnePoint K := N.equivFin.symm v

theorem aux_lem_22181 (N : Finset (OnePoint K)) (v : Fin N.card) : aux_sym_118 N v ∈ N := (N.equivFin.symm v).2

theorem aux_lem_17329 {N : Finset (OnePoint K)} {w : OnePoint K} (hw : w ∈ N) : ∃ v, aux_sym_118 N v = w :=
  ⟨N.equivFin ⟨w, hw⟩, by simp [aux_sym_118]⟩

theorem sum_eq_of_finset_lem_102 {A : Type*} [AddCommMonoid A] (N : Finset (OnePoint K)) (F : OnePoint K → A) :
    ∑ v, F (aux_sym_118 N v) = ∑ w ∈ N, F w :=
  (Equiv.sum_comp N.equivFin.symm fun w : N => F w).trans (Finset.sum_coe_sort N F)
end Node

theorem aux_ne_lem_99 {a b : OnePoint K} (h : a ≠ b) :
    aux_sym_439 a 0 0 * aux_sym_439 b 0 1 ≠ aux_sym_439 a 0 1 * aux_sym_439 b 0 0 := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;> simp_all [aux_sym_439, eq_comm]

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))

structure AuxNs2493 (f : ℕ) (y : OnePoint K → aux_sym_6424 M) (D : AuxStruct29 M N.card) : Prop where
  g : D.g = fun v => aux_sym_439 (aux_sym_196 p f (aux_sym_118 N v))
  z : ∀ v, D.z v = (p : ℝ≥0) ^ f • y (aux_sym_118 N v)
  fib : ∀ s, D.aux_sym_228.aux_sym_347 (aux_sym_283 (aux_sym_196 p f s)) = (p : ℝ≥0) ^ f • aux_sym_10283 p N y s

theorem aux_lem_28359 (f : ℕ) {y : OnePoint K → aux_sym_6424 M} (hy : ∀ v ∈ N, ∃ R, AuxNs2652 ((p : ℝ≥0) ^ f • y v) R) :
    ∃ D, AuxNs2493 p N f y D := by
  classical
  choose! R hR using hy
  let D : AuxStruct29 M N.card :=
    { g := fun v => aux_sym_439 (aux_sym_196 p f (aux_sym_118 N v))
      det := fun v => by simp [det_eq_lem_43]
      aux_sym_6434 := fun v w hvw => aux_ne_lem_99 fun h => hvw <| N.equivFin.symm.injective <|
        Subtype.val_injective (Function.LeftInverse.injective ((AuxNs1460.aux_decl_111 K p).aux_eq_lem_7907 f) h)
      z := fun v => (p : ℝ≥0) ^ f • y (aux_sym_118 N v)
      R := fun v => R (aux_sym_118 N v)
      int := fun v => hR _ (aux_lem_22181 N v) }
  refine ⟨D, rfl, fun _ => rfl, fun s => ?_⟩
  rw [← nnreal_lem_19]
  refine (aux_eq_lem_16461 (p := p) (N := N.image (aux_sym_196 p f))
    (z := fun v => (p : ℝ≥0) ^ f • y ((AuxNs1460.aux_decl_111 K p).up f v)) (s := aux_sym_196 p f s) D
    (fun v => aux_sym_196 p f (aux_sym_118 N v)) (fun w => ?_) (fun v => ?_) (fun v => ?_)).symm
  · aesop (add safe forward aux_lem_17329, safe aux_lem_22181)
  · exact (aux_iff_lem_201 _ _).2 rfl
  · rw [AuxNs1460.aux_eq_lem_7907]

theorem aux_exists_lem_113 (f : ℕ) (z : OnePoint K → aux_sym_6424 M) : ∃ D, AuxNs2493 p N f (fun v => aux_sym_5829 p f (z v)) D :=
  aux_lem_28359 p N f fun v _ => ⟨_, nnreal_lem_24 p f (z v)⟩

theorem tendsto_nhds_lem_46 {y : ℕ → OnePoint K → aux_sym_6424 M} {z : OnePoint K → aux_sym_6424 M}
    (h : ∀ v ∈ N, Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s : OnePoint K) :
    Tendsto (fun f => aux_sym_10283 p N (y f) s) atTop (𝓝 (aux_sym_10283 p N z s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun f => dist_sum_le_lem_6 p N (y f) z s) ?_
  simpa using tendsto_finsetSum N fun v aux_sym_6589 => (tendsto_iff_dist_tendsto_zero.1 (h v aux_sym_6589))

theorem tendsto_nhds_lem_216 (z : OnePoint K → aux_sym_6424 M) (s : OnePoint K) :
    Tendsto (fun f => aux_sym_10283 p N (fun v => aux_sym_5829 p f (z v)) s) atTop (𝓝 (aux_sym_10283 p N z s)) :=
  tendsto_nhds_lem_46 p N (fun v _ => tendsto_nhds_lem_99 p (z v)) s

theorem mem_of_card_lem_13 {𝒟 : Set (AuxNs420 M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (closed : AuxStruct315.aux_decl_224 𝒟 ⊆ 𝒟)
    (fib : ∀ D : AuxStruct29 M N.card, (∀ v a, (D.z v).step a ∈ 𝒟) → ∀ q ≠ 0, ∀ a, (D.aux_sym_228.aux_sym_347 q).step a ∈ 𝒟)
    {z : OnePoint K → aux_sym_6424 M} (hz : ∀ v ∈ N, ∀ a, (z v).step a ∈ 𝒟) (s : OnePoint K) (a : ℝ) :
    (aux_sym_10283 p N z s).step a ∈ 𝒟 := by
  refine (aux_sym_6440.aux_mem_lem_1457 closed).mem_of_tendsto (tendsto_nhds_lem_216 p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D, hD⟩ := aux_exists_lem_113 p N f z
  have hc := aux_ne_zero_lem_371 p f
  rw [← inv_smul_smul₀ hc (aux_sym_10283 p N _ s), ← hD.fib, aux_sym_6440.aux_sym_10291 (inv_ne_zero hc)]
  refine fib D (fun v c => ?_) _ (aux_ne_zero_lem_515 _) _
  rw [hD.z, aux_sym_6440.aux_sym_10291 hc]
  exact aux_mem_lem_2610 p top bot (hz _ (aux_lem_22181 N v)) f _
end aux_sym_4249.aux_sym_1256.AuxNs3021
