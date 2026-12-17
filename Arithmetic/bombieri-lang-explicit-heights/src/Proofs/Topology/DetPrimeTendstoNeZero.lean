module

public import Proofs.Measure.MeasurePolyZmodEq2
import Proofs.Measure.MeasureIntegrableIntegral28
import Proofs.Measure.MeasureIntegrableIntegralLe8

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs3021
open aux_sym_10020 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

section aux_sym_6093
variable (p : ℕ) [Fact p.Prime]

theorem aux_ne_zero_lem_371 (f : ℕ) : (p : ℝ≥0) ^ f ≠ 0 := pow_ne_zero f (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem tendsto_lem : Tendsto (fun f : ℕ => (p : ℝ) ^ f) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

def aux_sym_5829 (f : ℕ) (z : M.F) : M.F := ((p : ℝ≥0) ^ f)⁻¹ • aux_decl_664 (p ^ f * f) ((p : ℝ≥0) ^ f • z)

theorem aux_eq_lem_14205 (f : ℕ) (z : M.F) : (p : ℝ≥0) ^ f • aux_sym_5829 p f z = aux_decl_664 (p ^ f * f) ((p : ℝ≥0) ^ f • z) :=
  smul_inv_smul₀ (aux_ne_zero_lem_371 p f) _

theorem nnreal_lem_24 (f : ℕ) (z : M.F) : AuxNs2652 ((p : ℝ≥0) ^ f • aux_sym_5829 p f z) (p ^ f * f) :=
  aux_eq_lem_14205 p f z ▸ aux_lem_6400 _ _

theorem dist_le_lem_128 (f : ℕ) (z : M.F) : dist (aux_sym_5829 p f z) z ≤ √M.aux_sym_127 / p ^ f + dist z (z.aux_decl_133 f) := by
  have round : dist (aux_sym_5829 p f z) (z.aux_decl_133 f) ≤ √M.aux_sym_127 / p ^ f := by
    have aux_sym_3679 := aux_sym_6440.dist_le_lem_299 (θ := 0) one_pos ((p : ℝ≥0) ^ f • z.aux_decl_133 f)
    conv_lhs => rw [← inv_smul_smul₀ (aux_ne_zero_lem_371 p f) (z.aux_decl_133 f)]
    rw [aux_sym_5829, aux_sym_10020.dist_eq_of_nnreal_lem, aux_decl_664, Nat.cast_mul, Nat.cast_pow, aux_sym_6440.eq_of_nnreal_lem_516 (aux_ne_zero_lem_371 p f), dist_comm,
      div_eq_inv_mul]
    push_cast
    gcongr
    exact aux_sym_3679.trans_eq (one_mul _)
  linarith [dist_triangle_right (aux_sym_5829 p f z) z (z.aux_decl_133 f)]

theorem tendsto_nhds_lem_99 (z : M.F) : Tendsto (fun f => aux_sym_5829 p f z) atTop (𝓝 z) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => dist_le_lem_128 p f z) ?_)
  simpa using ((tendsto_lem p).const_div_atTop √M.aux_sym_127).add (aux_sym_6440.tendsto_nhds_lem_263 z)

theorem aux_mem_lem_2610 {𝒟 : Set (AuxNs420 M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) {z : M.F} (hz : ∀ a, z.step a ∈ 𝒟) (f : ℕ)
    (a : ℝ) : (aux_sym_5829 p f z).step a ∈ 𝒟 := by
  rw [aux_sym_5829, aux_sym_6440.aux_sym_10291 (inv_ne_zero (aux_ne_zero_lem_371 p f)), aux_decl_664, aux_sym_6440.aux_eq_lem_12189, aux_sym_6440.aux_sym_7525,
    aux_sym_6440.aux_sym_10291 (aux_ne_zero_lem_371 p f)]
  split_ifs
  exacts [top, hz _, bot]
end aux_sym_6093

section Node
omit [Field K]
def aux_sym_118 (N : Finset (OnePoint K)) (v : Fin N.card) : OnePoint K := N.equivFin.symm v

theorem aux_lem_22181 (N : Finset (OnePoint K)) (v : Fin N.card) : aux_sym_118 N v ∈ N := (N.equivFin.symm v).2

theorem aux_lem_17329 {N : Finset (OnePoint K)} {w : OnePoint K} (hw : w ∈ N) : ∃ v, aux_sym_118 N v = w :=
  ⟨N.equivFin ⟨w, hw⟩, by simp [aux_sym_118]⟩

theorem sum_eq_of_finset_lem_102 {A : Type*} [AddCommMonoid A] (N : Finset (OnePoint K)) (F : OnePoint K → A) :
    ∑ v, F (aux_sym_118 N v) = ∑ w ∈ N, F w :=
  (N.equivFin.symm.sum_comp fun w => F w).trans (Finset.sum_coe_sort N F)
end Node

theorem aux_ne_lem_99 {a b : OnePoint K} (h : a ≠ b) :
    aux_sym_439 a 0 0 * aux_sym_439 b 0 1 ≠ aux_sym_439 a 0 1 * aux_sym_439 b 0 0 := by
  cases a <;> cases b <;> simp_all [aux_sym_439, eq_comm]

variable [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K))

structure AuxNs2493 (f : ℕ) (y : OnePoint K → aux_sym_6424 M) (D : AuxStruct29 M N.card) : Prop where
  g : D.g = fun v => aux_sym_439 (aux_sym_196 p f (aux_sym_118 N v))
  z : ∀ v, D.z v = (p : ℝ≥0) ^ f • y (aux_sym_118 N v)
  fib : ∀ s, D.aux_sym_228.aux_sym_347 (aux_sym_283 (aux_sym_196 p f s)) = (p : ℝ≥0) ^ f • aux_sym_10283 p N y s

theorem aux_lem_28359 (f : ℕ) {y : OnePoint K → aux_sym_6424 M} (hy : ∀ v ∈ N, ∃ R, AuxNs2652 ((p : ℝ≥0) ^ f • y v) R) :
    ∃ D, AuxNs2493 p N f y D := by
  classical
  choose R hR using fun v => hy _ (aux_lem_22181 N v)
  have inj : Function.Injective fun v => aux_sym_196 p f (aux_sym_118 N v) := fun v w h =>
    N.equivFin.symm.injective (Subtype.ext (Function.LeftInverse.injective ((AuxNs1460.aux_decl_111 K p).aux_eq_lem_7907 f) h))
  let D : AuxStruct29 M N.card :=
    { g v := aux_sym_439 (aux_sym_196 p f (aux_sym_118 N v))
      det v := by rw [det_eq_lem_43]; exact one_ne_zero
      aux_sym_6434 _ _ h := aux_ne_lem_99 (inj.ne h)
      z v := (p : ℝ≥0) ^ f • y (aux_sym_118 N v)
      R := R
      int := hR }
  refine ⟨D, rfl, fun _ => rfl, fun s => ?_⟩
  rw [← nnreal_lem_19 p N y s f]
  refine (aux_eq_lem_16461 p _ _ _ D (fun v => aux_sym_196 p f (aux_sym_118 N v)) (fun w => ⟨fun hw => ?_, ?_⟩)
    (fun v => (aux_iff_lem_201 _ _).2 rfl) fun v => by rw [AuxNs1460.aux_eq_lem_7907]).symm
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨v, rfl⟩ := aux_lem_17329 hu
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact Finset.mem_image_of_mem _ (aux_lem_22181 N v)

theorem aux_exists_lem_113 (f : ℕ) (z : OnePoint K → aux_sym_6424 M) : ∃ D, AuxNs2493 p N f (fun v => aux_sym_5829 p f (z v)) D :=
  aux_lem_28359 p N f fun v _ => ⟨_, nnreal_lem_24 p f (z v)⟩

theorem tendsto_nhds_lem_46 {y : ℕ → OnePoint K → aux_sym_6424 M} {z : OnePoint K → aux_sym_6424 M}
    (h : ∀ v ∈ N, Tendsto (fun f => y f v) atTop (𝓝 (z v))) (s : OnePoint K) :
    Tendsto (fun f => aux_sym_10283 p N (y f) s) atTop (𝓝 (aux_sym_10283 p N z s)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun f => dist_sum_le_lem_6 p N _ z s) ?_)
  simpa using tendsto_finsetSum N fun v aux_sym_6589 => tendsto_iff_dist_tendsto_zero.1 (h v aux_sym_6589)

theorem tendsto_nhds_lem_216 (z : OnePoint K → aux_sym_6424 M) (s : OnePoint K) :
    Tendsto (fun f => aux_sym_10283 p N (fun v => aux_sym_5829 p f (z v)) s) atTop (𝓝 (aux_sym_10283 p N z s)) :=
  tendsto_nhds_lem_46 p N (fun v _ => tendsto_nhds_lem_99 p (z v)) s

theorem mem_of_card_lem_13 {𝒟 : Set (AuxNs420 M)} (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟) (closed : AuxStruct315.aux_decl_224 𝒟 ⊆ 𝒟)
    (fib : ∀ D : AuxStruct29 M N.card, (∀ v a, (D.z v).step a ∈ 𝒟) → ∀ q ≠ 0, ∀ a, (D.aux_sym_228.aux_sym_347 q).step a ∈ 𝒟)
    {z : OnePoint K → aux_sym_6424 M} (hz : ∀ v ∈ N, ∀ a, (z v).step a ∈ 𝒟) (s : OnePoint K) (a : ℝ) :
    (aux_sym_10283 p N z s).step a ∈ 𝒟 := by
  refine (aux_sym_6440.aux_mem_lem_1457 closed).mem_of_tendsto (tendsto_nhds_lem_216 p N z s) (.of_forall fun f b => ?_) a
  obtain ⟨D, hD⟩ := aux_exists_lem_113 p N f z
  have steps : ∀ v c, (D.z v).step c ∈ 𝒟 := fun v c => by
    rw [hD.z, aux_sym_6440.aux_sym_10291 (aux_ne_zero_lem_371 p f)]
    exact aux_mem_lem_2610 p top bot (hz _ (aux_lem_22181 N v)) f _
  rw [← inv_smul_smul₀ (aux_ne_zero_lem_371 p f) (aux_sym_10283 p N _ s), ← hD.fib, aux_sym_6440.aux_sym_10291 (inv_ne_zero (aux_ne_zero_lem_371 p f))]
  exact fib D steps _ (aux_ne_zero_lem_515 _) _
end aux_sym_4249.aux_sym_1256.AuxNs3021
