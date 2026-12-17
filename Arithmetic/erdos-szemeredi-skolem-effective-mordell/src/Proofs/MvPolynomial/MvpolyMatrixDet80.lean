module
public import Proofs.MvPolynomial.MvpolyLinIndepIdeal2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open MvPolynomial aux_sym_5167.AuxNs256 TensorProduct AuxNs60

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : AuxNs4083 R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]

namespace AuxNs4935

variable (π : AuxNs4935 F B)

private def linearMapRingHomDef_4 :
    aux_sym_2433 B F.coord F.order →ₗ[B] (Fin g → F.fld_1262) × Fin g × F.AuxNs781 → B where
  toFun s l := π.form l.2.2
    ⟨_, π.fld_1200.aux_mem_lem_2168 F.aux_sym_9665 l.1 l.2.1 F.origin s.2⟩
  map_add' s t := by
    ext l
    rw [Pi.add_apply, ← map_add]
    congr 1
    ext
    simp [add_div, mul_add]
  map_smul' b s := by
    ext l
    rw [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    congr 1
    ext
    simp [smul_div_assoc]

private theorem aux_eq_zero_lem_365 :
    π.linearMapRingHomDef_4 ⟨F.coord F.origin ^ F.order, aux_mem_lem_235 _ _ _⟩ = 0 := by
  ext l
  refine (congrArg (π.form l.2.2) (Subtype.ext ?_)).trans (map_zero _)
  simp [div_self (pow_ne_zero F.order (F.aux_sym_9665 F.origin))]

private theorem matrix_det_eq_zero_lem_12 (s : Fin (F.rank + 1) → aux_sym_2433 B F.coord F.order)
    (γ : Fin (F.rank + 1) → (Fin g → F.fld_1262) × Fin g × F.AuxNs781) :
    (Matrix.of fun i j => π.linearMapRingHomDef_4 (s j) (γ i)).det = 0 := by
  have : IsDomain B := π.injective.isDomain (algebraMap B K)
  let one : aux_sym_2433 B F.coord F.order := ⟨F.coord F.origin ^ F.order, aux_mem_lem_235 _ _ _⟩
  have h_step_32633 : ¬LinearIndependent B fun k => Option.elim k one s := fun h => by
    have := h.cardinal_le_rank.trans π.rank_le
    simp at this
  obtain ⟨c, hc, k, hk⟩ := Fintype.not_linearIndependent_iff.mp h_step_32633
  have hsum : ∑ j, c (some j) • π.linearMapRingHomDef_4 (s j) = 0 := by
    have aux_sym_3753 : π.linearMapRingHomDef_4 one = 0 := π.aux_eq_zero_lem_365
    have h1 : π.linearMapRingHomDef_4 (c none • Option.elim none one s) = 0 := by
      rw [map_smul]
      exact (congrArg _ aux_sym_3753).trans (smul_zero _)
    have := congrArg π.linearMapRingHomDef_4 hc
    rw [Fintype.sum_option, map_add, h1, zero_add, map_sum] at this
    simpa only [map_smul, Option.elim, map_zero] using this
  have aux_sym_8036 : (fun j => c (some j)) ≠ 0 := by
    intro h0
    have h_step_51736 : ∀ j, c (some j) = 0 := fun j => congrFun h0 j
    have hnone : c none = 0 := by
      apply π.injective
      have := congrArg Subtype.val hc
      simpa [Fintype.sum_option, h_step_51736, one, Algebra.smul_def, F.aux_sym_9665] using this
    rcases k with _ | j
    · exact hk hnone
    · exact hk (h_step_51736 j)
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, aux_sym_8036, ?_⟩
  ext i
  simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hsum (γ i)

end AuxNs4935

private theorem submodule_eq_lem_52 {M : Type} [AddCommGroup M] [Module B M] :
    Submodule.span T (Set.range fun s : M => (1 : T) ⊗ₜ[B] s) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x with
  | tmul a s =>
    rw [show a ⊗ₜ[B] s = a • ((1 : T) ⊗ₜ[B] s) by rw [smul_tmul', smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  | add x y hx hy => exact add_mem hx hy

private theorem linear_map_iff_lem_15 {π : AuxNs4935 F B} {𝒟 : auxDef_12311 F B T} (h_step_52168 : auxDef_7052 F B T)
    (h_step_33362 : π.AuxNs1447 𝒟) (z : T ⊗[B] aux_sym_2624 B F.coord) :
    z ∈ 𝒟.aux_decl_58 F.order ↔ z ∈ LinearMap.range (auxDef_11666 F B T F.order) := by
  obtain ⟨-, -, -, h_step_206, h_step_52772, -⟩ := h_step_33362
  rw [← (h_step_52168.2.2.2.2 F.order le_rfl).2 z]
  change (∀ c, 𝒟.pole c ^ F.order * z ∈ 𝒟.aux_sym_7565 c) ↔ _
  simp only [h_step_206, h_step_52772]

theorem aux_lem_10569 : auxDef_8661 := by
  intro aux_sym_4336 R K _ _ _ g F B T _ _ _ _ _ π 𝒟 μ h_step_52168 h_step_33362 h_step_838 z γ
  have hmem : ∀ t, auxDef_11666 F B T F.order t ∈ 𝒟.aux_decl_58 F.order := fun t =>
    (linear_map_iff_lem_15 h_step_52168 h_step_33362 _).2 ⟨t, rfl⟩
  let v : T ⊗[B] aux_sym_2433 B F.coord F.order →ₗ[T] Fin (F.rank + 1) → T :=
    LinearMap.pi fun i => μ.form (γ i) ∘ₗ 𝒟.linearMapDef_2 ∘ₗ
      (auxDef_11666 F B T F.order).codRestrict _ hmem
  let Φ := (Matrix.detRowAlternating (n := Fin (F.rank + 1)) (R := T)).compLinearMap v
  have hΦ : Φ.toMultilinearMap = 0 := by
    refine MultilinearMap.ext_of_span_eq_top (g := fun _ s => (1 : T) ⊗ₜ[B] s)
      (fun _ => submodule_eq_lem_52) fun s => ?_
    have aux_sym_6589 : ∀ j i, v ((1 : T) ⊗ₜ[B] s j) i =
        algebraMap B T (π.linearMapRingHomDef_4 (s j) (γ i)) := fun j i =>
      aux_sym_4336 R K g F B T π 𝒟 μ h_step_33362 h_step_838 (s j) _ (LinearMap.baseChange_tmul _ _ _)
        (γ i).1 (γ i).2.1 (γ i).2.2
    change (Matrix.of fun j i => v ((1 : T) ⊗ₜ[B] s j) i).det = 0
    simp_rw [aux_sym_6589]
    rw [← Matrix.det_transpose]
    refine ((RingHom.map_det (algebraMap B T) _).symm.trans ?_).trans (map_zero (algebraMap B T))
    exact congrArg _ (π.matrix_det_eq_zero_lem_12 s γ)
  choose t ht using fun j => (linear_map_iff_lem_15 h_step_52168 h_step_33362 _).1 (z j).2
  have hz : ∀ j, (auxDef_11666 F B T F.order).codRestrict _ hmem (t j) = z j := fun j =>
    Subtype.ext (ht j)
  rw [← Matrix.det_transpose]
  refine Eq.trans ?_ (congrArg (fun φ => φ t) hΦ)
  change _ = (Matrix.of fun j i => v (t j) i).det
  congr 1
  ext j i
  simp [v, hz]

end aux_sym_5167.aux_sym_6953.AuxNs1443
