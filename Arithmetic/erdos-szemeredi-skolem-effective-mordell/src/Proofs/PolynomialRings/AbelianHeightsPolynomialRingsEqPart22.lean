module
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisPred38

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MeasureTheory

variable {g : ℕ} {L E' : Type} [Field L] [Field E'] [Algebra L E'] {γ : L ≃+* L} {Γ : E' ≃+* E'}

private theorem polynomial_rings_eq_lem_378 (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (a : L) : Γ.symm (algebraMap L E' a) = algebraMap L E' (γ.symm a) := by
  apply Γ.injective
  rw [RingEquiv.apply_symm_apply, hΓ, RingEquiv.apply_symm_apply]

private def polynomialRingsDef_1228 (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (R : Subalgebra L E') : Subalgebra L E' :=
  { R.toSubring.comap (Γ.symm : E' →+* E') with
    algebraMap_mem' := fun a => by
      change Γ.symm (algebraMap L E' a) ∈ R
      rw [polynomial_rings_eq_lem_378 hΓ]
      exact R.algebraMap_mem _ }

private theorem polynomial_rings_iff_lem_448 (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (R : Subalgebra L E') {y : E'} : y ∈ polynomialRingsDef_1228 hΓ R ↔ Γ.symm y ∈ R :=
  Iff.rfl

private def polynomialRingsDef_1012 (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (R : Subalgebra L E') : R ≃+* polynomialRingsDef_1228 hΓ R where
  toFun y := ⟨Γ y, by
    rw [polynomial_rings_iff_lem_448, RingEquiv.symm_apply_apply]
    exact y.2⟩
  invFun z := ⟨Γ.symm z, z.2⟩
  left_inv y := Subtype.ext (Γ.symm_apply_apply _)
  right_inv z := Subtype.ext (Γ.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul Γ _ _)
  map_add' x y := Subtype.ext (map_add Γ _ _)

private theorem polynomial_rings_eq_lem_7336
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (R : Subalgebra L E') (a : L) :
    polynomialRingsDef_1012 hΓ R (algebraMap L R a) = algebraMap L (polynomialRingsDef_1228 hΓ R) (γ a) :=
  Subtype.ext (hΓ a)

private theorem polynomial_rings_eq_lem_5110
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (R : Subalgebra L E') (a : L) :
    (polynomialRingsDef_1012 hΓ R).symm (algebraMap L (polynomialRingsDef_1228 hΓ R) a) =
      algebraMap L R (γ.symm a) := by
  apply (polynomialRingsDef_1012 hΓ R).injective
  rw [RingEquiv.apply_symm_apply, polynomial_rings_eq_lem_7336, RingEquiv.apply_symm_apply]

private theorem polynomial_rings_prop_lem_1372 (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    {R : Subalgebra L E'} (hR : R.FG) : (polynomialRingsDef_1228 hΓ R).FG := by
  classical
  obtain ⟨t, ht⟩ := hR
  have key : ∀ w ∈ Algebra.adjoin L (t : Set E'),
      Γ w ∈ Algebra.adjoin L (Γ '' (t : Set E')) := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap a => rw [hΓ]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  refine ⟨t.image Γ, ?_⟩
  rw [Finset.coe_image]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, polynomial_rings_iff_lem_448, RingEquiv.symm_apply_apply, ← ht]
    exact Algebra.subset_adjoin hx
  · intro y hy
    have h2 : Γ.symm y ∈ Algebra.adjoin L (t : Set E') := by
      rw [ht]
      exact hy
    simpa using key _ h2

private theorem polynomial_rings_prop_lem_1822
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (R : Subalgebra L E')
    [IsFractionRing R E'] : IsFractionRing (polynomialRingsDef_1228 hΓ R) E' := by
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨p, q, -, hpq⟩ := IsFractionRing.div_surjective (A := R) (Γ.symm z)
  refine ⟨polynomialRingsDef_1012 hΓ R p, polynomialRingsDef_1012 hΓ R q, ?_⟩
  calc z = Γ (Γ.symm z) := (Γ.apply_symm_apply z).symm
    _ = Γ ((p : E') / q) := by rw [← hpq]; rfl
    _ = Γ p / Γ q := map_div₀ Γ _ _

private theorem polynomial_rings_prop_lem_476
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) {ι : Type} {x : ι → E'}
    (hx : AlgebraicIndependent L x) : AlgebraicIndependent L (Γ ∘ x) :=
  hx.ringHom_of_comp_eq γ Γ γ.surjective Γ.injective (RingHom.ext fun a => by simp [hΓ])

private theorem polynomial_rings_prop_lem_1314
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) {ι : Type} {x : ι → E'}
    (hx : IsTranscendenceBasis L x) : IsTranscendenceBasis L (Γ ∘ x) := by
  refine ⟨polynomial_rings_prop_lem_476 hΓ hx.1, fun s hs hxs => ?_⟩
  have hind : AlgebraicIndependent L (Γ.symm ∘ fun y : s => (y : E')) :=
    polynomial_rings_prop_lem_476 (polynomial_rings_eq_lem_378 hΓ) hs
  have ht := hx.2 _ hind.to_subtype_range (by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨Γ (x j), hxs ⟨j, rfl⟩⟩, by simp⟩)
  refine Set.Subset.antisymm hxs fun y hy => ?_
  have hmem : Γ.symm y ∈ Set.range x := by
    rw [ht]
    exact ⟨⟨y, hy⟩, rfl⟩
  obtain ⟨j, hj⟩ := hmem
  exact ⟨j, by simp [hj]⟩

private def polynomialRingsDef_64 (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (m : AbelianHeightsNs168 L E' g) : AbelianHeightsNs168 L E' g :=
  haveI := m.isFractionRing
  { ring := polynomialRingsDef_1228 hΓ m.ring
    ring_fg := polynomial_rings_prop_lem_1372 hΓ m.ring_fg
    isFractionRing := polynomial_rings_prop_lem_1822 hΓ m.ring
    coord := fun j => polynomialRingsDef_1012 hΓ m.ring (m.coord j)
    isTranscendenceBasis := polynomial_rings_prop_lem_1314 hΓ m.isTranscendenceBasis
    coeff := polynomialRingsDef_1012 hΓ m.ring m.coeff
    coeff_ne_zero := (map_ne_zero_iff _ (polynomialRingsDef_1012 hΓ m.ring).injective).mpr m.coeff_ne_zero }

private def IsPolynomialRingsEqPred1178 (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a))
    (m : AbelianHeightsNs168 L E' g) (s : L →+* ℂ) (z : Fin g → ℂ) :
    {ψ : polynomialRingsDef_1228 hΓ m.ring →+* ℂ //
        ψ.comp (algebraMap L (polynomialRingsDef_1228 hΓ m.ring)) = s ∧
          ∀ j, ψ (polynomialRingsDef_1012 hΓ m.ring (m.coord j)) = z j} ≃
      {φ : m.ring →+* ℂ //
        φ.comp (algebraMap L m.ring) = s.comp (γ : L →+* L) ∧ ∀ j, φ (m.coord j) = z j} where
  toFun ψ := ⟨ψ.1.comp (polynomialRingsDef_1012 hΓ m.ring : m.ring →+* polynomialRingsDef_1228 hΓ m.ring), by
    refine ⟨RingHom.ext fun a => ?_, fun j => ψ.2.2 j⟩
    change ψ.1 (polynomialRingsDef_1012 hΓ m.ring (algebraMap L m.ring a)) = s (γ a)
    rw [polynomial_rings_eq_lem_7336]
    exact RingHom.congr_fun ψ.2.1 (γ a)⟩
  invFun φ := ⟨φ.1.comp
      ((polynomialRingsDef_1012 hΓ m.ring).symm : polynomialRingsDef_1228 hΓ m.ring →+* m.ring), by
    refine ⟨RingHom.ext fun a => ?_, fun j => ?_⟩
    · change φ.1 ((polynomialRingsDef_1012 hΓ m.ring).symm (algebraMap L _ a)) = s a
      rw [polynomial_rings_eq_lem_5110]
      simpa using RingHom.congr_fun φ.2.1 (γ.symm a)
    · change φ.1 ((polynomialRingsDef_1012 hΓ m.ring).symm (polynomialRingsDef_1012 hΓ m.ring (m.coord j))) = z j
      rw [RingEquiv.symm_apply_apply]
      exact φ.2.2 j⟩
  left_inv ψ := Subtype.ext (RingHom.ext fun y =>
    congrArg ψ.1 ((polynomialRingsDef_1012 hΓ m.ring).apply_symm_apply y))
  right_inv φ := Subtype.ext (RingHom.ext fun y =>
    congrArg φ.1 ((polynomialRingsDef_1012 hΓ m.ring).symm_apply_apply y))

private theorem polynomial_rings_eq_lem_2562
    (hΓ : ∀ a, Γ (algebraMap L E' a) = algebraMap L E' (γ a)) (m : AbelianHeightsNs168 L E' g)
    (s : L →+* ℂ) :
    (polynomialRingsDef_64 hΓ m).IsCoeffNormSumEqPred s = m.IsCoeffNormSumEqPred (s.comp (γ : L →+* L)) := by
  unfold AbelianHeightsNs168.IsCoeffNormSumEqPred
  refine lintegral_congr fun z => ?_
  exact Equiv.tsum_eq (IsPolynomialRingsEqPred1178 hΓ m s z) fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

theorem polynomial_rings_eq_lem_4588 : IsCoeffExistsPred20 := by
  intro g L E' _ _ _ γ Γ hΓ m
  exact ⟨polynomialRingsDef_64 hΓ m, fun j => rfl, rfl, polynomial_rings_eq_lem_2562 hΓ m⟩

end Arithmetic2.AbelianHeights
