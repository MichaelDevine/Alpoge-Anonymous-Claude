import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation77
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459

namespace AuxNs2676

theorem aux_lem_118 {N : ℕ} {S S' : Set (AuxStruct22 N)} (h : S ⊆ S') {L : ℝ} {p q : AuxStruct22 N}
    (hc : AuxNs423 S L p q) : AuxNs423 S' L p q := by
  induction hc with
  | refl p c hc0 => exact .refl p c hc0
  | step L p X a c hX h_step_20085 ha hc0 _ ih =>
    exact .step L p X a c hX (fun z hz => h (h_step_20085 z hz)) ha hc0 ih

theorem aux_lem_4325 {N : ℕ} {S S' Δ Δ' : Set (AuxStruct22 N)} (hS : S' ⊆ S) (hΔ : Δ ⊆ Δ')
    (h : HyperbolicModuloInternal S Δ) : HyperbolicModuloInternal S' Δ' := by
  intro p hp q hq hpq
  rcases h p (hS hp) q (hS hq) fun ε hε =>
      (hpq ε hε).imp fun L hL => ⟨hL.1, aux_lem_118 hS hL.2⟩ with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hΔ h.1, hΔ h.2⟩

variable (k : IntermediateField ℚ ℂ) {M : ℕ} (y : Fin (M + 1) → ℂ)

def aux_decl_194 : MvPolynomial (Fin (M + 1)) k →ₐ[k] Polynomial ℂ :=
  aeval fun i => Polynomial.C (y i) * Polynomial.X

theorem poly_aeval_eq_of_mvpoly_lem_8 {q : MvPolynomial (Fin (M + 1)) k} {d : ℕ} (hq : q.IsHomogeneous d) :
    aux_decl_194 k y q = Polynomial.C (aeval y q) * Polynomial.X ^ d := by
  conv_lhs => rw [q.as_sum]
  conv_rhs => rw [q.as_sum]
  rw [map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
  have aux_sym_8921 : ∑ i ∈ v.support, v i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hq (mem_support_iff.mp aux_sym_6589)
  simp only [aux_decl_194, aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, aux_sym_8921, map_mul, map_prod, map_pow, Polynomial.algebraMap_apply]
  ring

theorem poly_aeval_of_mvpoly_lem_5 (p : MvPolynomial (Fin (M + 1)) k) (i : ℕ) :
    aux_decl_194 k y (homogeneousComponent i p) =
      Polynomial.C (aeval y (homogeneousComponent i p)) * Polynomial.X ^ i :=
  poly_aeval_eq_of_mvpoly_lem_8 k y (homogeneousComponent_isHomogeneous i p)

theorem coeff_aeval_eq_of_mvpoly_lem_9 (p : MvPolynomial (Fin (M + 1)) k) (d : ℕ) :
    (aux_decl_194 k y p).coeff d = aeval y (homogeneousComponent d p) := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp only [poly_aeval_of_mvpoly_lem_5, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simp only [Finset.mem_range] at h; omega), map_zero]

theorem ring_hom_mem_of_mvpoly_aeval_lem {f : MvPolynomial (Fin (M + 1)) k} {a : ℕ} (hf : f.IsHomogeneous a)
    (hy : aeval y f = 0) : f ∈ RingHom.ker (aux_decl_194 k y) := by
  rw [RingHom.mem_ker, poly_aeval_eq_of_mvpoly_lem_8 k y hf, hy, map_zero, zero_mul]

theorem ring_hom_mem_of_mvpoly_lem {p : MvPolynomial (Fin (M + 1)) k}
    (hp : p ∈ RingHom.ker (aux_decl_194 k y)) (d : ℕ) : homogeneousComponent d p ∈ RingHom.ker (aux_decl_194 k y) := by
  refine ring_hom_mem_of_mvpoly_aeval_lem k y (homogeneousComponent_isHomogeneous d p) ?_
  rw [← coeff_aeval_eq_of_mvpoly_lem_9, RingHom.mem_ker.mp hp, Polynomial.coeff_zero]

theorem ring_hom_of_mvpoly_aeval_lem {f : MvPolynomial (Fin (M + 1)) k} {a : ℕ} (hf : f.IsHomogeneous a)
    (hy : aeval y f ≠ 0) : f ∉ RingHom.ker (aux_decl_194 k y) := by
  rw [RingHom.mem_ker, poly_aeval_eq_of_mvpoly_lem_8 k y hf]
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr hy) (pow_ne_zero _ Polynomial.X_ne_zero)

variable {y} {b : Fin (M + 1)}

theorem ring_hom_lem_2 (hb : y b = 1) : X b ∉ RingHom.ker (aux_decl_194 k y) :=
  ring_hom_of_mvpoly_aeval_lem k y (isHomogeneous_X k b) (by simp [hb])

def aux_sym_645 (hb : y b = 1) : ProjVarietyInternal k where
  M := M
  ideal := RingHom.ker (aux_decl_194 k y)
  isPrime := RingHom.ker_isPrime _
  homogeneous _ hp d := ring_hom_mem_of_mvpoly_lem k y hp d
  relevant := ⟨b, ring_hom_lem_2 k hb⟩


abbrev polyLocalizationComplexDef : Type := FractionRing (Polynomial ℂ)

variable {k}

def auxDef_10532 (hb : y b = 1) :
    MvPolynomial (Fin ((aux_sym_645 k hb).M + 1)) k ⧸ (aux_sym_645 k hb).ideal →ₐ[k] polyLocalizationComplexDef :=
  (IsScalarTower.toAlgHom k (Polynomial ℂ) polyLocalizationComplexDef).comp (Ideal.kerLiftAlg (aux_decl_194 k y))

theorem aux_injective_lem_240 (hb : y b = 1) : Function.Injective (auxDef_10532 (k := k) hb) :=
  (IsFractionRing.injective (Polynomial ℂ) polyLocalizationComplexDef).comp (Ideal.kerLiftAlg_injective _)

def lift (hb : y b = 1) : (aux_sym_645 k hb).mvpolyLocalizationDef_2 →ₐ[k] polyLocalizationComplexDef :=
  IsFractionRing.liftAlgHom (aux_injective_lem_240 (k := k) hb)

variable (k) in
def aux_sym_3465 : ℂ →ₐ[k] polyLocalizationComplexDef :=
  (IsScalarTower.toAlgHom k (Polynomial ℂ) polyLocalizationComplexDef).comp (Polynomial.CAlgHom)

theorem poly_alg_hom_eq_lem_45 (z : ℂ) : aux_sym_3465 k z = algebraMap (Polynomial ℂ) polyLocalizationComplexDef (Polynomial.C z) := rfl

theorem aux_lem_29869 (hb : y b = 1) (i : Fin (M + 1)) : lift hb ((aux_sym_645 k hb).aux_sym_271 i) =
    algebraMap (Polynomial ℂ) polyLocalizationComplexDef (Polynomial.C (y i) * Polynomial.X) := by
  unfold lift ProjVarietyInternal.aux_sym_271
  refine (IsFractionRing.lift_algebraMap (g := (auxDef_10532 (k := k) hb).toRingHom)
    (aux_injective_lem_240 (k := k) hb) _).trans ?_
  change algebraMap (Polynomial ℂ) polyLocalizationComplexDef
    (Ideal.kerLiftAlg (aux_decl_194 k y) (Ideal.Quotient.mk (RingHom.ker (aux_decl_194 k y)) (X i))) = _
  rw [Ideal.kerLiftAlg_mk]
  simp [aux_decl_194]

theorem aux_eq_lem_11714 (hb : y b = 1) (i j : Fin (M + 1)) :
    lift hb ((aux_sym_645 k hb).aux_sym_271 i / (aux_sym_645 k hb).aux_sym_271 j) = aux_sym_3465 k (y i) / aux_sym_3465 k (y j) := by
  have hX : algebraMap (Polynomial ℂ) polyLocalizationComplexDef Polynomial.X ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
    exact Polynomial.X_ne_zero
  rw [map_div₀, aux_lem_29869, aux_lem_29869, poly_alg_hom_eq_lem_45, poly_alg_hom_eq_lem_45, map_mul, map_mul,
    mul_div_mul_right _ _ hX]

theorem intermediate_field_lem_10 (hb : y b = 1) : (aux_sym_645 k hb).auxDef_212.map (lift hb) =
    (IntermediateField.adjoin k (Set.range y)).map (aux_sym_3465 k) := by
  rw [ProjVarietyInternal.auxDef_212, IntermediateField.adjoin_map, IntermediateField.adjoin_map]
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, j, -, rfl⟩, rfl⟩
    erw [aux_eq_lem_11714]
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨y i, ⟨i, rfl⟩, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨y j, ⟨j, rfl⟩, rfl⟩)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    refine IntermediateField.subset_adjoin _ _ ⟨_, ⟨i, b, ring_hom_lem_2 k hb, rfl⟩, ?_⟩
    erw [aux_eq_lem_11714]
    rw [hb, map_one, div_one]

def aux_decl_377 (hb : y b = 1) : (aux_sym_645 k hb).auxDef_212 ≃ₐ[k] IntermediateField.adjoin k (Set.range y) :=
  ((IntermediateField.equivMap _ (lift hb)).trans
    (IntermediateField.equivOfEq (intermediate_field_lem_10 hb))).trans
    (IntermediateField.equivMap _ (aux_sym_3465 k)).symm

open scoped IntermediateField.algebraAdjoinAdjoin in
variable (k y) in
theorem aux_lem_33230 : ∃ n, HasTrdeg2 k (IntermediateField.adjoin k (Set.range y)) n := by
  have : Algebra.FiniteType k (Algebra.adjoin k (Set.range y)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.finite_range y, rfl⟩)
  have : FaithfulSMul k (Algebra.adjoin k (Set.range y)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (algebraMap k _).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k (Algebra.adjoin k (Set.range y))
  have hfin : Finite s := Cardinal.lt_aleph0_iff_finite.mp
    (hs.cardinalMk_eq_trdeg ▸ trdeg_lt_aleph0_of_finiteType)
  exact ⟨Nat.card s, _,
    (hs.algebraMap_comp (A := IntermediateField.adjoin k (Set.range y))).comp_equiv
      (Finite.equivFin s).symm⟩

end AuxNs2676

theorem aux_lem_27514 : AuxNs2676 := by
  intro hMod h_step_4500 k _ N S Δ y b e h h_step_2684 hb hS hh hΔ hyh
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := b.pos; omega⟩
  open AuxNs2676 in
  obtain ⟨n, s, hs⟩ := aux_lem_33230 k y
  have hV : HasTrdeg2 k (AuxNs2676.aux_sym_645 k hb).auxDef_212 n :=
    ⟨_, (AuxNs2676.aux_decl_377 hb).symm.isTranscendenceBasis hs⟩
  have : CharZero (AuxNs2676.aux_sym_645 k hb).auxDef_212 :=
    charZero_of_injective_algebraMap (algebraMap k _).injective
  have hG : 0 < n → algHomDef_167 k (AuxNs2676.aux_sym_645 k hb).auxDef_212 n :=
    fun aux_sym_1930 => hMod k (AuxNs2676.aux_sym_645 k hb) n e h aux_sym_1930 hV hh
      (AuxNs2676.ring_hom_of_mvpoly_aeval_lem k y hh hyh)
      (AuxNs2676.aux_lem_4325
        (fun x hx => hS x hx.1 fun _ f hf hfy => hx.2 f (AuxNs2676.ring_hom_mem_of_mvpoly_aeval_lem k y hf hfy))
        (fun x hx => hΔ x hx) h_step_2684)
  exact h_step_4500.2 _ _ (AuxNs2676.aux_decl_377 hb).toRingEquiv (h_step_4500.1 k _ n hV hG)

end aux_sym_5167.AuxNs5782
