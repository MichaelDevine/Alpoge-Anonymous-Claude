import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Galois.GaloisNumberFieldPlace40
import Proofs.Galois.GaloisNumberFieldPlace25
import Proofs.Finset.FinsetCardSum87
import Proofs.Galois.GaloisNumberFieldPlace42
import Proofs.Galois.GaloisNumberFieldPlaceIff7
import Proofs.NumberField.NumberFieldPlaceFinsetEq4
import Proofs.Galois.GaloisNumberFieldPlaceLt6
import Proofs.NumberField.NumberFieldPlaceFinsetEqZero

namespace AuxNs288

namespace AuxNs3766

namespace AuxNs5869

namespace AuxNs220

open NumberField NumberField.InfinitePlace AuxNs3193

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem aux_eq_lem_10126 (σ : Gal(M/K)) (x : Mˣ) :
    ((auxDef_8069 K M σ x : Mˣ) : M) = σ (x : M) := rfl

private noncomputable def auxDef_9361 (w : InfinitePlace M) : InfinitePlace M :=
  (Quotient.mk (MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w).out

private theorem eq_of_place_lem_73 (w : InfinitePlace M) :
    ∃ g : Gal(M/K), g • auxDef_9361 (K := K) w = w := by
  have h := Quotient.mk_out (s := MulAction.orbitRel Gal(M/K) (InfinitePlace M)) w
  rw [MulAction.orbitRel_apply] at h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp h
  refine ⟨g⁻¹, ?_⟩
  simp only [auxDef_9361, ← hg, inv_smul_smul]

private theorem eq_of_place_lem_42 (σ : Gal(M/K)) (w : InfinitePlace M) :
    auxDef_9361 (K := K) (σ • w) = auxDef_9361 (K := K) w := by
  unfold auxDef_9361
  congr 1
  exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit w σ))

private noncomputable def aux_sym_3966 (w : InfinitePlace M) : Gal(M/K) :=
  (eq_of_place_lem_73 (K := K) w).choose

private theorem eq_of_place_lem_14 (w : InfinitePlace M) : aux_sym_3966 (K := K) w • auxDef_9361 (K := K) w = w :=
  (eq_of_place_lem_73 (K := K) w).choose_spec

private noncomputable def placeAlgHomDef_2 (v : InfinitePlace M) : Mˣ :=
  Units.map (algebraMap (𝓞 M) M : 𝓞 M →* M) (place_log_lt_lem (K := K) v).choose

private theorem log_lt_of_place_lem (v w : InfinitePlace M) (h : w ≠ v) :
    Real.log (w ((placeAlgHomDef_2 (K := K) v : Mˣ) : M)) < 0 :=
  (place_log_lt_lem (K := K) v).choose_spec.1 w h

private theorem eq_of_place_lem_35 (v : InfinitePlace M) (g : Gal(M/K)) (h : g • v = v) :
    g ((placeAlgHomDef_2 (K := K) v : Mˣ) : M) = (placeAlgHomDef_2 (K := K) v : Mˣ) :=
  (place_log_lt_lem (K := K) v).choose_spec.2 g h

private noncomputable def aux_decl_401 (w : InfinitePlace M) : Mˣ :=
  auxDef_8069 K M (aux_sym_3966 (K := K) w) (placeAlgHomDef_2 (K := K) (auxDef_9361 (K := K) w))

private theorem mem_of_place_lem_6 (w : InfinitePlace M) : aux_decl_401 (K := K) w ∈ algHomSubgroupDef_4 M :=
  aux_mem_lem_2122 _ _ ⟨_, rfl⟩

private theorem aux_eq_lem_1858 (w : InfinitePlace M) (g : Gal(M/K)) (hg : g • auxDef_9361 (K := K) w = w) :
    aux_decl_401 (K := K) w = auxDef_8069 K M g (placeAlgHomDef_2 (K := K) (auxDef_9361 (K := K) w)) := by
  apply Units.ext
  rw [aux_decl_401, aux_eq_lem_10126, aux_eq_lem_10126]
  have hfix : (g⁻¹ * aux_sym_3966 (K := K) w) • auxDef_9361 (K := K) w = auxDef_9361 (K := K) w := by
    rw [mul_smul, eq_of_place_lem_14, inv_smul_eq_iff]
    exact hg.symm
  have h1 := congrArg g (eq_of_place_lem_35 (K := K) _ _ hfix)
  rw [AlgEquiv.mul_apply] at h1
  simpa [AlgEquiv.aut_inv] using h1

private theorem eq_of_place_lem_31 (σ : Gal(M/K)) (w : InfinitePlace M) :
    auxDef_8069 K M σ (aux_decl_401 (K := K) w) = aux_decl_401 (K := K) (σ • w) := by
  rw [aux_eq_lem_1858 (σ • w) (σ * aux_sym_3966 (K := K) w) (by rw [eq_of_place_lem_42, mul_smul, eq_of_place_lem_14]), eq_of_place_lem_42]
  apply Units.ext
  rw [aux_decl_401, aux_eq_lem_10126, aux_eq_lem_10126, aux_eq_lem_10126, AlgEquiv.mul_apply]

private theorem log_lt_of_place_lem_2 (w w' : InfinitePlace M) (h : w' ≠ w) :
    Real.log (w' ((aux_decl_401 (K := K) w : Mˣ) : M)) < 0 := by
  have aux_sym_8036 : (aux_sym_3966 (K := K) w)⁻¹ • w' ≠ auxDef_9361 (K := K) w := by
    intro h'
    apply h
    rw [← eq_of_place_lem_14 (K := K) w, ← h', smul_inv_smul]
  have := log_lt_of_place_lem (K := K) (auxDef_9361 (K := K) w) _ aux_sym_8036
  rw [InfinitePlace.smul_apply] at this
  simpa [aux_decl_401, aux_eq_lem_10126, AlgEquiv.aut_inv] using this

private noncomputable def placeProdDef (f : InfinitePlace M → ℤ) : Mˣ := ∏ w, aux_decl_401 (K := K) w ^ f w

private theorem mem_of_place_lem_4 (f : InfinitePlace M → ℤ) : placeProdDef (K := K) f ∈ algHomSubgroupDef_4 M :=
  Subgroup.prod_mem _ fun w _ => zpow_mem (mem_of_place_lem_6 w) _

private noncomputable def auxDef_6574 : finsetSumDef_39 (InfinitePlace M) →+ Additive (algHomSubgroupDef_4 M) :=
  AddMonoidHom.mk' (fun f => Additive.ofMul ⟨placeProdDef (K := K) (f : InfinitePlace M → ℤ), mem_of_place_lem_4 (K := K) _⟩) (by
    intro f g
    apply Additive.toMul.injective
    apply Subtype.ext
    change placeProdDef (K := K) ((f : InfinitePlace M → ℤ) + (g : InfinitePlace M → ℤ)) =
      placeProdDef (K := K) (f : InfinitePlace M → ℤ) * placeProdDef (K := K) (g : InfinitePlace M → ℤ)
    simp only [placeProdDef, Pi.add_apply, zpow_add, Finset.prod_mul_distrib])

private theorem place_eq_lem_2 (f : finsetSumDef_39 (InfinitePlace M)) :
    ((Additive.toMul (auxDef_6574 (K := K) f) : algHomSubgroupDef_4 M) : Mˣ) = placeProdDef (K := K) (f : InfinitePlace M → ℤ) := rfl

private theorem place_log_lem_7 (f : InfinitePlace M → ℤ) (w' : InfinitePlace M) :
    Real.log (w' ((placeProdDef (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) =
      ∑ w, (f w : ℝ) * Real.log (w' ((aux_decl_401 (K := K) w : Mˣ) : M)) := by
  rw [placeProdDef, Units.coe_prod, map_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, Real.log_zpow]
  · intro w _
    exact (InfinitePlace.pos_iff.mpr (Units.ne_zero _)).ne'

theorem place_eq_zero_lem (σ : Gal(M/K)) :
    ∃ ψ : finsetSumDef_39 (InfinitePlace M) →+ Additive (algHomSubgroupDef_4 M),
      (∀ f, ψ (auxDef_1666 (auxDef_2812 (placeDef_14 K M σ)) (finsetSumDef_39 (InfinitePlace M))
          (aux_mem_lem_1851 _) f) =
        subgroupDef_48 (auxDef_8069 K M σ) (algHomSubgroupDef_4 M) (aux_mem_lem_2122 σ) (ψ f)) ∧
      ∀ f, IsOfFinAddOrder (ψ f) → f = 0 := by
  refine ⟨auxDef_6574 (K := K), ?_, ?_⟩
  · intro f
    apply Additive.toMul.injective
    apply Subtype.ext
    change placeProdDef (K := K) (fun w => (f : InfinitePlace M → ℤ) (placeDef_14 K M σ w)) =
      auxDef_8069 K M σ (placeProdDef (K := K) (f : InfinitePlace M → ℤ))
    rw [placeProdDef, placeProdDef, map_prod]
    simp only [map_zpow, eq_of_place_lem_31]
    symm
    refine Fintype.prod_equiv (MulAction.toPerm σ) _ _ fun w => ?_
    simp [placeDef_14, MulAction.toPerm_apply]
  · intro f hfin
    have h1 : IsOfFinOrder (placeProdDef (K := K) (f : InfinitePlace M → ℤ)) := by
      have h0 : IsOfFinOrder (Additive.toMul (auxDef_6574 (K := K) f)) :=
        (isOfFinAddOrder_ofMul_iff (x := Additive.toMul (auxDef_6574 (K := K) f))).mp hfin
      exact (algHomSubgroupDef_4 M).subtype.isOfFinOrder h0
    obtain ⟨n, hn, hxn⟩ := h1.exists_pow_eq_one
    have hw : ∀ w' : InfinitePlace M, Real.log (w' ((placeProdDef (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M)) = 0 := by
      intro w'
      have hp : w' ((placeProdDef (K := K) (f : InfinitePlace M → ℤ) : Mˣ) : M) ^ n = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hxn, Units.val_one, map_one]
      rw [(pow_eq_one_iff_of_nonneg (apply_nonneg w' _) hn.ne').mp hp, Real.log_one]
    have hsum : ∑ w, (f : InfinitePlace M → ℤ) w = 0 := f.2
    have hx := eq_zero_of_sum_lem_15
      (fun w' w => (w'.mult : ℝ) * Real.log (w' ((aux_decl_401 (K := K) w : Mˣ) : M)))
      (fun w' w h => mul_neg_of_pos_of_neg (by exact_mod_cast InfinitePlace.mult_pos)
        (log_lt_of_place_lem_2 w w' h))
      (fun w => by
        obtain ⟨v, aux_sym_6589⟩ := mem_of_place_lem_6 (K := K) w
        rw [← aux_sym_6589]
        exact NumberField.Units.sum_mult_mul_log v)
      (fun w => ((f : InfinitePlace M → ℤ) w : ℝ))
      (by exact_mod_cast hsum)
      (fun w' => by
        have h2 := place_log_lem_7 (K := K) (f : InfinitePlace M → ℤ) w'
        rw [hw w'] at h2
        calc ∑ w, (w'.mult : ℝ) * Real.log (w' ((aux_decl_401 (K := K) w : Mˣ) : M)) *
              ((f : InfinitePlace M → ℤ) w : ℝ)
            = (w'.mult : ℝ) * ∑ w, ((f : InfinitePlace M → ℤ) w : ℝ) *
              Real.log (w' ((aux_decl_401 (K := K) w : Mˣ) : M)) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun w _ => by ring
          _ = 0 := by rw [← h2, mul_zero])
    apply Subtype.ext
    funext w
    have := congrFun hx w
    simpa using this

end AuxNs220

end AuxNs5869

end AuxNs3766

end AuxNs288
