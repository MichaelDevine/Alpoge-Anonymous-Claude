module

public import Proofs.LinearMap.LinearMapTendstoNhdsLe
public import Proofs.Measure.MeasureFilterEnnrealEq6
import Proofs.Measure.MeasureIntegrableIntegralLe20

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs6302
universe u
open AuxStruct26 AuxStruct26.Sub aux_sym_3844 aux_sym_10020

variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem nnreal_card_eq_lem_6 (x y : M.F) : aux_sym_6440.aux_decl_825 (auxDef_12351 ι x) (auxDef_12351 ι y) = (Fintype.card ι : ℝ≥0) • aux_sym_6440.aux_decl_825 x y :=
  aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b => by
    rw [measureReal_nnreal_smul_apply, aux_sym_6440.aux_eq_lem_1601, aux_eq_lem_8829, aux_eq_lem_8829, ← aux_eq_lem_10547, aux_eq_lem_4150, aux_eq_lem_4150, aux_lem_27474,
      NNReal.coe_natCast]

theorem nnreal_card_eq_lem (x : M.F) : (auxDef_12351 ι x).aux_decl_3 = (Fintype.card ι : ℝ≥0) • x.aux_decl_3 := by
  rw [aux_sym_6440.aux_decl_3, nnreal_card_eq_lem_6, Measure.map_smul _ (by fun_prop), aux_sym_6440.aux_decl_3]

theorem aux_eq_lem_13548 (x y : M.F) : auxDef_12351 ι (x ⊞₂ y) = auxDef_12351 ι x ⊞₂ auxDef_12351 ι y := by
  have law : (auxDef_12351 ι (x ⊞₂ y)).aux_decl_3 = (auxDef_12351 ι x ⊞₂ auxDef_12351 ι y).aux_decl_3 := by
    rw [nnreal_card_eq_lem, aux_sym_6440.aux_eq_lem_12986, aux_sym_6440.aux_eq_lem_12986, nnreal_card_eq_lem_6, Measure.map_smul _ (by fun_prop)]
  ext1
  funext c
  refine (AuxStruct315.aux_eq_lem_1841 ?_ (by rw [← aux_sym_6440.aux_eq_lem_3850, ← aux_sym_6440.aux_eq_lem_3850, law])).symm
  refine aux_sym_6440.aux_le_lem_1601 (fun a b => ?_) c
  rw [aux_eq_lem_8829, aux_eq_lem_8829, aux_eq_lem_8829, ← aux_eq_lem_10547]
  exact aux_lem_22845 (aux_sym_6440.aux_le_lem_6193 x y a b)

theorem aux_eq_zero_lem_1319 : auxDef_12351 ι (0 : M.F) = 0 := by
  ext1
  funext a
  rw [aux_eq_lem_8829, aux_sym_6440.aux_sym_8603, aux_sym_6440.aux_sym_8603]
  split_ifs
  exacts [aux_eq_lem_10144, aux_eq_lem_4696]

theorem aux_lem_30207 {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') : aux_sym_6440.aux_sym_9799 (auxDef_12351 ι x) (auxDef_12351 ι x') := by
  rw [aux_sym_6440.aux_sym_9799, ← aux_eq_lem_13548, h, aux_eq_zero_lem_1319]

theorem aux_eq_lem_9034 (x : M.F) : auxDef_12351 Unit x = x := aux_sym_6440.ext (funext fun a => aux_eq_lem_16223 (x.step a))

theorem aux_iff_lem_1821 {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') : ∃ E : Set M.toAuxStruct26.subalgebraDef_25,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), aux_sym_6440.AuxNs6352 (auxDef_12351 ι x) (auxDef_12351 ι x') S ↔ ∀ e ∈ E, S.linearMapDef_4 e ≤ S := by
  choose e he h₁ h₂ using fun a (ha : x.aux_decl_3 {a} = 0) => aux_eq_lem_443 (h.aux_lem_330 ha)
  have cut : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι) a ha,
      S.linearMapDef_4 (e a ha) ≤ S ↔ S = S ⊓ (auxDef_12351 ι x).step a ⊔ S ⊓ (auxDef_12351 ι x').step (-a) := fun ι _ S a ha => by
    rw [aux_iff_lem_872 (he a ha), aux_eq_lem_9804, aux_eq_lem_9804 (1 - e a ha), h₁, h₂, aux_eq_lem_8829, aux_eq_lem_8829]
  refine ⟨{f | ∃ a ha, e a ha = f}, fun ι _ S => ((aux_lem_30207 h).aux_iff_lem_110 S).trans ⟨?_, fun hS a ha => ?_⟩⟩
  · rintro hS _ ⟨a, ha, rfl⟩
    exact (cut ι S a ha).2 (hS a (by rw [nnreal_card_eq_lem, Measure.smul_apply, ha, _root_.smul_zero]))
  · obtain _ | _ := isEmpty_or_nonempty ι
    · exact Subtype.ext (Subsingleton.elim _ _)
    · rw [nnreal_card_eq_lem, Measure.smul_apply, smul_eq_zero] at ha
      have atom := ha.resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
      exact (cut ι S a atom).1 (hS _ ⟨a, atom, rfl⟩)

theorem of_matrix_lem_341 {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : aux_sym_6440.AuxNs6352 (auxDef_12351 ι x) (auxDef_12351 ι x') S) : aux_sym_6440.AuxNs6352 (auxDef_12351 κ x) (auxDef_12351 κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := aux_iff_lem_1821 h
  refine (hE κ _).2 fun e he => ?_
  rw [eq_of_matrix_lem_313]
  exact Sub.aux_lem_91 t ((hE ι S).1 hS e he)

theorem of_matrix_lem_172 {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : aux_sym_6440.AuxNs6352 (auxDef_12351 κ x) (auxDef_12351 κ x') S) : aux_sym_6440.AuxNs6352 (auxDef_12351 ι x) (auxDef_12351 ι x') (S.aux_sym_254 t) := by
  obtain ⟨E, hE⟩ := aux_iff_lem_1821 h
  refine (hE ι _).2 fun e he => ?_
  rw [← iff_of_matrix_lem_7, ← eq_of_matrix_lem_313]
  exact (aux_le_lem_3456 e (le_of_matrix_lem_3 t S)).trans ((hE κ S).1 hS e he)

theorem aux_lem_1533 {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') {𝒰 : Set (M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, aux_sym_6440.AuxNs6352 x x' U)
    {S : M.Sub ι} (hS : AuxNs457 𝒰 ι S) : aux_sym_6440.AuxNs6352 (auxDef_12351 ι x) (auxDef_12351 ι x') S := by
  induction hS with
  | gen hU => rw [aux_eq_lem_9034, aux_eq_lem_9034]; exact h𝒰 _ hU
  | bot => exact (aux_lem_30207 h).aux_subset_lem_98.1
  | inf _ _ a b => exact (aux_lem_30207 h).aux_subset_lem_98.2.2.2.1 a b
  | sup _ _ a b => exact (aux_lem_30207 h).aux_subset_lem_98.2.2.1 a b
  | map t _ a => exact of_matrix_lem_341 h t a
  | comap t _ a => exact of_matrix_lem_172 h t a

end aux_sym_4249.AuxNs6302
