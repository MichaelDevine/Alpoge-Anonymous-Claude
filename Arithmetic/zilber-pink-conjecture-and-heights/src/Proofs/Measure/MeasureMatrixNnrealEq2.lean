module

public import Proofs.LinearMap.LinearMapTendstoNhdsLe2
public import Proofs.Measure.MeasureFilterEnnrealEq11
import Proofs.Measure.MeasurableMeasureIntegrableLe61

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs6302
universe u
open AuxStruct26 AuxStruct26.Sub aux_sym_3844 aux_sym_10020

variable {R : Type} [CommRing R] {M : aux_sym_3844.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem nnreal_card_eq_lem_6 (x y : M.F) :
    aux_sym_6440.aux_decl_825 (auxDef_12351 ι x) (auxDef_12351 ι y) = (Fintype.card ι : ℝ≥0) • aux_sym_6440.aux_decl_825 x y := by
  refine aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b => ?_
  rw [aux_eq_lem_8829, aux_eq_lem_8829, ← aux_eq_lem_10547, aux_eq_lem_4150, aux_lem_27474, ← aux_eq_lem_4150, ← aux_sym_6440.aux_eq_lem_1601]
  simp

theorem nnreal_card_eq_lem (x : M.F) : (auxDef_12351 ι x).aux_decl_3 = (Fintype.card ι : ℝ≥0) • x.aux_decl_3 := by
  simp only [aux_sym_6440.aux_decl_3, nnreal_card_eq_lem_6]
  exact Measure.map_smul _ measurable_fst.aemeasurable

private theorem card_eq_lem_117 (x : M.F) : (auxDef_12351 ι x).aux_sym_181 = Fintype.card ι * x.aux_sym_181 := by
  simp only [aux_sym_6440.aux_sym_181, nnreal_card_eq_lem, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_natCast]

theorem aux_eq_lem_13548 (x y : M.F) : auxDef_12351 ι (x ⊞₂ y) = auxDef_12351 ι x ⊞₂ auxDef_12351 ι y := by
  refine (aux_sym_6440.aux_eq_lem_1030 (fun a b => ?_) ?_).symm
  · rw [aux_eq_lem_8829, aux_eq_lem_8829, aux_eq_lem_8829, ← aux_eq_lem_10547]
    exact aux_lem_22845 (aux_sym_6440.aux_le_lem_6193 x y a b)
  · rw [card_eq_lem_117, card_eq_lem_117, card_eq_lem_117, aux_sym_6440.aux_eq_lem_2289, mul_add]

theorem aux_eq_zero_lem_1319 : auxDef_12351 ι (0 : M.F) = 0 := by
  refine aux_sym_6440.aux_eq_lem_550 dense_univ fun a _ => ?_
  rw [aux_eq_lem_8829, aux_sym_6440.aux_sym_8603, aux_sym_6440.aux_sym_8603]
  split_ifs <;> simp

theorem aux_lem_30207 {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') : aux_sym_6440.aux_sym_9799 (auxDef_12351 ι x) (auxDef_12351 ι x') := by
  unfold aux_sym_6440.aux_sym_9799 at *
  rw [← aux_eq_lem_13548, h, aux_eq_zero_lem_1319]

theorem aux_eq_lem_9034 (x : M.F) : auxDef_12351 Unit x = x :=
  aux_sym_6440.aux_eq_lem_550 dense_univ fun a _ => by rw [aux_eq_lem_8829, aux_eq_lem_16223]

theorem aux_iff_lem_1821 {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') : ∃ E : Set M.toAuxStruct26.subalgebraDef_25,
    ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      aux_sym_6440.AuxNs6352 (auxDef_12351 ι x) (auxDef_12351 ι x') S ↔ ∀ e ∈ E, S.linearMapDef_4 e ≤ S := by
  refine ⟨{e | ∃ a, x.aux_decl_3 {a} = 0 ∧ e * e = e ∧ linearMapDef_4 e ⊤ = x.step a ∧
    linearMapDef_4 (1 - e) ⊤ = x'.step (-a)}, fun ι _ S => ?_⟩
  rw [(aux_lem_30207 h).aux_iff_lem_110]
  simp only [nnreal_card_eq_lem, aux_eq_lem_8829]
  constructor
  · rintro hS e ⟨a, ha, he, h1, h2⟩
    rw [aux_iff_lem_872 he, aux_eq_lem_9804, aux_eq_lem_9804 (1 - e), h1, h2]
    exact hS a (by simp [ha])
  · intro hS a ha
    by_cases h0 : x.aux_decl_3 {a} = 0
    · obtain ⟨e, he, h1, h2⟩ := aux_eq_lem_443 (h.aux_lem_330 h0)
      have := (aux_iff_lem_872 he S).1 (hS e ⟨a, h0, he, h1, h2⟩)
      rwa [aux_eq_lem_9804, aux_eq_lem_9804 (1 - e), h1, h2] at this
    · have : IsEmpty ι := by simpa [h0, Fintype.card_eq_zero_iff] using ha
      refine Sub.ext fun y => ?_
      rw [show y = 0 from funext isEmptyElim]
      exact iff_of_true (zero_mem _) (zero_mem _)

theorem of_matrix_lem_341 {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') (t : Matrix κ ι R) {S : M.Sub ι}
    (hS : aux_sym_6440.AuxNs6352 (auxDef_12351 ι x) (auxDef_12351 ι x') S) :
    aux_sym_6440.AuxNs6352 (auxDef_12351 κ x) (auxDef_12351 κ x') (S.map t) := by
  obtain ⟨E, hE⟩ := aux_iff_lem_1821 h
  refine (hE κ _).2 fun e he => ?_
  rw [eq_of_matrix_lem_313]
  exact aux_lem_91 t ((hE ι S).1 hS e he)

theorem of_matrix_lem_172 {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') (t : Matrix κ ι R) {S : M.Sub κ}
    (hS : aux_sym_6440.AuxNs6352 (auxDef_12351 κ x) (auxDef_12351 κ x') S) :
    aux_sym_6440.AuxNs6352 (auxDef_12351 ι x) (auxDef_12351 ι x') (S.aux_sym_254 t) := by
  obtain ⟨E, hE⟩ := aux_iff_lem_1821 h
  refine (hE ι _).2 fun e he => ?_
  have hS' := (hE κ S).1 hS e he
  rw [aux_iff_lem_16]
  intro y hy
  obtain ⟨z, hz, rfl⟩ := aux_iff_lem_152.1 hy
  rw [iff_of_matrix_lem] at hz ⊢
  have hc : aux_sym_47 _ t (fun i => e.1 (z i)) = fun k => e.1 (aux_sym_47 _ t z k) := by
    funext k
    simp [aux_sym_9294, map_sum, map_smul]
  rw [hc]
  exact aux_iff_lem_16.1 hS' (aux_iff_lem_152.2 ⟨_, hz, rfl⟩)

theorem aux_lem_1533 {x x' : M.F} (h : aux_sym_6440.aux_sym_9799 x x') {𝒰 : Set (M.Sub Unit)}
    (h𝒰 : ∀ U ∈ 𝒰, aux_sym_6440.AuxNs6352 x x' U)
    {S : M.Sub ι} (hS : AuxNs457 𝒰 ι S) : aux_sym_6440.AuxNs6352 (auxDef_12351 ι x) (auxDef_12351 ι x') S := by
  induction hS with
  | @gen U hU => rw [aux_eq_lem_9034, aux_eq_lem_9034]; exact h𝒰 U hU
  | bot ι => exact (aux_lem_30207 h).aux_subset_lem_98.1
  | inf _ _ ha hb => exact (aux_lem_30207 h).aux_subset_lem_98.2.2.2.1 ha hb
  | sup _ _ ha hb => exact (aux_lem_30207 h).aux_subset_lem_98.2.2.1 ha hb
  | map t _ ha => exact of_matrix_lem_341 h t ha
  | comap t _ hb => exact of_matrix_lem_172 h t hb

end aux_sym_4249.AuxNs6302
