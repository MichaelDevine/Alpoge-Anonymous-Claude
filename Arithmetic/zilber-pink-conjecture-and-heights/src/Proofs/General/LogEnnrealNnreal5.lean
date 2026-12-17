module
public import Proofs.Measure.MeasureMatrixDetEq11
import Proofs.Measure.MeasureIntegralMatrixEq7
import Proofs.General.EnnrealNe2

@[expose] public section

open scoped ENNReal

noncomputable section

namespace aux_sym_4249.AuxNs6456
open AuxStruct315 aux_sym_223 AuxNs227

variable {A : aux_sym_279} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev auxDef_12955 (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.aux_sym_2528 ℓ U) ((A.pl ℓ).T.aux_sym_3054 φ (A.aux_sym_2528 ℓ U'))).toReal

variable {ℓ} in
private theorem aux_ne_lem_134 (hφ : 0 ≤ φ) :
    (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ U) ((A.pl ℓ).T.aux_sym_3054 φ (A.aux_sym_2528 ℓ U')) ≠ ∞ :=
  aux_ne_lem_121 (A.fld_288 ℓ U).1.2.1 hφ _

private theorem aux_ne_lem_180 (d : AuxNs273 A) (h : A.AuxNs457 U) (h' : A.AuxNs457 U') :
    (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ (U ⊔ U')) (A.aux_sym_2528 ℓ U ⊔ A.aux_sym_2528 ℓ U') ≠ ∞ := by
  classical
  rw [← aux_sym_279.matrix_lem_48]
  exact aux_sym_279.aux_ne_lem_227 ℓ (d.summable _ _ (aux_sym_279.aux_lem_33532 h h'))

theorem log_lem_21 (d : AuxNs273 A) (h : A.AuxNs457 U) (h' : A.AuxNs457 U') :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.auxDef_9267 ℓ U U' := by
  classical
  simp only [aux_sym_279.matrix_eq_lem_88]
  exact aux_sym_279.log_of_matrix_lem (d.summable _ _ (aux_sym_279.aux_lem_33532 h h'))

theorem aux_le_lem_9732 (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) : auxDef_12955 ℓ φ U U' ≤ φ * rel U U' := by
  have nn : ∀ V : A.M.Sub ι, 0 ≤ φ * aux_sym_3844.aux_sym_6360 V := fun V => mul_nonneg hφ (aux_sym_7861.aux_sym_10201 V)
  have e := congrArg ENNReal.toReal
    (aux_eq_lem_4163 ((A.aux_sym_2528 ℓ).mono (inf_le_left (a := U) (b := U'))) φ)
  simp only [aux_eq_lem_2998 (A.fld_288 ℓ _).1 hφ, ennreal_eq_lem_12 (A.fld_288 ℓ _).1 hφ,
    (A.fld_288 ℓ _).2, ENNReal.toReal_ofReal (nn _),
    ENNReal.toReal_add (aux_ne_lem_134 (U' := U ⊓ U') hφ) ENNReal.ofReal_ne_top] at e
  have le : auxDef_12955 ℓ φ U U' ≤ auxDef_12955 ℓ φ U (U ⊓ U') := ENNReal.toReal_mono (aux_ne_lem_134 hφ)
    ((A.pl ℓ).T.aux_le_lem_9646 _ (sup_le_sup_right ((A.aux_sym_2528 ℓ).mono inf_le_right) _))
  show _ ≤ φ * (aux_sym_3844.aux_sym_6360 U - aux_sym_3844.aux_sym_6360 (U ⊓ U'))
  linarith

theorem aux_le_lem_3222 (hφ : 0 ≤ φ) (U U' h_step_3945 : A.M.Sub ι) :
    auxDef_12955 ℓ φ U h_step_3945 ≤ auxDef_12955 ℓ φ U U' + auxDef_12955 ℓ φ U' h_step_3945 :=
  ENNReal.toReal_le_add (aux_le_lem_7729 φ _ _ _) (aux_ne_lem_134 hφ) (aux_ne_lem_134 hφ)

private theorem le_of_ennreal_nnreal_lem_8 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞)
    (he : e ≠ ∞) : a.toReal ≤ b.toReal + c.toReal + e.toReal :=
  (ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he).trans_eq
    (by rw [ENNReal.toReal_add hb hc])

theorem aux_le_lem_1218 (d : AuxNs273 A) (hφ : 0 ≤ φ) (h : A.AuxNs457 U) (h' : A.AuxNs457 U') (V : A.M.Sub ι) :
    auxDef_12955 ℓ φ (U ⊔ U') V ≤ auxDef_12955 ℓ φ U V + auxDef_12955 ℓ φ U' V + A.auxDef_9267 ℓ U U' :=
  le_of_ennreal_nnreal_lem_8 (aux_le_lem_9290 _ _ _ _) (aux_ne_lem_134 hφ) (aux_ne_lem_134 hφ)
    (aux_ne_lem_180 ℓ d h h')

theorem aux_le_lem_182 (d : AuxNs273 A) (hφ : 0 ≤ φ) (h : A.AuxNs457 U) (h' : A.AuxNs457 U') (V : A.M.Sub ι) :
    auxDef_12955 ℓ φ V (U ⊓ U') ≤ auxDef_12955 ℓ φ V U + auxDef_12955 ℓ φ V U' + A.auxDef_9267 ℓ U U' := by
  have key := aux_le_lem_2392 (A.fld_288 ℓ U).1 (A.fld_288 ℓ U').1 (A.fld_288 ℓ (U ⊔ U')).1
    (by simp only [← aux_sym_279.aux_eq_lem_9675, (A.fld_288 ℓ _).2, aux_sym_3844.aux_eq_lem_14465]) hφ (A.aux_sym_2528 ℓ V)
  rw [← aux_sym_279.aux_eq_lem_9675] at key
  exact le_of_ennreal_nnreal_lem_8 key (aux_ne_lem_134 hφ) (aux_ne_lem_134 hφ) (aux_ne_lem_180 ℓ d h h')

theorem aux_le_lem_5790 (d : AuxNs273 A) (hφ : 0 ≤ φ) (h : A.AuxNs457 U) (h' : A.AuxNs457 U') :
    φ * rel U U' ≤ auxDef_12955 ℓ φ U U' + A.auxDef_9267 ℓ U U' := by
  have key := ennreal_le_lem_13 (A.fld_288 ℓ U').1 (A.fld_288 ℓ (U ⊔ U')).1 ((A.aux_sym_2528 ℓ).mono le_sup_right)
    hφ (A.aux_sym_2528 ℓ U)
  simp only [(A.fld_288 ℓ _).2, ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.add_ne_top.2 ⟨aux_ne_lem_134 hφ, aux_ne_lem_180 ℓ d h h'⟩)] at key
  show φ * (aux_sym_3844.aux_sym_6360 U - aux_sym_3844.aux_sym_6360 (U ⊓ U')) ≤ _
  exact (le_of_eq (by linear_combination -φ * aux_sym_3844.aux_eq_lem_14465 U U')).trans
    (key.trans ENNReal.toReal_add_le)

end aux_sym_4249.AuxNs6456
