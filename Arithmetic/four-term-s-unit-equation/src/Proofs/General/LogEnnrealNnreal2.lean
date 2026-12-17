module

public import Proofs.Measure.MeasureMatrixDetEq3
import Proofs.Measure.MeasureIntegralMatrixEq4
import Proofs.General.EnnrealNe

@[expose] public section

open scoped ENNReal

noncomputable section

namespace aux_sym_4249.AuxNs6456
open AuxStruct315

variable {A : aux_sym_279} {ι : Type} [Fintype ι] (ℓ : Nat.Primes) {U U' : A.M.Sub ι} {φ : ℝ}

abbrev auxDef_12955 (φ : ℝ) (U U' : A.M.Sub ι) : ℝ :=
  ((A.pl ℓ).T.rel (A.aux_sym_2528 ℓ U) ((A.pl ℓ).T.aux_sym_3054 φ (A.aux_sym_2528 ℓ U'))).toReal

private theorem aux_lem_276 (U : A.M.Sub ι) : (A.pl ℓ).T.AuxNs94 (A.aux_sym_2528 ℓ U) := (A.fld_288 ℓ U).1

private theorem aux_ne_lem_134 (hφ : 0 ≤ φ) (U U' : A.M.Sub ι) :
    (A.pl ℓ).T.rel (A.aux_sym_2528 ℓ U) ((A.pl ℓ).T.aux_sym_3054 φ (A.aux_sym_2528 ℓ U')) ≠ ∞ :=
  aux_ne_lem_121 (aux_lem_276 ℓ U).2.1 hφ _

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
  have le := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (aux_sym_3844.aux_ne_lem_71 U U'))
    ((A.aux_sym_6286 ℓ).ennreal_le_lem_30 U U' hφ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hφ, aux_sym_3844.aux_eq_lem_6490] at le

theorem aux_le_lem_3222 (hφ : 0 ≤ φ) (U U' h_step_3945 : A.M.Sub ι) :
    auxDef_12955 ℓ φ U h_step_3945 ≤ auxDef_12955 ℓ φ U U' + auxDef_12955 ℓ φ U' h_step_3945 :=
  ENNReal.toReal_le_add (aux_le_lem_7729 φ _ _ _) (aux_ne_lem_134 ℓ hφ U U') (aux_ne_lem_134 ℓ hφ U' h_step_3945)

private theorem le_of_ennreal_nnreal_lem_8 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem aux_le_lem_1218 (d : AuxNs273 A) (hφ : 0 ≤ φ) (h : A.AuxNs457 U) (h' : A.AuxNs457 U') (V : A.M.Sub ι) :
    auxDef_12955 ℓ φ (U ⊔ U') V ≤ auxDef_12955 ℓ φ U V + auxDef_12955 ℓ φ U' V + A.auxDef_9267 ℓ U U' :=
  le_of_ennreal_nnreal_lem_8 (aux_le_lem_9290 _ _ _ _) (aux_ne_lem_134 ℓ hφ U V) (aux_ne_lem_134 ℓ hφ U' V) (aux_ne_lem_180 ℓ d h h')

theorem aux_le_lem_182 (d : AuxNs273 A) (hφ : 0 ≤ φ) (h : A.AuxNs457 U) (h' : A.AuxNs457 U') (V : A.M.Sub ι) :
    auxDef_12955 ℓ φ V (U ⊓ U') ≤ auxDef_12955 ℓ φ V U + auxDef_12955 ℓ φ V U' + A.auxDef_9267 ℓ U U' := by
  refine le_of_ennreal_nnreal_lem_8 ?_ (aux_ne_lem_134 ℓ hφ V U) (aux_ne_lem_134 ℓ hφ V U') (aux_ne_lem_180 ℓ d h h')
  rw [aux_sym_279.aux_eq_lem_9675]
  refine aux_le_lem_2392 (aux_lem_276 ℓ U) (aux_lem_276 ℓ U') (aux_lem_276 ℓ _) ?_ hφ _
  simp only [← aux_sym_279.aux_eq_lem_9675, (A.fld_288 ℓ _).2, aux_sym_3844.aux_eq_lem_14465]

theorem aux_le_lem_5790 (d : AuxNs273 A) (hφ : 0 ≤ φ) (h : A.AuxNs457 U) (h' : A.AuxNs457 U') :
    φ * rel U U' ≤ auxDef_12955 ℓ φ U U' + A.auxDef_9267 ℓ U U' := by
  have le := ENNReal.toReal_le_add (ennreal_le_lem_13 (aux_lem_276 ℓ U') (aux_lem_276 ℓ (U ⊔ U')) ((A.aux_sym_2528 ℓ).mono le_sup_right) hφ _)
    (aux_ne_lem_134 ℓ hφ U U') (aux_ne_lem_180 ℓ d h h')
  rwa [(A.fld_288 ℓ _).2, (A.fld_288 ℓ _).2, ← aux_sym_3844.aux_eq_lem_4150, ← aux_sym_3844.aux_eq_lem_4150, ← aux_eq_lem_12754,
    ENNReal.toReal_ofReal (mul_nonneg hφ (aux_le_lem_9282 U U'))] at le

end aux_sym_4249.AuxNs6456
