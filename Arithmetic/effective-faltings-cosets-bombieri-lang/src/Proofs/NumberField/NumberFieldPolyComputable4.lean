module
public import Proofs.NumberField.NumberFieldPolyComputable2
public import Proofs.NumberField.NumberFieldPolyLog4
public import Proofs.NumberField.NumberFieldPolyRingHom12
public import Proofs.NumberField.NumberFieldPolyFinsetLe5

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

theorem aux_lem_4253 {A : ℕ → ℕ → ℕ} (hA : ∀ d m : ℕ, aux_sym_6738 d (1 / ((m : ℝ) + 1)) (A d m)) :
    polyCoeffDef_18 (auxDef_13606 auxDef_5491 auxDef_8750 A) :=
  aux_lem_20487 aux_lem_25225 hA

theorem computable_lem_640 {A : ℕ → ℕ → ℕ} (hA : Computable₂ A) :
    Computable fun p : ℕ × ℕ × ℕ × ℕ => auxDef_13606 auxDef_5491 auxDef_8750 A p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computable_lem_467 computable_lem_667.to_comp computable_lem_638.to_comp hA

theorem aux_lem_18480 {C' : ℕ → ℕ → ℕ} (hC : ∀ d m : ℕ, SharpInequalityAtInternal d (1 / ((m : ℝ) + 1)) (C' d m)) :
    polyCoeffDef_19 (auxDef_9369 auxDef_5491 auxDef_8750 C') :=
  aux_lem_19687 aux_lem_25225 hC

theorem computable_lem_67 {C' : ℕ → ℕ → ℕ} (hC : Computable₂ C') :
    Computable fun p : ℕ × ℕ × ℕ × ℕ =>
      auxDef_9369 auxDef_5491 auxDef_8750 C' p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  computable_lem_223 computable_lem_667.to_comp computable_lem_638.to_comp hC

theorem of_number_field_lem_26 (F : Type) [Field F] [NumberField F] {K : ℕ → ℕ} (hK : auxDef_289 F K) :
    numberFieldPolyCoeffDef F (auxDef_11952 auxDef_5491 auxDef_8750 K) :=
  of_number_field_lem_84 F aux_lem_25225 hK

theorem computable_lem_830 {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => auxDef_11952 auxDef_5491 auxDef_8750 K p.1 p.2.1 p.2.2 :=
  computable_lem_323 computable_lem_667.to_comp computable_lem_638.to_comp hK

theorem aux_lem_31719 {K : ℕ → ℕ} (hK : ∀ m : ℕ, NaturalInequalityAtInternal (1 / ((m : ℝ) + 1)) (K m)) :
    polyCoeffDef_47 (auxDef_6670 auxDef_5491 auxDef_8750 K) :=
  aux_lem_15394 aux_lem_25225 hK

theorem computable_lem_450 {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ × ℕ => auxDef_6670 auxDef_5491 auxDef_8750 K p.1 p.2.1 p.2.2 :=
  computable_lem_739 computable_lem_667.to_comp computable_lem_638.to_comp hK

theorem aux_lem_7683 {K : ℕ → ℕ} (hK : ∀ m : ℕ, NaturalInequalityAtInternal (1 / ((m : ℝ) + 1)) (K m)) :
    polyCoeffDef_20 (fun e H n => auxDef_6670 auxDef_5491 auxDef_8750 K e H n + 1) :=
  aux_lem_2390 (aux_lem_31719 hK)

theorem aux_lem_13930 {K : ℕ → ℕ} (hK : ∀ m : ℕ, NaturalInequalityAtInternal (1 / ((m : ℝ) + 1)) (K m)) :
    polyCoeffEvalDef_5 (auxDef_6670 auxDef_5491 auxDef_8750 K) :=
  aux_lem_26061 (aux_lem_31719 hK)

end AuxNs3019
