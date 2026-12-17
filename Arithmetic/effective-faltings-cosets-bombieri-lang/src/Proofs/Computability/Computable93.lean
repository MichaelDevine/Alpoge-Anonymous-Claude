module
public import Proofs.Computability.Computable98
public import Proofs.Computability.Computable109
public import Proofs.Computability.Computable91
public import Proofs.Computability.Computable112
public import Proofs.Computability.Computable101
public import Proofs.Computability.Computable103
public import Proofs.General.AuxLemmas1113
public import Proofs.General.AuxLemmas1092

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

theorem aux_lem_1551 {K : ℕ → ℕ} (hK : auxDef_4824 K) :
    auxDef_1339 (auxDef_10715 K) := by
  have h' := hK 9
  have he : (1 : ℝ) / (((9 : ℕ) : ℝ) + 1) = 1 / 10 := by norm_num
  rw [he] at h'
  exact aux_lem_12680 (K 9) (AuxNs3019.aux_lem_31392 (by norm_num) h')

theorem aux_lem_23848 {K : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hK : auxDef_4824 K) (hT : auxDef_10262 T) :
    tendstoNhdsFilterDef_6 (auxDef_12883 T) ∧ finsetProdDef_8 (auxDef_8269 T) ∧
      auxDef_9726 (auxDef_12560 K) ∧ auxDef_3774 (auxDef_13259 K) ∧
      auxDef_1339 (auxDef_10715 K) ∧
      logDef_11 (auxDef_4248 (K 0)) ∧
      auxDef_1144 (auxDef_9675 (K 0)) ∧ polyPrimeFinsetDef_11 (auxDef_8716 T) ∧
      finsetCardProdDef_3 (finsetSumDef_84 K) ∧ primeLogDef_3 10 (auxDef_4102 (K 63)) :=
  ⟨aux_lem_5551 (aux_lem_32357 hT), aux_lem_8205 hT,
    aux_lem_22492 hK, aux_lem_13389 hK, aux_lem_1551 hK, 
    aux_lem_5410 hK, aux_lem_26391 hK, aux_lem_17039 hT, aux_lem_10645 hK,
    (computable_lem_46 hK).1⟩

theorem computable_lem_206 {K : ℕ → ℕ} {T : ℕ → ℕ → ℕ} (hK : Computable K) (hT : Computable₂ T) :
    Computable₂ (finsetSumDef_64 (auxDef_12883 T)) ∧ Computable₂ (auxDef_8269 T) ∧
      Computable (auxDef_12560 K) ∧ Computable (auxDef_4248 (K 0)) ∧
      Computable₂ (auxDef_9675 (K 0)) ∧
      Computable (fun x : ℕ × ℕ × ℕ => auxDef_8716 T x.1 x.2.1 x.2.2) ∧
      Computable (finsetSumDef_84 K) ∧ Computable auxDef_4102 :=
  have hR := computable_lem_810 hT
  have hP := computable_lem_353 hK
  ⟨computable_lem_203 hR.2.1, hR.2.2.1, computable_lem_315 hK, hP.1, hP.2.1, hR.2.2.2, hP.2.2,
    aux_lem_13017⟩

end aux_sym_5167.AuxNs3164.AuxNs3439
