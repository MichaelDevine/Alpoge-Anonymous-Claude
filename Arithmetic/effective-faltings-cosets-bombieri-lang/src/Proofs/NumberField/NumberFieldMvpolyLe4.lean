module
public import Proofs.NumberField.NumberFieldMvpoly8
public import Proofs.General.AuxLeLemmas72

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField IsDedekindDomain AuxNs4389

theorem aux_le_lem_1501 {G G' : ℕ → ℕ} (aux_sym_5952 : aux_sym_5167.V.aux_sym_7037.AuxNs156 4 G G') (g j : ℕ) (hj : j ≤ g + 1) :
    auxDef_4840 G ((aux_sym_7037.auxDef_10971 (aux_sym_7037.auxDef_5892 G))^[j] (aux_sym_7037.auxDef_14122 g)) ≤ G' g := by
  have h := (aux_le_lem_4656 aux_sym_5952 g 0 j hj).1
  simp only [aux_sym_5167.V.aux_sym_7037.auxDef_4561, add_zero] at h
  refine le_trans ?_ h
  unfold auxDef_4840 aux_sym_7037.auxDef_4850
  exact Nat.le_mul_of_pos_right _ (by positivity)

theorem AuxNs3590.le_of_number_field_lem_72 {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : AuxNs3590 ρ) {F : Type} [Field F] [NumberField F]
    (z : Fin (r + 1) → F) : 0 ≤ ω.aux_sym_2182 z :=
  finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_nonneg <| by
    exact_mod_cast (HeightOneSpectrum.one_lt_absNorm v).le

end AuxNs3019.AuxNs3294
