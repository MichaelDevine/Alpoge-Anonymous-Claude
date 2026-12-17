import Proofs.NumberField.NumberFieldLe
import Proofs.General.AuxLemmas1209
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly21
import Proofs.Computability.PrimeComputable4
import Proofs.NumberField.NumberFieldPolyComputable6
import Proofs.Computability.Computable115
import Proofs.NumberField.NumberFieldMvpolyFinrank120

namespace aux_sym_5167.aux_sym_10058.aux_sym_388
open AuxNs21 NumberField E.AuxNs6786
open aux_sym_4157 (aux_sym_8097)

def auxDef_14278 (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (4 * k + 160)
def auxDef_13629 : ℕ → ℕ → ℕ := auxDef_11053 auxDef_14278
def auxDef_14036 : ℕ → ℕ := aux_sym_10775 auxDef_13629

open AuxNs781.AuxNs4009 in
theorem computable_lem_531 : (Computable fun q : ℕ × ℕ => auxDef_13629 q.1 q.2) ∧ Computable auxDef_14036 :=
  have h : Computable auxDef_14278 := computable_lem_787 (.const 2) (computable_lem_787 (.const 2) (computable_lem_787 (.const 2)
    (computable_lem_529 (computable_lem_807 (.const 4) computable_lem_585) (.const 160))))
  ⟨computable_lem_349 h, computable_lem_320 h⟩

variable (slope : AuxNs1676)
include slope

theorem aux_lem_12752 : auxDef_14062 auxDef_14278 := by
  intro F _ _ ι κ _ _ n s k J hι hκ hn hnk hs aux_sym_5952
  have one : k ≤ 2 ^ (k + 20) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have aux_sym_7269 : 36 * (k + 20) + 460 ≤ 2 ^ (4 * k + 160) := by
    have := Nat.lt_two_pow_self (n := 4 * k)
    rw [pow_add]
    omega
  have factor : auxDef_8577 n k k ≤ auxDef_14278 k := AuxNs258.aux_lem_22129
    (aux_lem_31531 (by omega) hn (hnk.trans one) one (AuxNs258.aux_lem_26680 one (by omega))) aux_sym_7269
  have exponent : auxDef_5922 n ≤ auxDef_14278 k :=
    AuxNs258.aux_lem_26680 (y := 2 ^ (4 * k + 160)) (aux_le_lem_8012 hn (hnk.trans one)) (by omega)
  refine aux_sym_5681.AuxNs3439.AuxNs4113.of_number_field_lem_6 (aux_lem_32817 slope hn hnk F ι κ s k J hι hκ hs le_rfl ?_) factor
  exact (((aux_sym_6226 _ F).2.1 _ _ factor).trans ((aux_lem_28781 F).2.2.2.1 _ _ exponent)).trans aux_sym_5952

theorem aux_lem_19704 : auxDef_6710 auxDef_13629 :=
  aux_lem_15895 (aux_lem_12752 slope)

open AuxNs5932 in
theorem aux_lem_30036 : numberFieldMvpolyRingHomDef_20 auxDef_14036 :=
  aux_lem_23873 (aux_lem_12752 slope) aux_sym_5772
    (aux_lem_19531 aux_lem_22259 aux_sym_4612 (aux_lem_18545 aux_sym_4612) aux_sym_5772 aux_sym_4433) aux_lem_5368
    aux_decl_360 aux_decl_884

theorem aux_lem_4965 : aux_sym_5681.AuxNs3439.AuxNs6293 fun g => ack 12 (g + 5) :=
  (AuxNs105.AuxNs6557.aux_lem_31927 (aux_lem_12752 slope)).mono (aux_le_lem_9297 fun j => by
    have h : 4 * j + 160 ≤ 2 ^ (j + 180) := by
      have := Nat.lt_two_pow_self (n := j)
      rw [pow_add]
      omega
    exact aux_lem_28060 3 (h.trans (Nat.pow_le_pow_right two_pos (aux_le_lem_8039 4 _))))

theorem aux_lem_24857 : logDef_151 := (AuxNs105.AuxNs6557.aux_lem_6298 (aux_lem_12752 slope)).1

end aux_sym_5167.aux_sym_10058.aux_sym_388
