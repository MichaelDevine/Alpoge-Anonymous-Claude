import Proofs.General.AuxDefs72
import Proofs.General.AuxDefs56
import Proofs.General.AuxLemmas1638
import Proofs.General.AuxLemmas1643
import Proofs.General.AuxLemmas1459
import Proofs.General.AuxModule155

set_option autoImplicit false
namespace AuxNs5269.aux_sym_10509
open aux_sym_6671 AuxNs1671 AuxNs1671.aux_sym_10509
theorem aux_sym_7898 : aux_sym_7894 :=
  ⟨aux_lem_4410, aux_lem_6225, aux_sym_6483, AuxNs3166.aux_lem_15575 ⟨⟩, AuxNs3166.aux_lem_5190 ⟨⟩, AuxNs3166.aux_lem_20992 ⟨⟩, aux_sym_2281.AuxNs3645.aux_sym_7649 AuxNs4002.aux_sym_8060 AuxNs4002.aux_sym_1139, o.en, A.aux_sym_6384 aux_lem_6225, aux_sym_1764.aux_sym_10669 aux_lem_4410,
    A.aux_lem_3887 aux_lem_4410 aux_lem_6225, aux_lem_24665 ⟨⟩, aux_lem_26218 ⟨⟩, aux_lem_7589 ⟨⟩, aux_lem_7006 ⟨⟩, aux_lem_5294 ⟨⟩, aux_lem_5413 ⟨⟩, aux_lem_7315 ⟨⟩, aux_lem_25669 ⟨⟩, aux_lem_24753 ⟨⟩, aux_lem_21276 ⟨⟩, aux_lem_3631 ⟨⟩,
    aux_lem_21762 ⟨⟩, aux_lem_8087 ⟨⟩, aux_lem_13503 ⟨⟩, aux_lem_14181 ⟨⟩, aux_lem_15462 ⟨⟩, aux_lem_21505 ⟨⟩, aux_lem_22319 ⟨⟩, aux_lem_25454 ⟨⟩, aux_lem_14139 ⟨⟩, aux_lem_7151 ⟨⟩, aux_lem_22045 ⟨⟩, aux_lem_11940 ⟨⟩,
    aux_lem_32099 ⟨⟩, aux_lem_14698 ⟨⟩⟩
theorem aux_decl_371 {k : ℕ} (hk : 6 ≤ k) : aux_sym_4831 k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have f := AuxNs893.J.aux_lem_53 (n := n) (by omega)
  exact AuxNs5269.aux_decl_371 aux_sym_7898 ⟨f.good, f.aux_sym_3079, f.pair, f.as⟩ (aux_decl_61 aux_sym_2832.aux_sym_5475.aux_sym_6674 (AuxNs3166.aux_lem_11346 ⟨⟩) f.good)
theorem aux_sym_10730 {k : ℕ} (hk : 7 ≤ k) : aux_sym_8003 k := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact AuxNs5269.aux_sym_10730 aux_sym_7898 (aux_decl_371 (by omega)) (aux_decl_371 (by omega))
theorem aux_decl_347 {k : ℕ} (hk : 8 ≤ k) (S : aux_sym_10109) (e : auxDef_37 S) : ringHomSubfieldComplexDef_4 k S ∧ aux_sym_4146 k S :=
  AuxNs5269.aux_decl_347 aux_sym_7898 hk (aux_decl_371 (by omega)) (AuxNs893.J.aux_sym_6549 AuxNs893.J.aux_sym_5089 AuxNs893.J.aux_sym_6174) (AuxNs893.J.hb AuxNs893.J.aux_sym_6174)
    (fun _ _ l => AuxNs893.L.aux_lem_27587 (AuxNs3166.aux_lem_7133 ⟨⟩) (AuxNs3166.aux_lem_10810 ⟨⟩) AuxNs893.J.aux_lem_23196 (l.mono (by omega) le_rfl)) S
    (aux_lem_27240 ⟨⟩ S e) (aux_lem_17729 ⟨⟩ S) (aux_lem_31720 ⟨⟩ S e) (o.aux_sym_822 S e)
end AuxNs5269.aux_sym_10509
