import Proofs.General.AuxLemmas313
import Proofs.Computability.Computable2
import Proofs.Computability.Computable39

namespace aux_sym_5167.AuxNs2305.AuxNs3864

open aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs5683 aux_sym_5167.aux_sym_6953.AuxNs110 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876

def auxDef_6247 (t : ℕ) : ℕ := 2 * finsetSumDef_94 (finsetSumDef_90 aux_sym_4217) t

theorem aux_lem_1291 : auxDef_10939 auxDef_6247 aux_sym_7512 := by
  intro g hg
  obtain ⟨h₀, h⟩ := (computable_lem_21 AuxNs5591.aux_sym_10516 AuxNs32.aux_sym_1864).1 g hg
  refine ⟨h₀, fun M hM hd => ?_⟩
  obtain ⟨𝒞, hθ, hs, hS⟩ := h M hM hd
  have le : aux_decl_968 g M ≤ auxDef_6247 (g + M) := Nat.le_mul_of_pos_left _ two_pos
  exact ⟨𝒞, _, le, hθ, aux_lem_29778 le hs, hS⟩

def auxDef_977 : ℕ → ℕ → ℕ := aux_decl_928 aux_sym_7512

def auxDef_1289 : ℕ → ℕ → ℕ → ℕ → ℕ := auxDef_9660 auxDef_6247 auxDef_11990 (aux_sym_1727 (aux_sym_1727 auxDef_11990))

theorem aux_lem_28530 : numberFieldMatrixFinrankDef_7 auxDef_977 auxDef_1289 :=
  have l := (AuxNs5591.aux_sym_6476.2.2.2.2 _ fun _ => le_rfl).2.1
  aux_lem_4629 l.2.2.2.2.1 l.2.2.1 (AuxNs5591.aux_sym_2018 AuxNs5591.aux_sym_6476.2.1 _ fun _ => le_rfl) aux_lem_1291

theorem aux_lem_5425 : computableDef_2 :=
  aux_lem_20739 (aux_lem_14708 AuxNs5591.aux_sym_10516 AuxNs32.aux_sym_1864)

end aux_sym_5167.AuxNs2305.AuxNs3864
