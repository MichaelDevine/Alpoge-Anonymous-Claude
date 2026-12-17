import Proofs.General.AuxLemmas1143
import Proofs.General.AuxLemmas849
import Proofs.Computability.PrimeComputable3
import Proofs.Computability.Computable53
import Proofs.General.AuxLemmas1197

namespace aux_sym_5167.AuxNs671
open aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168 aux_sym_5167.AuxNs890

theorem aux_decl_426 : auxDef_190 := aux_lem_8686 AuxNs228.aux_lem_30814 AuxNs228.aux_lem_16204 V.aux_sym_388.AuxNs3439.aux_lem_1539
  aux_sym_1529 aux_sym_7928

theorem aux_sym_8652 : aux_sym_6479 := aux_lem_13400 AuxNs228.aux_lem_30814 AuxNs228.aux_lem_16204 V.aux_sym_388.AuxNs3439.aux_lem_1539
  aux_sym_1529 aux_sym_4663

theorem aux_sym_7363 : computableDef_62 := aux_lem_5477 AuxNs409.aux_decl_435 AuxNs409.aux_lem_1384 AuxNs5844.aux_sym_223.aux_lem_32287

theorem aux_le_lem_603 (g : ℕ) : auxDef_9936 g ≤ ack 15 (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have mono := ack_mono_right 13
  have aux_sym_9019 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  rw [Nat.add_comm]
  exact (aux_le_lem_2857 (G := auxDef_13708) (m := 13) (by norm_num) (aux_sym_9019 _ mono step) g).trans (aux_le_lem_1409 14 5 g)

end aux_sym_5167.AuxNs671
