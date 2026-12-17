module
public import Proofs.ZMod.ZmodPrimeNnreal39
public import Proofs.Finset.NnrealFinset20

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs783
open _root_.aux_sym_4249
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {n : ℕ} {x y z : aux_sym_6687 W n}

private def aux_sym_9805 (x y z : aux_sym_6687 W n) (A D Z : aux_sym_1797 → ZMod (p ^ n)) : W.M.F := x A ⊞₂ (y D ⊞₂ z Z)

section Triple
variable (hx : AuxStruct273 x) (hy : AuxStruct273 y) (hz : Eqv z) {A D Z : aux_sym_1797 → ZMod (p ^ n)}
  (h : AuxNs6234.aux_sym_311 A D Z) (aux_sym_5944 : AuxNs2909 Z)
include hx hy hz h aux_sym_5944

private theorem aux_eq_lem_11655 : aux_sym_9805 x y z A D Z = (x A ⊞₂ y D) ⊞₂ z Z :=
  (dist_eq_lem_62 h.indA (hx.aux_sym_3123 A h.fld_1142) (hx.eqv.aux_sym_35 h.fld_1142)
    ((hy.eqv.aux_sym_35 h.fld_2846).mono (AuxNs6234.aux_sym_10186 D Z))
    ((hz.aux_sym_35 aux_sym_5944).mono (AuxNs6234.aux_sym_2975 D Z))).2

private theorem aux_eq_lem_14781 : aux_sym_9805 x y z A D Z = y D ⊞₂ (x A ⊞₂ z Z) := by
  rw [aux_eq_lem_11655 hx hy hz h aux_sym_5944, aux_sym_7494 (x A)]
  exact (dist_eq_lem_62 h.aux_lem_21756 (hy.aux_sym_3123 D h.fld_2846) (hy.eqv.aux_sym_35 h.fld_2846)
    ((hx.eqv.aux_sym_35 h.fld_1142).mono (AuxNs6234.aux_sym_10186 A Z))
    ((hz.aux_sym_35 aux_sym_5944).mono (AuxNs6234.aux_sym_2975 A Z))).2.symm

private theorem eq_of_zmod_lem_53 {κ : ZMod (p ^ n)} (s : AuxNs4970.AuxStruct242 κ x y) :
    aux_sym_9805 x y z (fun ω => A ω + κ * D ω) D Z = aux_sym_9805 x y z A D Z := by
  rw [aux_eq_lem_11655 hx hy hz (h.left fun q => κ * q.1) aux_sym_5944, aux_eq_lem_11655 hx hy hz h aux_sym_5944, s A D h.aux_sym_4795]

omit [W.IsDense] hx hy hz in
private theorem eq_of_zmod_lem_14 {κ : ZMod (p ^ n)} (s : AuxNs4970.AuxStruct242 κ y z)
    (A' : aux_sym_1797 → ZMod (p ^ n)) :
    aux_sym_9805 x y z A' (fun ω => D ω + κ * Z ω) Z = aux_sym_9805 x y z A' D Z := by
  rw [aux_sym_9805, aux_sym_9805, s D Z (aux_sym_3104.2 ⟨h.fld_2846, aux_sym_5944, h.aux_sym_2109⟩)]

private theorem eq_of_zmod_lem_279 {κ κ' : ZMod (p ^ n)} (s : AuxNs4970.AuxStruct242 κ x y)
    (s' : AuxNs4970.AuxStruct242 κ' y z) :
    aux_sym_9805 x y z (fun ω => A ω + κ * κ' * Z ω) D Z = aux_sym_9805 x y z A D Z := by
  have h₁ : AuxNs6234.aux_sym_311 (fun ω => A ω + -κ * D ω) D Z := h.left fun q => -κ * q.1
  rw [show (fun ω => A ω + κ * κ' * Z ω) = fun ω => A ω + -κ * D ω + κ * (D ω + κ' * Z ω) from
    funext fun ω => by ring, ← eq_of_zmod_lem_14 h aux_sym_5944 s',
    eq_of_zmod_lem_53 hx hy hz (h₁.right (κ' * ·)) aux_sym_5944 s, eq_of_zmod_lem_14 h aux_sym_5944 s',
    ← eq_of_zmod_lem_53 hx hy hz h₁ aux_sym_5944 s]
  congr 1; funext ω; ring

end Triple

theorem of_zmod_lem_3 (hx : AuxStruct273 x) (hy : AuxStruct273 y) (hz : Eqv z) {κ κ' : ZMod (p ^ n)}
    (s : AuxNs4970.AuxStruct242 κ x y) (s' : AuxNs4970.AuxStruct242 κ' y z) : AuxNs4970.AuxStruct242 (κ * κ') x z :=
  fun E E' hE => by
  obtain ⟨u, u', ind⟩ := aux_sym_3104.1 hE
  obtain ⟨D, hD⟩ := AuxNs6234.aux_lem_15347 u ind
  have key := eq_of_zmod_lem_279 hx hy hz hD u' s s'
  rw [aux_eq_lem_14781 hx hy hz (hD.left fun q => κ * κ' * q.2) u', aux_eq_lem_14781 hx hy hz hD u'] at key
  have fix : ∀ F, AuxNs2909 F → auxDef_10189 F (aux_sym_352 E E') → aux_sym_34 (aux_sym_352 E E') (x F ⊞₂ z E') := fun F hF hFE =>
    (aux_lem_5172 _).1.box _ ((hx.eqv.aux_sym_35 hF).mono hFE) _ ((hz.aux_sym_35 u').mono (AuxNs6234.aux_sym_2975 E E'))
  have c := (dist_eq_lem_62 hD.aux_lem_21756 (hy.aux_sym_3123 D hD.fld_2846) (hy.eqv.aux_sym_35 hD.fld_2846)
    (fix _ (aux_sym_3104.1 (AuxNs4970.of_zmod_lem_22 hE (κ * κ'))).1
      fun ω ω' e => by simp_all [Prod.ext_iff]) (fix E u (AuxNs6234.aux_sym_10186 E E'))).1
  simpa [key] using c

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs783
