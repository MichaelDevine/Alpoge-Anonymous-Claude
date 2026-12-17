import Proofs.General.AuxLemmas866

namespace aux_sym_5167.aux_sym_7962.AuxNs102
open Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma aux_eq_lem_14120 [Fintype V] (hw : cardDef_3) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (g h : Order.aux_sym_348 (d + 2)) : aux_sym_310 ε v h = aux_sym_310 ε v g * aux_sym_310 ε (auxDef_106 ε v g) (g⁻¹ * h) := by
  have := ((hw d V ε v).2.2.2.2 g).1 (g⁻¹ * h)
  rw [mul_inv_cancel_left] at this
  exact this.2

private lemma aux_iff_lem_1885 [Fintype V] (hw : cardDef_3) {ε ε' : Fin (d + 2) → Sym2 V}
    {φ : MulAut (Order.aux_sym_348 (d + 2))} (hφ : aux_sym_9908 φ ε ε') (v : V) (g h : Order.aux_sym_348 (d + 2)) :
    aux_sym_310 ε' v (φ g) = aux_sym_310 ε' v (φ h) ↔ aux_sym_310 ε v g = aux_sym_310 ε v h := by
  have key := (hφ.2 (auxDef_106 ε v g) (g⁻¹ * h)).2.1
  rw [aux_eq_lem_14120 hw ε' v (φ g) (φ h), aux_eq_lem_14120 hw ε v g h, (hφ.2 v g).1,
    ← map_inv, ← map_mul]
  simpa using key

private lemma aux_lem_6886 (ε : Fin d → Sym2 V) : aux_sym_9908 1 ε ε := by
  refine ⟨rfl, fun v g => ⟨rfl, Iff.rfl, fun h => rfl⟩⟩

private lemma aux_lem_795 {ε ε' : Fin d → Sym2 V} {φ : MulAut (Order.aux_sym_348 d)}
    (hφ : aux_sym_9908 φ ε ε') : aux_sym_9908 φ⁻¹ ε' ε := by
  refine ⟨?_, fun v g => ?_⟩
  · conv_lhs => rw [← hφ.1]
    exact φ.symm_apply_apply _
  · have e := hφ.2 v (φ⁻¹ g)
    have hg : φ (φ⁻¹ g) = g := φ.apply_symm_apply g
    rw [hg] at e
    refine ⟨e.1.symm, e.2.1.symm, fun h => ?_⟩
    have e' := e.2.2 (φ⁻¹ h)
    rw [show φ (φ⁻¹ h) = h from φ.apply_symm_apply h] at e'
    exact e'.symm

private lemma aux_lem_3749 {ε ε' ε'' : Fin d → Sym2 V} {φ ψ : MulAut (Order.aux_sym_348 d)}
    (hφ : aux_sym_9908 φ ε ε') (hψ : aux_sym_9908 ψ ε' ε'') : aux_sym_9908 (ψ * φ) ε ε'' := by
  refine ⟨?_, fun v g => ?_⟩
  · change ψ (φ _) = _
    rw [hφ.1, hψ.1]
  · change auxDef_106 ε'' v (ψ (φ g)) = _ ∧ (aux_sym_310 ε'' v (ψ (φ g)) = 1 ↔ _) ∧
      ∀ h, Order.aux_decl_989 Order.aux_decl_501 (aux_sym_310 ε'' v (ψ (φ g))) (aux_sym_310 ε'' v (ψ (φ h))) = _
    refine ⟨((hψ.2 v (φ g)).1).trans (hφ.2 v g).1,
      ((hψ.2 v (φ g)).2.1).trans (hφ.2 v g).2.1, fun h => ?_⟩
    exact ((hψ.2 v (φ g)).2.2 (φ h)).trans ((hφ.2 v g).2.2 h)

private lemma aux_eq_lem_6010 {e e' : Sym2 V} (he : ¬e.IsDiag) (h : aux_sym_159 e' = aux_sym_159 e) : e' = e := by
  induction e with | h p q => ?_
  induction e' with | h x y => ?_
  have hpq : p ≠ q := fun c => he (Sym2.mk_isDiag_iff.mpr c)
  change swap x y = swap p q at h
  have hxy : x ≠ y := by
    rintro rfl
    rw [swap_self] at h
    apply hpq
    simpa using congrArg (fun σ : Perm V => σ p) h
  have hx : swap p q x ≠ x := by
    rw [← h, swap_apply_left]
    exact hxy.symm
  have hy : swap p q y ≠ y := by
    rw [← h, swap_apply_right]
    exact hxy
  rw [swap_apply_ne_self_iff] at hx hy
  rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hxy

theorem aux_lem_21302 : auxDef_2531 := by
  intro hw d V _ _ ε
  refine ⟨aux_lem_6886 ε, fun φ ε' hφ => ⟨aux_lem_795 hφ, fun ψ ε'' hψ => aux_lem_3749 hφ hψ,
    fun v g => ⟨fun h => aux_iff_lem_1885 hw hφ v g h, ?_⟩⟩, fun ε' hd hf => ?_⟩
  · refine forall_congr' fun n => not_congr ?_
    have hc : φ (Order.aux_sym_160 .univ ^ n) = Order.aux_sym_160 .univ ^ n := by rw [map_zpow, hφ.1]
    have e := aux_iff_lem_1885 hw hφ v g (Order.aux_sym_160 .univ ^ n)
    rwa [hc] at e
  · funext i
    exact aux_eq_lem_6010 (hd i) (hf i)

end aux_sym_5167.aux_sym_7962.AuxNs102
