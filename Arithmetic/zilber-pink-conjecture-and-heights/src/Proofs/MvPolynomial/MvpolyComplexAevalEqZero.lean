import Proofs.MvPolynomial.MvpolyPolyMatrix5
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq8

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.U
open aux_sym_9078 MvPolynomial

theorem aux_lem_23379 (aux_sym_5336 : F.AuxNs249) (aux_sym_5555 : F.AuxNs452) (aux_sym_6806 : F.aux_sym_8323) (aux_sym_5355 : auxDef_229) {g M : ℕ} {V : Set (aux_sym_3628 g)} (lv : AuxNs34 g M) (hV : Sub M V) :
    ∃ J : Fin (aux_sym_3558 M V + 1) → aux_sym_6119 g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (aux_sym_3558 M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (aux_sym_9136 M τ ∘ J) Q = 0) → Q = 0 := by
  classical
  have aux_sym_1403 := aux_sym_5355 g M _ lv.1
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  have sub : V ⊆ aux_sym_5808 g := by obtain ⟨T, -, e⟩ := hV.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (aux_sym_1403.ne τ₀ (sub h₀))
  obtain ⟨pr, -, -⟩ := ((aux_sym_5555 _ _ _ _ _ aux_sym_1403).2 c₀).1 V hV ⟨τ₀, h₀, hc⟩
  have h_step_21256 : aux_sym_3558 M V = _ := (aux_sym_6806 _ _ _ _ _ aux_sym_1403).2 V c₀ hV ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, -⟩ := aux_sym_5336 _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 h_step_21256.le
  have mem : ∀ P, (∀ τ ∈ V, aux_sym_9136 M τ c₀ ≠ 0 → aeval (F.aux_sym_138 (aux_sym_9136 M) c₀ τ) P = 0) → P ∈ F.aux_sym_3151 (aux_sym_9136 M) c₀ V :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  clear h_step_21256 a1
  generalize aux_sym_3558 M V = w at j hj
  refine ⟨Fin.cons c₀ j, fun k Q hQ h => by_contra fun h0 => ?_⟩
  have key : ∀ z : Fin w → ℂ, aeval z (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) =
      aeval (Fin.cons 1 z : Fin (w + 1) → ℂ) Q := fun z => by
    rw [comp_aeval_apply]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have aux_sym_7579 := hj (aeval (Fin.cons 1 X : Fin (w + 1) → MvPolynomial (Fin w) ℂ) Q) (mem _ fun τ a b => by
    have e := X.of_mvpoly_lem_378 hQ (aux_sym_9136 M τ c₀)⁻¹ (aux_sym_9136 M τ ∘ (Fin.cons c₀ j : Fin (w + 1) → aux_sym_6119 g M))
    rw [show aeval (aux_sym_9136 M τ ∘ _) Q = 0 from h τ a, mul_zero] at e
    rw [aeval_rename, key, ← e]
    congr 2
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [b]
    · simpa [F.aux_sym_138] using div_eq_inv_mul _ _)
  obtain ⟨x, x0, hx⟩ := X.aux_lem_33268 hQ h0 0
  have e := key (Fin.tail x)
  rw [aux_sym_7579, map_zero, ← x0, Fin.cons_self_tail] at e
  exact hx e.symm

theorem aux_lem_150 (fx : aux_sym_4831) {g M : ℕ} {V : Set (aux_sym_3628 g)} (lv : AuxNs34 g M) (hV : Sub M V) :
    ∃ J : Fin (aux_sym_3558 M V + 1) → aux_sym_6119 g M, ∀ (k : ℕ) (Q : MvPolynomial (Fin (aux_sym_3558 M V + 1)) ℂ), Q.IsHomogeneous k →
      (∀ τ ∈ V, eval (aux_sym_9136 M τ ∘ J) Q = 0) → Q = 0 :=
  aux_lem_23379 fx.fld_917 fx.fld_710 fx.fld_1818 fx.fld_1549 lv hV

end aux_sym_3620.U
