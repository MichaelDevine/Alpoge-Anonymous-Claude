import Proofs.MvPolynomial.MvpolyPolyMatrix5
import Proofs.MvPolynomial.MvpolyPolySubmoduleEq8

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.U.AuxNs4361
open aux_sym_9078 MvPolynomial

theorem aux_lem_28792 (aux_sym_5336 : F.AuxNs249) (aux_sym_5555 : F.AuxNs452) (aux_sym_6806 : F.aux_sym_8323) (aux_sym_5355 : auxDef_229) {g M ω R : ℕ} {𝒯} {W : Set (aux_sym_3628 g)} (lv : AuxNs5727 g M 𝒯)
    (hR : aux_sym_6058 R) (hM : M ^ (2 * g) ≤ R) (hω : ω ≤ R) (hW : Sub M W) (hd : mvpolyComplexDef_10 Set.univ M (aux_sym_3558 M W) ω W) :
    complexDef_231 Set.univ M (aux_sym_8248 11 R) W := by
  classical
  have aux_sym_1403 := aux_sym_5355 g M _ lv
  obtain ⟨τ₀, h₀⟩ := hW.2.1
  have sub : W ⊆ aux_sym_5808 g := by obtain ⟨T, -, e⟩ := hW.1; rw [e]; exact Set.sep_subset _ _
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 (aux_sym_1403.ne τ₀ (sub h₀))
  obtain ⟨pr, hz, -⟩ := ((aux_sym_5555 _ _ _ _ _ aux_sym_1403).2 c₀).1 W hW ⟨τ₀, h₀, hc⟩
  have h_step_21256 : aux_sym_3558 M W = _ := (aux_sym_6806 _ _ _ _ _ aux_sym_1403).2 W c₀ hW ⟨τ₀, h₀, hc⟩
  obtain ⟨a1, a2, -⟩ := aux_sym_5336 _ _ pr
  obtain ⟨j, hj⟩ := (a1 _).1 h_step_21256.le
  rw [← h_step_21256] at a2
  have N : Fintype.card (aux_sym_6119 g M) ≤ R := by simpa [two_mul] using hM
  have mem : ∀ P, (∀ τ ∈ W, aux_sym_9136 M τ c₀ ≠ 0 → aeval (F.aux_sym_138 (aux_sym_9136 M) c₀ τ) P = 0) → P ∈ F.aux_sym_3151 (aux_sym_9136 M) c₀ W :=
    fun P h => mem_vanishingIdeal_iff.2 (by rintro _ ⟨τ, a, rfl⟩; exact h τ a.1 a.2)
  generalize F.aux_sym_3151 (aux_sym_9136 M) c₀ W = 𝔭 at pr hz hj mem
  generalize aux_sym_3558 M W = w at j hj a2 hd
  have ev : ∀ P, aeval (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) P = 0 ↔ P ∈ 𝔭 := fun P => by
    rw [← comp_aeval_apply, aeval_X_left_apply]; exact Ideal.Quotient.eq_zero_iff_mem
  refine ⟨{P | AuxNs781 Set.univ (aux_sym_8248 11 R) P ∧ P ∈ 𝔭}, fun P h => h.1, Set.Subset.antisymm (fun τ h => ?_) fun τ h => ?_⟩
  · refine ⟨sub h, ?_⟩
    rintro P ⟨⟨⟨n, -, p1⟩, -⟩, p2⟩
    exact (hz.ge h).2 P p2 n p1
  refine hz.le ⟨h.1, fun f aux_sym_1305 d hf => by_contra fun aux_sym_10730 => ?_⟩
  let e : Fin (w + 2) ≃ Option (Option (Fin w)) := (finSuccEquiv _).trans (finSuccEquiv w).optionCongr
  obtain ⟨n, n1, f', aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := X.mvpoly_card_ne_zero_of_option_lem (k := ℂ) (fun c => Ideal.Quotient.mkₐ ℂ 𝔭 (X c)) (fun o => o.elim c₀ j)
    (Ideal.Quotient.eq.2 (mem _ fun τ _ a => by simp [F.aux_sym_138, a]))
    (fun P a => hj P ((ev _).1 (by rw [aeval_rename]; exact a))) (b := R) (lt_of_lt_of_le (by norm_num) hR)
    (fun a => by
      obtain ⟨n, P, p1, p2, ⟨⟨m, m1, aux_sym_1112⟩, -⟩, aux_sym_2364⟩ := hd fun i => (e i).elim a fun o => o.elim c₀ j
      refine ⟨m, m1.trans ((Nat.cast_le.1 p1).trans hω), rename e P,
        (map_ne_zero_iff _ (rename_injective _ e.injective)).2 p2, aux_sym_1112.rename_isHomogeneous, ?_⟩
      have := (ev _).2 (mem (rename (fun i => (e i).elim a fun o => o.elim c₀ j) P) fun τ a1 _ => by
        have := X.of_mvpoly_lem_378 aux_sym_1112 (aux_sym_9136 M τ c₀)⁻¹ (aux_sym_9136 M τ ∘ fun i => (e i).elim a fun o => o.elim c₀ j)
        rw [show aeval (aux_sym_9136 M τ ∘ _) P = 0 from aux_sym_2364 τ a1, mul_zero] at this
        rw [aeval_rename, ← this]; congr 2; ext i; exact div_eq_inv_mul _ _)
      rw [aeval_rename] at this ⊢
      exact this) (aux_sym_1403.ne τ h.1) hf ((ev f).2 aux_sym_1305) aux_sym_10730
  refine aux_sym_5404 (h.2 f' ⟨⟨⟨n, n1.trans ((?_ : Le 11 R _) hR), aux_sym_8407⟩, fun _ => trivial⟩, (ev f').1 aux_sym_6691⟩)
  have aux_sym_7933 : ∀ i, Le i R R := fun _ => .aux_decl_256 le_rfl
  have aux_sym_9989 : ∀ i, Le i R (Fintype.card (aux_sym_6119 g M)) := fun _ => .aux_decl_256 N
  have l1 : ∀ i, Le (i + 1) R (w + 1) := fun _ => .add (.aux_decl_256 (a2.trans N)) .aux_sym_373
  have aux_sym_1247 : ∀ i, Le (i + 2) R (w + 1 + 1) := fun i => .add (l1 i) .aux_sym_373
  exact ((aux_sym_1247 8).mul (((aux_sym_7933 7).pow (aux_sym_9989 7)).mul ((Le.add (((aux_sym_1247 2).mul ((aux_sym_1247 1).mul .aux_sym_373)).mul ((aux_sym_9989 4).mul (aux_sym_7933 4))) .aux_sym_373).pow
    (l1 6))))

theorem aux_lem_14664 (aux_sym_5336 : F.AuxNs249) (aux_sym_5555 : F.AuxNs452) (aux_sym_6806 : F.aux_sym_8323) (aux_sym_5355 : auxDef_229) : AuxNs4361 := fun _ _ _ _ _ lv hR hM hω hW hd => by
  obtain ⟨𝒢, h1, h2⟩ := aux_lem_28792 aux_sym_5336 aux_sym_5555 aux_sym_6806 aux_sym_5355 lv.1 hR hM hω hW hd
  refine ⟨𝒢, fun P h => ?_, h2⟩
  obtain ⟨⟨n, a, b⟩, c⟩ := h1 P h
  exact ⟨⟨n, aux_sym_10407 hR (Le.mono (j := 11) fun _ => a), b⟩, c⟩

end aux_sym_3620.U.AuxNs4361
