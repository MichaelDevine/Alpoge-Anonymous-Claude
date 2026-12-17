import Proofs.MvPolynomial.MvpolySubmoduleAlgHomLe2
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomEq2
import Proofs.WittVector.WittMvpolySubmodule32

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

private theorem coeff_of_witt_mvpoly_lem_7 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β S : Type}
    [CommRing S] [Algebra K S] (hn : 0 < n) (den : MvPolynomial α (WittVector p K))
    (x : aux_sym_3628 p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (aux_sym_5221 p K n (β := β) den) =
      (wittMvpolyRingHomDef p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [aux_sym_5221, map_pow]
  congr 1
  have key : ∀ W : WittVector p (AuxNs536 K n (α ⊕ β)), ev K (fun _ : α ⊕ β => n) x (W.coeff 0) =
      WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (AuxNs536 K n (α ⊕ β)))) (fun a => aux_sym_3790 p _ K (Sum.inl a))
        den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp only [ev, AlgHom.toRingHom_eq_coe, aux_sym_3790, Function.comp_apply,
      WittVector.constantCoeff_apply, WittVector.map_coeff, WittVector.coeff_mk, hn, ↓reduceDIte,
      RingHom.coe_coe]
    exact aeval_X _ _

theorem aux_lem_29966 : AuxNs793 := by
  intro aux_sym_6476 aux_sym_10562 aux_sym_7162 N n k H len t c hn hc k' hk' p _ α β κ _ _ _ den num ρ u τ γ hden
    hnum hρ hτ h_step_27413 x hx h_step_12634
  by_cases h0 : aux_sym_5221 p (aux_sym_7932 p) n (β := β) den = 0
  · have h := congrArg (ev (aux_sym_7932 p) (fun _ : α ⊕ β => n) fun l => x (.inl l)) h0
    rw [coeff_of_witt_mvpoly_lem_7 hn, map_zero] at h
    have hw : wittMvpolyRingHomDef p (aux_sym_7932 p) ((fun l => x (.inl l)) ∘ Sum.inl) den =
        eval (fun l => x (.inl (.inl l))) den := by
      simp only [wittMvpolyRingHomDef, coe_eval₂Hom, eval]
      congr 1
    rw [hw] at h
    exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h
  obtain ⟨T, aux_sym_3375, aux_sym_3753, aux_sym_8921, h_step_17180⟩ :=
    (aux_sym_6476 p (aux_sym_7932 p) n).1 α β den num N 1 hn one_pos hden hnum h0
  let D : AuxNs793.AuxStruct29 p α β κ :=
    { n := n, N := N, k := k, H := H, len := len, t := t, c := c, k' := k', den := den,
      num := num, ρ := ρ, u := u, τ := τ, γ := γ, aux_sym_974 := hn, aux_sym_7896 := hc, fld_2196 := hk',
      mvpoly_fld_7 := hden, num_le := hnum, fld_1432 := hρ, fld_854 := hτ, fld_988 := h0, T := T,
      aux_sym_2474 := aux_sym_3375, T_one := by rw [aux_sym_3753, mul_one],
      aux_sym_1176 := fun ω t₀ δ A ht₀ hω hA => by simpa only [mul_one] using aux_sym_8921 ω t₀ δ A ht₀ hω hA,
      fld_2498 := fun b A hb hA hV => by simpa [aux_sym_8070, aux_sym_8787] using h_step_17180 b A hb hA hV,
      aux_sym_6574 := (aux_sym_6476 p (aux_sym_7932 p) n).2.2.2.1, aux_sym_10562 := aux_sym_10562, aux_sym_7162 := aux_sym_7162 }
  obtain ⟨𝒞, h𝒞⟩ := D.submodule_exists_lem h_step_27413
  have h_step_3455 : ∀ a ≤ D.len, D.AuxNs4199 𝒞 a := by
    intro a
    induction a with
    | zero => exact fun _ => D.of_submodule_lem_7 𝒞 h𝒞
    | succ a ih => exact fun ha => D.of_submodule_lem_32 𝒞 h𝒞 ha (ih (Nat.le_of_succ_le ha))
  exact D.coeff_eval_eq_zero_of_submodule_lem 𝒞 h𝒞 (h_step_3455 _ le_rfl) x hx h_step_12634

end aux_sym_5167.AuxNs1036
