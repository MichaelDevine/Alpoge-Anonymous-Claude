import Proofs.MatrixLinear.WittSubspaceNs130WittSubspaceLe
import Proofs.MatrixLinear.WittSubspaceNs130MatrixLinearMem
import Proofs.WittSubspace.WittSubspaceNs130WittCoeffEq

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

private theorem witt_subspace_eq_of_witt_mvpoly_lem_30 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β S : Type}
    [CommRing S] [Algebra K S] (hn : 0 < n) (den : MvPolynomial α (WittVector p K))
    (x : ArtinGaloisNs1088 p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (coeffDef_64 p K n (β := β) den) =
      (wittMvpolyPolyDef_6 p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [coeffDef_64, map_pow]
  congr 1
  have key : ∀ W : WittVector p (MatrixLinearNs166 K n (α ⊕ β)), ev K (fun _ : α ⊕ β => n) x (W.coeff 0) =
      WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (MatrixLinearNs166 K n (α ⊕ β)))) (fun a => threeSiteGhzOrWittVar p _ K (Sum.inl a))
        den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp only [ev, AlgHom.toRingHom_eq_coe, threeSiteGhzOrWittVar, Function.comp_apply,
      WittVector.constantCoeff_apply, WittVector.map_coeff, WittVector.coeff_mk, hn, ↓reduceDIte,
      RingHom.coe_coe]
    exact aeval_X _ _

theorem witt_subspace_eq_lem_3206 : WittSubspaceNs130 := by
  intro core_arithmetic_eq_lem_14920 abs_eq_lem_1488 generic N n k H len t c hn hc k' hk' p _ α β κ _ _ _ den num ρ u τ γ hden
    hnum hρ hτ h_step_hyp_31068 x hx h_step_hyp_14332
  by_cases h0 : coeffDef_64 p (AlgClosureLoc6 p) n (β := β) den = 0
  · have h := congrArg (ev (AlgClosureLoc6 p) (fun _ : α ⊕ β => n) fun l => x (.inl l)) h0
    rw [witt_subspace_eq_of_witt_mvpoly_lem_30 hn, map_zero] at h
    have hw : wittMvpolyPolyDef_6 p (AlgClosureLoc6 p) ((fun l => x (.inl l)) ∘ Sum.inl) den =
        eval (fun l => x (.inl (.inl l))) den := by
      simp only [wittMvpolyPolyDef_6, coe_eval₂Hom, eval]
      congr 1
    rw [hw] at h
    exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h
  obtain ⟨T, analyticMatrixDef, matrix_linear_le_lem_796, IsPolyCoeffNatDegLePred6, h_mem_hyp_1406⟩ :=
    (core_arithmetic_eq_lem_14920 p (AlgClosureLoc6 p) n).1 α β den num N 1 hn one_pos hden hnum h0
  let D : WittSubspaceNs130.Data2 p α β κ :=
    { n := n, N := N, k := k, H := H, len := len, t := t, c := c, k' := k', den := den,
      num := num, ρ := ρ, u := u, τ := τ, γ := γ, core_arithmetic_le_lem_538 := hn, mvpoly_poly_sum_mem_lem_30 := hc, prop_fld_1734 := hk',
      tot_deg_le_fld_6 := hden, num_le := hnum, tot_deg_le_fld := hρ, prop_fld_636 := hτ, prop_fld_728 := h0, T := T,
      matrix_le_lem_58 := analyticMatrixDef, T_one := by rw [matrix_linear_le_lem_796, mul_one],
      nat_deg_le_lem_14 := fun ω t₀ δ A ht₀ hω hA => by simpa only [mul_one] using IsPolyCoeffNatDegLePred6 ω t₀ δ A ht₀ hω hA,
      prop_fld_1994 := fun b A hb hA hV => by simpa [IsConvexMeasureLePred100, submoduleAbsDef_20] using h_mem_hyp_1406 b A hb hA hV,
      prime_prop_lem_34 := (core_arithmetic_eq_lem_14920 p (AlgClosureLoc6 p) n).2.2.2.1, abs_eq_lem_1488 := abs_eq_lem_1488, generic := generic }
  obtain ⟨𝒞, h𝒞⟩ := D.submodule_prop_lem_8 h_step_hyp_31068
  have h_step_hyp_3924 : ∀ a ≤ D.len, D.MatrixLinearNs1690 𝒞 a := by
    intro a
    induction a with
    | zero => exact fun _ => D.matrix_linear_le_of_submodule_lem_20 𝒞 h𝒞
    | succ a ih => exact fun ha => D.matrix_linear_prop_of_submodule_lem_78 𝒞 h𝒞 ha (ih (Nat.le_of_succ_le ha))
  exact D.coeff_eq_zero_of_submodule_lem 𝒞 h𝒞 (h_step_hyp_3924 _ le_rfl) x hx h_step_hyp_14332

end Arithmetic2.FixedDegree
