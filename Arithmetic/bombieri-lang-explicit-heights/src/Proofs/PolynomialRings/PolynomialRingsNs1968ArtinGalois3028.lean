module
public import Proofs.PolynomialRings.PolynomialRingsNs1968MvpolyPoly318

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
open MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14

private theorem artin_galois_prop_lem_3028 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  unfold AlgOfSize Exceptional at hx ⊢
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, he⟩

theorem polynomial_rings_prop_of_deriv_lem_10 (above : PolynomialRingsNs848) (closure : IsPolynomialRingsEqPred1436) (sizes : IsPolynomialRingsLePred170)
    (indep : IsPolynomialRingsEqZeroPred2) (IsValIffPred12 : IsPolynomialRingsEqPred1280) (deriv : ArtinGaloisNs2136) (h_step_hyp_60274 : PolynomialRingsNs1262)
    (basis : ArtinGaloisNs2164) (artin_galois_eq_lem_7100 : PolynomialRingsNs162) (h_step_hyp_55570 : Field.PolynomialRingsNs44.PolynomialRingsStruct186) :
    IsArtinGaloisEqPred600 := by
  intro dual lift etale G G' hL witt_subspace_eq_of_mvpoly_poly_lem_350 X g τ _ ω S c hX hτ hS h_eq_hyp_5778
  obtain ⟨h_le_hyp_8720, hT, a, ha⟩ := h_eq_hyp_5778
  have hp : ∀ k, X.y k ∈ X.z.A := by
    rintro (k | i)
    · exact X.mem.1 _
    · exact X.mem.2.2 _
  obtain ⟨K', _, _, x', z', hloc, zmodDef_48, hx', heq, hind, htop⟩ :=
    lift X.K ℚ (Fin X.m ⊕ Fin X.s) (S.γ ⊕ τ) X.z X.y (mvpolyPolyDef_1170 X S a) (mvpolyPolyDef_318 X S a) (Sum.elim c ω) hp
      (closure X g hX) (above X τ ω S c a h_le_hyp_8720 hT ha)
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap X.K K').injective
  have hs : X.s ≤ g := by
    have := hX.card_le
    simp only [Fintype.card_sum, Fintype.card_fin] at this
    omega
  obtain ⟨hU, core_arithmetic_eq_lem_7230⟩ := sizes etale G witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.2.2.2.2.2.1 X g τ ω S c a K' x' z' (by omega) hS h_le_hyp_8720 hT ha
    zmodDef_48 hx' heq
  have coreArithmeticDef_2274 : ∀ b, 3 * b ≤ G b := fun b => by
    have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hL.1.2 b
    nlinarith
  have mvpoly_poly_ideal_exists_lem_42 : ∀ m b, b ≤ G^[m] b := by
    intro m
    induction m with
    | zero => intro b; rfl
    | succ m ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans (by have := coreArithmeticDef_2274 (G^[m] b); omega)
  have hle : G (3 * g) ≤ G' g :=
    calc G (3 * g) ≤ G^[2] g := hL.1.1 (by have := coreArithmeticDef_2274 g; simpa using this)
      _ ≤ G^[97] (G^[2] g) := mvpoly_poly_ideal_exists_lem_42 97 _
      _ = G^[99] g := (Function.iterate_add_apply G 97 2 g).symm
      _ ≤ G' g := hL.2 g
  have h_dvd_hyp_98 : 8 * g ≤ G' g := by have := coreArithmeticDef_2274 (3 * g); omega
  have hb := basis h_step_hyp_55570 indep IsValIffPred12 h_step_hyp_60274 X g (G' g) τ S a K' x' hX hT (fun k => (ha k).1) heq hind htop
    (fun j => artin_galois_prop_lem_3028 hle (hU j)) (fun l => artin_galois_prop_lem_3028 hle (core_arithmetic_eq_lem_7230 l))
  exact artin_galois_eq_lem_7100 dual indep deriv h_step_hyp_60274 X g (G' g) τ ω S c a K' x' z' hX hτ hS h_dvd_hyp_98 hT ha hloc zmodDef_48 hx' heq hind htop
    (fun l => artin_galois_prop_lem_3028 hle (core_arithmetic_eq_lem_7230 l)) hb

end Arithmetic2.Variants.PolynomialRingsNs966.PolynomialRingsNs1968
