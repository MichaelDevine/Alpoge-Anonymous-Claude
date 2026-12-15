import Proofs.SchemesCurves.Log2OffBoundary
import Proofs.ArtinGalois.PolynomialRingsNs622ArtinGaloisEq

noncomputable section

open MvPolynomial Arithmetic2.V.SchemeSetting Arithmetic2.WittSubspaceNs904 Arithmetic2.WittSubspaceNs904.PolynomialRingsNs622

namespace Arithmetic2.Hyperbolic.Log2

variable {k K : Type} [Field k] [Field K] [Algebra k K] {s d : ℕ}

def mvpolyPolyDef_1194 (Y : ArtinGaloisNs80 k K) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k) (hg : ∀ l, (g l).IsHomogeneous d)
    (h : ∃ l, aeval Y.x (g l) ≠ 0) : PolynomialRingsNs1372 Y :=
  ⟨1, s, fun _ => g, fun _ => d, 1, fun _ => 0, one_pos, fun _ => hg, fun _ => h⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_374 (Y : ArtinGaloisNs80 k K) (g : Fin s → MvPolynomial (Fin (Y.M + 1)) k)
    (hg : ∀ l, (g l).IsHomogeneous d) (h : ∃ l, aeval Y.x (g l) ≠ 0) (O : ValuationSubring K) {p m : ℕ}
    {ω : PluriForm k K p m} (hω : IsLogOn g d Y.x O ω) : (mvpolyPolyDef_1194 Y g hg h).LinearRecurrenceNs O ω := by
  obtain ⟨t, c, z, hc, hz, hsum⟩ := hω
  by_cases hoff : OffBoundary g d Y.x O
  · refine ⟨t, c, z, fun _ _ _ => none, fun a e i => (hz a e i).2 hoff, fun a => ?_, hsum⟩
    simpa [mvpolyPolyDef_1194] using hc a
  · simp only [OffBoundary, not_forall, not_exists, not_le] at hoff
    obtain ⟨b, -, hb, hlt⟩ := hoff
    obtain ⟨l₀, -⟩ := id h
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (aeval Y.x (g l)))
      ⟨l₀, Finset.mem_univ _⟩
    refine ⟨t, c, z, fun _ _ _ => some (0 : Fin 1), fun a e i => Or.inr ⟨rfl, aeval Y.x (g l) / Y.x b ^ d,
      ⟨b, l, hb, rfl, fun l' => hl l' (Finset.mem_univ _)⟩, hlt l⟩, fun a => ?_, hsum⟩
    simpa [mvpolyPolyDef_1194] using hc a

theorem polynomial_rings_eq_lem_2174 (hFI : MvpolyPolyStruct278) : LangVojtaGenerated := by
  intro k K _ _ _ _ Y n s d g hn hk hg h ⟨matrix_linear_mem_lem_1702, m, ω, hind, hreg⟩
  obtain ⟨G, e, hG, h_ne_zero_hyp_1812, hfin⟩ := mvpoly_poly_exists_lem_20 hFI hk Y (mvpolyPolyDef_1194 Y g hg h) hn matrix_linear_mem_lem_1702 ω hind
    fun i O hO => polynomial_rings_prop_of_mvpoly_poly_lem_374 Y g hg h O (hreg i O hO)
  refine ⟨G * X 0, e + 1, hG.mul (isHomogeneous_X _ _), by simpa [Y.x_zero] using h_ne_zero_hyp_1812, fun F _ _ T hF => ?_⟩
  let φ : Projectivization F (Fin (Y.M + 1) → F) → Fin (Y.M + 1) → F := fun x j => (x.rep 0)⁻¹ * x.rep j
  have coeff_ne_zero_of_val_lem : ∀ x : Projectivization F (Fin (Y.M + 1) → F), aeval x.rep (G * X 0) ≠ 0 →
      x.rep 0 ≠ 0 ∧ aeval x.rep G ≠ 0 := by
    intro x hx
    rw [map_mul, aeval_X] at hx
    exact ⟨right_ne_zero_of_mul hx, left_ne_zero_of_mul hx⟩
  refine Set.Finite.of_finite_image (f := φ) ((hfin F T hF).subset ?_) ?_
  · rintro _ ⟨x, ⟨hx, h_step_hyp_56972, h_step_hyp_16180⟩, rfl⟩
    obtain ⟨h0, h_ne_zero_hyp_1506⟩ := coeff_ne_zero_of_val_lem x h_step_hyp_56972
    refine ⟨inv_mul_cancel₀ h0, artin_galois_eq_lem_3014 Y hx (inv_ne_zero h0), ?_, fun O hO j b hb hy => Or.inl ?_⟩
    · change aeval (fun i => (x.rep 0)⁻¹ * x.rep i) G ≠ 0
      rw [ArtinGaloisNs140.matrix_linear_eq_of_mvpoly_poly_lem_186 hG]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) h_ne_zero_hyp_1506
    · obtain ⟨l, hl⟩ := h_step_hyp_16180 O hO b (right_ne_zero_of_mul hb) fun i => by
        have := hy i
        simp only [φ] at this
        rwa [mul_div_mul_left _ _ (inv_ne_zero h0)] at this
      refine ⟨l, ?_⟩
      change 1 ≤ O.valuation (aeval (fun i => (x.rep 0)⁻¹ * x.rep i) (g l) / ((x.rep 0)⁻¹ * x.rep b) ^ d)
      rwa [ArtinGaloisNs140.matrix_linear_eq_of_mvpoly_poly_lem_186 (hg l), mul_pow,
        mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero h0))]
  · rintro x ⟨-, h_step_hyp_56972, -⟩ x' ⟨-, h_step_hyp_36622, -⟩ hxx'
    have h0 := (coeff_ne_zero_of_val_lem x h_step_hyp_56972).1
    rw [← Projectivization.mk_rep x, ← Projectivization.mk_rep x', Projectivization.mk_eq_mk_iff']
    refine ⟨x.rep 0 * (x'.rep 0)⁻¹, funext fun i => ?_⟩
    have hi := congrFun hxx' i
    simp only [φ] at hi
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, ← hi, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]

end Arithmetic2.Hyperbolic.Log2
