import Proofs.MatrixLinear.MatrixLinearNs2160ArtinGaloisNs1316
import Proofs.CombinatoricsGraph.PolynomialRingsNs6MatrixLinearNs98
set_option autoImplicit false

namespace MatrixLinearNs2160.PolynomialRingsNs6
open MvPolynomial Filter ArtinGaloisNs3042 PolynomialRingsNs

theorem matrix_linear_eq_lem_14106 (σ : CoreArithmeticNs3364) {M δ e : ℕ} (two : 2 ≤ δ) (n : σ.I → ℕ) (hn : Tendsto n σ.U atTop) (A : ∀ i, MvpolyPolyStruct48 ArtinGaloisStruct462 M δ e (n i)) :
    Nonempty (ArtinGaloisNs2300 σ) := by
  obtain ⟨δ, κ, f, F, J, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, artin_galois_le_lem_2288, b, c⟩ := CombinatoricsGraphNs32.matrix_linear_eq_lem_14106 (Q := σ.Q)
    ⟨σ.U, Germ.coeRingHom (σ.U : Filter σ.I), σ.rep, σ.artin_galois_eventually_lem_144, fun _ _ => Germ.coe_eq⟩ two n hn A
  refine ⟨⟨⟨M, δ, a1, f, a2, F, a3, J, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, fun x h => a7 x fun P p => h p⟩, κ, core_arithmetic_le_lem_6554, artin_galois_le_lem_2288, fun x h => ⟨1, ?_⟩, fun G e h g => ?_⟩⟩
  · rw [one_smul]
    obtain ⟨p, q, r, s⟩ := b x ⟨h.1, fun P p => h.2.1 p, h.2.2.1, h.2.2.2⟩
    exact ⟨p, fun P a => q P a, r, s⟩
  · obtain ⟨x, ⟨p, q, r, s⟩, t⟩ := c G e h g
    exact ⟨x, ⟨p, fun P a => q P a, r, s⟩, t⟩

theorem zmodZmodDef : IsArtinGaloisExistsPred504 := fun h => by
  obtain ⟨N, δ, d, two, h⟩ : ∃ N δ d, 2 ≤ δ ∧ ∀ n : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : PolynomialRingsNs2312.PolynomialRingsNs582 K N δ),
      Module.finrank ℚ K = d ∧ (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) | f.CoreArithmeticNs228 x.rep}.encard := by
    by_contra! c
    refine h fun N δ d two => ?_
    choose B hB using fun d => c N δ d two
    exact ⟨(Finset.range (d + 1)).sup B, fun K _ _ f l => (hB _ K _ inferInstance f rfl).trans
      (Nat.cast_le.2 (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))))⟩
  obtain ⟨M, hM⟩ := coreArithmeticDef_1732 (k := ArtinGaloisStruct462) N d
  exact ⟨⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩,
    matrix_linear_eq_lem_14106 _ (e := d + 1) two id Nat.hyperfilter_le_atTop fun n => Classical.choice (by
      obtain ⟨K, _, _, f, a, b⟩ := h n
      exact hM δ n K f.F f.hom f.matrix_linear_eq_zero_lem_812 a b)⟩

end MatrixLinearNs2160.PolynomialRingsNs6
