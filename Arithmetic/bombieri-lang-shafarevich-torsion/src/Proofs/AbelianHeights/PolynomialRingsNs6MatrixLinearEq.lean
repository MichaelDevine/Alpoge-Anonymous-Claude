import Proofs.ArtinGalois.AbelianHeightsNs384ComplexAnalytic
import Proofs.PolynomialRings.PolynomialRingsNs6MvpolyPolyStruct48
import Proofs.AbelianHeights.PolynomialRingsNs6WittSubspaceLe
set_option autoImplicit false

namespace AbelianHeightsNs384.PolynomialRingsNs6
open MatrixLinearNs2160.PolynomialRingsNs6
open MvPolynomial Filter ArtinGaloisNs3042 PolynomialRingsNs

theorem matrix_linear_eq_lem_14106 (σ : CoreArithmeticNs3364) {M δ e : ℕ} (two : 2 ≤ δ) (n : σ.I → ℕ) (hn : Tendsto n σ.U atTop) (A : ∀ i, MvpolyPolyStruct48 (M := M) affineHeight δ e (n i)) :
    Nonempty (ArtinGaloisNs2300 σ) := by
  obtain ⟨δ, κ, f, F, J, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, artin_galois_le_lem_2288, b, c⟩ := mvpoly_poly_eventually_of_tendsto_lem (Q := σ.Q)
    ⟨σ.U, Germ.coeRingHom (σ.U : Filter σ.I), σ.rep, σ.artin_galois_eventually_lem_144, fun _ _ => Germ.coe_eq⟩ two n hn witt_subspace_le_lem_930 A
  refine ⟨⟨⟨M, δ, a1, f, a2, F, a3, J, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, fun x h => a7 x fun P p => h p⟩, κ, core_arithmetic_le_lem_6554, artin_galois_le_lem_2288, fun x h => ⟨1, ?_⟩, fun G e h g => ?_⟩⟩
  · rw [one_smul]
    obtain ⟨p, q, r, s⟩ := b x ⟨h.1, fun P p => h.2.1 p, h.2.2.1, h.2.2.2⟩
    exact ⟨p, fun P a => q P a, r, s⟩
  · obtain ⟨x, ⟨p, q, r, s⟩, t⟩ := c G e h g
    exact ⟨x, ⟨p, fun P a => q P a, r, s⟩, t⟩

theorem zmodZmodDef : IsArtinGaloisExistsPred504 := fun h => by
  obtain ⟨N, δ, d, two, h⟩ : ∃ N δ d, 2 ≤ δ ∧ ∀ n : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : PolynomialRingsNs2312.PolynomialRingsNs582 K N δ),
      Module.finrank ℚ K = d ∧ (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) |
        CoreArithmeticNs3798 Height.logHeight (MatrixLinearNs98 f.F) δ (1 * (n + 1)) x.rep}.encard := by
    by_contra! c
    refine h fun N δ d two => ?_
    choose B hB using fun d => c N δ d two
    refine ⟨(Finset.range (d + 1)).sup B + 1 + 1, fun K _ _ f l => ?_⟩
    have q : B (Module.finrank ℚ K) ≤ _ := Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))
    generalize (Finset.range (d + 1)).sup B = b at q
    refine (Set.encard_le_encard fun x hx => ?_).trans ((hB _ K _ inferInstance f rfl).trans (Nat.cast_le.2 (by omega)))
    replace hx : ((b + 1 + 1 : ℕ) : ℝ) * f.abelianHeightsDef_12 x.rep ≤ 1 := hx
    obtain ⟨C, hC⟩ := matrix_linear_eq_of_ideal_lem two f x.rep
    refine CoreArithmeticNs3798.mono Height.logHeight_nonneg (l := b + 1) (by omega) ⟨((b + 1 : ℕ) + 1) * C, fun n =>
      (mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans ?_⟩
    rw [mul_add, ← mul_assoc, ← Nat.cast_succ]
    exact add_le_add (mul_le_of_le_one_left (by positivity) hx) le_rfl
  obtain ⟨M, hM⟩ := coreArithmeticDef_1732 (k := ArtinGaloisStruct462) N d
  exact ⟨⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩,
    matrix_linear_eq_lem_14106 _ (e := d + 1) two id Nat.hyperfilter_le_atTop fun n => Classical.choice (by
      obtain ⟨K, _, _, f, a, b⟩ := h n
      refine hM δ n K f.F f.hom f.matrix_linear_eq_zero_lem_812 a _ _ Height.logHeight_nonneg (fun e L hL => ?_) b
      choose P PolynomialRingsNs244 BinaryPolynomial using hL
      refine (complexAnalyticDef P PolynomialRingsNs244).imp fun C hC x => ?_
      rw [show L (MatrixLinearNs2160.PolynomialRingsNs6.sum_iff_lem_44 fun s j => e s (x j)) = _ from funext fun t => (BinaryPolynomial t _).symm]
      refine (hC _).trans (add_le_add (mul_le_mul_of_nonneg_left ((abs_sum_le_lem_146 _ _).trans_eq ?_) (Nat.cast_nonneg _)) le_rfl)
      rw [Finset.sum_congr rfl fun s _ => log_height_finrank_exists_lem_2 (e s) x, Finset.sum_const, Finset.card_fin, ← a, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')])⟩

end AbelianHeightsNs384.PolynomialRingsNs6
