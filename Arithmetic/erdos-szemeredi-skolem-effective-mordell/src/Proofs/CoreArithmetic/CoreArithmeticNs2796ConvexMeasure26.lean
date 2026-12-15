import Proofs.ArtinGalois.CoreArithmeticNs3620CoreArithmetic394
import Proofs.CoreArithmetic.CoreArithmeticNs1650MatrixDetNe
import Proofs.CoreArithmetic.CoreArithmeticNs2796CoreArithmeticMem
import Proofs.SchemesCurves.SchemesCurvesNs450SchemesCurvesMem
import Proofs.CoreArithmetic.CoreArithmeticNs2796SchemesCurvesEq

open ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module
noncomputable section
namespace CoreArithmeticNs1650.CoreArithmeticNs2796

variable {K M L : AlgClosureLoc10} [NumberField K] [NumberField M] [NumberField L] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ}
  {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : PolynomialRingsStruct384 (Fin g) →+ SchemesCurvesNs36.CoreArithmeticNs1034 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 (Fin g)}

theorem CoreArithmeticNs1252.convexMeasureDef_26 (z : CoreArithmeticNs1252 X π W φ l) (le : K ≤ L) (f : ∀ γ : CoreArithmeticNs92 L, SchemesCurvesNs922 ε π φ (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ)) :
    ∃ Y : Ab L e ε n, Y.Ω = W ∧ (∀ γ (a a' : PolynomialRingsStruct384 n),
      (∀ i, ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ • π (φ i a) = π (φ i a')) → Y.Φ γ a = a') ∧
      ∀ m, SchemesCurvesNs752 (fun (γ : CoreArithmeticNs92 K) (P : SchemesCurvesNs36.CoreArithmeticNs1034 A) => γ • P) m → SchemesCurvesNs752 (fun γ => Y.Φ γ) m := by
  classical
  obtain ⟨c, θ, finrankDef_12, law⟩ := z.schemes_curves_eq_lem_2
  let w : CoreArithmeticNs92 L →* AddMonoid.End (SchemesCurvesNs36.CoreArithmeticNs1034 A) :=
    (DistribMulAction.toAddMonoidEnd (CoreArithmeticNs92 K) (SchemesCurvesNs36.CoreArithmeticNs1034 A)).comp (ArtinGaloisNs790.tensor_liouville_le_lem_2 le)
  let ρ : ι → PolynomialRingsStruct384 n →+ SchemesCurvesNs36.CoreArithmeticNs1034 A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, MatrixLinearNs996, hN⟩ := CoreArithmeticNs2794.core_arithmetic_ne_zero_lem_692 a
    obtain ⟨U, -, u⟩ := law _ (f γ) N MatrixLinearNs996
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n := z.low
  have up : ∀ a ∈ PolynomialRingsNs410.MatrixLinearNs2444 n, ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := core_arithmetic_eq_lem_12698 w ρ (PolynomialRingsNs410.MatrixLinearNs2444 n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, val_iff_lem_160⟩ := SchemesCurvesNs286.T.PolynomialRingsNs1188.poly_tot_deg_mem_of_mvpoly_lem (r := 2) l z.iso.ne
  have fx : ∀ γ : CoreArithmeticNs92 L, (∀ (j : ℕ) (P : SchemesCurvesNs36.CoreArithmeticNs1034 A), 2 ^ j • P = 0 → ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ • P = P) →
      ∀ j, core_arithmetic_prop_lem_394 Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (core_arithmetic_eq_zero_of_coprime_lem_2 (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := val_iff_lem_160
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have IsIntegralExistsPred : MatrixLinearOneNs2 ε θ Φ := by
    refine core_arithmetic_prop_lem_2664 finrankDef_12 ⟨fun γ N MatrixLinearNs996 => ?_, fun N MatrixLinearNs996 => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N MatrixLinearNs996
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : MatrixLinearNs1568 n N × ι => CoreArithmeticNs1650.SchemesCurvesNs450.schemes_curves_mem_lem_188 (ρ x.2 (polynomialRingsDef_1072 x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := PolynomialRingsNs410.PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_412 MatrixLinearNs996 hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.abs_lt_lem_418.polynomial_rings_eq_zero_of_inj_lem_4.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, IsIntegralExistsPred, finrankDef_12⟩, rfl, hΦ, fun m u p _ i γ lt fr N y nd hy => ?_⟩
  have pp : p.Prime := Fact.out
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : PolynomialRingsStruct384 n ⧸ PolynomialRingsNs410.MatrixLinearNs2444 n) = x • (p ^ s • a : PolynomialRingsStruct384 n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u p i (ArtinGaloisNs790.tensor_liouville_le_lem_2 le γ) lt fr (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end CoreArithmeticNs1650.CoreArithmeticNs2796

end
