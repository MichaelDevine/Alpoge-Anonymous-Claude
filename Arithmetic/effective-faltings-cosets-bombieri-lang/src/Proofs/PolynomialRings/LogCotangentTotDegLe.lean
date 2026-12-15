module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot
public import Proofs.CoreArithmetic.LogCotangentMvpolyPolyEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.PolynomialRings.LogCotangentMvpolyPoly792
public import Proofs.PolynomialRings.PolynomialRingsNs1838PolynomialRingsEq
public import Proofs.PolynomialRings.PolynomialRingsNs1838PolynomialRingsExists

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PolynomialRingsNs1838
open Polynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs832 CoreArithmeticNs2500

theorem tot_deg_le_of_mvpoly_poly_lem_46 {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have mvpoly_poly_tot_deg_le_lem_206 : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans
        (Finset.sum_mul _ _ _).symm.le)
  have := MvPolynomial.le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, MvPolynomial.totalDegree_C, zero_add]
  exact mvpoly_poly_tot_deg_le_lem_206.trans (Nat.mul_le_mul_right D this)

theorem tot_deg_le_lem_90 {S : MatrixLinearNs708} {g : ℕ} {θ : S.k} (h : S.PolynomialRingsNs1340 g θ) (j : Fin S.G.n)
    (l : Fin (S.r + 1)) : (S.G.law j l).totalDegree ≤ g := by
  obtain ⟨_, -, h_step_hyp_28838⟩ := h
  obtain ⟨q, hq, h_step_hyp_20832⟩ := h_step_hyp_28838 j l
  rw [← h_step_hyp_20832]
  refine (tot_deg_le_of_mvpoly_poly_lem_46 (D := 1) _ (fun o => ?_) q).trans (by simpa using hq.1)
  cases o with
  | none => simp
  | some i => simp

theorem polynomial_rings_le_lem_1560 {S : MatrixLinearNs708} {g : ℕ} {θ : S.k} (h : S.PolynomialRingsNs1340 g θ) : S.r + 1 ≤ g := by
  obtain ⟨_, ⟨-, -, -, hr, -⟩, -⟩ := h
  exact hr

theorem polynomial_rings_le_lem_630 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {g : ℕ} (hg : 2 ≤ g) : G (5 * (g + 2) ^ 2) ≤ G' g := by
  have h1 : 5 * (g + 2) ^ 2 ≤ G g := by
    have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hx : 5 ≤ (g + 2) ^ 2 := by nlinarith
    have h5 : 5 * (g + 2) ^ 2 ≤ (g + 2) ^ 4 :=
      calc 5 * (g + 2) ^ 2 ≤ (g + 2) ^ 2 * (g + 2) ^ 2 := Nat.mul_le_mul_right _ hx
        _ = (g + 2) ^ 4 := by ring
    exact h5.trans (h4.trans (matrix_eq_zero_lem_168.1.2 g))
  have h2 : G (5 * (g + 2) ^ 2) ≤ G^[2] g := matrix_eq_zero_lem_168.1.1 h1
  have h3 : G^[2] g ≤ G^[G^[99] g] g := matrix_eq_zero_lem_168.1.core_arithmetic_le_lem_2330 (by have := matrix_eq_zero_lem_168.1.artin_galois_le_lem_3310 99 g; omega) le_rfl
  exact h2.trans (h3.trans (matrix_eq_zero_lem_168.2 g))

end PolynomialRingsNs1838

open Polynomial Arithmetic2.V.EffectiveForm PolynomialRingsNs832 CoreArithmeticNs2500 PolynomialRingsNs1838 in
theorem polynomial_rings_eq_lem_6380 : PolynomialRingsNs1838 := by
  intro IsPolyCoeffNatDegLePred6 _ hCE h_eq_hyp_8782 G G' matrix_eq_zero_lem_168 h_step_hyp_15192 S g θ hab O hO q σ hq h_step_hyp_23992 hσ
  obtain ⟨hsize, hΛ, K₀, _, _, _, _, Z, -, -, -, -, IsConvexMeasureExistsPred82⟩ := hab
  obtain ⟨H, H₁, hH, hH₁, h_iff_hyp_86⟩ := h_eq_hyp_8782 S O hO
  obtain ⟨law, c, h_step_hyp_10824, hc⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_826 S O hO H H₁ hH h_iff_hyp_86
  have := val_prop_lem_2 O
  have h_mem_hyp_918 : ∀ a, a ∈ O → σ a ∈ O := fun a => (hσ.1 a).1
  have h_val_hyp : ∀ a, O.valuation a = 1 → O.valuation (σ a) = 1 := fun a ha => by
    have h_mem_hyp_1278 : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have h2 : O.valuation (a ^ q) = 1 := by rw [map_pow, ha, one_pow]
    refine le_antisymm ((O.valuation_le_one_iff _).2 (h_mem_hyp_918 a h_mem_hyp_1278)) (not_lt.1 fun hlt => ?_)
    have h3 : O.valuation (-(σ a - a ^ q)) < 1 := by rw [Valuation.map_neg]; exact hσ.2 a h_mem_hyp_1278
    have := Valuation.map_add_lt O.valuation hlt h3
    rw [show σ a + -(σ a - a ^ q) = a ^ q by ring, h2] at this
    exact lt_irrefl _ this
  have h_step_hyp_47216 : ∀ d, O.valuation d < 1 → O.valuation (σ d) < 1 := fun d hd => by
    have h_step_hyp_58820 : d ∈ O := (O.valuation_le_one_iff d).1 hd.le
    have h2 : O.valuation (d ^ q) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hd (by omega)
    have := Valuation.map_add_lt O.valuation (hσ.2 d h_step_hyp_58820) h2
    rwa [sub_add_cancel] at this
  have h_step_hyp_26672 : ∀ a, a ∈ O → reduce O (σ a) = reduce O a ^ q := fun a ha => by
    rw [← val_iff_lem_296 O ha, core_arithmetic_iff_lem_520 O (h_mem_hyp_918 a ha) (pow_mem ha q)]
    exact hσ.2 a ha
  have h_eq_hyp_8170 : ∀ y, S.CoreArithmeticNs148 O y → S.CoreArithmeticNs148 O fun l => σ (y l) := fun y hy =>
    ⟨fun l => h_mem_hyp_918 _ (hy.1 l), hy.2.choose, hy.2.choose_spec.1, h_val_hyp _ hy.2.choose_spec.2⟩
  have h_mem_hyp_1098 : ∀ p ∈ H, S.arithmeticAction σ p ∈ H := fun p hp => by
    obtain ⟨y, hy, hyp⟩ := (hH p).1 hp
    exact (hH _).2 ⟨_, S.G.polynomial_rings_eq_lem_3870 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy, h_eq_hyp_8170 y hyp⟩
  have h_mem_hyp_2070 : ∀ p ∈ H₁, S.arithmeticAction σ p ∈ H₁ := fun p hp => by
    obtain ⟨x, y, hx, hy, hxp, hxy⟩ := (hH₁ p).1 hp
    refine (hH₁ _).2 ⟨_, fun l => σ (y l), S.G.polynomial_rings_eq_lem_3870 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hx, ?_, h_eq_hyp_8170 x hxp,
      fun l => ?_⟩
    · have := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy
      rwa [map_zero] at this
    · change O.valuation (σ (x l) - σ (y l)) < 1
      rw [← map_sub]
      exact h_step_hyp_47216 _ (hxy l)
  let h_step_hyp_26572 : H →+ H := ((S.arithmeticAction σ).toAddMonoidHom.comp H.subtype).codRestrict H fun p => h_mem_hyp_1098 p p.2
  have hle : H₁.addSubgroupOf H ≤ (H₁.addSubgroupOf H).comap h_step_hyp_26572 := fun p hp => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact h_mem_hyp_2070 _ hp
  let π : Module.End ℤ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.map _ _ h_step_hyp_26572 hle).toIntLinearMap
  have hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q := by
    intro v x core_arithmetic_eq_lem_15176
    obtain ⟨p, rfl, y, hy, hyp, rfl⟩ := (hc v x).1 core_arithmetic_eq_lem_15176
    refine (hc _ _).2 ⟨h_step_hyp_26572 p, rfl, fun l => σ (y l), S.G.polynomial_rings_eq_lem_3870 S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy,
      h_eq_hyp_8170 y hyp, ?_⟩
    funext l
    exact (h_step_hyp_26672 (y l) (hyp.1 l)).symm
  have hint : ∀ p, p ∈ H := fun p => (hH p).2 (polynomial_rings_prop_lem_300 S hΛ O p)
  have h_eq_hyp_6330 := polynomial_rings_prop_lem_654 S hCE IsConvexMeasureExistsPred82
  let φ : S.G.CoreArithmeticNs62 S.E →+ H ⧸ H₁.addSubgroupOf H :=
    (QuotientAddGroup.mk' _).comp ((AddMonoidHom.id _).codRestrict H hint)
  have hφ : ∀ p, φ (S.arithmeticAction σ p) = π (φ p) := fun _ => rfl
  let W : AddSubgroup (H ⧸ H₁.addSubgroupOf H) := (AddCommGroup.torsion (S.G.CoreArithmeticNs62 S.E)).map φ
  have h_step_hyp_818 : ∀ v, v ∈ W ↔ ∃ u, IsOfFinAddOrder u ∧ φ u = v := fun v => by
    simp [W, AddSubgroup.mem_map, AddCommGroup.mem_torsion]
  have h_step_hyp_46994 : ∀ m : ℕ, m ≠ 0 → ∀ w ∈ W, ∃ w' ∈ W, m • w' = w := by
    intro m hm w hw
    obtain ⟨u, hu, rfl⟩ := (h_step_hyp_818 w).1 hw
    obtain ⟨t, -, hmt⟩ := h_eq_hyp_6330 m hm u (AddSubgroup.mem_top u)
    have h_ne_hyp_304 : IsOfFinAddOrder t := by
      obtain ⟨N, hN, h_le_hyp_1094⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N * m, Nat.mul_pos hN (Nat.pos_of_ne_zero hm), ?_⟩
      rw [mul_nsmul', hmt, h_le_hyp_1094]
    exact ⟨φ t, (h_step_hyp_818 _).2 ⟨t, h_ne_hyp_304, rfl⟩, by rw [← map_nsmul, hmt]⟩
  have h_step_hyp_21306 : ∀ w ∈ W, π w ∈ W := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (h_step_hyp_818 w).1 hw
    obtain ⟨N, hN, h_le_hyp_1094⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (h_step_hyp_818 _).2 ⟨S.arithmeticAction σ u, (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, ?_⟩, hφ u⟩
    rw [← map_nsmul, h_le_hyp_1094, map_zero]
  let s : Module.End ℤ W :=
    ((π.toAddMonoidHom.comp W.subtype).codRestrict W fun w => h_step_hyp_21306 w w.2).toIntLinearMap
  have h_step_hyp_44034 : MatrixLinearNs18 (⊤ : AddSubgroup W) := fun m hm w _ => by
    obtain ⟨w', hw', h⟩ := h_step_hyp_46994 m hm w w.2
    exact ⟨⟨w', hw'⟩, AddSubgroup.mem_top _, Subtype.ext h⟩
  have h_step_hyp_49832 : ∀ w : W, IsOfFinAddOrder w := fun w => by
    obtain ⟨u, hu, hw⟩ := (h_step_hyp_818 w).1 w.2
    obtain ⟨N, hN, h_le_hyp_1094⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, Subtype.ext ?_⟩
    rw [AddSubgroup.coe_nsmul, ← hw, ← map_nsmul, h_le_hyp_1094, map_zero, AddSubgroup.coe_zero]
  obtain ⟨C, hC⟩ := ncard_abs_ne_zero_lem_4 c IsPolyCoeffNatDegLePred6 W h_step_hyp_46994
  have hg : 2 ≤ g := hq.trans h_step_hyp_23992
  have hL : abelianHeightsDef_752 law ≤ g :=
    Finset.sup_le fun p _ => (h_step_hyp_10824 p.1 p.2).trans (tot_deg_le_lem_90 hsize _ _)
  have hr := polynomial_rings_le_lem_1560 hsize
  have hgg : g ≤ 5 * (g + 2) ^ 2 := by nlinarith
  have matrix_linear_eq_lem_5150 : 4 * (abelianHeightsDef_752 law + 2) * (S.r + 1) ≤ 5 * (g + 2) ^ 2 := by
    have h1 : 4 * (abelianHeightsDef_752 law + 2) * (S.r + 1) ≤ 4 * (g + 2) * g :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
    exact h1.trans (by nlinarith)
  obtain ⟨Φ, hΦ, hΦs, h_cont_hyp_218⟩ := h_step_hyp_15192 (5 * (g + 2) ^ 2) (IsLocalRing.ResidueField O) S.r S.G.n law _ c q π hq
    (by nlinarith) (fun j l => (h_step_hyp_10824 j l).trans ((tot_deg_le_lem_90 hsize j l).trans hgg)) hπ W s W.subtype
    (fun _ => rfl) h_step_hyp_44034 h_step_hyp_49832 (fun m hm => (hC m hm).1)
    ⟨C, fun m hm => (hC m hm).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm) matrix_linear_eq_lem_5150))⟩
  have hb := polynomial_rings_le_lem_630 matrix_eq_zero_lem_168 hg
  refine ⟨Φ, hΦ, ⟨hΦs.1.trans hb, fun i => (hΦs.2 i).trans hb⟩, fun u hu => ?_⟩
  have h0 := h_cont_hyp_218 ⟨φ u, (h_step_hyp_818 _).2 ⟨u, hu, rfl⟩⟩
  have mvpoly_poly_coeff_eq_lem_106 := mvpoly_poly_eq_lem_6 φ (S.arithmeticAction σ) π hφ Φ u
  change aeval π Φ (φ u) = 0 at h0
  rw [← mvpoly_poly_coeff_eq_lem_106] at h0
  change ((⟨_, hint _⟩ : H) : H ⧸ H₁.addSubgroupOf H) = 0 at h0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
  exact (hH₁ _).1 h0

end Corollaries.LogCotangent
