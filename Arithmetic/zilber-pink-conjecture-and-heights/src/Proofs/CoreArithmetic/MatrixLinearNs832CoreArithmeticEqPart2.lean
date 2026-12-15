import Mathlib
import Proofs.CoreArithmetic.MatrixLinearNs832CoreArithmeticLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs832
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv WittSubspaceNs24 ContainsSpecialLinear matrixMatrixDef_106 mvpoly_poly_eq_lem_4 IsArtinGaloisExistsPred334)

theorem core_arithmetic_eq_lem_5736 {P Q : ℕ → ValuationSubring ℂ → Prop} (hP : IsPrimeValExistsPred4 P) (hQ : IsPrimeValExistsPred4 Q) :
    IsPrimeValExistsPred4 fun p V => P p V ∧ Q p V := by
  obtain ⟨N, hN, h⟩ := hP
  obtain ⟨N', hN', h'⟩ := hQ
  exact ⟨N * N', Nat.mul_pos hN hN', fun p hp hd V hV =>
    ⟨h p hp (fun d => hd (Dvd.dvd.mul_right d _)) V hV, h' p hp (fun d => hd (Dvd.dvd.mul_left d _)) V hV⟩⟩

theorem core_arithmetic_eq_lem_22146 {P Q : ∀ p, CoreArithmeticNs226 p → Prop} (hP : PolynomialRingsNs402 P) (h : ∀ p v, P p v → Q p v) : PolynomialRingsNs402 Q := by
  obtain ⟨N, hN, hP⟩ := hP
  exact ⟨N, hN, fun p hp hd V hV hV' => h p _ (hP p hp hd V hV hV')⟩

theorem core_arithmetic_eq_lem_18054 {P Q : ∀ p, CoreArithmeticNs226 p → Prop} (hP : PolynomialRingsNs402 P) (hQ : PolynomialRingsNs402 Q) : PolynomialRingsNs402 fun p v => P p v ∧ Q p v := by
  obtain ⟨N, hN, h⟩ := core_arithmetic_eq_lem_5736 hP hQ
  exact ⟨N, hN, fun p hp hd V hV hV' => ⟨(h p hp hd V hV).1 hV', (h p hp hd V hV).2 hV'⟩⟩

theorem core_arithmetic_eq_lem_16740 {P Q : ∀ p, CoreArithmeticNs226 p → Prop} (hP : ComplexAnalyticNs6 P) (hQ : ComplexAnalyticNs6 Q) : ComplexAnalyticNs6 fun p v => P p v ∧ Q p v := by
  obtain ⟨K, hK, hP⟩ := hP
  obtain ⟨K', hK', hQ⟩ := hQ
  haveI := hK
  haveI := hK'
  refine ⟨K ⊔ K', inferInstance, core_arithmetic_eq_lem_22146 (core_arithmetic_eq_lem_18054 hP hQ) fun p v h hs => ⟨h.1 ?_, h.2 ?_⟩⟩
  · exact fun a ha => hs a (le_sup_left (a := K) ha)
  · exact fun a ha => hs a (le_sup_right (a := K) ha)

theorem core_arithmetic_le_lem_608 {D : PolynomialRingsNs280} (a b : ℕ) : D.core_arithmetic_eq_of_matrix_lem_476 (a * b) ≤ D.core_arithmetic_eq_of_matrix_lem_476 b :=
  Subgroup.closure_mono fun γ hγ => ⟨hγ.1, fun i j => Dvd.dvd.trans ⟨(a : ℤ), by push_cast; ring⟩ (hγ.2 i j)⟩

theorem core_arithmetic_eq_lem_25432 {D : PolynomialRingsNs280} {d e : ℕ} {α : CoreArithmeticNs1920 D.n ℚ} (h : ArtinGaloisNs3002 D D d α) (he : 0 < e) : ArtinGaloisNs3002 D D (d * e) α := by
  obtain ⟨hd, hH, β, hβ, h1, h2, hden⟩ := h
  refine ⟨Nat.mul_pos hd he, hH, β, hβ, h1, h2, fun i j => ⟨?_, ?_⟩⟩
  · have hq := (Rat.den_eq_one_iff _).1 (hden i j).1
    rw [show ((d * e : ℕ) : ℚ) * α i j = ((e * ((d : ℚ) * α i j).num : ℤ) : ℚ) by push_cast; rw [hq]; ring]
    exact Rat.den_intCast _
  · have hq := (Rat.den_eq_one_iff _).1 (hden i j).2
    rw [show ((d * e : ℕ) : ℚ) * β j i = ((e * ((d : ℚ) * β j i).num : ℤ) : ℚ) by push_cast; rw [hq]; ring]
    exact Rat.den_intCast _

theorem core_arithmetic_prop_lem_2770 {p : ℕ} {v : CoreArithmeticNs226 p} {D : PolynomialRingsNs280} {𝔱 : MatrixLinearNs1520 D.n} {h : IsPolynomialRingsEqPred490 D.n ℂ} {δ : CoreArithmeticNs1920 D.n ℚ} {m₀ : ℕ}
    (ht : WittSubspaceNs24 v 𝔱 (3 * m₀) h δ) : WittSubspaceNs24 v 𝔱 3 h δ := by
  obtain ⟨h1, h2, ⟨k, A, hA⟩, h4⟩ := ht
  refine ⟨h1, h2, ⟨k, (m₀ : ℤ) • A, ?_⟩, h4⟩
  rw [hA]
  ext a b
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  push_cast
  ring

theorem core_arithmetic_eq_lem_17972 {n r j : ℕ} {α : CoreArithmeticNs1920 n ℚ} (h : Eqv r 3 α 1) : Eqv (r ^ (j + 1)) 3 α 1 := by
  obtain ⟨k, B, hB⟩ := h
  refine ⟨k, (r : ℤ) ^ (j * k) • B, ?_⟩
  ext a b
  have h := congrFun (congrFun hB a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul] at h ⊢
  push_cast at h ⊢
  rw [← pow_mul, show (j + 1) * k = j * k + k by ring, pow_add, mul_assoc, h]
  ring

theorem core_arithmetic_lt_lem_750 : IsCoreArithmeticEqPred160 := by
  intro h_step_hyp_29878 h_step_hyp_33620 h_step_hyp_23728 h_step_hyp_56832 h_step_hyp_1230 h_step_hyp_28636 h_step_hyp_21180 h_step_hyp_11578 h_step_hyp_54570 h_step_hyp_4928 h_step_hyp_34000 h_step_hyp_41244 h_step_hyp_42184 val_fld_4622 S hS
  intro D 𝔱 T o m x val_fld_6034 hIs hxQ m₀ hm₀
  have h0 : (0 : ℕ) < 3 := by norm_num
  have coeffSumPolyDef : CombinatoricsGraphNs544 (S.C D) (o.pr x) 𝔱 := h_step_hyp_4928 D (S.C D) (o.pr x) 𝔱 ⟨S⟩ val_fld_6034
  have h_eq_hyp_6464 := val_fld_4622 S hS D (o.pr x) 𝔱 val_fld_6034 m₀ hm₀
  have h_eq_hyp_3746 := h_step_hyp_41244 S hS D (o.pr x) 𝔱 3 T o m val_fld_6034 h0 dvd_rfl hIs
  obtain ⟨r, -, hr, h_step_hyp_22056, h_step_hyp_39036, h_le_hyp_5952⟩ := h_step_hyp_28636.2 _ (core_arithmetic_eq_lem_16740 h_eq_hyp_6464.2 h_eq_hyp_3746) (3 * m₀) (by positivity)
  have hrM : ¬ r ∣ 3 := fun e => h_step_hyp_22056 (e.mul_right _)
  have h_eq_hyp_5520 := h_step_hyp_56832 D (S.C D) 3 T o m h0 dvd_rfl hIs (o.pr x) 𝔱 r val_fld_6034 coeffSumPolyDef hr hrM h_le_hyp_5952
  have hG := (h_step_hyp_1230 D (S.C D) 3 T o m h0 dvd_rfl hIs).2
  have hL := h_step_hyp_54570 D (S.C D) 3 T o m h0 dvd_rfl hIs
  obtain ⟨Δ, -, hΔ, -⟩ := hL.1 r 3 𝔱
  have hK := h_step_hyp_34000 D (S.C D) 3 T o m h0 dvd_rfl hIs
  have hE := h_step_hyp_42184 S hS D (o.pr x) 𝔱 3 T o m val_fld_6034 h0 dvd_rfl hIs
  have h_coeff_nat_deg_eq_hyp : PolynomialRingsNs402 fun p v => ∀ d α y, ArtinGaloisNs3002 D D d α → IsArtinGaloisExistsPred334 v (S.C D) y → IsArtinGaloisExistsPred334 v (S.C D) (mvpoly_poly_eq_lem_4 α y) := by
    obtain ⟨N₀, hN₀, hA⟩ := hS D D
    exact ⟨N₀, hN₀, fun p hp hd V _ h => (hA p hp hd ⟨V, h⟩).2.1⟩
  have h_step_hyp_29500 : PolynomialRingsNs402 fun p v => m.ArtinGaloisNs1088 v.V x := by
    obtain ⟨N, hN, h⟩ := (h_step_hyp_29878 T m m).2 x hxQ
    exact ⟨N, hN, fun p hp hd V hV _ => h p hp hd V hV⟩
  have coeff_ne_zero_of_val_lem : PolynomialRingsNs402 fun p (_ : CoreArithmeticNs226 p) => p ≠ r :=
    ⟨r, hr.pos, fun p _ hd _ _ _ e => hd (e ▸ dvd_rfl)⟩
  obtain ⟨K, hKf, hR⟩ := core_arithmetic_eq_lem_16740 h_step_hyp_39036 (core_arithmetic_eq_lem_16740 h_eq_hyp_5520 (core_arithmetic_eq_lem_16740 hE h_le_hyp_5952))
  obtain ⟨N, hN, core_arithmetic_eq_lem_7230⟩ := core_arithmetic_eq_lem_18054 hR (core_arithmetic_eq_lem_18054 h_eq_hyp_6464.1 (core_arithmetic_eq_lem_18054 hG
    (core_arithmetic_eq_lem_18054 hL.2.1 (core_arithmetic_eq_lem_18054 hK (core_arithmetic_eq_lem_18054 h_coeff_nat_deg_eq_hyp (core_arithmetic_eq_lem_18054 h_step_hyp_29500 coeff_ne_zero_of_val_lem))))))
  refine ⟨r, N, K, hr, h_step_hyp_22056, hN, hKf, fun p hp h_dvd_hyp_62 v => ?_⟩
  obtain ⟨h_supp_mem_hyp_58, hunr, ⟨hgd, h_step_hyp_4572, -⟩, polynomial_rings_mem_of_mvpoly_poly_lem_170, hkp, matrix_linear_ne_zero_lem_686, matrix_linear_exists_lem_288, hpr⟩ := core_arithmetic_eq_lem_7230 p hp h_dvd_hyp_62 v.V v.lt v.lt
  refine ⟨hunr, fun h1 => ?_⟩
  obtain ⟨⟨δ', hS2⟩, hb, he, hd⟩ := h_supp_mem_hyp_58 h1
  have h_step_hyp_5276 : SchemesCurvesNs588 v (o.pr x) 𝔱 δ' := core_arithmetic_prop_lem_2770 hS2.core_arithmetic_eq_lem_18274
  obtain ⟨δ, rfl⟩ := (o.inj.2 δ').2 (by obtain ⟨j', hj'⟩ := h_step_hyp_5276.1; exact ⟨_, hj'⟩)
  obtain ⟨I, τ, hτ⟩ := (h_step_hyp_33620 T m v.V p hgd x).1 matrix_linear_exists_lem_288
  obtain ⟨s, Φ, h_subset_hyp_210, -⟩ := hb δ x I τ h_step_hyp_5276 rfl hxQ hτ
  refine ⟨δ, hS2, ⟨hgd, ?_, ?_, ?_, ⟨s, Φ, I, τ, h_subset_hyp_210⟩, ?_⟩⟩
  · intro M' A hM' h_step_hyp_44108 h_step_hyp_24042
    obtain ⟨A', hA', h_step_hyp_62280, -⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_170 M' 0 hM'
    refine h_step_hyp_23728 T m v.V p hgd A A' h_step_hyp_62280 (he M' 0 A' hM' hA') (fun g hg => ?_) h_step_hyp_44108
    obtain ⟨γ, hγ, h_step_hyp_10646⟩ := (hA' g).1 hg
    exact h_step_hyp_24042 g γ (core_arithmetic_le_lem_608 3 M' hγ.1) h_step_hyp_10646
  · intro d g hd h_step_hyp_7586
    exact (hkp matrix_linear_ne_zero_lem_686 d hd (Or.inr fun N A hN hA => he N 0 A hN hA) g h_step_hyp_7586 g (Subgroup.mem_zpowers g)).1
  · intro g y hy
    obtain ⟨d, hdk⟩ := (o.inj.2 (o.mat g)).1 ⟨g, rfl⟩
    have h2 := matrix_linear_ne_zero_lem_686 d _ _ hdk ((h_step_hyp_4572 y).2 ⟨1, by simpa using hy⟩)
    rw [← o.eqv g y] at h2
    exact (h_step_hyp_4572 (g • y)).1 h2
  · refine ⟨Δ, fun g hg => ?_, hd Δ x hΔ rfl matrix_linear_exists_lem_288⟩
    obtain ⟨⟨j, hj⟩, hq⟩ := (hΔ g).1 hg
    refine ⟨r ^ (j + 1), Nat.Coprime.pow_left _ ((Nat.coprime_primes hr hp).2 (Ne.symm hpr)), ?_, core_arithmetic_eq_lem_17972 hq⟩
    rw [pow_succ]
    exact core_arithmetic_eq_lem_25432 hj hr.pos

end PureShimura.MatrixLinearNs832
