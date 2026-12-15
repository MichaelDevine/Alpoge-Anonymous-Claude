import Proofs.PolynomialRings.MatrixLinearNs2398ArtinGaloisMem

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.MatrixLinearNs2398
open MvPolynomial hiding funext
open Matrix hiding map
open PureShimura PureShimura.MatrixLinearNs2048 PureShimura.MatrixLinearNs2048.P Fintype
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 AlgebraicNumbers)
open M (IsMultiplicativeSpectrumPoint MatrixLinearNs14 ArtinGaloisNs2070)
open PolynomialRingsNs274 (polynomial_rings_eq_lem_1320)
open scoped Classical
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {R b N n : ℕ} {F : ℕ → ℕ} {x : T.X}

theorem SchemesCurvesNs32 (s : MatrixLinearNs14 m b) (k : RingHom.ker (aeval m.z : MvPolynomial m.κ AlgebraicNumbers →ₐ[AlgebraicNumbers] T.R) = .span {P | PolynomialRingsNs8 R P ∧ aeval m.z P = 0}) (l : R ≤ b)
    {u v : Fin n → T.R} (mvpoly_poly_ideal_mem_lem_34 : ∀ j, IsMultiplicativeSpectrumPoint m b (u j)) (schemesCurvesDef_666 : ∀ j, v j ∈ T.polynomial_rings_exists_lem m.Γ) {c} (h : c ∈ m.χ) {e : ℕ} (w : m.prod_eq_lem_2 c ^ e = ∑ j, v j * u j) :
    ∃ (e : ℕ) (v : Fin n → T.R), (∀ j, IsMultiplicativeSpectrumPoint m (A 15 b) (v j)) ∧ m.prod_eq_lem_2 c ^ e = ∑ j, v j * u j := by
  choose U PolynomialRingsNs994 PolynomialRingsNs2000 using mvpoly_poly_ideal_mem_lem_34
  choose V PolynomialRingsNs1990 using fun j => (AlgHom.mem_range _).1 ((Algebra.adjoin_range_eq_range_aeval AlgebraicNumbers m.z).le ((m.full _).1 (schemesCurvesDef_666 j)))
  obtain ⟨r, y, g, p⟩ := Submodule.mem_span_set'.1 (k.le (show monomial c 1 ^ e - ∑ j, V j * U j ∈ _ by
    simp only [RingHom.mem_ker, map_sub, map_pow, map_sum, map_mul, ← mvpoly_poly_eq_lem_74, PolynomialRingsNs1990, ← PolynomialRingsNs2000, w, sub_self]))
  obtain ⟨e, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := matrixNormSumDef (f := Sum.elim U fun i => (g i).1) (c := Sum.elim V y) (e := e) s.1 s.2.1 (by simp)
    (Sum.rec PolynomialRingsNs994 fun i => polynomial_rings_eq_lem_1320 (g i).2.1 l) (tot_deg_eq_lem s h) (by
      rw [Fintype.sum_sum_type]; exact (congrArg _ p).trans (add_sub_cancel _ _))
  refine ⟨e, fun j => aeval m.z (z (.inl j)), fun j => ⟨_, matrix_linear_mem_lem_1776 _, rfl⟩, ?_⟩
  simpa only [Fintype.sum_sum_type, map_add, map_pow, map_sum, map_mul, ← mvpoly_poly_eq_lem_74, Sum.elim_inl, Sum.elim_inr, ← PolynomialRingsNs2000, fun i => (g i).2.2,
    mul_zero, Finset.sum_const_zero, add_zero] using congrArg (aeval m.z) matrix_linear_ne_zero_lem_38
theorem matrix_linear_eq_lem_8498 {a : MatrixLinearNs1998 m n} {f} (h : ArtinGaloisNs2824 R m a (IsMultiplicativeSpectrumPoint m R) f) (l : R ≤ b) : ArtinGaloisNs2824 b m a (IsMultiplicativeSpectrumPoint m b) f :=
  let ⟨e, p, Φ, q, r, t⟩ := h; ⟨e, p.trans l, Φ, q, polynomial_rings_eq_lem_2570 r l, t⟩
theorem det_exists_lem_34 (s : ArtinGaloisNs2070 m b) (WittSubspaceWeightNs10 : N ≤ b) (a : MatrixLinearNs1998 m n) (h : a.ArtinGaloisNs846 x) {f : CoreArithmeticNs1920 N T.F} (o : ∀ i j, ArtinGaloisNs2824 b m a (IsMultiplicativeSpectrumPoint m b) (f i j)) : ∃ u,
    T.PolynomialRingsNs64 (b * N * (T.k * (T.n + 1) + 2)) u ∧ IsMultiplicativeSpectrumPoint m (A 6 b) u ∧ T.φ f.det * T.ι (m.z (a.I 0) * m.J a.I) ^ (b * N) = T.ι u := by
  have r := polynomial_rings_ne_zero_lem_438 s.1
  have : ∀ i j, ∃ Φ, T.PolynomialRingsNs64 (b * (T.k * (T.n + 1) + 2)) Φ ∧ IsMultiplicativeSpectrumPoint m (A 3 b) Φ ∧ T.ι Φ = T.ι (m.z (a.I 0) * m.J a.I) ^ b * T.φ (f i j) := fun i j => by
    obtain ⟨e, p, Φ, -, q, d, t⟩ := o i j
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le p
    refine ⟨Φ * (m.z (a.I 0) * m.J a.I) ^ k, ?_, r.mul (r.le (i := 0) q) (r.pow (r.mul (j := 0) (matrix_linear_le_lem_2232 (c := algebraMap AlgebraicNumbers T.R) s.1.1 (a.I 0))
      (s.2 a.I)) (ArtinGaloisNs2270.IsIdealAbsExistsPred (Nat.le_add_left _ _))), by rw [map_mul, map_pow, ← t]; ring⟩
    convert linear_recurrence_eq_lem_306 d (abs_eq_lem_810 (linear_recurrence_eq_lem_306 (m.matrix_linear_mem_lem_1776 _) (polynomial_rings_eq_lem_6700 a h)) k) using 1
    ring
  choose Φ d q t using this
  refine ⟨(of Φ).det, fun z y => ?_, r.det ((card_fin N).trans_le WittSubspaceWeightNs10) q, ?_⟩
  · simp only [AlgHom.map_det]
    rw [show (T.ev (z • y)).mapMatrix (of Φ) = z.1 ^ (b * (T.k * (T.n + 1) + 2)) • (T.ev y).mapMatrix (of Φ) from
      Matrix.ext fun i j => d i j z y, det_smul, card_fin, ← pow_mul, mul_right_comm]
  · rw [T.ι.map_det, T.φ.map_det, show T.ι.mapMatrix (of Φ) = T.ι (m.z (a.I 0) * m.J a.I) ^ b • T.φ.mapMatrix f from Matrix.ext t,
      det_smul, card_fin, ← pow_mul, mul_comm]

theorem matrix_linear_prop_lem_2140 (c2 : MatrixLinearNs826.IsPolynomialRingsEqPred1016) (el : MatrixLinearNs806.IsFinrankExistsPred98) (mvpoly_poly_eq_lem_1152 : CoreArithmeticNs1416) (fs : IsMatrixCardExistsPred2) (va : IsFinrankLogAbsExistsPred) (pt : IsPolynomialRingsExistsPred100) (polynomial_rings_mem_lem_312 : CoreArithmeticNs830) (ln : IsPolynomialRingsEqPred850) (fr : IsMatrixLinearExistsPred404) (ta : MvpolyPolyContStruct4) (hk : IsMatrixLinearExistsPred510)
    (gb : IsSchemesCurvesExistsPred132) (kl : IsSumEqPred50) (g : PolynomialRingsNs712 F) (core_arithmetic_eq_lem_22208 : M.IsPolynomialRingsExistsPred142 F) (artinGaloisDef_934 : M.IsMatrixLinearExistsPred330 F) (polynomial_rings_eq_lem_3392 : IsMvpolyPolyTotDegExistsPred8 F) (mvpolyPolyDef_950 : IsSchemesCurvesEqPred46 F) (core_arithmetic_eq_lem_9840 : IsSchemesCurvesEqPred18 F) : IsSumExistsPred20 (IsCombinatoricsGraphLePred60 F) := by
  intro T D o C m is R s l H ν 𝒬 E₀ R' q matrix_linear_le_lem_2338 sh matrixMatrixDef_114 lR sq IsNormLePred22
  obtain ⟨K⟩ := c2 D
  obtain ⟨μ⟩ := polynomial_rings_mem_lem_312 D K
  obtain ⟨ψ, abs_exists_lem_148⟩ := ln T D o C m is K μ
  have B := matrix_linear_le_lem_2338.2.1.1.1
  have n0 := matrix_linear_le_lem_2338.2.1.1.2.1
  have MatrixLinearNs996 : s.N ≤ R := sh.sz.1.1
  have du := fun a x h => polynomial_rings_exists_lem_14 (n := s.m) (x := x) g core_arithmetic_eq_lem_22208 polynomial_rings_eq_lem_3392 artinGaloisDef_934 matrix_linear_le_lem_2338.2.1 a h
  have l1 : F R ≤ F^[8] R := J.abs_le_of_mono_lem_12 g (a := 1) (by decide) R
  have sqrtNormIntegralDef : A 30 (F^[8] R) ≤ IsCombinatoricsGraphLePred60 F R := PolynomialRingsNs736.artin_galois_le_lem_1066 (k := 99) g R
  have core_arithmetic_le_lem_1308 : A 4 R' ≤ IsCombinatoricsGraphLePred60 F R' := PolynomialRingsNs736.artin_galois_le_lem_1066 (i := 0) (k := 99) g R'
  have core_arithmetic_le_lem_2090 : 3 * R ≤ F R := (ArtinGaloisNs2270.up (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (j := 0) (le_trans (by decide) B) le_rfl)).trans (g.le R)
  generalize F^[8] R = b at du l1 sqrtNormIntegralDef
  have CoreArithmeticNs626 : 3 ≤ R := le_trans (by decide) B
  have core_arithmetic_le_lem_3120 : ArtinGaloisNs2070 m b := ⟨polynomial_rings_le_lem_500 matrix_linear_le_lem_2338.2.1.1 (by omega), fun I => polynomial_rings_eq_lem_2570 (matrix_linear_le_lem_2338.2.1.2 I) (by omega)⟩
  have core_arithmetic_le_lem_6338 : b ≤ R' := ((ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl).trans sqrtNormIntegralDef).trans lR
  suffices ∀ x, ∃ c 𝓔, ∃ a : CoreArithmeticNs228 o m H 𝒬 E₀, ArtinGaloisNs2300 o ψ a.toSchemesCurvesNs4 a.P c 𝓔 ∧ (a.E = fun y => 𝓔.map (μ.val y)) ∧ T.ev x a.u ≠ 0 ∧
      IsMultiplicativeSpectrumPoint m (A 7 b) a.u ∧ ↑a.cs = Set.range q ∧ ∃ ρ : Fin 2 ⊕ Option m.κ → a.A, IsMvpolyPolyCoeffLePred24 (IsCombinatoricsGraphLePred60 F R') ρ a.P 𝒬 ∧
      (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap AlgebraicNumbers T.R (q i))) ∧ ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0)) by
    choose c 𝓔 a a2 a3 a1 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 using this
    obtain ⟨r, x, h⟩ := (pt T m s.m).2 (fun x => (a x).u) fun x => ⟨polynomial_rings_mem_lem_228 _, a1 x⟩
    refine ⟨r, fun i => a (x i), abs_exists_lem_148.cm, fun i j g π p => by
      simpa only [a3] using core_arithmetic_exists_lem_758 mvpoly_poly_eq_lem_1152 va pt hk abs_exists_lem_148 (a2 (x i)) (a2 (x j)) g π p, fun c k => ?_, fun j => polynomial_rings_le_lem_1056 _⟩
    obtain ⟨e, v, v1, v2⟩ := h c k
    obtain ⟨e, v, v1, v2⟩ := SchemesCurvesNs32 (polynomial_rings_le_lem_500 core_arithmetic_le_lem_3120.1 (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)) (core_arithmetic_eq_lem_22208 T m R matrix_linear_le_lem_2338.2.1.1).1 (ArtinGaloisNs2270.IsIdealAbsExistsPred l1) (fun j => polynomial_rings_le_lem_1128 (x j)) v1 k v2
    exact ⟨e, v, fun j => polynomial_rings_eq_lem_2570 (v1 j) ((ArtinGaloisNs2270.up ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le).trans sqrtNormIntegralDef), v2⟩
  intro x
  obtain ⟨a₀, matrixDef_332⟩ := ((va T).2.2 m s.m).1 (matrixMatrixDef_114.1.trans o.can.2.symm) x
  obtain ⟨c, hc, polynomial_rings_eq_lem_3886⟩ := abs_exists_lem_148.co _ a₀
  obtain ⟨L, h_step_hyp_3844, hL, -⟩ := (va T).1 m.Γ x
  replace hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z := fun f => ⟨fun h => ⟨_, (hL _ _).2 ⟨h, rfl⟩⟩, fun ⟨_, h⟩ => ((hL _ _).1 h).1⟩
  obtain ⟨P₀, w, β, h_step_hyp_35608, hs, h_le_hyp_11512, -, hw⟩ := gb T D o m K μ ψ _ a₀ c x L abs_exists_lem_148 hc polynomial_rings_eq_lem_3886 matrixDef_332 hL s E₀ matrixMatrixDef_114
  obtain ⟨τ, h_le_hyp_8212⟩ := ta D s l H ν 𝒬 E₀ sh.toPolynomialRingsNs1658 matrixMatrixDef_114 T o m K μ ψ a₀ c x L P₀ _ abs_exists_lem_148 polynomial_rings_eq_lem_3886 matrixDef_332 hL h_step_hyp_35608 h_le_hyp_11512
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := kl D K μ _ c _ L P₀ _ _ h_le_hyp_11512
  choose G CoreArithmeticNs3954 G2 using fun u a (h : u.length ≤ 3) j => mvpolyPolyDef_950 T D o C m is R s E₀ K μ ψ a₀ c matrix_linear_le_lem_2338 matrixMatrixDef_114 abs_exists_lem_148 ⟨x, matrixDef_332⟩ hc polynomial_rings_eq_lem_3886 u a (w j) (β j) h
    ((hw j).1.trans (by decide))
  have ArtinGaloisNs678 := core_arithmetic_eq_lem_9840 T D o C m is R s E₀ K μ ψ a₀ c matrix_linear_le_lem_2338 matrixMatrixDef_114 abs_exists_lem_148 ⟨x, matrixDef_332⟩ hc polynomial_rings_eq_lem_3886 l H ν 𝒬 sh w β fun i => (hw i).1
  replace CoreArithmeticNs3954 : ∀ u a h, ψ ∘ G u a h = c.row u a ᵥ* ((matrix_linear_mem_lem_2370 D.L μ.M)⁻¹ * (of fun i => c.row (w i) (β i))ᵀ) := fun u a h =>
    funext fun j => (CoreArithmeticNs3954 u a h j).trans (by rw [matrixMatrixDef_4, dotProduct_mulVec, ← vecMul_vecMul]; rfl)
  generalize (of fun i => c.row (w i) (β i)) = 𝓔 at h_le_hyp_11512 h_le_hyp_8212 linear_recurrence_eq_lem_486 CoreArithmeticNs3954 ArtinGaloisNs678
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ : ∃ Z : CoreArithmeticNs1920 s.N T.F, Z.det ∈ L ∧ 𝓔 * ((matrix_linear_mem_lem_2370 D.L μ.M)⁻¹ * 𝓔ᵀ * Z.map ψ) = 1 :=
    ⟨_, (congrArg (· ∈ L) (L.subtype.map_det (of fun i j => (P₀.c i * P₀.c j).trace))).mp (Subtype.prop _),
      by simp only [← Matrix.mul_assoc]; exact linear_recurrence_eq_lem_486⟩
  have idealSubmoduleDef : ∀ u a h k, (P₀.mvpoly_poly_ideal_eq_zero_lem_10 u a k : T.F) = (G u a h ᵥ* Z) k := fun u a h k => ψ.injective (by
    rw [ψ.map_vecMul, CoreArithmeticNs3954, ← matrix_linear_eq_lem_6964 h_le_hyp_11512, vecMul_vecMul, vecMul_vecMul, matrix_linear_ne_zero_lem_38, vecMul_one]; rfl)
  let f : CoreArithmeticNs1920 s.N T.F := of fun i => G (w i) (β i) ((hw i).1.trans (by decide))
  have abelianHeightsDef_16 : f * Z = 1 := Matrix.ext fun i k => (idealSubmoduleDef _ _ _ k).symm.trans (by
    rw [(hw i).2.1, Pi.single_apply, one_apply, apply_ite Subtype.val]; exact if_congr eq_comm rfl rfl)
  have polynomial_rings_eq_lem_4466 : ∀ i j, ArtinGaloisNs2824 b m a₀ (IsMultiplicativeSpectrumPoint m b) (f i j) := fun i j => matrix_linear_eq_lem_8498 (G2 _ _ _ j) l1
  clear_value f
  have fd : Z.det * f.det = 1 := by rw [mul_comm, ← det_mul, abelianHeightsDef_16, det_one]
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := det_exists_lem_34 core_arithmetic_le_lem_3120 (by omega) a₀ matrixDef_332 polynomial_rings_eq_lem_4466
  replace wittMvpolyPolyDef_84 : T.φ Z.det * T.ι u = T.ι (m.z (a₀.I 0) * m.J a₀.I) ^ (b * s.N) := by rw [← wittMvpolyPolyDef_84, ← mul_assoc, ← map_mul, fd, map_one, one_mul]
  obtain ⟨k, h_step_hyp_5338, card_le_lem_444⟩ := ((m.matrix_linear_nonempty_lem_12 _).1 ⟨x, rfl⟩).1
  obtain ⟨a, ρ, υ, rfl, contDef_48, mvpoly_poly_ideal_mem_lem_34, cs, core_arithmetic_eq_zero_lem_70, r1, r2, h⟩ := ring pt core_arithmetic_le_lem_3120 a₀ matrixDef_332 h_step_hyp_5338 (by
      rw [CombinatoricsGraphNs618.MatrixLinearNs1644.prod_eq_lem_2, Finsupp.prod, map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i p => (map_pow _ _ _).trans_ne (pow_ne_zero _ (card_le_lem_444 i p)))
    (((hL _).1 matrix_linear_mem_lem_1776).elim fun _ v => right_ne_zero_of_mul ((artin_galois_mem_lem_24 v (wittMvpolyPolyDef_84.trans (map_pow _ _ _).symm)).trans_ne
      ((map_pow _ _ _).trans_ne (pow_ne_zero _ matrixDef_332)))) u1 (ArtinGaloisNs2270.core_arithmetic_le_lem_90 core_arithmetic_le_lem_3120.1.1 (j := 0) le_rfl (MatrixLinearNs996.trans (by omega : R ≤ b))) core_arithmetic_eq_lem_20322 (sqrtNormIntegralDef.trans lR)
    (by simp; omega) sq (fun z p => IsNormLePred22 z (PolynomialRingsNs274.polynomial_rings_le_lem_1476 p sqrtNormIntegralDef)) (du a₀ x matrixDef_332)
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := h _ rfl
  have WittSubspaceWeightNs10 : card (Fin s.N) ≤ b := by simp; omega
  have S := mvpoly_poly_deriv_eq_lem_68 (c := linearRecurrenceDef_74 T) (ρ := υ) core_arithmetic_le_lem_3120.1.1 (by simp; omega)
  have sZ : ∀ i j, PolynomialRingsNs782 b (linearRecurrenceDef_74 T) υ 13 (Z i j) := fun i j => by
    rw [show Z = Z.det • f.adjugate by
      rw [← mul_one f.adjugate, ← abelianHeightsDef_16, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_smul, fd, one_smul]]
    exact S.mul (S.le (matrix_linear_eq_lem_662 _ wittMvpolyPolyDef_84)) (S.matrix_linear_eventually_lem_2 WittSubspaceWeightNs10 (fun i j => matrix_linear_eq_lem_9940 _ (polynomial_rings_eq_lem_4466 i j)) i j)
  have h_sum_hyp_170 : ∀ u a, u.length ≤ 3 → ∀ k, PolynomialRingsNs782 b (linearRecurrenceDef_74 T) υ 15 (P₀.mvpoly_poly_ideal_eq_zero_lem_10 u a k) := fun u a h k =>
    (idealSubmoduleDef u a h k).symm ▸ S.sum_eq_lem_42 WittSubspaceWeightNs10 (fun j => S.le (matrix_linear_eq_lem_9940 _ (matrix_linear_eq_lem_8498 (G2 u a h j) l1))) fun j => sZ j k
  obtain ⟨h_step_hyp_50978, sc⟩ := matrix_linear_prop_of_sum_lem_54 (S.tensorLiouvilleDef_10 L.subtype) (by omega) (a.hn.trans_le core_arithmetic_le_lem_3120.1.2.2.2.1) h_step_hyp_35608 (fun i j y p t =>
    (congrArg (PolynomialRingsNs782 b _ υ _) ((hs i).2 y)).mpr ((e2 i).2.2 j _ (by omega) t)) h_sum_hyp_170
    (fun b p q => Subtype.ext (ψ.injective (linear_recurrence_eq_lem_500 b p q))) fun i => ⟨_, _, (hw i).1, (hw i).2.1⟩
  have sτ : ∀ Q ∈ 𝒬, (τ Q).totalDegree ≤ R ∧ ∀ e, PolynomialRingsNs782 b (linearRecurrenceDef_74 T) υ 24 ((τ Q).coeff e) := fun Q p => by
    obtain ⟨W, v⟩ := (mem_range_map_iff_coeffs_subset (f := ψ)).2 fun y t =>
      let ⟨e, _, t⟩ := mem_coeffs_iff.1 t; let ⟨y, _, z⟩ := ArtinGaloisNs678 Q p e; ⟨y, z.trans t.symm⟩
    have d : W.totalDegree ≤ R := ((Finset.sup_mono ((support_map_of_injective W ψ.injective).ge.trans_eq (congrArg _ v))).trans
      (tot_deg_le_of_mvpoly_poly_lem_352 _ _ Q)).trans (sh.sz.2.2.2.2 Q p).1
    have t : map L.subtype (τ Q) = artin_galois_le_lem_2234 (.id _) Z W := map_injective ψ ψ.injective (by
      rw [MvPolynomial.map_map, mvpoly_poly_eq_lem_1088, RingHom.comp_id, ← matrix_linear_eq_lem_1518 ψ, v, ← matrix_linear_eq_lem_10842, Matrix.mul_assoc (E₀.map _), Matrix.mul_assoc (E₀.map _), matrix_linear_eq_lem_10842,
        ← h_le_hyp_8212 Q p, ← matrix_linear_eq_lem_10842, matrix_linear_ne_zero_lem_38, matrix_linear_eq_lem_2414])
    refine ⟨((Finset.sup_mono ((support_map_of_injective _ L.subtype_injective).ge.trans_eq (congrArg _ t))).trans (tot_deg_le_of_mvpoly_poly_lem_352 _ _ W)).trans d,
      fun e => (congrArg (PolynomialRingsNs782 b _ υ _) ((coeff_map L.subtype _ e).symm.trans (congrArg (·.coeff e) t))).mpr (coeff_prop_of_mvpoly_poly_lem_6 core_arithmetic_le_lem_3120.1.1 (by simp; omega)
        (d.trans (by omega)) (fun e => ?_) sZ e)⟩
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := ArtinGaloisNs678 Q p e
    rw [ψ.injective ((coeff_map ψ W e).symm.trans ((congrArg (·.coeff e) v).trans y2.symm))]
    exact S.le (matrix_linear_eq_lem_9940 _ (matrix_linear_eq_lem_8498 core_arithmetic_le_lem_1694 l1))
  have st : ∀ i, PolynomialRingsNs782 b (linearRecurrenceDef_74 T) υ 30 (P₀.t i) := fun i => (hs i).1.symm ▸ S.le (e2 i).1
  have h_step_hyp_1910 : ∀ i, PolynomialRingsNs782 b (linearRecurrenceDef_74 T) υ 30 (P₀.h i) := fun i => (S.tensorLiouvilleDef_10 L.subtype).coeff_exists_lem_24 ((hw i).2.2.imp_right .inr)
  obtain ⟨scheme_eq_lem_284, ex, al⟩ := (pt T m s.m).1 a
  have le : a.A ≤ L := fun f p => (hL f).2 ⟨_, (ex x contDef_48).choose_spec.2 ⟨f, p⟩⟩
  have mem : ∀ {y : L}, PolynomialRingsNs782 b (linearRecurrenceDef_74 T) υ 30 y → y ∈ (Subring.inclusion le).range := fun p => ⟨⟨_, (e1 _ p).1⟩, rfl⟩
  obtain ⟨P, ok, up⟩ := matrix_linear_prop_of_inj_coeff_lem (P := { P₀ with τ := τ }) ⟨h_step_hyp_35608.1, h_step_hyp_35608.2, h_step_hyp_35608.3, h_step_hyp_35608.4, h_step_hyp_35608.5, h_step_hyp_35608.6, h_step_hyp_35608.7⟩ 𝒬 (Subring.inclusion_injective le)
    (fun i => ⟨mem (st i), fun j => ⟨mem (S.le (h_sum_hyp_170 [] i (by simp) j)), fun k => mem (S.le (h_step_hyp_50978 i j k))⟩⟩)
    (fun i => ⟨mem (h_step_hyp_1910 i), fun j k => mem (S.le (sc i j k))⟩) (fun Q p e => mem (S.le ((sτ Q p).2 e)))
    (fun i f => ⟨⟨_, a.st i _ f.2⟩, Subtype.ext ((hs i).2 (Subring.inclusion le f)).symm⟩) fun i => ⟨_, _, (hw i).2.1⟩
  have dt : ArtinGaloisNs2300 o ψ a P c 𝓔 := ⟨ok, fun b => ⟨(congrArg Subtype.val (up.2.2.2.2 b).1).symm.trans (hs b).1,
    fun f => (congrArg Subtype.val ((up.2.2.2.2 b).2.2 f)).symm.trans ((hs b).2 _)⟩, hc, polynomial_rings_eq_lem_3886,
    (combinatorics_graph_le_lem_2032 (φ := ψ.comp L.subtype) up ⟨h_le_hyp_11512.1, h_le_hyp_11512.2⟩ :)⟩
  have polynomial_rings_iff_lem_474 : CoreArithmeticNs1216 P.τ (ψ.comp a.A.subtype) 𝓔 𝒬 E₀ := fun Q q => by
    rw [← h_le_hyp_8212 Q q, show τ Q = _ from up.2.2.2.1 Q q, ← matrix_linear_eq_lem_1518 (ψ.comp L.subtype), MvPolynomial.map_map, matrix_linear_eq_lem_1518]; rfl
  have matrix_linear_eq_lem_8308 : ∀ {y : a.A} {y' : T.F}, PolynomialRingsNs782 b (linearRecurrenceDef_74 T) υ 30 y' → y' = y → MatrixLinearNs2678 (IsCombinatoricsGraphLePred60 F R') ρ y := fun p t =>
    (e1 _ (t ▸ p)).2.imp fun _ v => ⟨⟨v.1.1.trans core_arithmetic_le_lem_1308, fun e => (v.1.2 e).trans (Nat.cast_le.2 core_arithmetic_le_lem_1308)⟩, v.2⟩
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := up
  exact ⟨c, 𝓔, matrix_linear_eq_lem_7862 el mvpoly_poly_eq_lem_1152 fs va pt fr hk abs_exists_lem_148 sh.toPolynomialRingsNs1658 matrixMatrixDef_114 dt polynomial_rings_iff_lem_474 contDef_48 (fun a P => T.ev x a.u ≠ 0 ∧ IsMultiplicativeSpectrumPoint m (A 7 b) a.u ∧ ↑a.cs = Set.range q ∧
    ∃ ρ : Fin 2 ⊕ Option m.κ → a.A, IsMvpolyPolyCoeffLePred24 (IsCombinatoricsGraphLePred60 F R') ρ P 𝒬 ∧ (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap AlgebraicNumbers T.R (q i))) ∧
      ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0))) ⟨contDef_48, mvpoly_poly_ideal_mem_lem_34, cs, ρ, ⟨⟨core_arithmetic_eq_zero_lem_70.1.trans core_arithmetic_le_lem_1308, core_arithmetic_eq_zero_lem_70.2.1, fun w y w' y' t =>
      core_arithmetic_eq_zero_lem_70.2.2 w y w' y' fun P Q p r => t P Q (polynomial_rings_eq_lem_1320 p core_arithmetic_le_lem_1308) (polynomial_rings_eq_lem_1320 r core_arithmetic_le_lem_1308)⟩, fun i => ⟨matrix_linear_eq_lem_8308 (st i) (congrArg Subtype.val (core_arithmetic_iff_lem_736 i).1),
      fun t => matrix_linear_eq_lem_8308 (S.le ((e2 i).2.1 t)) ((dt.convex_measure_prop_lem_1812 i).2 _).symm, fun j => ⟨matrix_linear_eq_lem_8308 (S.le (h_sum_hyp_170 [] i (by simp) j)) (congrArg (fun M => (M i j).1) p2),
      fun k => matrix_linear_eq_lem_8308 (S.le (h_step_hyp_50978 i j k)) (congrArg (fun M => (M j k).1) (core_arithmetic_iff_lem_736 i).2.1)⟩⟩, fun i => ⟨matrix_linear_eq_lem_8308 (h_step_hyp_1910 i) (congrArg (fun M => (M i).1) p1),
      fun j k => matrix_linear_eq_lem_8308 (S.le (sc i j k)) (congrArg (fun M => (M j k).1) (core_arithmetic_ne_zero_lem_70 i))⟩, fun Q p => ⟨((Finset.sup_mono ((support_map_of_injective _
        (Subring.inclusion_injective le)).ge.trans_eq (congrArg _ (matrix_linear_le_lem_512 Q p).symm))).trans (sτ Q p).1).trans ((ArtinGaloisNs2270.IsIdealAbsExistsPred (by omega)).trans core_arithmetic_le_lem_1308),
      fun e => matrix_linear_eq_lem_8308 (S.le ((sτ Q p).2 e)) (congrArg Subtype.val ((congrArg (·.coeff e) (matrix_linear_le_lem_512 Q p)).trans (coeff_map _ _ e)))⟩⟩, r1, r2⟩⟩

end PureShimuraBounds.C.MatrixLinearNs2398
