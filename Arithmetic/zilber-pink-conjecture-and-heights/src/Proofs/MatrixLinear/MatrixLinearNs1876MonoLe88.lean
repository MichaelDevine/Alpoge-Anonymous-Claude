import Proofs.ArtinGalois.MatrixLinearNs1876CoeffDegSum
import Proofs.ArtinGalois.MatrixLinearNs1876Sum210
import Proofs.PolynomialRings.BMono
import Proofs.PolynomialRings.BCoreArithmeticLe
import Proofs.PolynomialRings.UPolynomialRingsExists
import Proofs.PolynomialRings.MatrixLinearNs2118PolynomialRingsLt
import Proofs.MatrixLinear.BMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1876
open PureShimura Matrix MvPolynomial PureShimuraBounds.B ArtinGaloisNs2270
open MatrixLinearNs2372 (ArtinGaloisNs1088 artin_galois_exists_of_submodule_lem TensorLiouvilleNs68 ConvexMeasureNs1122 matrix_linear_eq_zero_of_mvpoly_poly_lem_124 MatrixLinearNs1568)
open CoreArithmeticNs1418 (E)
open MatrixLinearNs1676.MatrixLinearNs2118 (core_arithmetic_iff_lem_556)
attribute [local irreducible] PureShimuraBounds.A CoreArithmeticNs1418.E
theorem mono_le_lem_88 (j : ℕ) : Monotone (A j) := by unfold A; exact (ack_mono_right 6).iterate j
theorem matrix_linear_le_lem_188 {R a j k x : ℕ} (abs_lt_lem_418 : ContainsSpecialLinear R) (h : a ≤ E j x) (u : x ≤ A k R) (l : j ≤ 999 := by decide) : a ≤ A (3 + k) R :=
  (convexMeasureDef_40 (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) (h.trans (CoreArithmeticNs1418.matrix_linear_le_lem_1746 j u)) l).trans_eq core_arithmetic_le_lem_2860
theorem matrix_linear_eq_lem_5860 {D : PolynomialRingsNs280} {Λ s} (l : Λ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3) (h : WittSubspaceNs16 D.L D.y₀ Λ s) : CoreArithmeticNs3740.ConvexMeasureCellNs8 D Λ s := by
  obtain ⟨-, T, t1, t2⟩ := h
  choose f f1 f2 using fun q : D.core_arithmetic_eq_of_matrix_lem_476 3 ⧸ Λ.subgroupOf (D.core_arithmetic_eq_of_matrix_lem_476 3) => t2 _ (MatrixLinearNs1676.MatrixLinearNs2118.polynomial_rings_eq_lem_90 q.out.2)
  have i : Function.Injective fun q => (⟨f q, f1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (f2 q)) (f2 q')
    rw [show f q = f q' from congrArg Subtype.val e, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact q.out_eq.symm.trans ((QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 this)).trans q'.out_eq)
  have := Finite.of_injective _ i
  exact ⟨l, Nat.card_pos, (Nat.card_le_card_of_injective _ i).trans (by simpa using t1)⟩
theorem matrix_linear_prop_of_prod_lem_8 {κ : Type} {n : ℕ} (n0 : 0 < n) {a a' : κ → ℂ} {t : ℂ} (t0 : t ≠ 0) (h : a ≠ 0)
    (e : ∀ I : Fin n → κ, ∏ l, a' (I l) = t * ∏ l, a (I l)) : ConvexMeasureNs1122 a a' := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 n0
  obtain ⟨o, (u : a o ≠ 0)⟩ := Function.ne_iff.1 h
  have k := fun i => e (Fin.cons i fun _ => o)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_fin] at k
  have v : a' o ^ n ≠ 0 := right_ne_zero_of_mul ((k o).trans_ne (mul_ne_zero t0 (mul_ne_zero u (pow_ne_zero _ u))))
  exact ⟨t * a o ^ n / a' o ^ n, div_ne_zero (mul_ne_zero t0 (pow_ne_zero _ u)) v, funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff v, k]; ring⟩
theorem prod_ne_zero_lem_58 {g p : ℕ} {D : PolynomialRingsNs280} {τ : _ → ArtinGaloisNs1088 g} {𝒥} (h : CoreArithmeticNs3740.CoreArithmeticNs1748 D 1 τ p 1 𝒥) (b : ℕ) : CoreArithmeticNs3740.CoreArithmeticNs1748 D 1 τ (p * b) b (𝒥 ^ b) :=
  ⟨⟨(AbelianHeightsNs16.artin_galois_prop_lem_1672 D).pow_mem h.artin_galois_prop_lem_1672.1 b, h.artin_galois_prop_lem_1672.2⟩, let ⟨C, c, e⟩ := h.norm_integral_eq_of_measurable_lem; ⟨C ^ b, pow_pos c b, fun y u => by
    rw [← mul_pow, ← pow_one (Matrix.det _), ← e y u, Pi.pow_apply, norm_pow]; ring⟩, fun γ a δ c d e y u => by
      have := congrArg (· ^ b) (h.eqv γ a δ c d e y u)
      simpa only [mul_pow, pow_one, ← pow_mul, Pi.pow_apply] using this⟩

theorem matrix_linear_eq_lem_10066 (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) : IsArtinGaloisEqPred1030 := by
  rintro artin_galois_eq_lem_5126 bal convex_eq_lem_2 polyIdealPrimeDef matrix_linear_eq_lem_9676 mul core_arithmetic_eq_lem_3266 artin_galois_eq_lem_5750 matrix_linear_eq_lem_12876 artin_galois_eq_lem_812 sep val F diffOnDiffProdDef D R₀ s matrix_linear_le_lem_2338 ⟨g₀, a1, m₀, a2, c₀, h1, h2, -⟩ B l M MvpolyPolyCardStruct14
  replace s := matrix_linear_le_lem_2262 s l
  have b₀ := s.1
  have ht : ∀ {q : ℚ}, PolynomialRingsNs410 R₀ q → AbelianHeightsNs252 (A 1 B) q := fun h =>
    ⟨IsIdealAbsExistsPred ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (poly_coeff_nat_deg_eq_lem h).2)).trans l), IsIdealAbsExistsPred ((poly_coeff_nat_deg_eq_lem h).1.trans l)⟩
  have n0 : MatrixLinearExpansionNs D (A 1 B) := ⟨matrix_linear_mem_of_mvpoly_poly_lem_134 b₀, (matrix_linear_le_lem_2262 s (IsIdealAbsExistsPred le_rfl)).2.1, _, CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62, fun i => by
    have := (K.CoreArithmeticNs186.norm_le_lem_130 B _ (K.MatrixLinearNs2644.coeff_ne_zero_lem_18 Complex.ofRealHom (s.2.2 (i, ())))).1
    exact ((Complex.norm_real _).ge.trans this).trans (by exact_mod_cast ArtinGaloisNs2270.ad b₀ (j := 0) (IsIdealAbsExistsPred le_rfl) (IsAbelianHeightsLePred24 b₀ (a := 1) (by decide)))⟩
  obtain ⟨g, m, c, q, q0, witt_subspace_eq_lem_336, cs, matrixLinearDef_486⟩ := bal D g₀ m₀ c₀ _ n0 ⟨IsIdealAbsExistsPred (a1.trans l), IsIdealAbsExistsPred (a2.trans l), fun _ _ _ => ht (h1 _ _ _),
    fun _ _ _ => ht (h2 _ _ _)⟩
  obtain ⟨y, u, tr, -⟩ := artin_galois_eq_lem_5126 D _ n0
  choose! τ mvpoly_poly_le_of_submodule_lem using on g _ m _ _ c D.mem
  have r1 : E 8 (A 1 B) ≤ A 4 B := matrix_linear_le_lem_188 b₀ le_rfl le_rfl
  have matrixLinearDef_900 : CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g ≤ A 7 B := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 b₀ ((ack_le_ack (Nat.le_succ 5) (ArtinGaloisNs2270.ad b₀ (cs.1.trans r1) (IsAbelianHeightsLePred24 b₀ (by decide)))).trans_eq core_arithmetic_eq_lem_4466.symm)
  have matrixLinearDef_936 := (core_arithmetic_eq_lem_3266 g _ (Nat.factorial_pos _) dvd_rfl).1
  have IsMvpolyPolyCoeffEventuallyPred : (0 : ℝ) < 1 / MatrixLinearNs2372.N.zmodZmodDef g := one_div_pos.2 (by exact_mod_cast MatrixLinearNs2372.N.abelian_heights_lt_lem_88 g)
  have matrix_linear_exists_lem_470 : ∀ k, IsMatrixLinearExistsPred262 g (A k (A 10 B)) := fun k => ⟨_, IsMvpolyPolyCoeffEventuallyPred, by rw [one_div, inv_inv]; exact_mod_cast IsIdealAbsExistsPred (matrix_linear_le_lem_188 b₀ matrixLinearDef_936.red.2.2 matrixLinearDef_900),
    fun σ h => (matrixLinearDef_936.red.1 σ h).imp fun _ => matrixLinearDef_936.red.2.1 _⟩
  have n1 := n0.mono (up le_rfl : _ ≤ A 10 B)
  have c1 := polynomial_rings_le_lem_448 cs (up r1 : _ ≤ A 10 B)
  replace witt_subspace_eq_lem_336 : q ≤ A 10 B := up (witt_subspace_eq_lem_336.trans r1)
  replace matrixLinearDef_900 : CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g ≤ A 10 B := up matrixLinearDef_900
  have submodule_iff_lem_122 : M ≤ A 10 B := IsIdealAbsExistsPred MvpolyPolyCardStruct14.2.2
  have ex : ∀ {a B'}, B ≤ B' → a ≤ A 99 (A 10 B') → a ≤ IsCombinatoricsGraphLePred60 F B' := fun _ h => core_arithmetic_eq_zero_lem_8 diffOnDiffProdDef (i := 0) (h.trans_eq core_arithmetic_le_lem_2860)
  have mvpolyPolyDef_182 : ∀ {B'}, B ≤ B' → A 10 B ≤ A 10 B' := fun h => mono_le_lem_88 10 h
  replace ex := And.intro (fun a => ex (a := a) le_rfl) fun B' (h : B ≤ B') => And.intro (mvpolyPolyDef_182 h) fun a => ex (a := a) h
  clear mvpolyPolyDef_182 r1 cs n0
  generalize A 10 B = R at *
  have abs_lt_lem_418 : ContainsSpecialLinear R := n1.1
  obtain ⟨B', mvpoly_poly_eq_lem_1986, IsNormLePred22⟩ := convex_eq_lem_2 D g m c R n1 c1 q τ q0 matrixLinearDef_486 mvpoly_poly_le_of_submodule_lem
  obtain ⟨N, MatrixLinearNs996, WittSubspaceWeightNs10, sp⟩ := sep D g m c _ (n1.mono (IsIdealAbsExistsPred le_rfl)) (polynomial_rings_le_lem_448 c1 (IsIdealAbsExistsPred le_rfl)) (matrix_linear_exists_lem_470 0) τ mvpoly_poly_le_of_submodule_lem
  replace WittSubspaceWeightNs10 := matrix_linear_le_lem_188 abs_lt_lem_418 WittSubspaceWeightNs10 le_rfl
  replace mvpoly_poly_eq_lem_1986 := convexMeasureDef_40 abs_lt_lem_418 mvpoly_poly_eq_lem_1986
  obtain ⟨M', hM⟩ : ∃ M', M' = N * M * CoreArithmeticNs1418.core_arithmetic_eq_of_matrix_lem_476 g := ⟨_, rfl⟩
  have M0 : 0 < M' := (Nat.mul_pos (Nat.mul_pos MatrixLinearNs996 MvpolyPolyCardStruct14.1) (Nat.factorial_pos _)).trans_eq hM.symm
  have MatrixLinearNs328 : M' ≤ A 5 R := hM.trans_le (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  have val_iff_lem_160 : ((N * M : ℕ) : ℤ) ∣ (2 * M' : ℕ) := Int.natCast_dvd_natCast.2 (by rw [hM]; exact (dvd_mul_right _ _).mul_left 2)
  have matrix_linear_le_lem_2088 : 3 ∣ M' := by rw [hM]; exact (MvpolyPolyCardStruct14.2.1.mul_left N).mul_right _
  obtain ⟨tac_step_4, hT⟩ := core_arithmetic_eq_lem_3266 g M' M0 (by rw [hM]; exact dvd_mul_left _ _)
  clear hM
  obtain ⟨e, e1, val_fld_3814⟩ := artin_galois_eq_lem_5750 g M' _ tac_step_4 hT
  replace e1 : e ≤ A 38 R := e1.trans ((mono_le_lem_88 30 (matrix_linear_le_lem_188 abs_lt_lem_418 le_rfl MatrixLinearNs328)).trans_eq core_arithmetic_le_lem_2860)
  obtain ⟨coreArithmeticDef_2492, cg⟩ := mul g M' _ tac_step_4.polynomial_rings_prop_lem_952
  obtain ⟨𝒥, mvpolyPolyDef_720⟩ := matrix_linear_eq_lem_9676 D g _ τ B' q y u IsNormLePred22 tr
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Subgroup (matrixLinearDef_768 D.n), ∀ γ, γ ∈ Λ ↔ ∃ δ ∈ artin_galois_exists_of_submodule_lem g M', IsFinrankEqPred22 τ γ δ :=
    ⟨(CoreArithmeticNs3740.R.CoreArithmeticInjNs2 IsNormLePred22 1 ⊓ (artin_galois_exists_of_submodule_lem g M').comap (MonoidHom.snd _ _)).map (MonoidHom.fst _ _), fun γ =>
      ⟨by rintro ⟨a, ⟨m, m'⟩, rfl⟩; exact ⟨a.2, m', m.1, fun x hx => m.2.2.2 x (val_lt_lem_18 hx)⟩, fun ⟨δ, m', m⟩ =>
        ⟨(γ, δ), ⟨⟨m.1, fun _ _ => one_dvd _, (mul_one _).trans (one_mul _).symm, fun x hx => m.2 x hx.1⟩, m'⟩, rfl⟩⟩⟩
  have matrixDef_32 := c1.1
  have nR := n1.2.1.1
  have core_arithmetic_le_lem_4728 := CoreArithmeticNs3740.U.core_arithmetic_eq_lem_19992 (matrix_linear_eq_lem_5860 (fun γ h => ((hΛ γ).1 h).elim fun _ k => k.2.1) (IsArtinGaloisLtPred2 (polyIdealPrimeDef D g _ τ B' q (2 * M' ^ 2) (A 7 R) Λ
    (n1.mono (IsIdealAbsExistsPred le_rfl)) IsNormLePred22 (matrix_linear_exists_lem_470 7) (IsIdealAbsExistsPred matrixDef_32) (up mvpoly_poly_eq_lem_1986) (IsIdealAbsExistsPred witt_subspace_eq_lem_336) (by positivity) (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
    (fun γ h => ((hΛ γ).1 h).elim fun _ k => CoreArithmeticNs3740.R.polynomial_rings_eq_lem_90 k.2.1) fun γ δ k t => (hΛ γ).2 ⟨δ, cg δ k, t⟩) (matrix_linear_le_lem_188 abs_lt_lem_418 le_rfl le_rfl)))
    (MatrixLinearNs1676.MatrixLinearNs2118.polynomial_rings_prop_lem_952 MvpolyPolyCardStruct14.1 MvpolyPolyCardStruct14.2.1)
  have cd : Fintype.card (MatrixLinearNs1568 g M') ≤ A 6 R := by
    rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  have matrix_linear_eq_lem_4104 : 0 < 8 * M' ^ 2 * (Fintype.card (MatrixLinearNs1568 g M')).factorial := by positivity
  have polynomial_rings_eq_lem_4406 : 8 * M' ^ 2 * (Fintype.card (MatrixLinearNs1568 g M')).factorial ≤ A 9 R := by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  have ev : Even (8 * M' ^ 2 * (Fintype.card (MatrixLinearNs1568 g M')).factorial) := ((show Even 8 by decide).mul_right _).mul_right _
  generalize 8 * M' ^ 2 * (Fintype.card (MatrixLinearNs1568 g M')).factorial = β at coreArithmeticDef_2492 matrix_linear_eq_lem_4104 polynomial_rings_eq_lem_4406 ev
  have sg := fun y u => (mvpoly_poly_le_of_submodule_lem y u).1.1
  obtain ⟨_, -, ideal_zmod_eventually_lem⟩ := det_norm_exists_lem_2 mvpolyPolyDef_720 sg
  replace ideal_zmod_eventually_lem := fun y u => pow_ne_zero β (ideal_zmod_eventually_lem y u).1
  obtain ⟨st, -, -, nz, -⟩ := MatrixLinearNs2372.core_arithmetic_le_lem_1154 g M' _ tac_step_4.polynomial_rings_prop_lem_952
  obtain ⟨r, r1, ⟨ε⟩⟩ : ∃ r ≤ A 12 R, Nonempty (Fin r ≃ (Fin (2 * β) → MatrixLinearNs1568 g M')) := ⟨_, by
    rw [Fintype.card_fun, Fintype.card_fin]; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, ⟨(Fintype.equivFin _).symm⟩⟩
  have cn : ∀ y i, 𝒥 y ^ β * ∏ l, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M' (τ y) (ε (ε.symm fun _ => i) l) = CoreArithmeticNs3740.absMeasurableDef D τ M' β (𝒥 ^ β) y i := fun y i => by
    rw [ε.apply_symm_apply, Finset.prod_const, Finset.card_fin]; rfl
  have : A (3 + 7) R ≤ A 10 R := le_rfl
  refine ⟨Λ ⊓ D.core_arithmetic_eq_of_matrix_lem_476 M, inf_le_right, 2 * q * β, r, fun y i => 𝒥 y ^ β * ∏ l, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M' (τ y) (ε i l), ⟨⟨core_arithmetic_le_lem_4728.1, core_arithmetic_le_lem_4728.2.1, ex.1 _ (core_arithmetic_le_lem_4728.2.2.trans
    (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418))⟩, ex.1 _ (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun B₁ l₁ y cm => ?_⟩, ⟨fun i => core_arithmetic_iff_lem_556.2 ⟨?_, fun γ v y u => ?_⟩, by positivity, fun j f h => ?_⟩,
    fun x hx x' hx' ⟨t, t0, p⟩ => ?_⟩
  · obtain ⟨l₂, ex⟩ := ex.2 B₁ l₁
    replace cm : PolynomialRingsNs1402.CoreArithmeticNs782 D (A 10 B₁) y := ⟨cm.1, matrix_le_lem_198 cm.2 (IsIdealAbsExistsPred le_rfl)⟩
    generalize A 10 B₁ = R' at l₂ ex cm
    replace abs_lt_lem_418 : ContainsSpecialLinear R' := abs_lt_lem_418.trans l₂
    obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -, t, t0, linear_recurrence_eq_lem_320⟩ := val_fld_3814 _ _ (val D g m c _ (n1.mono l₂) (polynomial_rings_le_lem_448 c1 l₂) τ mvpoly_poly_le_of_submodule_lem y cm)
    replace e1 := e1.trans (mono_le_lem_88 _ l₂)
    replace polynomial_rings_eq_lem_4406 := polynomial_rings_eq_lem_4406.trans (mono_le_lem_88 _ l₂)
    have : A 30 R' ≤ A 30 R' := le_rfl
    have w : (A 30 R' + 2) ^ e ≤ A 40 R' := by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
    obtain ⟨o, (v : _ ≠ (0 : ℂ))⟩ := Function.ne_iff.1 (nz _ (sg y cm.1.1))
    refine ⟨Function.ne_iff.2 ⟨ε.symm fun _ => o, (cn y o).trans_ne (mul_ne_zero (ideal_zmod_eventually_lem y cm.1.1) (pow_ne_zero _ v))⟩, t ^ (2 * β) / 𝒥 y ^ β,
      div_ne_zero (pow_ne_zero _ t0) (ideal_zmod_eventually_lem y cm.1.1), fun i => ?_⟩
    have := PolynomialRingsNs274.prod_le_of_card_lem_2 (s := .univ) (R := A 43 R') ((Finset.card_fin (2 * β)).trans_le (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)) fun l _ =>
      core_arithmetic_le_lem_2860 (j := 3) (k := 40) ▸ matrix_linear_eq_lem_12876 _ k _ (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418) linear_recurrence_eq_lem_486.2.1 (linear_recurrence_eq_lem_500.trans w) (linear_recurrence_eq_lem_320 (ε i l)).1 (W.MatrixLinearNs852.mono (linear_recurrence_eq_lem_320 _).2 (by exact_mod_cast w))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] at this
    rw [← mul_assoc, div_mul_cancel₀ _ (ideal_zmod_eventually_lem y cm.1.1)]
    exact PolynomialRingsNs274.polynomial_rings_le_lem_1476 this (ex _ (up ((PolynomialRingsNs274.mvpoly_poly_le_lem_174 (matrix_linear_mem_of_mvpoly_poly_lem_134 abs_lt_lem_418)).trans_eq core_arithmetic_le_lem_2860)))
  · have := CoreArithmeticNs3740.U.log_exists_lem_10 IsNormLePred22 (prod_ne_zero_lem_58 mvpolyPolyDef_720 β) tac_step_4.polynomial_rings_prop_lem_952 (P := ∏ l, X (ε i l)) (by
      simpa using IsHomogeneous.prod .univ _ (fun _ => 1) fun l _ => isHomogeneous_X ℂ (ε i l))
    simp only [map_prod, eval_X] at this
    exact this
  · obtain ⟨δ, w, t⟩ := (hΛ γ).1 v.1
    obtain ⟨s, -, e⟩ := (st δ).1 w _ (sg y u)
    have e2 := polynomial_rings_eq_lem_3784 mvpolyPolyDef_720 sg tac_step_4.polynomial_rings_prop_lem_952 matrix_linear_le_lem_2088 ev coreArithmeticDef_2492 w t u e
    simp only [t.2 y u, e, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    linear_combination (∏ l, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M' (τ y) (ε i l)) * e2
  · obtain ⟨C, k⟩ := artin_galois_eq_lem_812 g M' _ tac_step_4.polynomial_rings_prop_lem_952 D _ τ B' q _ β _ matrix_linear_le_lem_2338 IsNormLePred22 (prod_ne_zero_lem_58 mvpolyPolyDef_720 β) (D.core_arithmetic_eq_of_matrix_lem_476 3) 1 j f ⟨le_rfl, by simp⟩ (core_arithmetic_iff_lem_556.2 h)
    exact ⟨|C|, fun y u => (k y u).trans (mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg
      (norm_nonneg _)).2 fun i => (congrArg _ (cn y i)).ge.trans (norm_le_pi_norm (fun i => 𝒥 y ^ β * ∏ l, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M' (τ y) (ε i l)) _)) j)
      (by positivity) (abs_nonneg C))⟩
  obtain ⟨δ, d, e⟩ := tac_step_4.base.sep _ (sg x hx) _ (sg x' hx') (matrix_linear_prop_of_prod_lem_8 (n := 2 * β) (by positivity) (div_ne_zero (mul_ne_zero t0 (ideal_zmod_eventually_lem x hx))
    (ideal_zmod_eventually_lem x' hx')) (nz _ (sg x hx)) (ε.surjective.forall.2 fun i => by
      rw [div_mul_eq_mul_div, eq_div_iff (ideal_zmod_eventually_lem x' hx'), mul_comm, mul_assoc]; exact congrFun p i))
  obtain ⟨γ, v, t⟩ : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, IsFinrankEqPred22 τ γ δ := by
    obtain k | k := tac_step_4.base.polynomial_rings_prop_of_mvpoly_poly_lem_702 δ d
    · exact sp M MvpolyPolyCardStruct14.1 MvpolyPolyCardStruct14.2.1 δ (fun i j => val_iff_lem_160.trans (k i j)) x hx x' hx' e
    have matrix_linear_eq_lem_8260 := fun x hx => CoreArithmeticNs192.Top.polynomial_rings_eq_lem_4328 MatrixLinearNs2372.abelian_heights_eq_lem_1568 δ (sg x hx)
    obtain ⟨γ, v, t⟩ := sp M MvpolyPolyCardStruct14.1 MvpolyPolyCardStruct14.2.1 ⟨-δ.1, SymplecticGroup.neg_mem δ.2⟩ (fun i j => val_iff_lem_160.trans (by
      rw [← dvd_neg, ← Matrix.neg_apply, neg_sub', neg_neg]; exact k i j)) x hx x' hx' (e.trans (matrix_linear_eq_lem_8260 x hx).symm)
    exact ⟨γ, v, t.1, fun x hx => (t.2 x hx).trans (matrix_linear_eq_lem_8260 x hx)⟩
  exact ⟨γ, ⟨(hΛ γ).2 ⟨δ, d, t⟩, v⟩, MatrixLinearNs642.B.inj_eq_lem_454 c ((mvpoly_poly_le_of_submodule_lem x' hx').2.symm.trans ((congrArg _ (e.trans (t.2 x hx).symm)).trans
    (mvpoly_poly_le_of_submodule_lem _ ((MatrixLinearNs1676.MatrixLinearNs2118.polynomial_rings_eq_lem_90 t.1).2.le ⟨x, hx, rfl⟩)).2))⟩
end PureShimuraBounds.MatrixLinearNs1876
