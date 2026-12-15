import Proofs.CombinatoricsGraph.MCombinatoricsGraphEq
import Proofs.MatrixLinear.ArtinGaloisNs2926MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.MatrixLinearNs832 PureShimura.L
open CoreArithmeticNs3762 (CoreArithmeticNs226 ArtinGaloisNs3002 Eqv ContainsSpecialLinear matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4 WittSubspaceNs24)
open PureShimura.SchemesCurvesNs

open IsLocalRing in
theorem matrix_linear_exists_lem_212 {F : ℕ → ℕ} (matrixLinearDef_1292 : PureShimuraBounds.PolynomialRingsNs712 F) (linear_recurrence_eq_lem_228 : MatrixLinearNs806.PolynomialRingsNs2176) (combinatoricsGraphDef_234 : IsPrimeZmodExistsPred14) (matrix_linear_eq_lem_12938 : IsFinrankSubmodulePrimeExistsPred) (matrix_linear_eq_lem_5674 : PureShimuraBounds.M.IsSubmoduleLtPred F) : PureShimuraBounds.M.ConvexMeasureNs918 (PureShimuraBounds.IsCombinatoricsGraphLePred60 F) := fun D 𝔱 ρ M R sd matrixLinearDef_666 lv => by
  classical
  obtain ⟨E, E', t, i, -, -, coreArithmeticDef_222, dg⟩ := matrix_linear_exists_lem_1150 ρ
  have h_eq_hyp_1880 := dg _ _ ρ.cen.2.2
  have am : ∀ {S : Subring ℂ}, MatrixLinearNs36 S E → MatrixLinearNs36 S E' → ∀ σ, ρ.a σ ∈ S := fun a a' σ => by
    have : ρ.a (t (t.symm (σ, 0))).1 ∈ _ := (matrix_linear_iff_lem_1086 i a a').1 (h_eq_hyp_1880 ▸ matrixLinearDef_906 ρ.ω ▸ matrix_linear_iff_lem_600 ρ.ω) _
    rwa [t.apply_symm_apply] at this
  have := matrixLinearDef_1292.complex_analytic_eq_lem_4 sd.1
  obtain ⟨M0, LinearRecurrenceNs110, IsMatrixLinearExistsPred124⟩ := id lv
  have nn : Fintype.card (Fin D.n) ≤ R := (Fintype.card_fin _).trans_le sd.2.1.1
  have artinGaloisDef_678 : ∀ x y, PureShimuraBounds.PolynomialRingsNs410 R (E x y) := fun x y => coreArithmeticDef_222 x y ▸ matrixLinearDef_666.2.2.1 _ (x, ())
  have h_eq_hyp_4246 := matrixLinearDef_1292.cont_measurable_matrix_eq_lem artinGaloisDef_678 i nn
  have polynomialRingsDef_692 : ∀ σ, PureShimuraBounds.PolynomialRingsNs410 (F (F (F R))) (ρ.a σ) := fun σ => by
    have := matrixLinearDef_1292.complex_analytic_eq_of_matrix_lem_20 (matrixLinearDef_1292.complex_analytic_eq_of_matrix_lem_20 h_eq_hyp_4246 (E' := coeff_deg_sum_mem_lem (matrixMatrixDef_106 ρ.ω)) (fun x y => (PureShimuraBounds.M.poly_coeff_nat_deg_eq_lem (matrixLinearDef_666.2.2.2 x y)).up) (by omega)) (fun x y => (artinGaloisDef_678 x y).up) (by omega)
      (by omega) (t.symm (σ, 0)) (t.symm (σ, 0))
    rwa [matrixLinearDef_906, h_eq_hyp_1880, ← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one, diagonal_apply_eq, Function.comp, t.apply_symm_apply] at this
  intro p hp d V l σ
  obtain ⟨v, rfl⟩ : ∃ v : CoreArithmeticNs226 p, v.V = V := ⟨⟨V, l⟩, rfl⟩
  have mv : ∀ {b z}, PureShimuraBounds.PolynomialRingsNs410 b z → b < p → z ∈ v.V := fun h o => PureShimuraBounds.M.matrix_linear_mem_lem_436 h p hp o _ l
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : M < p := by omega
  have a : MatrixLinearNs36 v.V.toSubring E := fun x y => mv (artinGaloisDef_678 x y) (by omega)
  have a' : MatrixLinearNs36 v.V.toSubring E' := fun x y => mv (h_eq_hyp_4246 x y) (by omega)
  have k := mv (PureShimuraBounds.PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem (matrixLinearDef_1292.det_eq_of_matrix_lem_126 (PureShimuraBounds.M.combinatorics_graph_eq_lem_4186 matrixLinearDef_1292 sd) (by omega))) (by omega)
  have u := fun σ τ => mv (PureShimuraBounds.PolynomialRingsNs274.poly_coeff_nat_deg_ne_zero_lem (matrixLinearDef_1292.matrix_linear_le_lem_990 (polynomialRingsDef_692 σ) (polynomialRingsDef_692 τ))) (by omega)
  have sp : ∀ j (A B : CoreArithmeticNs1920 D.n ℂ), (∀ s ∈ submoduleDef_162 '' (D.core_arithmetic_eq_of_matrix_lem_476 M : Set (matrixLinearDef_768 D.n)), MatrixLinearNs36 v.V.toSubring (A * coeff_deg_sum_mem_lem s * B)) →
      MatrixLinearNs36 v.V.toSubring (A * coeff_deg_sum_mem_lem (ad D.L ℚ (Pi.single j 1)) * B) := fun j A B h x y => by
    obtain ⟨S, c, m, q⟩ := matrix_linear_eq_lem_5674 D M R sd lv matrixLinearDef_666.1.2.1 j
    rw [q, show coeff_deg_sum_mem_lem (∑ γ ∈ S, c γ • submoduleDef_162 γ) = ∑ γ ∈ S, (c γ : ℂ) • coeff_deg_sum_mem_lem (submoduleDef_162 γ) from (map_sum (Rat.castHom ℂ).mapMatrix _ _).trans
      (Finset.sum_congr rfl fun γ _ => Matrix.ext fun _ _ => Rat.cast_mul _ _), Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
    refine sum_mem fun γ w => ?_
    rw [mul_smul_comm, smul_mul_assoc]
    exact (h _ ⟨γ, (m γ w).1, rfl⟩).smul (mv (PureShimuraBounds.M.poly_coeff_nat_deg_eq_lem (m γ w).2) (by omega)) x y
  have := Nat.le_of_dvd M0 LinearRecurrenceNs110
  have nu : ∀ {x : ℂ}, x ≠ 0 → x⁻¹ ∈ v.V → ¬ v.V.valuation x < 1 := fun n m h => by simpa [n] using matrix_linear_le_lem_2338 m h
  refine ⟨fun G _ μ Γ g r => ?_, fun _ d η η' δ co h e c ⟨⟨j, hk⟩, f, q, w⟩ => ?_⟩
  · have polynomial_rings_eq_lem : ∀ g, μ g⁻¹ = (μ g)⁻¹ := fun g => (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm
    refine ⟨fun β h => ⟨Set.mem_preimage.2 (polynomial_rings_eq_lem β ▸ matrix_linear_mem_lem_2530 k h), fun γ m => ?_, by_contra fun n => matrix_linear_eq_lem_11918 k h fun j => sp j _ _ ?_⟩, ?_⟩
    · obtain ⟨γ', b, e⟩ := (g γ).1 m
      exact Set.mem_preimage.2 (by rw [map_mul, e]; exact matrix_linear_mem_lem_334 linear_recurrence_eq_lem_228 LinearRecurrenceNs110 b h)
    · rintro _ ⟨γ, m, rfl⟩
      obtain ⟨x, e⟩ := r γ m
      obtain ⟨γ', -, b⟩ := (g _).1 (by_contra fun o => n ⟨x, (g x).2 ⟨γ, m, e⟩, o⟩)
      rw [map_mul, map_mul, polynomial_rings_eq_lem, e] at b
      rw [← matrix_eq_lem_2252, ← matrix_eq_lem_2252]
      exact (congrArg (fun X => MatrixLinearNs36 _ (coeff_deg_sum_mem_lem X)) b).mpr (matrix_linear_iff_lem_600 _)
    have := Fact.mk hp
    have := matrix_linear_eventually_lem_106 (v := v) hp
    let ι := ZMod.castHom (dvd_refl p) (ResidueField v.V)
    let a₀ := fun τ => (⟨_, am a a' τ⟩ : v.V)
    let E₀ : CoreArithmeticNs1920 D.n v.V := of fun x y => ⟨_, a x y⟩
    let E₁ : CoreArithmeticNs1920 D.n v.V := of fun x y => ⟨_, a' x y⟩
    have inj := Matrix.map_injective (m := Fin D.n) (n := Fin D.n) (f := v.V.subtype) Subtype.val_injective
    have i₀ : E₁ * E₀ = 1 := inj (Matrix.map_mul.trans (i.trans (Matrix.map_one _ rfl rfl).symm))
    have e₀ : ρ.ω.map Int.cast = E₀ * diagonal (fun j => a₀ (t j).1) * E₁ := inj (h_eq_hyp_1880.trans (by
      simp only [Matrix.map_mul, diagonal_map (map_zero _)]; rfl))
    have det_le_lem_16 : ∀ (R : Type) [CommRing R], (matrix_linear_mem_lem_2370 D.L R).det = (matrix_linear_mem_lem_2370 D.L ℤ).det := fun R _ => (Int.cast_det _).symm
    obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := finrank_submodule_eq_zero_of_det_prime_lem ι (ω := ρ.ω.map Int.cast) (E := E₀.map (residue _)) (E' := E₁.map (residue _))
      (a := fun j => residue _ (a₀ (t j).1)) (residue _ (a₀ σ)) (by rw [← Matrix.map_mul, i₀, Matrix.map_one _ (map_zero _) (map_one _)])
      (by rw [← diagonal_map (map_zero _), ← Matrix.map_mul, ← Matrix.map_mul, ← e₀]; ext; simp)
      ((Fintype.card_le_of_injective (fun j => (t j.1).2) fun x y e => by
        have s : ∀ x : {j // residue _ (a₀ (t j).1) = residue _ (a₀ σ)}, (t x.1).1 = σ := fun x => by_contra fun n =>
          nu (sub_ne_zero.2 (ρ.cen.1.ne n)) (u _ _) ((val_lt_of_mvpoly_poly_lem_10 (a₀ _ - a₀ σ)).1 (by rw [map_sub, x.2, sub_self]))
        exact Subtype.ext (t.injective (Prod.ext ((s x).trans (s y).symm) e))).trans_eq (Fintype.card_fin 3))
      (matrix_linear_eq_lem_9502 ρ _) (fun z => nu (det_ne_zero_lem_14 D.mem) k (by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 ((det_le_lem_16 _).symm.trans z)
        rw [det_le_lem_16, e, Int.cast_mul, Int.cast_natCast]; exact matrix_linear_le_lem_2338 (intCast_mem _ m) l))
    obtain ⟨ln, S, s1, s2⟩ := matrix_linear_eq_lem_12938 _ p _ W (by omega) matrix_eq_zero_lem_248 abelianHeightsDef_260 complexAnalyticDef_38
    have p0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have matrix_linear_eq_lem_6312 : ∀ {B B' : CoreArithmeticNs1920 D.n ℤ} {β β'}, matrixMatrixDef_106 B = (p : ℚ) • β → matrixMatrixDef_106 B' = (p : ℚ) • β' → matrixMatrixDef_106 (Bᵀ * matrix_linear_mem_lem_2370 D.L ℤ * B') = (p ^ 2 : ℚ) • (βᵀ * matrix_linear_mem_lem_2370 D.L ℚ * β') :=
      fun {B B' β β'} e e' => by
        rw [matrix_eq_lem_1324, matrix_eq_lem_1324, show matrixMatrixDef_106 Bᵀ = (matrixMatrixDef_106 B)ᵀ from rfl, e, e', transpose_smul, smul_mul_assoc, smul_mul_smul_comm, pow_two]; rfl
    let MatrixLinearNs1998 := fun β s => μ β ∈ ρ.H v.V p M σ ∧ ∃ B, matrixMatrixDef_106 B = (p : ℚ) • μ β ∧ MatrixLinearNs774 (p ^ 2) (Bᵀ * matrix_linear_mem_lem_2370 D.L ℤ * B) 0 ∧
      ∃ u : IsPolynomialRingsEqPred490 D.n (ZMod p), u ≠ 0 ∧ B.map Int.cast = vecMulVec s u
    have A : ∀ β, μ β ∈ ρ.H v.V p M σ → ∃ s ∈ S, MatrixLinearNs1998 β s := fun β h => by
      obtain ⟨b, -, -, e, n⟩ := exp_norm_iff_lem_2.1 h
      obtain ⟨-, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, ⟨B, eB⟩, -⟩ := complex_analytic_iff_lem_66.1 b
      have o : Bᵀ * matrix_linear_mem_lem_2370 D.L ℤ * B = (p : ℤ) ^ 2 • matrix_linear_mem_lem_2370 D.L ℤ := matrix_eq_lem_362 (by rw [matrix_linear_eq_lem_6312 eB eB, L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 polynomial_rings_eq_lem_4406.1 mvpoly_poly_eq_lem_1986, matrix_eq_lem_2158]; push_cast; rfl)
      let x := fun j i => (B i j : ZMod p)
      have x0 : ∀ j j', x j ⬝ᵥ matrix_linear_mem_lem_2370 D.L (ZMod p) *ᵥ x j' = 0 := fun j j' => by
        simpa [mul_apply, mulVec, dotProduct, matrix_linear_mem_lem_2370, x, -zsmul_eq_mul] using congrArg (Int.cast : ℤ → ZMod p) (congrFun₂ ((mul_assoc Bᵀ _ B).symm.trans o :) j j')
      have polynomialRingsDef_244 : B.map Int.cast = (p : ℂ) • coeff_deg_sum_mem_lem (μ β) := (matrixLinearDef_906 B).symm.trans (eB ▸ Matrix.ext fun _ _ => by simp)
      have tensorLiouvilleDef_118 : ∀ j, x j ∈ W := fun j => complexAnalyticDef_128 _ (funext fun y => by
        have := (val_lt_of_mvpoly_poly_lem_10 ((((ρ.ω * B) y j : ℤ) : v.V) - a₀ σ * ((B y j : ℤ) : v.V))).2 (Eq.trans_lt (congrArg _ (by
          have : (ρ.ω.map Int.cast * B.map Int.cast - ρ.a σ • B.map Int.cast : CoreArithmeticNs1920 D.n ℂ) =
              (p : ℂ) • ((ρ.ω.map Int.cast - ρ.a σ • 1) * coeff_deg_sum_mem_lem (μ β) : CoreArithmeticNs1920 D.n ℂ) := by
            rw [← mul_smul_comm, ← polynomialRingsDef_244, sub_mul, smul_mul_assoc, one_mul]
          simpa [mul_apply, a₀] using congrFun₂ this y j)) (matrix_linear_le_lem_2338 (e y j) l))
        simpa [mul_apply, mulVec, dotProduct, x, sub_eq_zero] using this)
      obtain ⟨j, x1⟩ : ∃ j, x j ≠ 0 := by_contra fun z => n fun y j => by
        obtain ⟨m, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (congrFun (not_not.1 (not_exists.1 z j)) y)
        rw [← mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (show (p : ℂ) * m = p * coeff_deg_sum_mem_lem (μ β) y j by simpa [e] using congrFun₂ polynomialRingsDef_244 y j)]
        exact intCast_mem _ _
      obtain ⟨s, m, c, e⟩ := s2 _ (tensorLiouvilleDef_118 j) (x0 j j) x1
      choose c' e' using fun j' => ln _ (tensorLiouvilleDef_118 j) _ (tensorLiouvilleDef_118 j') x1 (x0 j j) (x0 j j') (x0 j' j')
      have z : ∀ j' y, x j' y = s y * (c' j' * c) := fun j' y => by rw [e' j', e]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      exact ⟨s, m, h, B, eB, fun y y' => ⟨matrix_linear_mem_lem_2370 D.L ℤ y y', by simp [o, -zsmul_eq_mul]⟩, fun j => c' j * c,
        fun q => x1 (funext fun y => by rw [z, show c' j * c = 0 from congrFun q j, mul_zero]; rfl), Matrix.ext fun y j' => z j' y⟩
    have B : ∀ β β' s, MatrixLinearNs1998 β s → MatrixLinearNs1998 β' s → MatrixLinearNs36 v.V.toSubring (coeff_deg_sum_mem_lem ((μ β)⁻¹ * μ β')) := by
      rintro β β' s ⟨h, B, e, b⟩ ⟨-, B', e', b'⟩
      choose Z z using combinatoricsGraphDef_234 _ p _ B B' s hp (by omega) matrix_eq_zero_lem_248 (by rintro _ (rfl | rfl); exacts [b, b'])
      have o : matrixMatrixDef_106 (of Z) = (μ β)ᵀ * matrix_linear_mem_lem_2370 D.L ℚ * μ β' := Matrix.ext fun x y => mul_left_cancel₀ (pow_ne_zero 2 p0) (by
        simpa using (congrArg (Int.cast : ℤ → ℚ) ((z x y).symm.trans (sub_zero _))).trans (congrFun₂ (matrix_linear_eq_lem_6312 e e') x y))
      refine IsNormNormLePred k ?_
      have := matrix_linear_iff_lem_600 (S := v.V.toSubring) (of Z)
      rwa [o, matrix_eq_lem_2252, matrix_eq_lem_2252, show coeff_deg_sum_mem_lem (matrix_linear_mem_lem_2370 D.L ℚ) = matrix_linear_mem_lem_2370 D.L ℂ from Matrix.ext fun _ _ => Rat.cast_intCast _,
        show coeff_deg_sum_mem_lem (μ β)ᵀ = (coeff_deg_sum_mem_lem (μ β))ᵀ from rfl, ← matrix_linear_eq_lem_1504 h.1, mul_assoc, ← matrix_eq_lem_2252] at this
    choose! y hy using fun s (h : ∃ β, MatrixLinearNs1998 β s) => h
    refine ⟨S.image y, Finset.card_image_le.trans s1, fun β h => ?_⟩
    obtain ⟨s, m, c⟩ := A β h
    have c' := hy s ⟨β, c⟩
    obtain ⟨γ, b, e⟩ := artin_galois_le_lem_2804 hp (Nat.coprime_of_lt_prime M0.ne' matrix_linear_mem_of_mvpoly_poly_lem_134 hp).symm (j := 1) (j' := 1) ((pow_one p).symm ▸ c'.1.1)
      ((pow_one p).symm ▸ h.1) (tensor_liouville_eq_lem_122 c'.1.2.1 (tensor_liouville_eq_lem_148 h.2.1)) (B _ _ s c' c) (B _ _ s c c')
    exact ⟨_, Finset.mem_image_of_mem y m, (g _).2 ⟨γ, b, by rw [map_mul, polynomial_rings_eq_lem, e, ← mul_assoc, core_arithmetic_eq_lem_21856 c'.1.1, one_mul]⟩⟩
  obtain rfl := inv_eq_right_inv e
  choose x hx using LinearRecurrenceNs94.core_arithmetic_eq_lem_7054 ρ.wt (combinatorics_graph_eq_lem_2026 hk) fun τ => (Submodule.span_le (p := LinearMap.eqLocus (coeff_deg_sum_mem_lem δ).mulVecLin .id)).2 (by
    rintro _ ⟨a, m, rfl⟩
    exact (matrix_prime_coprime_eq_lem δ _).symm.trans (congrArg mvpoly_poly_eq_lem_10 ((matrix_eq_lem_1592 δ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (f a m))))) (ρ.tor τ)
  have h_step_hyp_21206 := dg _ _ hx
  have valDef_38 : ∀ j, v.V.valuation (x j) = v.V.valuation p ^ (if σ = j.1 then 1 - (j.2.1 : ℤ) else 0) := fun j =>
    w _ _ _ (ρ.e.ne_zero j) ((ρ.wt σ j).trans (by split_ifs <;> simp)) (hx j)
  obtain ⟨c1, c2, -⟩ := conj i (w := fun j => if σ = (t j).1 then 1 - ((t j).2.1 : ℤ) else 0) (fun j => by
    have := (t j).2.2
    split_ifs <;> omega) rfl hp a a' hk h_step_hyp_21206 fun j => valDef_38 _
  obtain ⟨-, h1, h2, h3, -⟩ := complex_analytic_iff_lem_66.1 hk
  have q' := artin_galois_eq_lem_3206 (show Eqv p (M * d * d) δ 1 by rwa [mul_assoc, ← pow_two]) (complex_analytic_iff_lem_66.1 h).2.2.2.2.1.choose_spec (complex_analytic_iff_lem_66.1 h).2.2.2.2.2.choose_spec
  rw [mul_one, e] at q'
  have r := (combinatorics_graph_eq_of_prime_coprime_lem (v := v) hp co h).le prime_val_exists_lem_2
  have r' := (combinatorics_graph_eq_of_prime_coprime_lem (v := v) hp co (core_arithmetic_eq_lem_25606 h)).le prime_val_exists_lem_2
  refine exp_norm_iff_lem_2.2 ⟨artin_galois_prop_of_prime_coprime_lem_2 hp v co h (core_arithmetic_eq_lem_25606 h) (complex_analytic_iff_lem_66.2 ⟨hp.pos, h1, h2, h3, core_arithmetic_eq_of_coprime_lem hp hk c1, core_arithmetic_eq_of_coprime_lem hp (core_arithmetic_eq_lem_25606 hk) c2⟩) (matrix_eq_lem_350.symm ▸ q'), q',
    (c.mul_left ?_).mul_left (matrix_linear_eq_lem_3344 h c), ?_, fun m => ?_⟩
  · refine Matrix.map_injective (f := (Rat.cast : ℚ → ℂ)) Rat.cast_injective ((matrix_eq_lem_2252 ..).trans (Eq.trans ?_ (matrix_eq_lem_2252 ..).symm))
    exact LinearRecurrenceNs94.matrix_eq_lem_776 ρ.e fun j => by simp only [matrixLinearDef_906, ← mulVec_mulVec, ρ.cen.2.2, hx, mulVec_smul, smul_smul, mul_comm]
  · rw [matrix_eq_lem_2252, matrix_eq_lem_2252, ← mul_assoc, ← mul_assoc, matrix_linear_eq_lem_4246 c, mul_assoc (coeff_deg_sum_mem_lem η), dg (_ * coeff_deg_sum_mem_lem δ) (fun j => x j * (ρ.a j.1 - ρ.a σ)) fun j => by
      simp only [← mulVec_mulVec, hx, mulVec_smul, sub_mulVec, ρ.cen.2.2, smul_mulVec, one_mulVec, ← sub_smul, smul_smul]]
    refine (r.mul ((matrix_linear_iff_lem_1086 i a a').2 fun j => ?_)).mul r'
    by_cases o : σ = (t j).1
    · simp [o]
    · exact mul_mem (val_lt_lem_176 (by simp [valDef_38, o])) (sub_mem (am a a' _) (am a a' _))
  · have := (r'.mul m).mul r
    rw [← matrix_eq_lem_2252, ← matrix_eq_lem_2252, mul_assoc, mul_assoc, core_arithmetic_eq_lem_21856 h, mul_one, ← mul_assoc, core_arithmetic_eq_lem_21856 h, one_mul, h_step_hyp_21206, matrix_linear_iff_lem_1086 i a a'] at this
    refine nu (Nat.cast_ne_zero.2 hp.ne_zero) (val_lt_lem_176 ?_) l
    simpa [valDef_38] using witt_subspace_le_of_fin_place_ideal_lem_2 (this (t.symm (σ, 2)))

end PureShimura.MatrixLinearNs2616.ArtinGaloisNs2926
