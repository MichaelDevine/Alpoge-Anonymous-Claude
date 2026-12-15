import Proofs.CombinatoricsGraph.CoreArithmeticNs1874MatrixLinearNs16
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmeticEqPart3
import Proofs.CoreArithmetic.MatrixLinearNs1452CoreArithmeticLe
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticMem
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
open Matrix PureShimura.L MatrixLinearNs2
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {Λ : ArtinGaloisFramesNs l} {F : Type} [Field F] {O : ValuationSubring F} {v u : Fˣ} {g g' : CoreArithmeticNs1920 n F} {r s : ℤ}
  {i j : Fin n} {a : Fin n → ℤ}
theorem matrix_sum_exists_lem_4 (σ : Std H) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 n).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 l).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 H))) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (D : ℕ) => 0 < D ∧ ∀ r : Fin n → ℤ, ∃ x, ∑ j, (D * r j + H.wt j ⬝ᵥ x) • H.wt j = 0 := by
  obtain ⟨M, bM, hM⟩ : ∃ M : Matrix (Fin l) (Fin l) ℤ, (∀ i j, (M i j).natAbs ≤ n * (n * n)) ∧ ∀ x, M *ᵥ x = ∑ a, (H.wt a ⬝ᵥ x) • H.wt a :=
    ⟨of fun k k' => ∑ a, H.wt a k * H.wt a k', PureShimuraBounds.CoreArithmeticNs3352.sum_le_lem_80 σ, fun x => funext fun k => by
      simp only [mulVec, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)⟩
  have := PureShimuraBounds.CoreArithmeticNs3352.core_arithmetic_eq_of_matrix_lem_368 bM
  refine ⟨M.det.natAbs, Int.natAbs_pos.2 fun z => ?_, fun r => ?_⟩
  · obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    exact x0 (combinatorics_graph_eq_zero_of_sum_lem_16 σ (by simpa only [hM, sum_dotProduct, sq, smul_dotProduct, smul_eq_mul, zero_dotProduct] using congrArg (· ⬝ᵥ x) e))
  obtain ⟨s, e⟩ := Int.dvd_natAbs.2 (dvd_refl M.det)
  refine ⟨-(s • M.adjugate *ᵥ ∑ j, r j • H.wt j), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib, ← hM, mul_smul, ← Finset.smul_sum]
  rw [mulVec_neg, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, e, mul_comm, add_neg_cancel]
variable (φ : CombinatoricsGraphNs1016 O v)
include φ
variable (γ : CoreArithmeticNs1036 H O.toSubring) (h : g ∈ G H Λ ⊤) (c : ∀ j, H.wt j ≠ 0 → ConvexMeasureGenNs O v g j (a j))
include γ h c
omit φ γ h c
theorem core_arithmetic_eq_lem_3850 : CoreArithmeticNs1734.IsCoreArithmeticExistsPred484 := fun s => by
  have σ := s.hH.1
  obtain ⟨c0, c1, h0⟩ := σ.core_arithmetic_le_lem_1712
  obtain ⟨D, CoreArithmeticNs646, hD⟩ := matrix_sum_exists_lem_4 σ
  refine ⟨s.s.N.factorial * D, c0 + s.s.N, by positivity, fun p e sum_eq_lem_1098 hp F E convex_measure_prop_lem_1812 Λ ϱ B tor IsMvpolyPolyCardExistsPred10 => ?_⟩
  subst sum_eq_lem_1098
  obtain ⟨-, -, -, -, complexAnalyticDef_66⟩ := convex_measure_prop_lem_1812.base
  have pr := E.val_exists_of_mvpoly_poly_lem.2.2.2.2.1
  have u := core_arithmetic_eq_of_prime_lem_4 E (N := c0.factorial) (pr.coprime_iff_not_dvd.2 fun z => (pr.dvd_factorial.1 z).not_gt (by omega)).symm
  have γ : CoreArithmeticNs1036 e.H E.W.toSubring := ⟨(h0 c0 le_rfl _ u).1, (h0 c0 le_rfl _ u).2⟩
  have h_matrix_hyp_46 := diffOnDiffProdDef E γ
  have h_eq_hyp_6568 := h_matrix_hyp_46.map F.subtype
  have δ := h_eq_hyp_6568.d.toArtinGaloisNs636
  have φ := core_arithmetic_eq_lem_4108 E.val_exists_of_mvpoly_poly_lem.2.1
  have mvpoly_poly_eq_lem_1152 : ∀ t ∈ T e.H (⊤ : Subring ℂ), ∀ τ, e.MatrixLinearNs62 τ → (ϱ * t)⁻¹ * (ϱ * t).map τ ∈ CombinatoricsGraphNs300 e.H Λ ⊤ := fun t a τ i => by
    obtain ⟨t', b, c⟩ := MatrixLinearNs2.matrix_linear_exists_lem_478 a
    rw [Matrix.mul_inv_rev, inv_eq_right_inv c, Matrix.map_mul, mul_assoc, ← mul_assoc ϱ⁻¹]
    exact CombinatoricsGraphNs300.mul (CombinatoricsGraphNs300.tor b) (CombinatoricsGraphNs300.mul (h_eq_hyp_6568.d.combinatorics_graph_mem_lem_20 (tor.2.2 τ i)) (CombinatoricsGraphNs300.tor (core_arithmetic_mem_lem_750 (τ : ℂ →+* ℂ) (fun _ _ => trivial) a)))
  choose k hk using σ.base.1
  choose r hr using matrix_exists_lem_158 (core_arithmetic_mem_lem_852 δ tor.1).2.1
  obtain ⟨t, t1, t2, matrix_linear_le_lem_2088⟩ : ∃ t ∈ T e.H (⊤ : Subring ℂ), (∀ i, (ϱ * t) (r (k i)) (k i) = 1) ∧ ∀ i j, IsAlgebraic e.K ((ϱ * t) i j) := by
    have al : ∀ i j, ϱ i j ∈ algebraicClosure e.K ℂ := fun i j => mem_algebraicClosure_iff.2 ((tor.2.1 i j).elim fun P a =>
      ⟨P.map (Subfield.inclusion inf_le_left), Polynomial.map_ne_zero a.1, by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact a.2⟩)
    refine ⟨_, matrix_linear_mem_lem_2716 fun i => (Units.mk0 _ (hr (k i)))⁻¹, fun i => ?_, fun i j => mem_algebraicClosure_iff.1 ?_⟩
    · rw [artin_galois_eq_lem_1714, mul_diagonal, hk, matrix_linear_mem_lem_1168]; exact mul_inv_cancel₀ (hr _)
    rw [artin_galois_eq_lem_1714, mul_diagonal]
    exact mul_mem (al i j) (matrix_linear_mem_lem_1000 (S := (algebraicClosure e.K ℂ).toSubmonoid.units)
      (fun i => ⟨(algebraicClosure e.K ℂ).inv_mem (al _ _), al _ _⟩) _).1
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := core_arithmetic_mem_lem_852 δ (mul_mem tor.1 (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 t1))
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (ℂ ≃+* ℂ), ∀ τ, τ ∈ Γ ↔ e.MatrixLinearNs62 τ ∧ ∀ a ∈ e.K, τ a = a :=
    ⟨{ carrier := {τ | e.MatrixLinearNs62 τ ∧ ∀ a ∈ e.K, τ a = a}
       one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
       mul_mem' := fun {a b} p q => ⟨fun x => (p.1 (b x)).trans (q.1 x), fun x m => (congrArg a (q.2 x m)).trans (p.2 x m)⟩
       inv_mem' := fun {a} p => ⟨fun x => (p.1 _).symm.trans (congrArg _ (a.apply_symm_apply x)),
         fun x m => a.symm_apply_eq.2 (p.2 x m).symm⟩ }, fun _ => Iff.rfl⟩
  have matrix_linear_eq_lem_8260 := fun τ : Γ => mvpoly_poly_eq_lem_1152 t t1 τ.1 ((hΓ _).1 τ.2).1
  choose π hπ using fun τ : Γ => bij_exists_lem δ (matrix_linear_eq_lem_8260 τ).1 (matrix_linear_eq_lem_8260 τ).2.choose_spec.1
  have IsMvpolyPolyCoeffNeZeroPred := fun i j => convex_measure_prop_lem_1812.root _ (dvd_mul_right _ D) Γ _ (MonoidHom.mk' π fun a b => combinatorics_graph_eq_lem_2262 (core_arithmetic_mem_lem_852 δ (matrix_linear_eq_lem_8260 _).1).2.1 (hπ _) (by
    obtain ⟨⟨w, p, q⟩, w', p', q'⟩ := And.intro (hπ a) (hπ b)
    refine ⟨w'.trans w, ?_, fun j => ⟨(q _).1.trans (congrArg w (q' j).1), fun z => (congrArg (π a) ((q' j).2 z)).trans ((q j).2 z)⟩⟩
    convert p.mul (g' := Matrix.map _ a.1) fun i j f => (congrArg a.1 (p' i j f)).trans (map_zero _) using 1
    rw [Matrix.map_mul (L := (ϱ * t)⁻¹), mul_assoc, matrix_linear_eq_of_ideal_lem (matrix_prime_eq_lem_4 a.1 g2)]
    rfl)) hΓ (by rw [Nat.card_perm, Nat.card_fin]) _ (matrix_linear_le_lem_2088 i j) fun τ (z : π τ = 1) => by
      obtain ⟨w, p, q⟩ := hπ τ
      obtain ⟨y, -, f⟩ := coeff_iff_lem_50.1 (h_eq_hyp_6568.d.tor (A := ⊤) (matrix_linear_mem_lem_466 δ (matrix_linear_eq_lem_8260 τ).1) (core_arithmetic_mem_lem_852 δ (matrix_linear_eq_lem_8260 τ).1).2.1
        (fun i j f => p i j fun y => f (sub_eq_zero.2 (by rw [y, ← (q j).1, z]; rfl))) fun _ => trivial)
      replace f := (matrix_linear_eq_of_ideal_lem g2 _).symm.trans (congrArg _ f)
      obtain rfl : y = 1 := funext fun i => Units.ext (by
        have := artinGaloisDef_934 f (r (k i)) (k i)
        rwa [map_apply, artin_galois_eq_lem_1714, mul_diagonal, t2, map_one, one_mul, hk, matrix_linear_mem_lem_1168, eq_comm] at this)
      exact artinGaloisDef_934 (f.trans (by rw [matrix_linear_eq_lem_3598, mul_one])) i j
  rw [Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] at IsMvpolyPolyCoeffNeZeroPred
  obtain ⟨g, hg⟩ : ∃ g : CoreArithmeticNs1920 _ F, g.map F.subtype = ϱ * t := ⟨of fun i j => ⟨_, (IsMvpolyPolyCoeffNeZeroPred i j).1⟩, rfl⟩
  have matrixLinearDef_936 := sum_eq_zero_lem_152 h_matrix_hyp_46 F.subtype (hg ▸ mul_mem tor.1 (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 t1))
  have v0 : 0 < e.v.ν (F.subtype E.v.1) := e.v.ν.pos ((map_ne_zero _).2 E.v.ne_zero)
  have coeffDef_70 : ∀ z : ℤ, e.v.ν (F.subtype (E.v ^ z).1) = e.v.ν (F.subtype E.v.1) ^ z := fun z => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀]
  choose a ha using fun j => combinatorics_graph_exists_lem_394 φ (j := j) (D := D) (core_arithmetic_mem_lem_852 h_matrix_hyp_46.d.toArtinGaloisNs636 matrixLinearDef_936).2.1 fun i z => by
    obtain ⟨x, f⟩ := (IsMvpolyPolyCoeffNeZeroPred i j).2 (hg ▸ (map_ne_zero F.subtype).2 z)
    have : e.v.ν (F.subtype ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z).1) = 1 := by
      rw [Units.val_mul, map_mul, map_mul, ← _root_.zpow_neg, coeffDef_70, _root_.zpow_neg]
      exact (inv_mul_eq_one₀ (zpow_ne_zero _ v0.ne')).2 (f.symm.trans (by rw [← hg]; rfl))
    exact ⟨x, (E.v ^ (D * x))⁻¹ * Units.mk0 _ z, ⟨(complexAnalyticDef_66 _).2 this.le, (complexAnalyticDef_66 _).2 (show e.v.ν (F.subtype
      ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z)⁻¹.1) ≤ 1 by
      rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, this, inv_one])⟩, (Units.mul_inv_cancel_left _ _).symm⟩
  obtain ⟨x, hx⟩ := hD a
  obtain ⟨b, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ : ∃ b : _ → ℤ, (∀ j, e.H.wt j = 0 → b j = 0) ∧ ∑ j, b j • e.H.wt j = 0 ∧
      ∀ j, e.H.wt j ≠ 0 → ConvexMeasureGenNs E.O E.v (g * e.H.tensorPower x E.v) j (b j) :=
    ⟨fun j => if e.H.wt j = 0 then 0 else D * a j + e.H.wt j ⬝ᵥ x, fun j z => if_pos z, (Finset.sum_congr rfl fun j _ => by
      by_cases z : e.H.wt j = 0
      · rw [z, smul_zero, smul_zero]
      · simp only [if_neg z]).trans hx, fun j z => by
        simp only [if_neg z]
        exact (ha j).mul (one_mem _) fun _ => by rw [ArtinGaloisNs1828.tensorPower, mul_diagonal, Units.val_one, mul_one]⟩
  have artin_galois_eq_lem_10278 := mul_mem matrixLinearDef_936 (MatrixLinearNs2.matrix_linear_ne_zero_lem_222 (core_arithmetic_mem_lem_1110 x E.v))
  have matrix_linear_lt_lem_352 := mul_mem t1 (core_arithmetic_mem_lem_750 F.subtype (fun _ _ => trivial) (core_arithmetic_mem_lem_1110 (H := e.H) x E.v))
  have artin_galois_eq_lem_1364 : (g * e.H.tensorPower x E.v).map F.subtype = _ := Matrix.map_mul.trans ((congrArg (· * _) hg).trans (mul_assoc _ _ _))
  generalize g * e.H.tensorPower x E.v = g at polynomial_rings_eq_lem_4406 artin_galois_eq_lem_10278 artin_galois_eq_lem_1364
  refine ⟨_, matrix_linear_lt_lem_352, g, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, fun i j => ?_, fun τ m => ?_⟩
  swap
  · obtain ⟨τ', i, f⟩ := convex_measure_prop_lem_1812.ext τ m
    obtain ⟨artin_galois_eq_lem_4184, matrix_linear_eq_lem_266, -⟩ := core_arithmetic_mem_lem_852 h_matrix_hyp_46.d.toArtinGaloisNs636 artin_galois_eq_lem_10278
    have := (CombinatoricsGraphNs300.N δ (mvpoly_poly_eq_lem_1152 _ matrix_linear_lt_lem_352 τ' i)).2
    rw [← artin_galois_eq_lem_1364, inv_eq_right_inv (matrix_prime_eq_lem_4 F.subtype matrix_linear_eq_lem_266), show (g.map F.subtype).map τ' = (g.map τ).map F.subtype from
      Matrix.ext fun _ _ => (f _).symm, ← Matrix.map_mul] at this
    replace this : g⁻¹ * g.map τ ∈ N e.H Λ ⊤ := ⟨mul_mem artin_galois_eq_lem_4184 (combinatorics_graph_mem_lem_60 (τ : F →+* F) h_matrix_hyp_46.d.two (fun _ _ => trivial) artin_galois_eq_lem_10278),
      fun j z => (this j z).imp fun _ y i f => (map_eq_zero F.subtype).1 (y i f)⟩
    rcases m with rfl | rfl
    exacts [combinatorics_graph_mem_of_sum_lem φ (core_arithmetic_eq_lem_11810 E γ) artin_galois_eq_lem_10278 polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986 (E.s : F →+* F) (fun a => (E.iso a).1.2) (one_mem _) (core_arithmetic_le_lem_22 E) this,
      combinatorics_graph_mem_of_sum_lem φ (core_arithmetic_eq_lem_11810 E γ) artin_galois_eq_lem_10278 polynomial_rings_eq_lem_4406 mvpoly_poly_eq_lem_1986 (E.τ : F →+* F) (fun a => (E.iso a).2.1.2) (zmod_mem_lem_8 E) (complexAnalyticDef_140 E) this]
  obtain ⟨y, -, f⟩ := coeff_iff_lem_50.1 matrix_linear_lt_lem_352
  replace f : ∀ i j, F.subtype (g i j) = ϱ i j * complex_analytic_eq_lem_4 y (e.H.wt j) := fun i j => (artinGaloisDef_934 (artin_galois_eq_lem_1364.trans (congrArg _ f)) i j).trans
    (mul_diagonal _ _ _ _)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 pr.one_lt
  by_cases z : e.H.wt j = 0
  · refine (complexAnalyticDef_66 _).2 (show e.v.ν (F.subtype ((p : F) ^ ((c0 + e.s.N) * B) * g i j)) ≤ 1 from ?_)
    rw [map_mul, f, z, matrix_linear_eq_lem_5506, Units.val_one, mul_one, map_mul, map_pow, map_pow, map_natCast, e.v.hp.2, inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact (IsMvpolyPolyCardExistsPred10 i j).trans (pow_le_pow_right₀ p1.le (Nat.le_mul_of_pos_left _ (by omega)))
  generalize e.s.N.factorial * D = ε at *
  have lp : Real.log p = ε * -Real.log (e.v.ν (F.subtype E.v.1)) := by
    rw [mul_neg, ← Real.log_pow, ← map_pow, ← map_pow, E.val_exists_of_mvpoly_poly_lem.2.2.2.1, map_natCast, e.v.hp.2, Real.log_inv, neg_neg]
  have sumDef_200 : ∀ w, 0 < e.v.ν (complex_analytic_eq_lem_4 y w).1 := fun w => e.v.ν.pos (Units.ne_zero _)
  obtain ⟨matrixLinearDef_900, hl⟩ : ∃ matrixLinearDef_900 : (Fin e.l → ℤ) →+ ℝ, ∀ w, matrixLinearDef_900 w = Real.log (e.v.ν (complex_analytic_eq_lem_4 y w).1) := ⟨.mk' (fun w => Real.log (e.v.ν (complex_analytic_eq_lem_4 y w).1)) fun a b => by
    beta_reduce
    rw [matrix_linear_eq_lem_9764, Units.val_mul, map_mul, Real.log_mul (sumDef_200 a).ne' (sumDef_200 b).ne'], fun _ => rfl⟩
  have linear_recurrence_eq_lem_476 := (pos_iff_pos_of_mul_pos (lp ▸ Real.log_pos p1)).1 (Nat.cast_pos.2 E.val_exists_of_mvpoly_poly_lem.2.2.2.2.2)
  have lo : ∀ j, e.H.wt j ≠ 0 → -(B * ε * -Real.log (e.v.ν (F.subtype E.v.1))) ≤
      b j * -Real.log (e.v.ν (F.subtype E.v.1)) + matrixLinearDef_900 (e.H.wt j) := fun j z => by
    obtain ⟨i, x, m, q⟩ := (polynomial_rings_eq_lem_4406 j z).2
    have := Real.log_le_log (zpow_pos v0 _) (show _ ≤ p ^ B * e.v.ν (complex_analytic_eq_lem_4 y (e.H.wt j)).1 by
      rw [← coeffDef_70 (b j), ← q, map_mul, map_mul, f, map_mul]
      exact (mul_le_of_le_one_right (by positivity) ((complexAnalyticDef_66 _).1 m)).trans (mul_le_mul_of_nonneg_right (IsMvpolyPolyCardExistsPred10 i j) (sumDef_200 _).le))
    rw [Real.log_zpow, Real.log_mul (by positivity) (sumDef_200 _).ne', Real.log_pow, lp, ← hl] at this
    linarith
  have := norm_eq_zero_lem_44 (β := B * ε) linear_recurrence_eq_lem_476 (by positivity) matrixLinearDef_900 mvpoly_poly_eq_lem_1986 (fun i => (em (e.H.wt i = 0)).elim (fun z => by
    rw [matrix_linear_eq_lem_4104 i z, z, map_zero, Int.cast_zero, zero_mul, add_zero, abs_zero]; positivity) fun z => abs_le.2 ⟨lo i z, by
      obtain ⟨i', q⟩ := matrix_linear_eq_lem_3368 σ i
      have a1 := lo i' (matrix_linear_ne_zero_lem_768 q z)
      have a2 : (b i + b i' : ℝ) ≤ 0 := by exact_mod_cast combinatorics_graph_le_lem_2080 φ (core_arithmetic_eq_lem_11810 E γ) artin_galois_eq_lem_10278 polynomial_rings_eq_lem_4406 z q
      rw [eq_neg_of_add_eq_zero_right q, map_neg] at a1
      linarith [mul_nonpos_of_nonpos_of_nonneg a2 linear_recurrence_eq_lem_476.le]⟩) j
  replace this : -(e.s.N * (B * ε) : ℤ) ≤ b j := by exact_mod_cast this
  have := mul_mem ((polynomial_rings_eq_lem_4406 j z).1 i) ((φ.pow (b j + (ε * ((c0 + e.s.N) * B) : ℕ))).2 (by
    push_cast
    linarith [show (0 : ℤ) ≤ ε * (c0 * B) by positivity]))
  rwa [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel_left, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul,
    E.val_exists_of_mvpoly_poly_lem.2.2.2.1, mul_comm] at this
end PureShimura.MatrixLinearNs1452.CoreArithmeticNs1874
