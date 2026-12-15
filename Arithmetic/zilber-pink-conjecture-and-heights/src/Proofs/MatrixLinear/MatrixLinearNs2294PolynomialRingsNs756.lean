import Proofs.MatrixLinear.MatrixLinearNs2294MatrixMatrix222
import Proofs.MatrixLinear.MatrixLinearNs1720MatrixSumEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452 PureShimura.LT.A CoreArithmeticNs1734 Complex Filter Topology
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {D : PolynomialRingsNs280} {l : ℕ} {𝔱 : MatrixLinearNs1520 D.n} {H : ArtinGaloisNs1828 D.n l} {P : CoreArithmeticNs1920 D.n ℂ} {σ τ : LinearRecurrenceNs94} {i j k o o' : Fin D.n} {x : IsPolynomialRingsEqPred490 D.n ℂ}

variable (P σ i j) in
abbrev PolynomialRingsNs756 : Prop := (P⁻¹ * P.map σ) i j ≠ 0
variable (P x) in
def MatrixLinearNs2466 : Prop := ∀ σ : LinearRecurrenceNs94, S σ (P *ᵥ x) = P *ᵥ x
theorem matrix_linear_lt_lem_238 : S σ (artin_galois_le_lem_2990 j) = artin_galois_le_lem_2990 j := funext fun i => show σ (artin_galois_le_lem_2990 j i) = _ by by_cases e : i = j <;> simp [e]
theorem matrix_linear_mem_lem_2242 (s : Std H) {ν h h'} (a : MatrixLinearNs44 H ν h) (b : MatrixLinearNs44 H ν h') : h = h' :=
  sub_eq_zero.1 (matrix_linear_eq_zero_lem_1126 s (sub_mem a.1 b.1) fun i _ _ => by rw [map_sub, a.2, b.2, sub_self])
theorem matrix_linear_eq_lem_12720 (c : x ∈ IsMatrixLinearExistsPred476 H) : polynomial_rings_exists_lem_10 H i (S σ x) = σ (polynomial_rings_exists_lem_10 H i x) := smul_left_injective ℂ (matrix_linear_ne_zero_lem_258 (i := i)) (by
  simp only [← matrix_eq_lem_1394 (matrix_linear_mem_lem_2678 σ c)]
  rw [← matrix_linear_lt_lem_238 (σ := σ), ← matrix_eq_lem_1498, matrix_eq_lem_1394 c, artin_galois_eq_lem_8172])
theorem matrix_linear_eq_lem_8286 (s : Std H) {ν h} (a : MatrixLinearNs44 H ν h) : S σ h = h := matrix_linear_mem_lem_2242 s ⟨matrix_linear_mem_lem_2678 σ a.1, fun i => by rw [matrix_linear_eq_lem_12720 a.1, a.2, map_intCast]⟩ a
namespace MatrixLinearNs1644
variable (d : MatrixLinearNs1644 D 𝔱 H P)
include d
theorem absDef_436 (σ x) : S σ (P *ᵥ x) = P *ᵥ (P⁻¹ * P.map σ) *ᵥ S σ x := by rw [← mulVec_mulVec, d.IsMatrixDetNeZeroPred8, artin_galois_eq_of_matrix_lem_80]
theorem inj_ne_zero_lem_14 : P *ᵥ artin_galois_le_lem_2990 j ≠ 0 := fun z => matrix_linear_ne_zero_lem_258 (by rw [← d.convex_measure_le_lem_54 (artin_galois_le_lem_2990 _), z, mulVec_zero])
theorem inj : Function.Injective P.mulVec := mulVec_injective_of_isUnit d.un
theorem lin_indep_eq_lem_48 {c : ℂ} (e : S σ (P *ᵥ artin_galois_le_lem_2990 j) = c • P *ᵥ artin_galois_le_lem_2990 i) : PolynomialRingsNs756 P σ i j := fun z => artin_galois_exists_lem_728 (σ := σ) d.inj_ne_zero_lem_14 (by
  have := congrFun (d.inj ((d.absDef_436 σ _).symm.trans (e.trans (mulVec_smul _ _ _).symm))) i
  rw [matrix_linear_lt_lem_238, mulVec_single_one, col_apply, z] at this
  rw [e, show c = 0 by simpa using this.symm, zero_smul])
theorem matrix_linear_exists_lem_1240 (r : PolynomialRingsNs756 P σ i j) (f : H.wt j ≠ 0) : S σ (P *ᵥ artin_galois_le_lem_2990 j) = (P⁻¹ * P.map σ) i j • P *ᵥ artin_galois_le_lem_2990 i := by
  rw [d.absDef_436, matrix_linear_lt_lem_238, (d.sj σ).suppSumDef r ((d.sj σ).matrix_linear_ne_zero_lem_306 r f), mulVec_smul]
theorem matrix_linear_exists_lem_626 (σ j) : ∃ i, PolynomialRingsNs756 P σ i j := by
  by_contra! f
  exact artin_galois_exists_lem_728 (σ := σ) (d.inj_ne_zero_lem_14 (j := j)) (by rw [d.absDef_436, matrix_linear_lt_lem_238, show _ *ᵥ artin_galois_le_lem_2990 j = 0 from funext fun i => by simpa using f i, mulVec_zero])
theorem matrix_linear_ne_zero_lem_326 (r : PolynomialRingsNs756 P σ i j) (r' : PolynomialRingsNs756 P σ k j) (f : H.wt j ≠ 0) : i = k := H.one _ _ ((d.sj σ).matrix_linear_eq_lem_4444 r r' rfl) ((d.sj σ).matrix_linear_ne_zero_lem_306 r f)
theorem matrix_linear_ne_zero_lem_776 (r : PolynomialRingsNs756 P σ i j) (r' : PolynomialRingsNs756 P τ j k) (f : H.wt k ≠ 0) : PolynomialRingsNs756 P (τ.trans σ) i k := d.lin_indep_eq_lem_48 (by
  rw [← artin_galois_eq_lem_6302, d.matrix_linear_exists_lem_1240 r' f, artin_galois_eq_lem_8172, d.matrix_linear_exists_lem_1240 r ((d.sj τ).matrix_linear_ne_zero_lem_306 r' f), smul_smul])
theorem matrix_linear_eq_lem_5076 (r : PolynomialRingsNs756 P σ i j) (f : H.wt j ≠ 0) : PolynomialRingsNs756 P σ.symm j i := d.lin_indep_eq_lem_48 (c := (σ.symm ((P⁻¹ * P.map σ) i j))⁻¹) (by
  rw [← artin_galois_eq_lem_2466 σ (P *ᵥ artin_galois_le_lem_2990 j), d.matrix_linear_exists_lem_1240 r f, artin_galois_eq_lem_8172, inv_smul_smul₀ ((map_ne_zero _).2 r)])
theorem matrix_linear_eq_lem_1546 (e : P.map σ = P) : PolynomialRingsNs756 P σ j j := by simp [PolynomialRingsNs756, e, d.mvpoly_poly_le_of_submodule_lem]
theorem matrix_linear_mem_lem_54 (a : IsPolynomialRingsEqPred490 D.n ℚ) : MatrixLinearNs2466 P (P⁻¹ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a)) := fun σ => by rw [d.IsMatrixDetNeZeroPred8, ← LT.matrix_linear_eq_lem_13572]; exact LT.matrix_linear_eq_lem_2016 σ a
theorem matrix_linear_ne_zero_lem_254 (a : MatrixLinearNs2466 P x) (c : x ∈ IsMatrixLinearExistsPred476 H) (r : PolynomialRingsNs756 P σ i j) : σ (polynomial_rings_exists_lem_10 H j x) = polynomial_rings_exists_lem_10 H i x := by
  rw [← matrix_linear_eq_lem_12720 c, (d.sj σ).artinGaloisDef_934 (matrix_linear_mem_lem_2678 σ c) r, d.inj ((d.absDef_436 σ x).symm.trans (a σ))]
theorem matrix_linear_eq_lem_13234 (a : MatrixLinearNs2466 P x) (r : PolynomialRingsNs756 P σ i j) (f : H.wt j ≠ 0) : S σ (P *ᵥ (x j • artin_galois_le_lem_2990 j)) = P *ᵥ (x i • artin_galois_le_lem_2990 i) := by
  obtain ⟨V, w⟩ := (d.sj σ).IsMvpolyPolyLtPred22
  rw [mulVec_smul, artin_galois_eq_lem_8172, d.matrix_linear_exists_lem_1240 r f, smul_smul, mulVec_smul, ← congrFun (d.inj ((d.absDef_436 σ x).symm.trans (a σ))) i, mul_comm]
  exact congrArg (· • _) (Finset.sum_eq_single (f := fun b => (P⁻¹ * P.map σ) i b * σ (x b)) j (fun b _ u => mul_eq_zero_of_left (not_not.1 fun z => u
    (H.one _ _ ((w _ _ r).trans (w _ _ z).symm) f).symm) _) fun u => (u (Finset.mem_univ _)).elim).symm
theorem matrix_linear_ne_zero_lem_58 {y} (m : y ∈ matrixLinearDef_666 𝔱) : star (polynomial_rings_exists_lem_10 H j (P⁻¹ *ᵥ mvpoly_poly_eq_lem_10 y)) = -polynomial_rings_exists_lem_10 H j (P⁻¹ *ᵥ mvpoly_poly_eq_lem_10 y) :=
  (LT.mvpolyPolySumDef_28 D.mem (inj_ne_zero_lem_10 ((inj_eq_lem_266 _ _).trans ((M.artin_galois_eq_zero_lem_244 d.matrix_linear_mem_of_mvpoly_poly_lem_134 _ (M.matrix_linear_iff_lem_426 d.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2) _ (M.matrix_linear_iff_lem_426 m)).trans
    (funext fun _ => ofReal_zero.symm))))).1 d.inj_ne_zero_lem_14 (by
      conv_lhs => rw [← d.IsMatrixDetNeZeroPred8 (mvpoly_poly_eq_lem_10 y)]
      rw [← artin_galois_eq_lem_5694, ← d.artinGaloisDef_58, matrix_eq_lem_1394 (d.matrix_deriv_coeff_eq_lem (M.matrix_linear_iff_lem_426 m)), mulVec_smul])
theorem matrix_linear_eq_lem_6300 (f : H.wt j ≠ 0) (e : H.wt j + H.wt k = 0) : PolynomialRingsNs756 P val_lt_lem_128 k j := by
  obtain ⟨i, r⟩ := d.matrix_linear_exists_lem_626 val_lt_lem_128 j
  obtain ⟨y, m, -, u⟩ := matrixDef_8 d.σ
  have := M.submodule_le_lem_38 (W := LinearMap.eqLocus (polynomial_rings_exists_lem_10 H k ∘ₗ P⁻¹.mulVecLin) (polynomial_rings_exists_lem_10 H i ∘ₗ P⁻¹.mulVecLin)) (fun t b => by
    have c := d.matrix_deriv_coeff_eq_lem (M.matrix_linear_iff_lem_426 (submodule_iff_lem_144 b))
    rw [LT.matrix_linear_eq_lem_13572]
    exact (poly_nat_deg_eq_lem_26 d.σ c e).trans ((d.matrix_linear_ne_zero_lem_58 (submodule_iff_lem_144 b)).symm.trans (d.matrix_linear_ne_zero_lem_254 (d.matrix_linear_mem_lem_54 t) c r))) ((d.matrix_linear_le_lem_378 y).2 m)
  rwa [H.one _ _ (u k i (by simpa only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, d.convex_measure_le_lem_54] using this)) (MatrixLinearNs2.matrix_linear_ne_zero_lem_768 e f)]
theorem matrix_linear_exists_lem_898 : ∃ a ∈ 𝔱, ∀ o, H.wt o ≠ 0 → polynomial_rings_exists_lem_10 H o (P⁻¹ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a)) ≠ 0 := by
  obtain ⟨y, m, u, -⟩ := matrixDef_8 d.σ
  obtain ⟨a, b⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun o : {o // H.wt o ≠ 0} =>
    LinearMap.ker (((polynomial_rings_exists_lem_10 H o.1 ∘ₗ P⁻¹.mulVecLin).restrictScalars ℚ) ∘ₗ LT.matrixLinearDef_828 _ ∘ₗ 𝔱.subtype)) fun o z => u o.1 o.2 (by
      have := M.submodule_le_lem_38 (W := LinearMap.ker (polynomial_rings_exists_lem_10 H o.1 ∘ₗ P⁻¹.mulVecLin)) (fun t b => LinearMap.mem_ker.2 (LinearMap.congr_fun (LinearMap.ker_eq_top.1 z) ⟨t, b⟩ :)) ((d.matrix_linear_le_lem_378 y).2 m)
      simpa only [LinearMap.mem_ker, LinearMap.comp_apply, mulVecLin_apply, d.convex_measure_le_lem_54] using this)
  exact ⟨a, a.2, fun o f z => b ⟨o, f⟩ (LinearMap.mem_ker.2 (show polynomial_rings_exists_lem_10 H o (P⁻¹ *ᵥ LT.matrixLinearDef_828 _ a.1) = 0 by rwa [LT.matrix_linear_eq_lem_13572]))⟩
variable {s : Finset (Fin D.n)} {op m ν h}
theorem abelian_heights_le_lem_94 (IsCoreArithmeticExistsPred526 : ∀ o, H.wt o ≠ 0 → ∃ W, PolynomialRingsNs1070 D.L W ∧ P *ᵥ artin_galois_le_lem_2990 o ∈ W ∧ ∀ σ, (∃ o', ∃ c : ℂ, (o' = o ∨ H.wt o + H.wt o' = 0) ∧
      S σ (P *ᵥ artin_galois_le_lem_2990 o) = c • P *ᵥ artin_galois_le_lem_2990 o') ∨ ∀ z ∈ W, B D.L (S σ (P *ᵥ artin_galois_le_lem_2990 o)) z = 0) (r : MatrixLinearNs2754 H ∅ op m ν h) (f : H.wt k ≠ 0) :
    ∃ s, MatrixLinearNs2754 H s op m ν h ∧ k ∈ s ∧ ∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ, PolynomialRingsNs756 P σ a k := by
  classical
  obtain ⟨ρ, r1, r2⟩ : ∃ ρ, MatrixLinearNs2.PolynomialRingsNs1660 H ⊤ ρ ∧ 0 < H.wt k ⬝ᵥ ρ := (MatrixLinearNs2.core_arithmetic_eq_lem_14434 d.σ k f (AddSubgroup.mem_top _)).lt_or_gt.elim
    (fun a => ⟨_, (MatrixLinearNs2.core_arithmetic_eq_lem_14434 d.σ).mvpoly_poly_eq_lem_14, by rwa [dotProduct_neg, neg_pos]⟩) fun a => ⟨_, MatrixLinearNs2.core_arithmetic_eq_lem_14434 d.σ, a⟩
  have cl : ∀ a b, (∃ σ, PolynomialRingsNs756 P σ a k) → b = a ∨ b = op a → ∃ σ, PolynomialRingsNs756 P σ b k := fun a b ⟨σ, u⟩ e => e.elim (fun e => ⟨σ, e ▸ u⟩) fun e =>
    have g := (d.sj σ).matrix_linear_ne_zero_lem_306 u f
    ⟨_, d.matrix_linear_ne_zero_lem_776 (d.matrix_linear_eq_lem_6300 g (e ▸ (r.artin_galois_exists_lem_268 a g).matrix_linear_eq_lem_3368)) u f⟩
  have pm : ∀ a b, H.wt a ≠ 0 → b = a ∨ b = op a → H.wt b = H.wt a ∨ H.wt b = -H.wt a := fun a b g e =>
    e.imp (congrArg _) fun e : b = op a => e ▸ (r.artin_galois_exists_lem_268 a g).mvpoly_poly_eq_lem_14
  refine ⟨Finset.univ.filter fun o => (∃ σ, PolynomialRingsNs756 P σ o k) ∧ 0 < H.wt o ⬝ᵥ ρ, ⟨r.σ, r.artin_galois_exists_lem_268, r.co, fun o u => MatrixLinearNs2.matrix_linear_exists_lem_420 (Finset.mem_filter.1 u).2.2.ne',
    fun o u o' u' ne a b v matrix_linear_eq_lem_13958 eb' => ?_⟩, by simpa [r2] using ⟨_, d.matrix_linear_eq_lem_1546 (σ := .refl ℂ) rfl⟩, fun a =>
      ⟨fun ⟨o, u, e⟩ => cl o a (Finset.mem_filter.1 u).2.1 e, fun ⟨σ, u⟩ => ?_⟩⟩
  · obtain ⟨-, u, p⟩ := Finset.mem_filter.1 u
    obtain ⟨-, u', p'⟩ := Finset.mem_filter.1 u'
    obtain ⟨σ, matrixLinearDef_96⟩ := cl o a u matrix_linear_eq_lem_13958
    obtain ⟨τ, ub⟩ := cl o' b u' eb'
    have g := (d.sj τ).matrix_linear_ne_zero_lem_306 ub f
    have t := d.matrix_linear_ne_zero_lem_776 matrixLinearDef_96 (d.matrix_linear_eq_lem_5076 ub f) g
    obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := IsCoreArithmeticExistsPred526 b g
    rcases complexAnalyticDef_128 (τ.symm.trans σ) with ⟨c, z, e, w⟩ | w
    · obtain rfl := d.matrix_linear_ne_zero_lem_326 t (d.lin_indep_eq_lem_48 w) g
      have e' : H.wt a = H.wt b ∨ H.wt a = -H.wt b := e.imp (congrArg _) eq_neg_of_add_eq_zero_right
      refine (ne (H.one _ _ (Or.resolve_right (b := H.wt o = -H.wt o') ?_ fun q => ?_) (MatrixLinearNs2.matrix_linear_exists_lem_420 p.ne'))).elim
      · rcases pm _ _ (MatrixLinearNs2.matrix_linear_exists_lem_420 p.ne') matrix_linear_eq_lem_13958 with e1 | e1 <;> rcases pm _ _ (MatrixLinearNs2.matrix_linear_exists_lem_420 p'.ne') eb' with e2 | e2 <;>
          simpa [e1, e2, neg_eq_iff_eq_neg, or_comm] using e'
      · rw [q, neg_dotProduct] at p; omega
    · have := w _ (det_sum_eq_of_matrix_lem (P *ᵥ artin_galois_le_lem_2990 b) (P *ᵥ v) ▸ neg_mem (abelianHeightsDef_260 _ _ complexAnalyticDef_38))
      rw [d.matrix_linear_exists_lem_1240 t g, map_smul, LinearMap.smul_apply, ← d.artinGaloisDef_58, ← d.artinGaloisDef_58] at this
      exact d.inj (((smul_eq_zero.1 this).resolve_left t).trans (mulVec_zero _).symm)
  · have g := (d.sj σ).matrix_linear_ne_zero_lem_306 u f
    have c := r.artin_galois_exists_lem_268 a g
    rcases (r1 a g (AddSubgroup.mem_top _)).lt_or_gt with e | e
    · exact ⟨op a, Finset.mem_filter.2 ⟨Finset.mem_univ _, cl a _ ⟨σ, u⟩ (.inr rfl), by rwa [c.mvpoly_poly_eq_lem_14, neg_dotProduct, neg_pos]⟩,
        .inr (H.one _ _ (by rw [(r.artin_galois_exists_lem_268 _ c.matrix_linear_ne_zero_lem_6).mvpoly_poly_eq_lem_14, c.mvpoly_poly_eq_lem_14, neg_neg]) g)⟩
    · exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨σ, u⟩, e⟩, .inl rfl⟩
variable (r : MatrixLinearNs2754 H s op m ν h)
include r
theorem artinGaloisDef_1372 {x₀ y : IsPolynomialRingsEqPred490 D.n ℂ} (a₀ : MatrixLinearNs2466 P x₀) (c : x₀ ∈ IsMatrixLinearExistsPred476 H) (a : MatrixLinearNs2466 P y) (u : o ∈ s) (u' : o' ∈ s) (e : PolynomialRingsNs756 P σ o' o ∨ PolynomialRingsNs756 P σ (op o') o) :
    S σ (P *ᵥ (polynomial_rings_exists_lem_10 H o x₀ • h o)) = P *ᵥ (polynomial_rings_exists_lem_10 H o' x₀ • h o') ∧
    S σ (P *ᵥ (y o • artin_galois_le_lem_2990 o + y (op o) • artin_galois_le_lem_2990 (op o))) = P *ᵥ (y o' • artin_galois_le_lem_2990 o' + y (op o') • artin_galois_le_lem_2990 (op o')) ∧
    σ (polynomial_rings_exists_lem_10 H o x₀) ^ 2 = polynomial_rings_exists_lem_10 H o' x₀ ^ 2 ∧ σ (m o / 2 * y o * y (op o)) = m o' / 2 * y o' * y (op o') := by
  have c0 := r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u)
  have k : ∀ {a b μ ν' h'}, MatrixLinearNs510 H a b μ ν' → MatrixLinearNs44 H ν' h' → PolynomialRingsNs756 P σ a o → S σ (P *ᵥ (polynomial_rings_exists_lem_10 H o x₀ • h o)) = P *ᵥ (polynomial_rings_exists_lem_10 H a x₀ • h') ∧
      S σ (P *ᵥ (y o • artin_galois_le_lem_2990 o + y (op o) • artin_galois_le_lem_2990 (op o))) = P *ᵥ (y a • artin_galois_le_lem_2990 a + y b • artin_galois_le_lem_2990 b) ∧
      σ (polynomial_rings_exists_lem_10 H o x₀) ^ 2 = polynomial_rings_exists_lem_10 H a x₀ ^ 2 ∧ σ (m o / 2 * y o * y (op o)) = μ / 2 * y a * y b := fun {a' b μ ν' h'} c1 co e => by
    have linear_recurrence_eq_lem_486 : S σ (P *ᵥ h o) = P *ᵥ h' := by rw [d.absDef_436, matrix_linear_eq_lem_8286 d.σ (r.co o), (d.sj σ).diff_deriv_sum_eq_lem_2 e c1 c0 co (r.co o)]
    have linear_recurrence_eq_lem_500 := d.matrix_linear_eq_lem_13234 a e c0.polynomial_rings_prop_lem_12
    have linear_recurrence_eq_lem_320 := d.matrix_linear_eq_lem_13234 a ((d.sj σ).matrix_linear_eq_lem_3368 e c1.polynomial_rings_prop_lem_12 c1.matrix_linear_eq_lem_3368 c0.matrix_linear_eq_lem_3368) c0.matrix_linear_ne_zero_lem_6
    have linear_recurrence_eq_lem_844 := matrix_eq_lem_1498 (L := D.L) σ (P *ᵥ (y o • artin_galois_le_lem_2990 o)) (P *ᵥ (y (op o) • artin_galois_le_lem_2990 (op o)))
    simp only [linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, ← d.artinGaloisDef_58 _ _, map_smul (B H.L), map_smul (B H.L _), LinearMap.smul_apply, r.coreArithmeticDef_570 u, matrix_eq_lem_1752 d.σ c1 co, smul_smul] at linear_recurrence_eq_lem_844
    rw [mulVec_smul, artin_galois_eq_lem_8172, linear_recurrence_eq_lem_486, ← mulVec_smul] at linear_recurrence_eq_lem_844
    have linear_recurrence_eq_lem_372 := congrArg (polynomial_rings_exists_lem_10 H a') (d.inj linear_recurrence_eq_lem_844)
    rw [map_smul, map_smul, co.2, c1.two] at linear_recurrence_eq_lem_372
    refine ⟨by rw [mulVec_smul, artin_galois_eq_lem_8172, linear_recurrence_eq_lem_486, d.matrix_linear_ne_zero_lem_254 a₀ c e, mulVec_smul], by rw [mulVec_add, map_add, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, mulVec_add],
      by rw [d.matrix_linear_ne_zero_lem_254 a₀ c e], ?_⟩
    convert smul_left_injective ℂ (by norm_num) linear_recurrence_eq_lem_372 using 1
    exacts [congrArg _ (by ring), by ring]
  have c1 := r.artin_galois_exists_lem_268 o' (r.IsMvpolyPolyCoeffNeZeroPred o' u')
  refine e.elim (k c1 (r.co o')) fun e => ?_
  have := k c1.symm (h' := -h o') ⟨neg_mem (r.co o').1, fun i => by rw [map_neg, (r.co o').2, dotProduct_neg, Int.cast_neg]⟩ e
  rwa [poly_nat_deg_eq_lem_26 d.σ c c1.matrix_linear_eq_lem_3368, neg_smul_neg, neg_sq, add_comm (y (op o') • _), mul_right_comm _ (y (op o'))] at this
theorem sum_ne_zero_of_abs_lem {a₀} {y : IsPolynomialRingsEqPred490 D.n ℂ} (m₀ : a₀ ∈ 𝔱) (n₀ : ∀ o ∈ s, polynomial_rings_exists_lem_10 H o (P⁻¹ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a₀)) ≠ 0) (a : MatrixLinearNs2466 P y) : ∀ᶠ ε : ℝ in 𝓝 0,
    ∃ y₁ ∈ D.X, ∃ z : Fin D.n → ℂ, (∀ o ∈ s, z o ^ 2 = polynomial_rings_exists_lem_10 H o (P⁻¹ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a₀)) ^ 2 + ε ^ 2 * (m o / 2 * y o * y (op o))) ∧
      mvpoly_poly_eq_lem_10 y₁ = P *ᵥ (P⁻¹ *ᵥ mvpoly_poly_eq_lem_10 D.y₀ + ∑ o ∈ s, (polynomial_rings_exists_lem_10 H o (P⁻¹ *ᵥ mvpoly_poly_eq_lem_10 D.y₀) / 2) •
        ((z o)⁻¹ • (polynomial_rings_exists_lem_10 H o (P⁻¹ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a₀)) • h o + (ε * y o) • artin_galois_le_lem_2990 o + (ε * y (op o)) • artin_galois_le_lem_2990 (op o)) - h o)) := by
  have c := d.matrix_deriv_coeff_eq_lem (M.matrix_linear_iff_lem_426 (submodule_iff_lem_144 m₀))
  have i0 := fun o => d.matrix_linear_ne_zero_lem_58 (j := o) (submodule_iff_lem_144 m₀)
  have h_ne_zero_hyp_1068 := d.matrix_linear_mem_lem_54 a₀
  generalize P⁻¹ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a₀) = x₀ at *
  have t := fun o u => d.artinGaloisDef_1372 r h_ne_zero_hyp_1068 c a u u (.inr (d.matrix_linear_eq_lem_6300 (r.IsMvpolyPolyCoeffNeZeroPred o u) (r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u)).matrix_linear_eq_lem_3368))
  choose! K hK using fun o u => log_le_lem (t o u).1
  choose! R hR using fun o u => log_le_lem (t o u).2.1
  choose! w hw using fun o u => conj_eq_iff_real.1 (show starRingEnd ℂ (m o / 2 * y o * y (op o) / polynomial_rings_exists_lem_10 H o x₀ ^ 2) = _ by
    rw [map_div₀, map_pow]; exact congrArg₂ _ (t o u).2.2.2 (t o u).2.2.1)
  choose b hb using fun o => conj_eq_iff_real.1 (show starRingEnd ℂ (polynomial_rings_exists_lem_10 H o (P⁻¹ *ᵥ mvpoly_poly_eq_lem_10 D.y₀) / polynomial_rings_exists_lem_10 H o x₀) = _ by
    rw [map_div₀, starRingEnd_apply, starRingEnd_apply, i0, d.matrix_linear_ne_zero_lem_58 d.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2, neg_div_neg_eq])
  let f : ℝ → IsPolynomialRingsEqPred490 D.n ℝ := fun ε => D.y₀ + ∑ o ∈ s, (b o / 2) • ((√(1 + ε ^ 2 * w o))⁻¹ • (K o + ε • R o) - K o)
  have linear_recurrence_eq_lem_96 : f 0 = D.y₀ := by simp [f]
  have cf : ∀ ε, (∀ o, 0 < 1 + ε ^ 2 * w o) → ContinuousAt f ε := fun ε p => continuousAt_const.add (tendsto_finset_sum _ fun o _ => by
    have := (Real.sqrt_pos.2 (p o)).ne'
    exact show ContinuousAt (fun ε : ℝ => (b o / 2) • ((√(1 + ε ^ 2 * w o))⁻¹ • (K o + ε • R o) - K o)) ε by fun_prop (disch := assumption))
  have e1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ o, 0 < 1 + ε ^ 2 * w o := eventually_all.2 fun o =>
    ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (by simp)
  have k : ∀ ε : ℝ, (∀ o, 0 < 1 + ε ^ 2 * w o) → (∀ o ∈ s, (polynomial_rings_exists_lem_10 H o x₀ * √(1 + ε ^ 2 * w o)) ^ 2 = polynomial_rings_exists_lem_10 H o x₀ ^ 2 + ε ^ 2 * (m o / 2 * y o * y (op o))) ∧
      mvpoly_poly_eq_lem_10 (f ε) = P *ᵥ (P⁻¹ *ᵥ mvpoly_poly_eq_lem_10 D.y₀ + ∑ o ∈ s, (polynomial_rings_exists_lem_10 H o (P⁻¹ *ᵥ mvpoly_poly_eq_lem_10 D.y₀) / 2) •
        ((polynomial_rings_exists_lem_10 H o x₀ * √(1 + ε ^ 2 * w o))⁻¹ • (polynomial_rings_exists_lem_10 H o x₀ • h o + (ε * y o) • artin_galois_le_lem_2990 o + (ε * y (op o)) • artin_galois_le_lem_2990 (op o)) - h o)) := fun ε p =>
    ⟨fun o u => by
      rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (p o).le, (div_eq_iff (pow_ne_zero 2 (n₀ o u))).1 (hw o u)]; push_cast; ring, by
      rw [mulVec_add, d.IsMatrixDetNeZeroPred8, mulVec_sum, show mvpoly_poly_eq_lem_10 (f ε) = mvpoly_poly_eq_lem_10 D.y₀ + ∑ o ∈ s, (b o / 2 : ℂ) • ((√(1 + ε ^ 2 * w o) : ℂ)⁻¹ •
        (mvpoly_poly_eq_lem_10 (K o) + (ε : ℂ) • mvpoly_poly_eq_lem_10 (R o)) - mvpoly_poly_eq_lem_10 (K o)) from funext fun i => by simp [f, mvpoly_poly_eq_lem_10]]
      refine congrArg _ (Finset.sum_congr rfl fun o u => ?_)
      have := n₀ o u
      have : (√(1 + ε ^ 2 * w o) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (p o)).ne'
      simp only [hK o u, hR o u, (div_eq_iff (n₀ o u)).1 (hb o), mulVec_add, mulVec_sub, mulVec_smul]
      match_scalars <;> field_simp⟩
  obtain ⟨δ, δ0, e2⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and ((cf 0 fun o => by simp).eventually (linear_recurrence_eq_lem_96 ▸ E.MatrixLinearNs1720.cont_eventually_lem_22 D.mem)))
  refine eventually_of_mem (Metric.ball_mem_nhds 0 δ0) fun ε u => ⟨f ε, ?_, _, k ε (e2 ε u).1⟩
  refine ((convex_ball 0 δ).isPreconnected.image f fun ε u => (cf ε (e2 ε u).1).continuousWithinAt).subset_connectedComponentIn
    ⟨0, Metric.mem_ball_self δ0, linear_recurrence_eq_lem_96⟩ ?_ ⟨ε, u, rfl⟩
  rintro _ ⟨ε, u, rfl⟩
  obtain ⟨p, q⟩ := e2 ε u
  obtain ⟨g, g1, g2⟩ := r.IsAbsExistsPred256 (A := ⊤) (Ψ := Set.univ) (polynomial_rings_exists_lem_10 H · x₀) (ε * y ·) (fun o => polynomial_rings_exists_lem_10 H o x₀ * √(1 + ε ^ 2 * w o)) fun o v =>
    have := Real.sqrt_pos.2 (p o)
    ⟨trivial, trivial, mul_ne_zero (n₀ o v) (ofReal_ne_zero.2 this.ne'), by
      rw [← mul_add_one]; exact mul_ne_zero (n₀ o v) (by exact_mod_cast (add_pos this one_pos).ne'),
      ((k ε p).1 o v).trans (by ring), trivial, trivial⟩
  have artinGaloisDef_260 := (convexMeasureDef_464 d.σ).1.matrix_linear_prop_lem_1686 (matrix_linear_le_lem_1520 (Λ := ⊤) g1)
  have lm := (d.artinGaloisDef_58.mul (matrix_iff_lem_156.2 artinGaloisDef_260.2)).mul (d.artinGaloisDef_58.core_arithmetic_eq_lem_90 d.r)
  refine ⟨Matrix.map_injective ofReal_injective (show ofRealHom.mapMatrix _ = ofRealHom.mapMatrix _ from ?_), q⟩
  rw [map_pow, map_neg, show ofRealHom.mapMatrix (ad D.L ℝ (f ε)) = _ from (matrix_eq_lem_400 _).symm, (k ε p).2,
    ← g2 _ (d.matrix_deriv_coeff_eq_lem (M.matrix_linear_iff_lem_426 d.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2)), mulVec_mulVec, mulVec_mulVec]
  refine ext_iff_mulVec.2 fun v => ?_
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((d.un.mul artinGaloisDef_260.1).mul (IsUnit.of_mul_eq_one _ d.mvpoly_poly_le_of_submodule_lem)) v
  simp only [pow_three, ← mulVec_mulVec _ (ad _ _ _), neg_mulVec, ← artin_galois_eq_lem_5694, ← lm _ _, M.matrix_linear_eq_lem_12938, mulVec_neg]
end MatrixLinearNs1644
theorem linear_recurrence_le_lem {s op m ν h} (r : MatrixLinearNs2754 H s op m ν h) {P' : CoreArithmeticNs1920 D.n ℂ} (a : MatrixLinearNs2280 H.L D.L P) (e : P * P' = 1) (ζ : Fin D.n → ℂˣ)
    (k : ∀ o ∈ s, ∃ o' ∈ s, ∃ ε : ℤˣ, S σ (P *ᵥ h o) = ((ε : ℤ) : ℂ) • P *ᵥ h o' ∧ σ (ζ o) = (ζ o' ^ (ε : ℤ)).1) :
    (P * diagonal (fun j => ((∏ o ∈ s, ζ o ^ (H.wt j ⬝ᵥ ν o) : ℂˣ) : ℂ)) * P').map σ =
      P * diagonal (fun j => ((∏ o ∈ s, ζ o ^ (H.wt j ⬝ᵥ ν o) : ℂˣ) : ℂ)) * P' := by
  choose! f f1 ε f2 linear_recurrence_eq_lem_228 using k
  have t : ∀ o ∈ s, ∀ i j, (P' * P.map σ) i j ≠ 0 → H.wt j ⬝ᵥ ν o = ε o * H.wt i ⬝ᵥ ν (f o) := fun o u i j z => Int.cast_injective (α := ℂ) (by
    have := matrix_iff_lem_156.1 ((a.core_arithmetic_eq_lem_90 e).mul (a.map σ)) (h o)
    rw [← mulVec_mulVec, ← matrix_linear_eq_lem_8286 (σ := σ) r.σ (r.co o), ← artin_galois_eq_of_matrix_lem_80, f2 o u, matrix_linear_eq_lem_8286 r.σ (r.co o), mulVec_smul, mulVec_mulVec, mul_eq_one_comm.1 e,
      one_mulVec, matrix_linear_eq_zero_lem_1314, matrix_mem_lem_184 (r.co _).1, matrix_mem_lem_184 (r.co _).1, ← diagonal_smul] at this
    simpa only [(r.co _).2, Pi.smul_apply, smul_eq_mul, Int.cast_mul] using matrix_linear_eq_lem_10736.1 this i j z)
  have e' : P.map σ * P'.map σ = 1 := by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _)]
  have inj : ∀ o ∈ s, ∀ o' ∈ s, f o = f o' → o = o' := fun o u o' u' z => by_contra fun ne => by
    obtain ⟨i, b⟩ := MatrixLinearNs2.matrix_exists_lem_158 (g := P' * P.map σ) (g' := P'.map σ * P) (by
      rw [mul_assoc, ← mul_assoc (P.map σ), e', one_mul, mul_eq_one_comm.1 e]) o
    have t1 := t o u i o b
    have t2 := t o' u' i o b
    rw [r.sum_eq_lem_42 u u' ne, ← z] at t2
    rw [(r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o u)).two, (mul_eq_zero.1 t2.symm).resolve_left (ε o').ne_zero] at t1
    omega
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _), ← one_mul (P.map σ), ← e, mul_assoc P, mul_assoc P, matrix_linear_eq_lem_10736.2 fun i j z => ?_,
    mul_assoc, mul_assoc, mul_assoc, e', mul_one, mul_assoc]
  simp only [Units.coe_prod, map_prod]
  refine Finset.prod_bij (fun o _ => f o) f1 inj (fun b u => ?_) fun o u => ?_
  · obtain ⟨o, v, z⟩ := Finset.surj_on_of_inj_on_of_card_le (fun o _ => f o) f1 (fun o o' u u' => inj o u o' u') le_rfl b u
    exact ⟨o, v, z.symm⟩
  · rw [Units.val_zpow_eq_zpow_val, map_zpow₀, linear_recurrence_eq_lem_228 o u, ← Units.val_zpow_eq_zpow_val, ← _root_.zpow_mul, t o u i j z, ← mul_assoc,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
