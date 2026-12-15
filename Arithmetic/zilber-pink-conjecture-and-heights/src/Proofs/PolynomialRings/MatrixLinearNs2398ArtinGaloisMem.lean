import Proofs.MatrixLinear.PMatrixLinearSum
import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.LinearRecurrence.MatrixLinearNs2048LinearRecurrenceIffPart2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.C.MatrixLinearNs2398
open MvPolynomial hiding funext
open PureShimura PureShimura.MatrixLinearNs2048 Fintype
open MatrixLinearNs2048.P (inj_eq_lem_352)
open ArtinGaloisNs1350 (CombinatoricsGraphNs618 AlgebraicNumbers)
open M (polynomial_rings_eq_lem_4492 IsMultiplicativeSpectrumPoint MatrixLinearNs14 ArtinGaloisNs2070 GeneralPosition)
open PolynomialRingsNs274 (polynomial_rings_le_lem_1476 polynomial_rings_eq_lem_1320 mvpoly_poly_le_lem_318 mvpoly_poly_eq_lem_2430 artin_galois_prop_of_mvpoly_poly_lem_46)
open scoped Classical
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {R R' b e j n : ℕ} {F : ℕ → ℕ} {x : T.X} {Φ u : T.R} {f : T.F}

theorem artin_galois_mem_lem_24 {G : Subgroup T.G} {z : ℂ} (h : Val G x f z) (q : T.φ f * T.ι u = T.ι Φ) : z * T.ev x u = T.ev x Φ := by
  obtain ⟨_, p, -, g, -, -, -, matrixLinearDef_936, a, c⟩ := h
  refine mul_right_cancel₀ matrixLinearDef_936 ?_
  rw [mul_right_comm, c, ← map_mul, ← map_mul]
  exact congrArg _ (inj_eq_lem_352 (by rw [map_mul, map_mul, ← a, ← q, mul_right_comm]))
theorem mvpolyPolySumDef (h : GeneralPosition x) : ∃ ε, CoreArithmeticNs4008 x ε := by
  obtain ⟨L, ε, a, -⟩ := linear_recurrence_ne_zero_lem_10 T ⊥ x
  have : ∀ f, f ∈ L := fun f => by
    obtain ⟨j, p, g, p1, g1, e⟩ := (T.matrix_linear_iff_lem_150 _).1 ⟨f, rfl⟩
    obtain rfl | matrixLinearDef_936 := eq_or_ne g 0
    · rw [(map_eq_zero T.φ).1 (e.trans (by simp))]; exact L.zero_mem
    have := (map_ne_zero_iff _ h).2 matrixLinearDef_936
    exact ((a f _).1 ⟨j, p, linear_recurrence_mem_lem_26 p, g, linear_recurrence_mem_lem_26 g, p1, g1, this, e ▸ div_mul_cancel₀ _ ((map_ne_zero_iff _ inj_eq_lem_352).2 matrixLinearDef_936),
      div_mul_cancel₀ _ this⟩).1
  exact ⟨ε.comp ((RingHom.id _).codRestrict L this), h, fun f => (a f _).2 ⟨this f, rfl⟩⟩
theorem polynomial_rings_le_lem_500 (h : MatrixLinearNs14 m R) (l : R ≤ R') : MatrixLinearNs14 m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, fun w a w' a' q => h.2.2.2.2.2 w a w' a' fun P Q p r => q P Q (polynomial_rings_eq_lem_1320 p l) (polynomial_rings_eq_lem_1320 r l)⟩
theorem polynomial_rings_eq_lem_2570 (h : IsMultiplicativeSpectrumPoint m R Φ) (l : R ≤ R') : IsMultiplicativeSpectrumPoint m R' Φ := h.imp fun _ q => ⟨polynomial_rings_eq_lem_1320 q.1 l, q.2⟩
theorem polynomial_rings_ne_zero_lem_438 (h : MatrixLinearNs14 m b) : MatrixLinearNs290 b fun j => IsMultiplicativeSpectrumPoint m (A j b) := mvpoly_poly_deriv_eq_lem_68 (c := algebraMap AlgebraicNumbers T.R) (ρ := m.z) h.1 h.2.1
theorem polynomial_rings_ne_zero_lem_174 (h : T.ev x u ≠ 0) : T.ι u ≠ 0 := (map_ne_zero_iff _ inj_eq_lem_352).2 fun z => h (by rw [z, map_zero])
theorem polynomial_rings_exists_lem_738 {a : MatrixLinearNs1998 m n} (h : a.ArtinGaloisNs846 x) : polynomial_rings_eq_lem_4492 m x (a.I 0) ≠ 0 ∧ T.ev x (m.J a.I) ≠ 0 := mul_ne_zero_iff.1 ((map_mul _ _ _).symm.trans_ne h)
theorem mvpolyPolyCoeffDef_20 {i : m.κ} (z : T.ι (m.z i) ≠ 0) (h : IsMultiplicativeSpectrumPoint m (A j b) Φ) (d : T.PolynomialRingsNs64 e Φ) :
    ∃ y, T.φ y * T.ι (m.z i) ^ e = T.ι Φ ∧ PolynomialRingsNs782 b (linearRecurrenceDef_74 T) (linearRecurrenceDef_148 m i) j y := by
  obtain ⟨P, p, rfl⟩ := h
  obtain ⟨h1, h2⟩ := linear_recurrence_eq_zero_of_sum_lem_2 d (fun i => mvpoly_poly_prop_lem_308 m (homogeneousComponent_isHomogeneous i P))
    (show _ = ∑ i ∈ Finset.range (P.totalDegree + 1), _ by rw [← map_sum, sum_homogeneousComponent])
  have s : ∀ a, (homogeneousComponent e P).coeff a = 0 ∨ (homogeneousComponent e P).coeff a = P.coeff a := fun a => by
    rw [coeff_homogeneousComponent]; split_ifs <;> simp
  refine ⟨mvpolyPolyDef_82 m i (homogeneousComponent e P), ?_, _, ⟨(Finset.sup_mono fun a v => mem_support_iff.2 fun w => mem_support_iff.1 v
    ((s a).elim id (·.trans w))).trans p.1, fun a => (s a).elim (· ▸ PolynomialRingsNs274.polynomial_rings_le_lem_102 (PolynomialRingsNs274.abs_le_lem_52 (p.2 a))) (· ▸ p.2 a)⟩, rfl⟩
  rw [mvpoly_poly_eq_lem_1500 m i z (homogeneousComponent_isHomogeneous e P), div_mul_cancel₀ _ (pow_ne_zero _ z)]
  by_cases l : e ∈ Finset.range (P.totalDegree + 1)
  · rw [h1 e l, if_pos rfl]
  · rw [h2 l, homogeneousComponent_eq_zero _ _ (by simpa using l), map_zero]
theorem mvpoly_poly_eq_lem_74 (c : m.κ →₀ ℕ) : m.prod_eq_lem_2 c = aeval m.z (monomial c (1 : AlgebraicNumbers)) := by rw [aeval_monomial, map_one, one_mul]; rfl
theorem tot_deg_eq_lem (h : MatrixLinearNs14 m b) {c} (k : c ∈ m.χ) : PolynomialRingsNs8 b (monomial c (1 : AlgebraicNumbers)) :=
  ⟨(isHomogeneous_monomial _ (m.deg_lt_fld_2.2 c k)).totalDegree_le.trans h.2.2.1, PolynomialRingsNs274.mvpoly_poly_coeff_eq_lem_172 ((mvpoly_poly_le_lem_20 h.1).coeff_exists_lem_24 (j := 0) (.inr (.inl rfl))) _⟩
theorem polynomial_rings_eq_lem_6700 (a : MatrixLinearNs1998 m n) (h : a.ArtinGaloisNs846 x) : T.PolynomialRingsNs64 (T.k * (T.n + 1) + 1) (m.J a.I) := by
  obtain ⟨I, rfl, t, d, ht⟩ := a
  exact linear_recurrence_prop_lem_192 m I t (fun b => (ht b).1) fun z => h (by rw [z, mul_zero, map_zero])
theorem polynomial_rings_exists_lem_14 (g : PolynomialRingsNs712 F) (core_arithmetic_eq_lem_22208 : M.IsPolynomialRingsExistsPred142 F) (polynomial_rings_eq_lem_3392 : IsMvpolyPolyTotDegExistsPred8 F) (artinGaloisDef_934 : M.IsMatrixLinearExistsPred330 F) (s : ArtinGaloisNs2070 m R) (a : MatrixLinearNs1998 m n) (h : a.ArtinGaloisNs846 x) (i l) : ∃ r,
    T.PolynomialRingsNs64 (T.k * (T.n + 1) + 1) r ∧ IsMultiplicativeSpectrumPoint m (F^[8] R) r ∧ T.φ (a.d i (linearRecurrenceDef_148 m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r := by
  obtain ⟨r, r1, r2, matrix_linear_le_lem_238⟩ : ∃ r ∈ T.polynomial_rings_exists_lem m.Γ, T.PolynomialRingsNs64 (T.k * (T.n + 1) + 1) r ∧ T.φ (a.d i (linearRecurrenceDef_148 m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r := by
    obtain ⟨I, rfl, t, d, ht⟩ := a
    exact linear_recurrence_exists_lem_44 m I t d (fun b => (ht b).1) (fun i b => (ht b).2 i) x h i l
  obtain ⟨ξ, ge⟩ := (core_arithmetic_eq_lem_22208 T m R s.1).2.1
  obtain ⟨ε, p⟩ := mvpolyPolySumDef ge
  have s' := fun j : ℕ => polynomial_rings_le_lem_500 s.1 (J.abs_le_of_mono_lem_12 g j.zero_le R)
  have st := fun j => (Function.iterate_succ_apply' F j R).ge
  have v : a.ArtinGaloisNs846 ξ := (map_ne_zero_iff _ ge).2 fun z => h (by rw [z, map_zero])
  have v0 := (polynomial_rings_exists_lem_738 v).1
  have o := le_trans (by decide : 1 ≤ 65536) s.1.1
  have t : K.R.CoreArithmeticNs3162 R (polynomial_rings_eq_lem_4492 m ξ) (ε (linearRecurrenceDef_148 m (a.I 0) l)) :=
    ⟨Polynomial.C (X (a.I 0)) * Polynomial.X + Polynomial.C (-X l), Polynomial.natDegree_linear_le.trans o,
      fun k => by
        rcases k with _ | _ | k
        · simpa using show PolynomialRingsNs8 R (-X l : MvPolynomial m.κ AlgebraicNumbers) from ⟨by simpa using o, fun a => by
            rw [coeff_neg, coeff_X]; exact (mvpoly_poly_le_lem_20 s.1.1).coeff_exists_lem_24 (j := 0) (by split_ifs <;> simp)⟩
        · simpa using mvpoly_poly_eq_lem_2430 o (a.I 0)
        · simpa [Polynomial.coeff_X] using mvpoly_poly_le_lem_318 (σ := m.κ) (PolynomialRingsNs274.polynomial_rings_le_lem_102 (K := AlgebraicNumbers) o), by
        rw [Polynomial.eval₂_add, Polynomial.eval₂_mul_X, Polynomial.eval₂_C, Polynomial.eval₂_C, map_neg, add_neg_eq_zero, mul_comm]
        simpa only [RingHom.coe_coe, aeval_X, polynomial_rings_eq_lem_4492] using artin_galois_mem_lem_24 (p.2 _) ((congrArg (· * _) (sum_mem_lem_242 m (a.I 0) l)).trans
          (div_mul_cancel₀ _ (polynomial_rings_ne_zero_lem_174 v0))), fun z => v0 (by simpa using congrArg (·.coeff 1) z)⟩
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ : K.R.CoreArithmeticNs3162 (F^[3] R) (polynomial_rings_eq_lem_4492 m ξ) (ε (a.d i (linearRecurrenceDef_148 m (a.I 0) l))) := K.R.artin_galois_eq_lem_8528 (K.R.abs_eq_lem_924
    (polynomial_rings_eq_lem_3392 T m _ (s' 2) ξ ε p n a i _ v (K.R.abs_eq_lem_924 (K.R.polynomial_rings_eq_lem_2256 s.1.1 s.1.2.1 t) (PolynomialRingsNs736.artin_galois_le_lem_1066 (i := 0) g R))) (st 2)) ()
  obtain ⟨P, p1, p2⟩ := s.2 a.I
  have c := mvpoly_poly_exists_lem_134 (K := AlgebraicNumbers) (s' 3).1 (s' 3).2.1
  have w : aeval (polynomial_rings_eq_lem_4492 m ξ) P = T.ev ξ (m.J a.I) := by rw [p2, mvpoly_poly_eq_lem_1372]; rfl
  have B := s.1.1
  refine ⟨r, r2, polynomial_rings_eq_lem_2570 (((artinGaloisDef_934 T m _ (s' 7) r).2 ?_).2.2.1 _ ((ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred s.1.2.2.2.2.1) (ArtinGaloisNs2270.ad B (j := 0) s.1.2.2.2.1 o))
    (ArtinGaloisNs2270.IsIdealAbsExistsPred o)).trans (PolynomialRingsNs736.artin_galois_le_lem_1066 (i := 0) g R)) r2 r1) (st 7), matrix_linear_le_lem_238⟩
  rw [Function.iterate_succ_apply']
  refine (artinGaloisDef_934 T m _ (s' 6) r).1 ξ ge (K.R.abs_eq_lem_924 (K.R.polynomial_rings_eq_lem_2256 (s' 4).1 (s' 4).2.1 ⟨q.scaleRoots P, (q.natDegree_scaleRoots P).trans_le
    (witt_subspace_eq_lem_336.trans (J.abs_le_of_mono_lem_12 g (by decide) R)), fun k => ?_, ?_, fun z => core_arithmetic_exists_lem_1208 (Polynomial.ext fun k => ?_)⟩) (PolynomialRingsNs736.artin_galois_le_lem_1066 g R))
  · exact polynomial_rings_eq_lem_1320 (q.coeff_scaleRoots P k ▸ c.mul (c.le (i := 0) (core_arithmetic_exists_lem_182 k)) (c.pow (j := 0) (polynomial_rings_eq_lem_1320 p1 (J.abs_le_of_mono_lem_12 g (a := 0) (by decide) R))
      ((Nat.sub_le _ _).trans witt_subspace_eq_lem_336))) (PolynomialRingsNs736.artin_galois_le_lem_1066 g R)
  · rw [← artin_galois_mem_lem_24 (p.2 _) matrix_linear_le_lem_238, mul_comm, ← w]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ matrix_linear_ne_zero_lem_334
  · simpa [w, (polynomial_rings_exists_lem_738 v).2] using congrArg (·.coeff k) z
section
variable {B σ : Type} [CommRing B] [Fintype σ] {q : Fin 2 → AlgebraicNumbers}
theorem conv (g : ContainsSpecialLinear R') (n : card (Fin 2 ⊕ σ) ≤ R') (l : A j b ≤ R') (h : ∀ z, PolynomialRingsNs410 (A j b) z → MatrixLinearNs2678 R' q z) {c : AlgebraicNumbers →+* B} {ρ : σ → B}
    {y : B} (p : PolynomialRingsNs782 b c ρ j y) : MatrixLinearNs2678 (A 4 R') (Sum.elim (c ∘ q) ρ) y := by
  obtain ⟨P, p, rfl⟩ := p
  obtain ⟨Q, u, v⟩ := (mvpoly_poly_deriv_eq_lem_68 (c := algebraMap ℤ B) (ρ := Sum.elim (c ∘ q) ρ) g n).ev (j := 0) (f := c) (g := ρ)
    ((Fintype.card_le_of_injective _ Sum.inr_injective).trans n) (p.1.trans l) (fun a =>
      let ⟨Q, u, v⟩ := h _ (p.2 a)
      (congrArg (PolynomialRingsNs782 R' · (Sum.elim (c ∘ q) ρ) 0 _) (RingHom.ext_int _ _)).mp (matrix_linear_prop_of_inj_lem_44 (c := algebraMap ℤ AlgebraicNumbers) (ρ := q) c Sum.inl_injective
        (fun _ => rfl) ⟨Q, (PolynomialRingsNs1864.polynomial_rings_iff_of_mvpoly_poly_lem_104 g).1 u, v⟩))
    fun t => matrix_linear_le_lem_2232 g (Sum.inr t)
  exact ⟨Q, (PolynomialRingsNs1864.polynomial_rings_iff_of_mvpoly_poly_lem_104 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 g)).2 u, v⟩
omit [Fintype σ] in
theorem polynomial_rings_mem_lem_640 {ρ : σ → B} {y : B} {S : Subring B} (s : ∀ i, ρ i ∈ S) (h : MatrixLinearNs2678 R ρ y) : ∃ v : y ∈ S, MatrixLinearNs2678 R (fun i => (⟨ρ i, s i⟩ : S)) ⟨y, v⟩ := by
  obtain ⟨P, p, rfl⟩ := h
  have e : aeval ρ P = (aeval (fun i => (⟨ρ i, s i⟩ : S)) P).1 := (comp_aeval_apply (f := fun i => (⟨ρ i, s i⟩ : S)) S.subtype.toIntAlgHom P).symm
  exact ⟨(congrArg (· ∈ S) e).mpr (Subtype.prop _), P, p, Subtype.ext e⟩
end
theorem core_arithmetic_eq_zero_lem_70 (pt : IsPolynomialRingsExistsPred100) (s : MatrixLinearNs14 m b) (a : SchemesCurvesNs4 m n) (a0 : T.ev x a.u ≠ 0) (mvpoly_poly_ideal_mem_lem_34 : IsMultiplicativeSpectrumPoint m (A 7 b) a.u) (l : A 10 b ≤ R') {q : Fin 2 → AlgebraicNumbers}
    (k : card (Fin 2 ⊕ Option m.κ) ≤ b) (sq : ∀ i, PolynomialRingsNs410 R' (q i)) {ρ : Fin 2 ⊕ Option m.κ → a.A}
    (r1 : ∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap AlgebraicNumbers T.R (q i))) (r2 : ∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0)))
    (matrix_linear_le_lem_238 : T.φ (ρ (.inr none)) * T.ι a.u = T.ι (m.z (a.I 0) ^ a.e)) : IsArtinGaloisEqPred1512 R' fun ξ : _ → ℂ => ∃ y : a.A →+* ℂ, ξ = y ∘ ρ := by
  rintro w _ w' ξ h ⟨y, rfl⟩
  obtain ⟨-, ex, al⟩ := (pt T m n).1 a
  obtain ⟨P, p, mvpoly_poly_ideal_mem_lem_34⟩ := mvpoly_poly_ideal_mem_lem_34
  have v : ∀ x ε, a.ArtinGaloisNs1958 x ε → polynomial_rings_eq_lem_4492 m x (a.I 0) ≠ 0 ∧ (∀ i, ε (ρ (.inl i)) = q i) ∧ (∀ i, ε (ρ (.inr (some i))) * polynomial_rings_eq_lem_4492 m x (a.I 0) = polynomial_rings_eq_lem_4492 m x i) ∧
      ε (ρ (.inr none)) * T.ev x a.u = polynomial_rings_eq_lem_4492 m x (a.I 0) ^ a.e := fun x ε t =>
    have z := (polynomial_rings_exists_lem_738 (MatrixLinearNs2048.P.polynomial_rings_eq_lem_5652 a t.1)).1
    ⟨z, fun i => by simpa using artin_galois_mem_lem_24 (u := 1) (t.2 _) ((congrArg _ T.ι.map_one).trans ((mul_one _).trans (r1 i))), fun i => artin_galois_mem_lem_24 (t.2 _)
      (by rw [r2, div_mul_cancel₀ _ (polynomial_rings_ne_zero_lem_174 z)]), (artin_galois_mem_lem_24 (t.2 _) matrix_linear_le_lem_238).trans (map_pow _ _ _)⟩
  have norm_sum_le_lem_4 : ∀ x, T.ev x a.u = aeval (polynomial_rings_eq_lem_4492 m x) P := fun x => by rw [mvpoly_poly_ideal_mem_lem_34, mvpoly_poly_eq_lem_1372]; rfl
  obtain ⟨g, x₀, t⟩ := al (fun z => a0 (by rw [z, map_zero])) y
  obtain ⟨z, v1, v2, v3⟩ := v _ _ t
  have e0 : polynomial_rings_eq_lem_4492 m ((Units.mk0 _ z)⁻¹ • x₀) = g ∘ (y ∘ ρ) ∘ .inr ∘ some := funext fun i => (m.matrix_linear_mem_lem_1776 i _ _).trans (by
    rw [pow_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_eq_iff_eq_mul₀ z, mul_comm]; exact (v2 i).symm)
  have core_arithmetic_le_lem_4728 := Sum.inr_injective (α := Fin 2) |>.comp (Option.some_injective m.κ)
  obtain ⟨x₁, e1⟩ := s.2.2.2.2.2 _ _ _ _ (matrix_linear_prop_of_inj_lem_12 h g core_arithmetic_le_lem_4728 ((ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl).trans l)) ⟨_, e0⟩
  have h' := matrix_linear_prop_of_inj_lem_12 h g Function.injective_id le_rfl
  have c := mvpoly_poly_exists_lem_134 (K := AlgebraicNumbers) s.1 k
  have o : 1 ≤ A 7 b := ArtinGaloisNs2270.IsAbelianHeightsLePred24 s.1 (by decide)
  have u0 : polynomial_rings_eq_lem_4492 m x₁ (a.I 0) = 1 := (congrFun e1 _).trans (PolynomialRingsNs274.matrix_linear_eq_lem_11728 h' (polynomial_rings_le_lem_1476 ((mvpoly_poly_le_lem_20 s.1).coeff_exists_lem_24 (.inr (.inl rfl))) l)
    (mul_right_cancel₀ z ((v2 _).trans (one_mul _).symm)))
  have u1 : g (ξ (.inr none)) * T.ev x₁ a.u = 1 := by
    have := matrix_linear_eq_zero_of_mvpoly_poly_lem_148 h' (polynomial_rings_eq_lem_1320 (c.core_arithmetic_prop_lem_12 (c.mul (mvpoly_poly_eq_lem_2430 o (.inr none)) (artin_galois_prop_of_mvpoly_poly_lem_46 core_arithmetic_le_lem_4728 p)) (c.coeff_exists_lem_24 (.inr (.inl rfl)))) l) (by
      rw [map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero]
      refine (congrArg _ ((congrArg (aeval · P) e0.symm).trans ((norm_sum_le_lem_4 _).symm.trans (a.hu.1 _ _)))).trans ((mul_left_comm _ _ _).trans
        ((congrArg _ v3).trans ?_))
      rw [← mul_pow, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ z, one_pow])
    rw [map_sub, map_mul, aeval_X, aeval_rename, map_one, sub_eq_zero] at this
    rwa [norm_sum_le_lem_4, e1]
  obtain ⟨ε, t⟩ := ex x₁ (right_ne_zero_of_mul_eq_one u1)
  obtain ⟨-, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := v _ _ t
  refine ⟨g.symm.toRingHom.comp ε, funext fun i => g.eq_symm_apply.2 ?_⟩
  rcases i with i | _ | i
  · exact (PolynomialRingsNs274.matrix_linear_eq_lem_11728 h' (K.MatrixLinearNs2644.coeff_ne_zero_lem_18 (algebraMap AlgebraicNumbers ℂ) (sq i)) (v1 i)).trans (abelianHeightsDef_260 i).symm
  · exact mul_right_cancel₀ t.1 (u1.trans (complexAnalyticDef_128.trans (by rw [u0, one_pow])).symm)
  · exact (congrFun e1 i).symm.trans ((complexAnalyticDef_38 i).symm.trans (by rw [u0, mul_one]))
theorem ring (pt : IsPolynomialRingsExistsPred100) (s : ArtinGaloisNs2070 m b) (a : MatrixLinearNs1998 m n) (h : a.ArtinGaloisNs846 x) {c} (k : c ∈ m.χ) (card_le_lem_444 : T.ev x (m.prod_eq_lem_2 c) ≠ 0) (artin_galois_eq_lem_1126 : T.ev x u ≠ 0) {E : ℕ}
    (core_arithmetic_le_lem_1128 : T.PolynomialRingsNs64 (E * (T.k * (T.n + 1) + 2)) u) (CoreArithmeticNs3744 : E ≤ A 1 b) (mvpoly_poly_ideal_mem_lem_34 : IsMultiplicativeSpectrumPoint m (A 6 b) u) (l : A 30 b ≤ R') {q : Fin 2 → AlgebraicNumbers}
    (cd : card (Fin 2 ⊕ Option m.κ) ≤ b) (sq : ∀ i, PolynomialRingsNs410 R' (q i)) (IsNormLePred22 : ∀ z, PolynomialRingsNs410 (A 30 b) z → MatrixLinearNs2678 R' q z)
    (du : ∀ i l, ∃ r, T.PolynomialRingsNs64 (T.k * (T.n + 1) + 1) r ∧ IsMultiplicativeSpectrumPoint m b r ∧ T.φ (a.d i (linearRecurrenceDef_148 m (a.I 0) l)) * T.ι (m.J a.I) = T.ι r) :
    ∃ (a' : SchemesCurvesNs4 m n) (ρ : Fin 2 ⊕ Option m.κ → a'.A) (υ : Option m.κ → T.F), a'.toMatrixLinearNs1998 = a ∧ T.ev x a'.u ≠ 0 ∧ IsMultiplicativeSpectrumPoint m (A 7 b) a'.u ∧
      ↑a'.cs = Set.range q ∧ CoreArithmeticNs2170 (A 4 R') ρ ∧ (∀ i, T.φ (ρ (.inl i)) = T.ι (algebraMap AlgebraicNumbers T.R (q i))) ∧
      (∀ i, T.φ (ρ (.inr (some i))) = T.ι (m.z i) / T.ι (m.z (a.I 0))) ∧ ∀ S, S = PolynomialRingsNs782 b (linearRecurrenceDef_74 T) υ →
      (∀ f, S 30 f → ∃ v : f ∈ a'.A, MatrixLinearNs2678 (A 4 R') ρ ⟨f, v⟩) ∧ (∀ i, S 0 (a.t i) ∧ (∀ t, S 12 (a.d i (ρ t))) ∧ ∀ j f, 12 ≤ j → S j f → S (j + 3) (a.d i f)) ∧
      (∀ f, ArtinGaloisNs2824 b m a (IsMultiplicativeSpectrumPoint m b) f → S 9 f) ∧ ∀ f, T.φ f * T.ι u = T.ι (m.z (a.I 0) * m.J a.I) ^ E → S 3 f := by
  have B := s.1.1
  have B' : ContainsSpecialLinear R' := (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B).trans l
  have z0 : T.ι (m.z (a.I 0)) ≠ 0 := polynomial_rings_ne_zero_lem_174 (polynomial_rings_exists_lem_738 h).1
  have r := polynomial_rings_ne_zero_lem_438 s.1
  have finrankDef_12 : T.PolynomialRingsNs64 m.e (m.prod_eq_lem_2 c) := mvpoly_poly_eq_lem_74 c ▸ mvpoly_poly_prop_lem_308 m (isHomogeneous_monomial _ (m.deg_lt_fld_2.2 c k))
  have matrix_linear_le_lem_2338 : IsMultiplicativeSpectrumPoint m (A 0 b) (m.prod_eq_lem_2 c) := ⟨_, tot_deg_eq_lem s.1 k, mvpoly_poly_eq_lem_74 c⟩
  have sU : IsMultiplicativeSpectrumPoint m (A 7 b) (m.z (a.I 0) * m.J a.I * m.prod_eq_lem_2 c * u) :=
    r.mul (r.le (r.mul (r.mul (j := 0) (matrix_linear_le_lem_2232 (c := algebraMap AlgebraicNumbers T.R) B (a.I 0)) (s.2 a.I)) (r.le matrix_linear_le_lem_2338))) mvpoly_poly_ideal_mem_lem_34
  have IsArtinGaloisEqPred1428 : T.ev x (m.z (a.I 0) * m.J a.I * m.prod_eq_lem_2 c * u) ≠ 0 := by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero h card_le_lem_444) artin_galois_eq_lem_1126
  obtain ⟨J, ConvexMeasureNs1344, CoreArithmeticNs820⟩ := mvpolyPolyCoeffDef_20 (j := 0) z0 (s.2 a.I) (polynomial_rings_eq_lem_6700 a h)
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := mvpolyPolyCoeffDef_20 z0 matrix_linear_le_lem_2338 finrankDef_12
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := mvpolyPolyCoeffDef_20 z0 mvpoly_poly_ideal_mem_lem_34 core_arithmetic_le_lem_1128
  have PolynomialRingsNs994 : T.φ (J * y * w) * T.ι (m.z (a.I 0)) ^ (1 + (T.k * (T.n + 1) + 1) + m.e + E * (T.k * (T.n + 1) + 2)) =
      T.ι (m.z (a.I 0) * m.J a.I * m.prod_eq_lem_2 c * u) := by simp only [map_mul, ← ConvexMeasureNs1344, ← core_arithmetic_le_lem_1694, ← abelianHeightsDef_260]; ring
  have PolynomialRingsNs2000 : J * y * w ≠ 0 := fun z => polynomial_rings_ne_zero_lem_174 IsArtinGaloisEqPred1428 (by rw [← PolynomialRingsNs994, z, map_zero, zero_mul])
  obtain ⟨v, PolynomialRingsNs1746⟩ : ∃ v, v * (J * y * w) = 1 := ⟨_, inv_mul_cancel₀ PolynomialRingsNs2000⟩
  have ArtinGaloisNs1026 : T.φ v * T.ι (m.z (a.I 0) * m.J a.I * m.prod_eq_lem_2 c * u) =
      T.ι (m.z (a.I 0) ^ (1 + (T.k * (T.n + 1) + 1) + m.e + E * (T.k * (T.n + 1) + 2))) := by
    rw [← PolynomialRingsNs994, ← mul_assoc, ← map_mul, PolynomialRingsNs1746, map_one, one_mul, map_pow]
  let υ : Option m.κ → T.F := fun t => t.elim v (linearRecurrenceDef_148 m (a.I 0))
  have n1 := (Fintype.card_le_of_injective _ Sum.inr_injective).trans cd
  have g := mvpoly_poly_deriv_eq_lem_68 (c := linearRecurrenceDef_74 T) (ρ := υ) B n1
  have matrixLinearDef_936 := mvpoly_poly_deriv_eq_lem_68 (c := linearRecurrenceDef_74 T) (ρ := linearRecurrenceDef_148 m (a.I 0)) B s.1.2.1
  have up : ∀ j f, PolynomialRingsNs782 b (linearRecurrenceDef_74 T) (linearRecurrenceDef_148 m (a.I 0)) j f → PolynomialRingsNs782 b (linearRecurrenceDef_74 T) υ j f := fun j f =>
    matrix_linear_prop_of_inj_lem_44 (.id _) (Option.some_injective _) fun _ => rfl
  have schemesCurvesDef_666 : PolynomialRingsNs782 b (linearRecurrenceDef_74 T) υ 0 v := matrix_linear_le_lem_2232 B none
  have h_step_hyp_63304 := g.mul (g.le (g.mul schemesCurvesDef_666 (up _ _ y2))) (up _ _ complexAnalyticDef_38)
  have matrix_linear_eventually_lem_124 : ∀ {f y' : T.F} {e}, T.φ f * T.φ J ^ e = T.φ y' → f = y' * (v * y * w) ^ e := fun {f y' e} t => by
    rw [← T.φ.injective ((map_mul _ _ _).trans ((congrArg _ (map_pow _ _ _)).trans t)), mul_assoc, ← mul_pow,
      show J * (v * y * w) = 1 by rw [← PolynomialRingsNs1746]; ring, one_pow, mul_one]
  have supp_coeff_eq_lem_16 := fun i => linear_recurrence_eq_zero_lem_78 (linearRecurrenceDef_74 T) (a.d i)
  have d1 : ∀ i t, PolynomialRingsNs782 b (linearRecurrenceDef_74 T) υ 8 (a.d i (linearRecurrenceDef_148 m (a.I 0) t)) := fun i t => by
    obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := du i t
    obtain ⟨y', matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := mvpolyPolyCoeffDef_20 (j := 0) z0 p2 p1
    rw [matrix_linear_eventually_lem_124 (f := a.d i (linearRecurrenceDef_148 m (a.I 0) t)) (y' := y') (e := 1) (mul_right_cancel₀ (pow_ne_zero _ z0) (by rw [pow_one, mul_assoc, ConvexMeasureNs1344, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512])), pow_one]
    exact g.mul (g.le (up _ _ core_arithmetic_iff_lem_736)) h_step_hyp_63304
  have d2 : ∀ i t, PolynomialRingsNs782 b (linearRecurrenceDef_74 T) υ 12 (a.d i (υ t)) := by
    rintro i (_ | t)
    · rw [show a.d i (υ none) = -1 * (v * v) * a.d i (J * y * w) from (a.d i).leibniz_of_mul_eq_one PolynomialRingsNs1746 |>.trans (by
        rw [smul_eq_mul]; ring)]
      exact g.mul (g.le (g.mul (g.coeff_exists_lem_24 (.inr (.inr rfl))) (g.mul schemesCurvesDef_666 schemesCurvesDef_666))) (matrix_linear_prop_lem_1536 B s.1.2.1 g up _ (supp_coeff_eq_lem_16 i) (d1 i)
        (matrixLinearDef_936.le (matrixLinearDef_936.mul (matrixLinearDef_936.le (matrixLinearDef_936.mul CoreArithmeticNs820 y2)) complexAnalyticDef_38)))
    · exact g.le (d1 i t)
  have d3 : ∀ i t, PolynomialRingsNs782 b (linearRecurrenceDef_74 T) υ 12 (a.d i (Sum.elim (linearRecurrenceDef_74 T ∘ q) υ t)) := fun i => Sum.rec (fun t => g.coeff_exists_lem_24 (.inl (supp_coeff_eq_lem_16 i _))) (d2 i)
  have h_step_hyp_36872 := cd.trans ((ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl).trans l)
  have el := fun f (p : PolynomialRingsNs782 b (linearRecurrenceDef_74 T) υ 30 f) => polynomial_rings_mem_lem_640 (fun i => Subring.subset_closure (Set.mem_range_self i)) (conv B' h_step_hyp_36872 l IsNormLePred22 p)
  have cs : ((Finset.univ.image q : Finset AlgebraicNumbers) : Set AlgebraicNumbers) = Set.range q := by simp
  have cl : ∀ p, IsMultiplicativeSpectrumPoint m (A 30 b) p → p ∈ Subring.closure (algebraMap AlgebraicNumbers T.R '' (Finset.univ.image q : Finset AlgebraicNumbers) ∪ Set.range m.z) := fun p t =>
    (polynomial_rings_mem_lem_640 (Sum.rec (fun i => Subring.subset_closure (.inl ⟨_, cs.ge ⟨i, rfl⟩, rfl⟩)) fun i => Subring.subset_closure (.inr ⟨i, rfl⟩))
      (conv (c := algebraMap AlgebraicNumbers T.R) (ρ := m.z) B' (le_trans (by simp) h_step_hyp_36872) l IsNormLePred22 t)).1
  let a' : SchemesCurvesNs4 m n := ⟨a, _, _, Finset.univ.image q, .closure (Set.range (Sum.elim (linearRecurrenceDef_74 T ∘ q) υ)),
    ⟨linear_recurrence_eq_lem_306 (linear_recurrence_eq_lem_306 (linear_recurrence_eq_lem_306 (m.matrix_linear_mem_lem_1776 _) (polynomial_rings_eq_lem_6700 a h)) finrankDef_12) core_arithmetic_le_lem_1128, c, k, u, rfl, Set.pair_subset (cl _ (r.le mvpoly_poly_ideal_mem_lem_34))
      (cl _ (r.le (i := 0) (s.2 _)))⟩, by
      rw [RingHom.map_closure, cs, ← Set.range_comp, ← Set.range_comp, Sum.comp_elim, Set.Sum.elim_range, Option.range_eq, Set.union_insert]
      exact congrArg _ (congrArg₂ _ ((eq_div_iff (polynomial_rings_ne_zero_lem_174 IsArtinGaloisEqPred1428)).2 (ArtinGaloisNs1026.trans (map_pow _ _ _))) (congrArg₂ _
        (congrArg _ (funext fun i => mvpoly_poly_eq_lem_2320 _)) (congrArg _ (funext (sum_mem_lem_242 m _))))), fun i f p => by
      induction p using Subring.closure_induction with
      | mem f p => obtain ⟨t, rfl⟩ := p; exact (el _ (g.le (d3 i t))).1
      | zero => simp
      | one => simp
      | add f f' _ _ p p' => rw [map_add]; exact add_mem p p'
      | neg f _ p => rw [map_neg]; exact neg_mem p
      | mul f f' t t' p p' => rw [Derivation.leibniz]; exact add_mem (mul_mem t p') (mul_mem t' p)⟩
  refine ⟨a', fun i => ⟨_, Subring.subset_closure ⟨i, rfl⟩⟩, υ, rfl, IsArtinGaloisEqPred1428, sU, cs, ⟨ArtinGaloisNs2270.IsIdealAbsExistsPred h_step_hyp_36872, eq_top_iff.2 fun f _ =>
    (Subring.mem_map.1 (?_ : f.1 ∈ Subring.map a'.A.subtype _)).elim fun z t => (congrArg (· ∈ _) (Subtype.ext t.2)).mp t.1,
    core_arithmetic_eq_zero_lem_70 pt s.1 a' IsArtinGaloisEqPred1428 sU (ArtinGaloisNs2270.IsIdealAbsExistsPred ((ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)).trans l)) cd (fun i => polynomial_rings_le_lem_1476 (sq i) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl))
      (fun _ => mvpoly_poly_eq_lem_2320 _) (sum_mem_lem_242 m _) ArtinGaloisNs1026⟩, fun _ => mvpoly_poly_eq_lem_2320 _, sum_mem_lem_242 m _, ?_⟩
  · rw [RingHom.map_closure, ← Set.range_comp]; exact f.2
  rintro _ rfl
  refine ⟨el, fun i => ⟨T.φ.injective ((a.ht i).1.trans (sum_mem_lem_242 m _ _).symm) ▸ matrix_linear_le_lem_2232 B (some _), d3 i, fun j f t =>
    matrix_linear_prop_lem_1536 B n1 g (fun _ _ => id) _ (supp_coeff_eq_lem_16 i) fun p => g.le (d2 i p)⟩, fun f ⟨e, e1, p, _, p2, p1, core_arithmetic_ne_zero_lem_70⟩ => ?_, fun f t => ?_⟩
  · obtain ⟨y', matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := mvpolyPolyCoeffDef_20 (j := 0) z0 p2 p1
    rw [matrix_linear_eventually_lem_124 (f := f) (y' := y') (e := e) (mul_right_cancel₀ (pow_ne_zero _ z0) (Eq.trans (by rw [← core_arithmetic_ne_zero_lem_70, map_mul, ← ConvexMeasureNs1344]; ring) matrix_linear_le_lem_512.symm))]
    exact g.mul (g.le (up _ _ core_arithmetic_iff_lem_736)) (g.pow h_step_hyp_63304 (ArtinGaloisNs2270.IsIdealAbsExistsPred e1))
  · have : f * w = J ^ E := T.φ.injective (mul_right_cancel₀ (pow_ne_zero (E * (T.k * (T.n + 1) + 2)) z0) (by
      rw [map_mul, mul_assoc, abelianHeightsDef_260, t, map_mul, ← ConvexMeasureNs1344, map_pow]; ring))
    rw [show f = J ^ E * (v * J * y) by linear_combination -f * PolynomialRingsNs1746 + v * J * y * this]
    exact g.mul (g.pow (g.le (up _ _ CoreArithmeticNs820)) CoreArithmeticNs3744) (g.mul (g.mul schemesCurvesDef_666 (up _ _ CoreArithmeticNs820)) (g.le (up _ _ y2)))

end PureShimuraBounds.C.MatrixLinearNs2398
