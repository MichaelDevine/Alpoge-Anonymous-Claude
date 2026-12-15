import Proofs.ArtinGalois.CoreArithmeticNs3696MvpolyPolyIff
import Proofs.CoreArithmetic.CoreArithmeticNs170MatrixEq1324
import Proofs.MatrixLinear.MatrixLinearNs2232MatrixSumProd
import Proofs.PolynomialRings.CoreArithmeticNs170MatrixLinearEq
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace MixedShimura.CoreArithmeticNs3696
open PureShimura PureShimura.MatrixLinearNs806 PureShimura.MatrixLinearNs806.CoreArithmeticNs170 PureShimura.L PureShimura.PolynomialRingsNs280 Matrix Module
open MatrixLinearNs2372 (ConvexMeasureNs1122 ArtinGaloisNs1088)
open MatrixLinearNs2372.F (ArtinGaloisNs4)
variable {D D' E : PolynomialRingsNs280} {σ : ℂ ≃+* ℂ} {T : MatrixLinearNs1490 D} {T' : MatrixLinearNs1490 D'} {P : MatrixLinearNs1490 E}

theorem matrix_linear_exists_of_surj_lem (y : CoreArithmeticStruct132) {α : CombinatoricsGraphNs978 D'.n D.n ℚ} {p p' q u v} (pa : Pair T T') (h : D.Hom D' α)
    (on : ∀ x ∈ D'.X, ∃ z ∈ D.X, submoduleMatrixMatrixDef_2 α *ᵥ z = x) (mvpoly_poly_ideal_mem_lem_34 : Function.Surjective α.mulVecLin) (m : T.SchemesCurvesNs244 σ p p' u)
    (m' : T'.SchemesCurvesNs244 σ (submoduleMatrixMatrixDef_2 α *ᵥ p) q v) : ∃ β, D.Hom D' β ∧ artinGaloisDef_8 v * injDef_100 α = injDef_100 β * artinGaloisDef_8 u ∧ q = submoduleMatrixMatrixDef_2 β *ᵥ p' := by
  obtain ⟨U, c, c', t⟩ := (y.prod_mem_of_submodule_lem_12 D).1
  have hd : ∀ a ∈ D.cen U, ∀ x ∈ D'.X, CoreArithmeticNs3214 D' x (α *ᵥ a) := fun a p x q => by
    obtain ⟨z, s, rfl⟩ := on x q
    exact matrix_linear_eq_zero_lem_1210 h.1 ((c' a).1 p z s)
  obtain ⟨β, logHeightFinrankDef_2, rk, li, -, z, r⟩ := matrix_linear_prop_of_matrix_lem y.m0 y.matrix_linear_mem_lem_300 MatrixLinearNs2232.core_arithmetic_eq_lem_24986 y.graph pa h m m' c c' t fun a p => ⟨_, matrix_linear_eq_lem_5942 m' (hd a p)⟩
  obtain ⟨-, a', -, matrix_linear_eq_lem_2250, -⟩ := T.wf _ _ _ _ m
  obtain ⟨-, b', -, IsNormLePred22, -⟩ := T'.wf _ _ _ _ m'
  have h_subset_hyp_236 : Function.Surjective β.mulVecLin := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (rk.trans (by
    rw [Matrix.rank, LinearMap.range_eq_top.2 mvpoly_poly_ideal_mem_lem_34, finrank_top])))
  have e : q = submoduleMatrixMatrixDef_2 β *ᵥ p' := sub_eq_zero.1 (matrix_linear_eq_zero_lem_210 D'.mem (mvpoly_poly_coeff_eq_lem_76 fun s x => by
    rw [show _ *ᵥ x = 0 from matrix_linear_mem_of_submodule_lem_232 (W := ⊥) (fun x _ => ?_) x matrix_linear_mem_lem_2534, zero_mulVec]
    obtain ⟨x, rfl⟩ := h_subset_hyp_236 x
    obtain ⟨a, p, b, n, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := x)))
    have g : α *ᵥ b = β *ᵥ b := core_arithmetic_eq_lem_23236 (by
      rw [← (matrix_linear_iff_lem_1148 IsNormLePred22).1 (matrix_linear_eq_lem_5942 m' (hd b n)), ← inj_eq_lem_20, mulVec_mulVec, (matrix_iff_lem_62 matrix_linear_eq_lem_2250 IsNormLePred22).1 li, ← mulVec_mulVec,
        (matrix_linear_iff_lem_1148 matrix_linear_eq_lem_2250).1 (matrix_linear_eq_lem_5942 m ((c' b).1 n)), inj_eq_lem_20])
    rw [mulVecLin_apply, mulVec_add, matrix_linear_eq_lem_13676, mulVec_add, show _ *ᵥ matrix_linear_prop_of_prime_lem_26 _ = 0 from z a p, matrix_linear_eq_lem_7996,
      sub_mulVec, show _ *ᵥ matrix_linear_prop_of_prime_lem_26 _ = 0 from matrix_linear_eq_zero_lem_1210 logHeightFinrankDef_2 ((c' b).1 n p' a'), ← g, show _ *ᵥ matrix_linear_prop_of_prime_lem_26 _ = 0 from hd b n q b', sub_zero,
      add_zero]
    exact zero_mem _))
  exact ⟨β, (r e).1, (matrix_iff_lem_62 matrix_linear_eq_lem_2250 IsNormLePred22).1 li, e⟩

section
variable {R S : Type} [CommRing R] [CommRing S] {m n : ℕ} (f : Fin m → Fin n)
theorem matrix_eq_lem_716 {A B : CombinatoricsGraphNs978 m n R} (h : ∀ z, A *ᵥ z = B *ᵥ z) : A = B := Matrix.toLin'.injective (LinearMap.ext h)
def IsCoreArithmeticExistsPred526 : CombinatoricsGraphNs978 m n ℚ := Matrix.of fun i j => if f i = j then 1 else 0
theorem matrix_linear_exists_lem_232 (φ : ℚ →+* S) (z : IsPolynomialRingsEqPred490 n S) : (IsCoreArithmeticExistsPred526 f).map φ *ᵥ z = z ∘ f := funext fun i => by
  simp [IsCoreArithmeticExistsPred526, mulVec, dotProduct, apply_ite φ, -eq_ratCast]
end

theorem matrix_linear_iff_of_submodule_lem_24 (y : CoreArithmeticStruct132) (f : Fin D.n → Fin E.n) {p p' q u v} (pa : Pair P T)
    (hb : ∀ x z, (ad E.L ℚ x *ᵥ z) ∘ f = ad D.L ℚ (x ∘ f) *ᵥ (z ∘ f)) (hX : ∀ z ∈ E.X, z ∘ f ∈ D.X)
    (on : ∀ x ∈ D.X, ∃ z ∈ E.X, z ∘ f = x) (mvpoly_poly_ideal_mem_lem_34 : ∀ x : IsPolynomialRingsEqPred490 D.n ℚ, ∃ z, z ∘ f = x) (m : P.SchemesCurvesNs244 σ p p' u)
    (m' : T.SchemesCurvesNs244 σ (p ∘ f) q v) : ∃ β, E.Hom D β ∧ (∀ z, artinGaloisDef_8 v *ᵥ (z ∘ f) = injDef_100 β *ᵥ artinGaloisDef_8 u *ᵥ z) ∧ q = submoduleMatrixMatrixDef_2 β *ᵥ p' := by
  have e1 : ∀ z, IsCoreArithmeticExistsPred526 f *ᵥ z = z ∘ f := matrix_linear_exists_lem_232 f (RingHom.id ℚ)
  have e2 : ∀ z, submoduleMatrixMatrixDef_2 (IsCoreArithmeticExistsPred526 f) *ᵥ z = z ∘ f := matrix_linear_exists_lem_232 f (Rat.castHom ℝ)
  have matrix_linear_eq_lem_9940 : ∀ z, injDef_100 (IsCoreArithmeticExistsPred526 f) *ᵥ z = z ∘ f := matrix_linear_exists_lem_232 f (algebraMap ℚ MatrixLinearNs2008)
  obtain ⟨β, a, b, c⟩ := matrix_linear_exists_of_surj_lem y (α := IsCoreArithmeticExistsPred526 f) pa ⟨fun x => matrix_eq_lem_716 fun z => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, e1, e1, e1, hb], fun z h => (e2 z).symm ▸ hX z h⟩
    (fun x h => (on x h).imp fun z k => ⟨k.1, (e2 z).trans k.2⟩) (fun x => (mvpoly_poly_ideal_mem_lem_34 x).imp fun z k => (e1 z).trans k) m
    ((e2 p).symm ▸ m')
  exact ⟨β, a, fun z => by rw [← matrix_linear_eq_lem_9940, mulVec_mulVec, b, mulVec_mulVec], c⟩

variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n}
theorem matrix_linear_eq_lem_3360 {α : Type} (x : IsPolynomialRingsEqPred490 D.n α) (x' : IsPolynomialRingsEqPred490 D'.n α) : (card_abs_prod_le_lem e x x' ∘ fun a => e (.inl a)) = x := funext matrix_linear_eq_lem_8066
theorem matrix_linear_exists_lem_652 {α : Type} (x : IsPolynomialRingsEqPred490 D.n α) (x' : IsPolynomialRingsEqPred490 D'.n α) : (card_abs_prod_le_lem e x x' ∘ fun a => e (.inr a)) = x' := funext matrix_linear_exists_lem_1056
theorem matrixMatrixDef_98 (A : CombinatoricsGraphNs978 D.n E.n ℚ) (B : CombinatoricsGraphNs978 D'.n E.n ℚ) : ∃ C : CoreArithmeticNs1920 E.n ℚ, ∀ (S : Type) [CommRing S] (φ : ℚ → S) z,
    C.map φ *ᵥ z = card_abs_prod_le_lem e (A.map φ *ᵥ z) (B.map φ *ᵥ z) :=
  ⟨Matrix.of (card_abs_prod_le_lem e (R := IsPolynomialRingsEqPred490 E.n ℚ) A B), fun S _ φ z => funext fun i => by
    show (fun j => φ (card_abs_prod_le_lem e (R := IsPolynomialRingsEqPred490 E.n ℚ) A B i j)) ⬝ᵥ z = _
    obtain ⟨a | a, rfl⟩ := e.surjective i
    · exact (congrArg (fun t : IsPolynomialRingsEqPred490 E.n ℚ => (fun j => φ (t j)) ⬝ᵥ z) (matrix_linear_eq_lem_8066 a)).trans (matrix_linear_eq_lem_8066 (e := e) (x := A.map φ *ᵥ z) a).symm
    · exact (congrArg (fun t : IsPolynomialRingsEqPred490 E.n ℚ => (fun j => φ (t j)) ⬝ᵥ z) (matrix_linear_exists_lem_1056 a)).trans (matrix_linear_exists_lem_1056 (e := e) (x' := B.map φ *ᵥ z) a).symm⟩

theorem sum_prod_mem_of_mvpoly_poly_lem (y : CoreArithmeticStruct132) (h : MatrixLinearStruct24 e) (pa : Pair P T) (pa' : Pair P T') {a a' v b b' v' z u} (m : T.SchemesCurvesNs244 σ a a' v)
    (m' : T'.SchemesCurvesNs244 σ b b' v') (n : P.SchemesCurvesNs244 σ (card_abs_prod_le_lem e a b) z u) : ∃ w, P.SchemesCurvesNs244 σ (card_abs_prod_le_lem e a b) (card_abs_prod_le_lem e a' b') w := by
  have a0 := (T.wf _ _ _ _ m).1
  have matrix_linear_eq_lem_4104 := (T'.wf _ _ _ _ m').1
  obtain ⟨β₁, h1, l1, e1⟩ := matrix_linear_iff_of_submodule_lem_24 y (fun a => e (.inl a)) pa (fun x z => by
      obtain ⟨c, d, rfl⟩ := abs_exists_lem_418 e x
      obtain ⟨c', d', rfl⟩ := abs_exists_lem_418 e z
      rw [h.1, abs_eq_lem_874, matrix_linear_eq_lem_3360, matrix_linear_eq_lem_3360, matrix_linear_eq_lem_3360]) (fun z k => by
      obtain ⟨c, d, rfl⟩ := abs_exists_lem_418 e z
      rw [matrix_linear_eq_lem_3360]; exact ((h.2.1 c d).1 k).1) (fun x k => ⟨_, (h.2.1 x b).2 ⟨k, matrix_linear_eq_lem_4104⟩, matrix_linear_eq_lem_3360 _ _⟩) (fun x => ⟨_, matrix_linear_eq_lem_3360 x 0⟩) n
    ((matrix_linear_eq_lem_3360 a b).symm ▸ m)
  obtain ⟨β₂, h2, sqrtNormIntegralDef, e2⟩ := matrix_linear_iff_of_submodule_lem_24 y (fun a => e (.inr a)) pa' (fun x z => by
      obtain ⟨c, d, rfl⟩ := abs_exists_lem_418 e x
      obtain ⟨c', d', rfl⟩ := abs_exists_lem_418 e z
      rw [h.1, abs_eq_lem_874, matrix_linear_exists_lem_652, matrix_linear_exists_lem_652, matrix_linear_exists_lem_652]) (fun z k => by
      obtain ⟨c, d, rfl⟩ := abs_exists_lem_418 e z
      rw [matrix_linear_exists_lem_652]; exact ((h.2.1 c d).1 k).2) (fun x k => ⟨_, (h.2.1 a x).2 ⟨a0, k⟩, matrix_linear_exists_lem_652 _ _⟩) (fun x => ⟨_, matrix_linear_exists_lem_652 0 x⟩) n
    ((matrix_linear_exists_lem_652 a b).symm ▸ m')
  obtain ⟨β, st⟩ := matrixMatrixDef_98 (e := e) β₁ β₂
  have s1 : ∀ z, β *ᵥ z = card_abs_prod_le_lem e (β₁ *ᵥ z) (β₂ *ᵥ z) := st ℚ id
  have s2 : ∀ z, submoduleMatrixMatrixDef_2 β *ᵥ z = card_abs_prod_le_lem e (submoduleMatrixMatrixDef_2 β₁ *ᵥ z) (submoduleMatrixMatrixDef_2 β₂ *ᵥ z) := st ℝ _
  have witt_subspace_eq_lem_2272 : ∀ z, injDef_100 β *ᵥ z = card_abs_prod_le_lem e (injDef_100 β₁ *ᵥ z) (injDef_100 β₂ *ᵥ z) := st MatrixLinearNs2008 _
  obtain ⟨u', w, n', -⟩ := (y.m0 E P σ _ _ u n).1
  obtain ⟨s, abelianHeightsDef_260, -⟩ := (y.m0 D T σ _ _ v m).1
  obtain ⟨s', complexAnalyticDef_38, -⟩ := (y.m0 D' T' σ _ _ v' m').1
  have IsCoreArithmeticLtPred24 : ∀ {v : ℕ → CoreArithmeticNs1920 D.n ℤ} {v' : ℕ → CoreArithmeticNs1920 D'.n ℤ}, CoreArithmeticNs3900 v → CoreArithmeticNs3900 v' → CoreArithmeticNs3900 fun N => matrixLinearDef_486 e (v N) (v' N) :=
    fun c c' N N' p d => polynomial_rings_iff_lem_108.2 ⟨c N N' p d, c' N N' p d⟩
  have k : matrixLinearDef_486 e (artinGaloisDef_8 v) (artinGaloisDef_8 v') = injDef_100 β * artinGaloisDef_8 u := matrix_eq_lem_716 fun z => by
    obtain ⟨c, d, rfl⟩ := abs_exists_lem_418 e z
    rw [abs_eq_lem_874, ← mulVec_mulVec, witt_subspace_eq_lem_2272, ← l1, ← sqrtNormIntegralDef, matrix_linear_eq_lem_3360, matrix_linear_exists_lem_652]
  have linear_recurrence_eq_lem_486 : artinGaloisDef_8 (fun N => matrixLinearDef_486 e (v N) (v' N) * u' N) = injDef_100 β := by rw [matrix_eq_lem_62, polynomial_rings_eq_lem_3518, k, mul_assoc, w.i, mul_one]
  have linear_recurrence_eq_lem_500 : injDef_100 β * artinGaloisDef_8 (fun N => u N * matrixLinearDef_486 e (s N) (s' N)) = 1 := by
    rw [matrix_eq_lem_62, ← mul_assoc, ← k, polynomial_rings_eq_lem_3518, core_arithmetic_eq_of_matrix_lem_746, abelianHeightsDef_260.i, complexAnalyticDef_38.i, matrix_eq_lem_1240]
  have un : IsUnit β := mulVec_injective_iff_isUnit.1 fun c d f => core_arithmetic_eq_lem_23236 (by
    rw [← one_mulVec (matrix_linear_prop_lem_860 c), ← one_mulVec (matrix_linear_prop_lem_860 d), ← mul_eq_one_comm.1 linear_recurrence_eq_lem_500, ← mulVec_mulVec, ← mulVec_mulVec, inj_eq_lem_20, inj_eq_lem_20, f])
  have c1 := (IsCoreArithmeticLtPred24 abelianHeightsDef_260.c complexAnalyticDef_38.c).mul w.symm.c
  obtain ⟨B, rfl⟩ := matrix_linear_exists_of_coprime_lem_2 c1 linear_recurrence_eq_lem_486
  obtain ⟨β', i⟩ := un.exists_left_inv
  obtain ⟨C, rfl⟩ := matrix_linear_exists_of_coprime_lem_2 (w.c.mul (IsCoreArithmeticLtPred24 abelianHeightsDef_260.symm.c complexAnalyticDef_38.symm.c)) (β := β') (by
    rw [← one_mul (artinGaloisDef_8 _), ← matrix_eq_lem_186, ← i, matrix_linear_eq_of_matrix_lem_1010, mul_assoc, linear_recurrence_eq_lem_500, mul_one])
  have i' : C * B = 1 := matrix_eq_lem_362 (by rw [matrix_eq_lem_1324, i]; exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  let γ : matrixLinearDef_768 E.n := ⟨B, C, mul_eq_one_comm.1 i', i'⟩
  have logHeightFinrankDef_2 : E.Hom E (matrixMatrixDef_106 B) := ⟨fun x => matrix_eq_lem_716 fun z => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, s1, s1, s1, h.1, abs_eq_lem_874, matrix_linear_eq_lem_3882 h1.1, matrix_linear_eq_lem_3882 h2.1],
    fun x k => (s2 x).symm ▸ (h.2.1 _ _).2 ⟨h1.2 x k, h2.2 x k⟩⟩
  have matrix_linear_eq_lem_13958 : arithmeticAction γ = (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 B)).mulVec := (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ).symm
  have g : γ ∈ E.core_arithmetic_eq_of_matrix_lem_476 3 := Subgroup.subset_closure ⟨⟨fun x => matrix_eq_lem_362 (by
      rw [matrix_eq_lem_1324, matrix_eq_lem_1324, core_arithmetic_eq_lem_19866, core_arithmetic_eq_lem_19866, matrix_linear_eq_of_matrix_lem_974]; exact logHeightFinrankDef_2.1 _), by
      rw [matrix_linear_eq_lem_13958]; exact (matrix_linear_mem_lem_14 E E _ ⟨(rank_of_isUnit _ un).trans (Fintype.card_fin _), rfl, logHeightFinrankDef_2⟩).1⟩,
    core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 ((matrix_zmod_iff_lem_18 c1 (CoreArithmeticNs3900.const B)).2 (linear_recurrence_eq_lem_486.trans (core_arithmetic_eq_of_matrix_lem_304 B).symm) 3 three_pos)) (by
      rw [← one_mul (1 : CoreArithmeticNs1920 E.n ℤ)]
      exact matrix_dvd_lem_12 (polynomial_rings_eq_lem_2014 (T.wf _ _ _ _ m).2.2.1 (T'.wf _ _ _ _ m').2.2.1) (P.wf _ _ _ _ n').2.2.1)⟩
  have := ((y.m0 E P σ _ _ u n).2.2.1 γ g).1
  rw [matrix_linear_eq_lem_13958, s2, ← e1, ← e2] at this
  exact ⟨_, this⟩

open MatrixLinearNs2372.PolynomialRingsNs244 in
theorem matrix_linear_exists_lem_880 (G : OptimalSubvarieties.PolynomialRingsStruct232) {g M c 𝒯} (hg : OptimalSubvarieties.CoreArithmeticNs3170 g M c 𝒯) (abelian_heights_eq_lem_2914 : 3 ∣ M) (hσ : σ (MatrixLinearNs2372.hasDerivDef_8 M) = MatrixLinearNs2372.hasDerivDef_8 M) {τ τ' : ArtinGaloisNs1088 g}
    (h : ArtinGaloisNs4 (MatrixLinearNs2372.absDef_314 g) (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) σ τ τ') : ∃ v, MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ' v ∧ MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1 := by
  obtain ⟨t, v, m, k, e, hk⟩ := hg.galois_mem_lem_4 σ τ h.1
  have M0 := hg.polynomial_rings_prop_lem_952.1
  have h2 : 0 < 2 * M ^ 2 := by positivity
  have d : ((2 * M ^ 2 : ℕ) : ℤ) ∣ k - 1 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hk.symm.trans hσ)
    have : (M : ℂ) ≠ 0 := by exact_mod_cast M0.ne'
    rw [mul_comm (n : ℂ), ← mul_add, mul_right_inj' Complex.two_pi_I_ne_zero] at hn
    refine ⟨n, Int.cast_injective (α := ℂ) ?_⟩
    push_cast
    field_simp at hn
    linear_combination hn
  have c : MatrixLinearNs2372.TensorLiouvilleNs68 (2 * M ^ 2) (v (2 * M ^ 2)) 1 := by
    rw [e, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · have := d.mul_right ((1 : Matrix (Fin g) (Fin g) ℤ) i j)
      rwa [sub_mul, one_mul] at this
    all_goals simp [one_apply]
  obtain ⟨κ, linear_recurrence_eq_lem_476, V⟩ := m.val
  have p : ConvexMeasureNs1122 (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M t) fun i => σ (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i) := ⟨κ, linear_recurrence_eq_lem_476, funext fun i => by
    have := V M _ h2 dvd_rfl fun a => (i a : ℕ)
    rw [core_arithmetic_eq_lem_13900 G.f.val_fld_2902 t M0 (w := fun a => (i a : ℕ)) fun a => by
      have := Finset.dvd_sum (s := Finset.univ) fun b _ => (c a b).mul_right (i b : ℕ)
      rwa [show ∑ b, _ = ((v (2 * M ^ 2) - 1) *ᵥ fun b => ((i b : ℕ) : ℤ)) a from rfl, sub_mulVec, one_mulVec] at this] at this
    simp only [Int.cast_natCast] at this
    exact this⟩
  obtain ⟨γ, u, rfl⟩ := hg.base.sep t m.tgt τ' h.2.1 (matrix_linear_eq_lem_12252 p h.2.2)
  obtain ⟨ε, c1, c2⟩ := polynomial_rings_mem_lem_470 G.f.val_fld_4024 γ (hg.base.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ u)
  have d3 : 3 ∣ 2 * M ^ 2 := (abelian_heights_eq_lem_2914.pow two_ne_zero).mul_left 2
  refine ⟨_, c2 t m.tgt ▸ polynomial_rings_eq_lem_6134 G.core_arithmetic_eq_lem_4188 m ε (.inl (matrix_linear_eq_lem_9064 (hg.polynomial_rings_prop_lem_952.2.1.mul_left 2) c1)), ?_⟩
  rw [← one_mul (1 : MatrixLinearNs2372.AbelianHeightsNs14 g ℤ)]
  exact matrix_linear_prop_of_matrix_lem_262 (matrix_linear_eq_lem_9064 (abelian_heights_eq_lem_2914.mul_left 2) c1) (polynomial_rings_dvd_lem_58 (m.core_arithmetic_ne_zero_lem_468 3 _ h2 d3) (matrix_linear_eq_lem_9064 d3 c))

theorem matrix_linear_eq_lem_6474 (a : CoreArithmeticStruct268) (y : CoreArithmeticStruct132) (S : WittSubspaceNs1120) : IsWittSubspaceExistsPred40 S := by
  refine fun g => OptimalSubvarieties.ConvexMeasureNs412.mono (a.b.val_fld_284 g) fun M M0 ⟨c, 𝒯, hg⟩ r 𝔲 𝒟 abelian_heights_eq_lem_2914 B => ?_
  obtain ⟨poly_prop_of_coeff_lem_4, al⟩ := (S.C B.D).base M M0 abelian_heights_eq_lem_2914
  obtain ⟨h_step_hyp_11688, z0, linear_recurrence_eq_lem_96⟩ := deriv_val_exists_of_mvpoly_poly_lem (OptimalSubvarieties.artin_galois_iff_lem_484.1 (OptimalSubvarieties.artin_galois_mem_lem_34 M0)) al
  obtain ⟨ζ, z, f⟩ := deriv_val_exists_of_mvpoly_poly_lem z0 ((S.C B.E).base 3 three_pos dvd_rfl).2
  refine ⟨ζ, z, fun σ s x hx => ?_⟩
  obtain ⟨s1, s2⟩ := linear_recurrence_eq_lem_96 σ (f σ s).1
  obtain ⟨T, -, -, c1⟩ := a.b.val_fld_656 g r M M0 hg.galois_mem_lem_4 σ s1 x.1 hx.1
  obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 abelian_heights_eq_lem_2914 s2
  obtain ⟨p, u, m, c2⟩ := e1 x.2 hx.2
  replace c2 := e2 _ _ _ m c2
  have c0 := artin_galois_prop_lem_1574 𝒟 (p := x) (p' := (T, p)) c1 c2
  refine ⟨⟨_, c0⟩, fun x' h => ?_⟩
  obtain ⟨h1, h2⟩ := matrix_linear_ne_zero_lem_464 (x := 𝒟.θ T) (x' := (S.C B.D).θ M p) (𝒟.matrix_linear_ne_zero_of_matrix_lem_2 h.2.1.1) (poly_prop_of_coeff_lem_4.model.ne _ h.2.1.2)
    (matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_3008 c0.2.2) h.2.2)
  obtain ⟨γ, g1, w, g2, e⟩ := (𝒟.sep T c1.2.1 _ h.2.1.1).1 h1
  obtain ⟨δ, coreArithmeticDef_2204, e'⟩ := (poly_prop_of_coeff_lem_4.sep p c2.2.1 _ h.2.1.2).1 h2
  have matrixLinearDef_216 : ∀ T ∈ OptimalSubvarieties.absDef_574 g r, MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (OptimalSubvarieties.tau_2 T) = fun k => OptimalSubvarieties.co M T (none, k) := fun T h => funext fun k =>
    (((a.b.hB1 g r).1 T h).2.2.2 M (none, k)).2.symm
  have absDef_436 : OptimalSubvarieties.tau_2 w = OptimalSubvarieties.tau_2 T := by
    rw [(((a.l.val_fld_3830 g r).2.2 T c1.2.1).2.2.2.2.2 𝔲 𝒟.symm).2.2.2] at g2
    obtain ⟨S, -, rfl⟩ := g2
    ext i j
    simp [OptimalSubvarieties.tau_2, OptimalSubvarieties.IsMatrixCoeffMatrixEqZeroPred]
  obtain ⟨v, m1, matrix_linear_eq_lem_12938⟩ := matrix_linear_exists_lem_880 a.G hg abelian_heights_eq_lem_2914 s1 (τ := OptimalSubvarieties.tau_2 x.1) (τ' := OptimalSubvarieties.tau_2 x'.1) ⟨hx.1.2, h.2.1.1.2, by
    refine matrix_linear_eq_lem_12252 (y := MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (OptimalSubvarieties.tau_2 T)) ?_ ?_
    · rw [matrixLinearDef_216 _ hx.1, matrixLinearDef_216 _ c1.2.1]; exact artin_galois_eq_lem_4236 _ c1.2.2
    · rw [← absDef_436, matrixLinearDef_216 _ g2.1, matrixLinearDef_216 _ h.2.1.1, e]; exact artin_galois_eq_lem_4236 _ ((((a.b.val_fld_5832 g r M c 𝒯 hg).mem γ).1 g1).2 w g2.1)⟩
  obtain ⟨SchemesCurvesNs872, t1, t2⟩ := y.artin_galois_eq_lem_6502 g _ _ _ B.sum_prod_eq_lem_184
  obtain ⟨u1, log_sum_prod_exists_lem, -⟩ := t2 σ _ _ v m1 matrix_linear_eq_lem_12938
  obtain ⟨z', core_arithmetic_eq_lem_20322, val_fld_1812, -⟩ := ((S.C B.E).ex 3 σ three_pos dvd_rfl (f σ s).2).1 (B.IsMatrixLinearLePred x) (matrix_linear_mem_lem_328 hx)
  have val_fld_5106 := ((y.m0 _ (matrixLinearDef_1564 (S.C B.D)) σ _ _ u m).2.2.1 δ (core_arithmetic_le_lem_6248 abelian_heights_eq_lem_2914 coreArithmeticDef_2204)).1
  rw [← e'] at val_fld_5106
  exact sum_prod_mem_of_mvpoly_poly_lem y B.card_prod_le_lem_40 (P := matrixLinearDef_1564 (S.C B.E)) (y.mvpolyPolyIdealDef_138 g _ _ _ B.sum_prod_eq_lem_184 SchemesCurvesNs872 t1 _ _) (y.pc _ _ _ (S.C B.D)) log_sum_prod_exists_lem val_fld_5106 val_fld_1812
end MixedShimura.CoreArithmeticNs3696
