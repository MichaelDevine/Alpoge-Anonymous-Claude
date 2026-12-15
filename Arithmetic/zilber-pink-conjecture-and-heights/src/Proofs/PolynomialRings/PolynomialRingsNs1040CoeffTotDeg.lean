import Proofs.PolynomialRings.PolynomialRingsNs1040CoreArithmetic584
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.MatrixLinear.MCoprimeMemPred8

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.PolynomialRingsNs1040
open MvPolynomial PureShimuraBounds.K PolynomialRingsNs274 PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.MatrixLinearNs832 PureShimuraBounds.ArtinGaloisNs2270
open PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 hiding X ext
open PureShimura.MatrixLinearNs14.B (matrix_linear_eq_lem_2862 matrix_linear_mem_lem_2062)
variable {T T' : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {m' : T'.MatrixLinearNs1644} {R R' : ℕ} {F : ℕ → ℕ}
theorem coeff_tot_deg_eq_of_mvpoly_poly_lem_12 {σ τ K : Type} [CommRing K] (e : σ ≃ τ) {P : MvPolynomial σ K} (h : PolynomialRingsNs8 R P) : PolynomialRingsNs8 R (rename e P) :=
  ⟨(totalDegree_rename_le _ _).trans h.1, fun μ => by
    obtain ⟨d, rfl⟩ := Finsupp.mapDomain_surjective e.surjective μ
    rw [coeff_rename_mapDomain _ e.injective]; exact h.2 d⟩
theorem polynomial_rings_le_lem_500 (h : MatrixLinearNs14 m R) (l : R ≤ R') : MatrixLinearNs14 m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, P.matrix_linear_eq_lem_5486 h.2.2.2.2.2 l⟩
theorem polynomial_rings_eq_lem_4984 {f} (h : PolynomialRingsNs90 m R f) (l : R ≤ R') : PolynomialRingsNs90 m R' f :=
  h.imp fun _ q => ⟨q.1, q.2.1.trans l, fun i => (q.2.2.1 i).imp fun _ => And.imp_left (polynomial_rings_eq_lem_1320 · l), q.2.2.2⟩
theorem polynomial_rings_eq_lem_4124 (e : Ext m m') (y i) : polynomial_rings_eq_lem_4492 m' y i = polynomial_rings_eq_lem_4492 m (e.x y) (e.κ i) := (congrArg _ (e.finrankDef_12.1 i)).trans ((e.act y).2.2 _)
theorem polynomial_rings_eq_lem_4680 (e : Ext m m') (h : ArtinGaloisNs2070 m R) : ArtinGaloisNs2070 m' R := by
  obtain ⟨⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩, h7⟩ := h
  obtain ⟨x, -⟩ := not_forall.1 (mt finrank_inj_card_eq_lem T'.val_fld_3136.1)
  obtain ⟨c, k, -⟩ := ((m'.matrix_linear_nonempty_lem_12 _).1 ⟨x, rfl⟩).1
  obtain ⟨I, n, -⟩ := m'.core_arithmetic_eq_lem_19028 x
  have j := matrix_linear_eq_lem_2862 (SchemesCurvesNs.P.core_arithmetic_eq_lem_18068 I) (.mk0 2 two_ne_zero) x
  rw [map_mul] at n
  nth_rw 1 [e.finrankDef_12.2.2.2] at j
  rw [(e.act _).2.2, (e.act x).1, matrix_linear_eq_lem_2862 (SchemesCurvesNs.P.core_arithmetic_eq_lem_18068 _), ← (e.act x).2.2, ← e.finrankDef_12.2.2.2, mul_left_inj' (right_ne_zero_of_mul n), e.n] at j
  replace j := Nat.pow_right_injective (le_refl 2) (Nat.cast_injective (R := ℂ) ((Nat.cast_pow _ _).trans (j.trans (Nat.cast_pow 2 _).symm)))
  refine ⟨⟨h1, (Fintype.card_congr e.κ).trans_le h2, le_trans (ge_of_eq ((m.deg_lt_fld_2.2 _ ((e.finrankDef_12.2.2.1 c).1 k)).symm.trans (Eq.trans
    (Finsupp.sum_mapDomain_index (h := fun _ n => n) (fun _ => rfl) fun _ _ _ => rfl) (m'.deg_lt_fld_2.2 c k)))) h3, e.n.trans_le h4,
    (Nat.eq_of_mul_eq_mul_right T.n.succ_pos (Nat.succ_injective j)).ge.trans h5, ?_⟩, fun I => ?_⟩
  · rintro _ _ _ b q ⟨y, rfl⟩
    obtain ⟨y', z⟩ := core_arithmetic_eq_lem_23628 () (polynomial_rings_eq_lem_4492 m' y ∘ e.κ.symm) () (b ∘ e.κ.symm) (fun P Q p p' => by
      have := q _ _ (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 (e.κ.symm.prodCongr (.refl _)) p) (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 (e.κ.symm.prodCongr (.refl _)) p')
      simp only [PureShimuraBounds.ev, eval_rename] at this
      exact this)
      ⟨e.x y, _root_.funext fun i => by simp [polynomial_rings_eq_lem_4124 e]⟩
    exact ⟨e.x.symm y', _root_.funext fun i => by simp [polynomial_rings_eq_lem_4124 e, z]⟩
  · obtain ⟨P, p, q⟩ := h7 fun b => e.κ (I (b.cast (congrArg (· + 1) e.n.symm)))
    refine ⟨_, coeff_tot_deg_eq_of_mvpoly_poly_lem_12 e.κ.symm p, ?_⟩
    rw [e.finrankDef_12.2.2.2, q, comp_aeval_apply, aeval_rename]
    exact congrArg (aeval · P) (_root_.funext fun i => by simp [e.finrankDef_12.1])
theorem combinatoricsGraphDef_34 {D : PolynomialRingsNs280} {o : ArtinGaloisNs300 T D} {C : D.LinearRecurrenceNs6} {M} (h : Is o 1 C M m) (c : Fintype.card m.κ ≤ R) : C.r M ≤ R ∧ ∃ a ≤ R,
    ∃ f : m.κ → Fin a → Fin (C.r M), ∀ x, ∃ s ≠ 0, ∀ i, polynomial_rings_eq_lem_4492 m x i = s * ∏ k, C.θ M (o.pr x) (f i k) := by
  obtain ⟨a, e, v, -⟩ := h.prodDef_104
  have k : Fintype.card m.κ = C.r M ^ (a + 1) := by simpa using Fintype.card_congr e
  refine ⟨(Nat.le_self_pow a.succ_ne_zero _).trans (k ▸ c), (le_or_gt (C.r M) 1).elim (fun l => ⟨0, R.zero_le, fun _ => Fin.elim0, fun x => ?_⟩)
    fun l => ⟨_, (Nat.lt_pow_self l).le.trans (k ▸ c), e, fun x => (v x).imp fun s q => ?_⟩⟩
  · obtain ⟨j, n⟩ := m.prod_ne_zero_lem_6 x
    exact ⟨_, n, fun i => by rw [Fintype.card_le_one_iff.1 (k.trans_le (pow_le_one' l _)) i j, Fin.prod_univ_zero, mul_one]; rfl⟩
  · rw [ConvexMeasureNs1604.matrix_linear_ne_zero_lem_240] at q
    exact ⟨fun z => let ⟨i, n⟩ := m.prod_ne_zero_lem_6 x; n (by rw [q, z, zero_mul]), q⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 400000 in
theorem polynomial_rings_prop_of_card_prod_lem (B : ContainsSpecialLinear R) (L : MatrixLinearNs2280 T T') {e : m.κ → ℕ} {Y : Type} {U : Set Y} {r r' a a' : ℕ} {θ : Y → Fin r → ℂ} {θ' : Y → Fin r' → ℂ}
    {f : m.κ → Fin a → Fin r} {f' : m'.κ → Fin a' → Fin r'} {π : T'.X → Y} (p : ∀ x, π x ∈ U) (mvpoly_poly_ideal_mem_lem_34 : ∀ y ∈ U, ∃ x, ∀ u : ℂˣ, π (u • x) = y)
    (v : ∀ x, ∃ s ≠ 0, ∀ i, polynomial_rings_eq_lem_4492 m (L.l x) i = s * ∏ k, θ (π x) (f i k)) (v' : ∀ x, ∃ s ≠ 0, ∀ i, polynomial_rings_eq_lem_4492 m' x i = s * ∏ k, θ' (π x) (f' i k))
    (g : IsArtinGaloisEqPred1512 R (IsPolynomialRingsExistsPred280 U θ' θ)) (l : r ≤ R ∧ r' ≤ R ∧ a ≤ R ∧ a' ≤ R ∧ Fintype.card m.κ ≤ R ∧ Fintype.card m'.κ ≤ R ∧ ∀ i, e i ≤ R) :
    IsArtinGaloisEqPred1512 (A 1 R) fun u : Unit × _ => u.2 ∈ CoreArithmeticNs38 m m' L e := by
  have k : ∀ x t (s : ℂ), s ≠ 0 → ((coreArithmeticDef_584 e (polynomial_rings_eq_lem_4492 m (L.l x))).eval t = 0 ↔ ∑ i, (∏ k, (s • θ (π x)) (f i k)) * t ^ e i = 0) := fun x t s n => by
    obtain ⟨c, c0, q⟩ := v x
    simp [coreArithmeticDef_584, Polynomial.eval_finset_sum, q, Finset.prod_mul_distrib, mul_assoc, ← Finset.mul_sum, c0, n]
  rw [show (fun u : Unit × _ => u.2 ∈ CoreArithmeticNs38 m m' L e) = fun u => ∃ p q s, IsPolynomialRingsExistsPred280 U θ' θ (p, q) ∧ ¬ s = 0 ∧ (∀ i, u.2 (.inl i) = s * ∏ k, p (f' i k)) ∧
      ∑ i, (∏ k, q (f i k)) * u.2 (.inr ()) ^ e i = 0 from _root_.funext fun u => propext ⟨?_, ?_⟩]
  · generalize IsPolynomialRingsExistsPred280 U θ' θ = G at g
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) r 0 := ⟨l.1⟩
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) r' 0 := ⟨l.2.1⟩
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) a 0 := ⟨l.2.2.1⟩
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) a' 0 := ⟨l.2.2.2.1⟩
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) (Fintype.card m.κ) 0 := ⟨l.2.2.2.2.1⟩
    have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) (Fintype.card m'.κ) 0 := ⟨l.2.2.2.2.2.1⟩
    have : ∀ i, CoreArithmeticNs1070 (witt_subspace_le_lem_560 B) (e i) 0 := fun i => ⟨l.2.2.2.2.2.2 i⟩
    have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 B) g).comp
    exact polynomial_rings_prop_of_abs_lem_6 B
  · rintro ⟨x, q, z⟩
    obtain ⟨s, n, w⟩ := v' x
    exact ⟨_, _, s, ⟨_, p x, 1, 1, one_ne_zero, one_ne_zero, rfl⟩, n, fun i => (congrFun q i).trans (by rw [w, one_smul]), (k x _ 1 one_ne_zero).1 z⟩
  · rintro ⟨_, _, s, ⟨y, b, t', t, n', n, ⟨⟩⟩, s0, q, z⟩
    obtain ⟨x, w⟩ := mvpoly_poly_ideal_mem_lem_34 y b
    obtain ⟨c, c0, w'⟩ := v' x
    refine ⟨Units.mk0 _ (div_ne_zero (mul_ne_zero s0 (pow_ne_zero a' n')) c0) • x, _root_.funext fun i => (q i).trans (Eq.trans ?_ (schemes_curves_eq_lem_1672 _ x i).symm),
      (k _ _ t n).2 (by rwa [w])⟩
    rw [show T'.ev x _ = _ from w' i, ← one_smul ℂˣ x, w, ← mul_assoc, Units.val_mk0, div_mul_cancel₀ _ c0]
    simp [Finset.prod_mul_distrib, mul_assoc]
theorem matrix_linear_le_lem_224 (polyIdealPrimeDef : CardStruct106) (g : PolynomialRingsNs712 F) (core_arithmetic_eq_lem_22208 : IsPolynomialRingsExistsPred142 F) (artinGaloisDef_934 : IsMatrixLinearExistsPred330 F) (L : MatrixLinearNs2280 T T') (h : MatrixLinearNs14 m' R) (c : Fintype.card m.κ ≤ R)
    (c' : Fintype.card (m'.κ ⊕ Unit) ≤ R) (d : IsArtinGaloisEqPred1512 R fun u : Unit × _ => u.2 ∈ CoreArithmeticNs38 m m' L fun i => Fintype.equivFin m.κ i) :
    ∃ L' : MatrixLinearNs2280 T T', L'.l = L.l ∧ L'.b ≤ A 2 (A 9 R) ∧ CoreArithmeticNs428 m' (F (A 2 (A 1 (A 1 (A 9 R))))) m L' := by
  obtain ⟨ξ, convexMeasureDef_464⟩ := (core_arithmetic_eq_lem_22208 T' m' R h).2.1
  have B := matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 9) h.1
  have IsNormLePred22 := polynomial_rings_iff_lem_290 m m' L (Fin.val_injective.comp (Fintype.equivFin m.κ).injective) convexMeasureDef_464 (fun i => (Fin.is_lt _).le) (IsIdealAbsExistsPred c) (IsIdealAbsExistsPred c') (D := A 1 (A 9 R))
    (by rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
        exact (submodule_abs_le_lem_32.iterate 24 ((Nat.le_mul_self _).trans (sqrt_norm_sum_le_lem _))).trans (mvpoly_poly_le_lem_174 B (k := 25)))
    (((polyIdealPrimeDef Unit _ R _ () h.1 (P.IsCoreArithmeticEqPred2 h.1 (k := 0)) c' d).2 _ (Set.mem_insert _ _)).2 (·.elim)).le
  have wt := fun z (q : mvpolyPolyDef_48 (A 1 (A 9 R)) (polynomial_rings_eq_lem_4492 m' ξ, z)) => (CoreArithmeticNs186.polynomial_rings_eq_lem_1386 (m'.κ → ℂ) ℂ _ (matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_mem_of_mvpoly_poly_lem_134 B)) (IsIdealAbsExistsPred (IsIdealAbsExistsPred (IsIdealAbsExistsPred (by simpa [diff_deriv_eq_lem, MatrixLinearNs44.ι] using h.2.1))))
    (P.IsCoreArithmeticEqPred2 (matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_mem_of_mvpoly_poly_lem_134 B)) (k := 1)) _ (mvpoly_poly_card_exists_lem_16 (matrix_linear_mem_of_mvpoly_poly_lem_134 B) (IsIdealAbsExistsPred (IsIdealAbsExistsPred h.2.1))) () _ _ q).2 (abs_eq_lem_1268 _).countable
  haveI := (abs_eq_lem_1268 (R := A 1 (A 9 R)) (polynomial_rings_eq_lem_4492 m' ξ)).to_subtype
  obtain ⟨N, W, e⟩ := (Set.Finite.of_injOn (f := fun (W : m.κ → T'.R) i => T'.ev ξ (W i))
    (t := {u | ∀ i, u i ∈ {c | mvpolyPolyDef_48 (A 1 (A 9 R)) (polynomial_rings_eq_lem_4492 m' ξ, c)}}) (s := {W | ∃ s, ∀ i, T'.PolynomialRingsNs64 ((A 9 R + 1) * Fintype.card m.κ) (W i) ∧
    T'.ev ξ (W i) = s * polynomial_rings_eq_lem_4492 m (L.l ξ) i ∧ mvpolyPolyDef_48 (A 1 (A 9 R)) (polynomial_rings_eq_lem_4492 m' ξ, T'.ev ξ (W i))}) (fun _ ⟨_, q⟩ i => (q i).2.2)
    (fun _ _ _ _ q => _root_.funext fun i => convexMeasureDef_464 (congrFun q i)) (Set.Finite.pi' fun _ => abs_eq_lem_1268 _)).fin_embedding
  choose s w using fun a => e.le ⟨a, rfl⟩
  obtain ⟨_, ⟨i, -⟩, _, q⟩ := IsNormLePred22 ξ
  obtain ⟨L', l1, convexMeasureDef_642, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := mk m L convexMeasureDef_464 (Nat.mul_pos (Nat.succ_pos _) (Fintype.card_pos_iff.2 ⟨i⟩)) W (fun a => ⟨s a, fun i => ⟨(w a i).1, (w a i).2.1⟩⟩)
    fun y => let ⟨_, n, q⟩ := IsNormLePred22 y; let ⟨a, z⟩ := e.ge q; ⟨a, by rwa [z]⟩
  refine ⟨L', l1, convexMeasureDef_642.trans_le (core_arithmetic_le_lem_90 B (ad (j := 0) B le_rfl (P.IsCoreArithmeticEqPred2 B (k := 1))) (IsIdealAbsExistsPred (IsIdealAbsExistsPred c))), sqrtNormIntegralDef.trans_le (le_trans ?_ ((tensorPower (j := 0) (matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_mem_of_mvpoly_poly_lem_134 B))) (wt _ (q i).2.2).2 (IsIdealAbsExistsPred (IsIdealAbsExistsPred (IsIdealAbsExistsPred (IsIdealAbsExistsPred (IsIdealAbsExistsPred c)))))).trans
    ((core_arithmetic_le_lem_5182 (by omega)).trans (g.le _)))), fun a i => (core_arithmetic_le_lem_1308 a i).elim fun b z => z ▸ (artinGaloisDef_934 T' m' _ (polynomial_rings_le_lem_500 h (IsIdealAbsExistsPred (IsIdealAbsExistsPred (IsIdealAbsExistsPred (IsIdealAbsExistsPred le_rfl))))) _).1 ξ convexMeasureDef_464
      (wt _ (w b i).2.2).1⟩
  have := Nat.card_le_card_of_injective (fun a i => (⟨_, (w a i).2.2⟩ : {c | mvpolyPolyDef_48 (A 1 (A 9 R)) (polynomial_rings_eq_lem_4492 m' ξ, c)}))
    fun a b z => W.injective (_root_.funext fun i => convexMeasureDef_464 (congrArg Subtype.val (congrFun z i)))
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := m.κ), Nat.card_eq_fintype_card (α := Fin N), Fintype.card_fin] at this
  exact this
theorem polynomial_rings_eq_lem_4472 (core_arithmetic_eq_lem_15082 : MatrixLinearNs832.IsMatrixLinearExistsPred172) (polyIdealPrimeDef : CardStruct106) (g : PolynomialRingsNs712 F) {S : WittSubspaceNs1120} (nm : ExplicitInequalities F S) (core_arithmetic_eq_lem_22208 : IsPolynomialRingsExistsPred142 F) (artinGaloisDef_934 : IsMatrixLinearExistsPred330 F) : IsMatrixLinearExistsPred152 (IsCombinatoricsGraphLePred60 F) S := by
  rintro D _ M T o m R ⟨I, rfl⟩ D₁ _ M₁ T₁ o₁ m₁ α z ⟨I₁, rfl⟩ s1 s2 mvpoly_poly_le_of_submodule_lem
  obtain ⟨⟨B, -, ⟨p, t, l⟩, ms, -⟩, B₁, -, ⟨p₁, t₁, l₁⟩, ms₁, -⟩ := And.intro I.sz I₁.sz
  obtain ⟨T', m', e, L, can, pr, artin_galois_prop_lem_1672⟩ := core_arithmetic_eq_lem_15082 D _ M T o m p t I.is D₁ _ M₁ T₁ o₁ m₁ p₁ t₁ I₁.is α z mvpoly_poly_le_of_submodule_lem
  have u : ∀ R, R ≤ F R := fun R => (IsIdealAbsExistsPred le_rfl).trans (g.le R)
  have ms' := polynomial_rings_eq_lem_4680 e ms₁
  obtain ⟨⟨r1, a, a1, f, v⟩, r2, a', a2, f', v'⟩ := And.intro (combinatoricsGraphDef_34 I.is (ms.1.2.1.trans (u R))) (combinatoricsGraphDef_34 I₁.is (ms₁.1.2.1.trans (u R)))
  obtain ⟨L', l1, convexMeasureDef_642, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := matrix_linear_le_lem_224 polyIdealPrimeDef g core_arithmetic_eq_lem_22208 artinGaloisDef_934 L (polynomial_rings_le_lem_500 ms'.1 (IsIdealAbsExistsPred (u R))) (IsIdealAbsExistsPred (ms.1.2.1.trans (u R))) (Fintype.card_sum.trans_le
    (ad (j := 0) (B.1.trans (u R)) (ms'.1.2.1.trans (u R)) (P.IsCoreArithmeticEqPred2 (B.1.trans (u R)) (k := 1)))) (polynomial_rings_prop_of_card_prod_lem (B.1.trans (u R)) L (π := fun x => o₁.pr (e.x x))
      (f' := fun i => f' (e.κ i)) (fun _ => matrix_linear_mem_lem_2062 _) (fun y k => ⟨e.x.symm (o₁.sec y), fun u => by
        rw [(e.act _).1, e.x.apply_symm_apply]; exact ((o₁.im.2 _ _).2 ⟨u, rfl⟩).symm.trans (o₁.sc y k).1⟩) (fun x => by simpa only [pr] using v (L.l x))
      (fun x => (v' (e.x x)).imp fun _ => And.imp_right fun q i => (polynomial_rings_eq_lem_4124 e x i).trans (q _)) (nm.matrixLinearDef_1292 _ _ α z _ _ R B₁ B ⟨p₁, t₁, l₁⟩ ⟨p, t, l⟩ s1 s2 ⟨mvpoly_poly_le_of_submodule_lem.lie, mvpoly_poly_le_of_submodule_lem.cen, mvpoly_poly_le_of_submodule_lem.mem⟩)
      ⟨r1, r2, a1, a2, ms.1.2.1.trans (u R), ms'.1.2.1.trans (u R), fun i => (Fin.is_lt _).le.trans (ms.1.2.1.trans (u R))⟩)
  have k : F (A 2 (A 1 (A 1 (A 9 (A 1 (F R)))))) ≤ IsCombinatoricsGraphLePred60 F R := by
    rw [core_arithmetic_le_lem_2860, core_arithmetic_le_lem_2860, core_arithmetic_le_lem_2860, core_arithmetic_le_lem_2860]
    exact (g.mono (core_arithmetic_le_lem_2526 g (n := 2) (by omega) _)).trans (Function.monotone_iterate_of_id_le u (show 4 ≤ 99 by omega) R)
  exact ⟨T', m', e, L', can, ms', ⟨sqrtNormIntegralDef.trans k, fun a i => polynomial_rings_eq_lem_4984 (core_arithmetic_le_lem_1308 a i) k⟩, convexMeasureDef_642.trans (by rw [core_arithmetic_le_lem_2860, core_arithmetic_le_lem_2860]; exact core_arithmetic_le_lem_4370 g (by omega)), l1 ▸ pr, artin_galois_prop_lem_1672⟩
theorem polynomial_rings_eq_lem_4250 {S : WittSubspaceNs1120} (h : IsMatrixLinearExistsPred152 F S) : M.IsMatrixLinearExistsPred172 F S := fun D M T o m R I D₁ M₁ T₁ o₁ m₁ α z I₁ s1 s2 mvpoly_poly_le_of_submodule_lem _ =>
  let ⟨T', m', e, L, a, b, c, _, d⟩ := h D _ M T o m R ⟨I, rfl⟩ D₁ _ M₁ T₁ o₁ m₁ α z ⟨I₁, rfl⟩ s1 s2 mvpoly_poly_le_of_submodule_lem; ⟨T', m', e, L, a, b, c, d⟩
end PureShimuraBounds.M.PolynomialRingsNs1040
