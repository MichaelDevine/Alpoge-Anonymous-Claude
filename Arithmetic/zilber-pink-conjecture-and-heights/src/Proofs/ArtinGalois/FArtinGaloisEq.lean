import Proofs.ArtinGalois.PureShimuraBoundsArtinGalois144
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.ComplexAnalytic.MatrixLinearNs1644ArtinGaloisIff
import Proofs.PolynomialRings.MatrixLinearNs1644MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.F
open PureShimura PureShimuraBounds.MatrixLinearNs1644 MvPolynomial Filter

theorem artin_galois_eq_lem_2904 (lv : PureShimura.F.CanonicalHeights) (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (ch : AbelianHeightsNs16.IsDiffExistsPred10) (nu : AbelianHeightsNs16.CoreArithmeticNs938) (mvpolyPolyIdealDef_138 : AbelianHeightsNs16.IsComplexAnalyticIffPred14) {D : PolynomialRingsNs280} {M k n c R : ℕ}
    {θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin n → ℂ} {ζ' : ℂ} (M0 : 0 < M) (bs : MatrixLinearNs826.ComplexAnalyticNs18 M k θ) (c2 : 2 ≤ c) (matrix_linear_le_lem_238 : n * n ≤ R) (val_fld_864 : k * 2 ≤ R)
    (al : PolynomialRingsNs410 R ζ') (combinatoricsGraphDef_88 : ∀ r (G : MvPolynomial (Fin r) ℂ), PolynomialRingsNs8 c G → ∃ H : MvPolynomial (Option (Fin r)) ℤ, MatrixLinearNs466 R H ∧
      ∀ x, aeval (fun o => o.elim ζ' x) H = 0 ↔ eval x G = 0)
    (g2 : ∀ u, (∀ G, PolynomialRingsNs8 c G → (∀ y ∈ D.X, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) G = 0) → eval u G = 0) →
      ∀ k (P : MvPolynomial (Fin n) ℂ), P.IsHomogeneous k → (∀ y ∈ D.X, eval (θ y) P = 0) → eval u P = 0) :
    ∃ (r : ℕ) (θ' : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ), ArtinGaloisNs80 D.L D.y₀ θ' M R ζ' ∧ CombinatoricsGraphNs618 D θ θ' ζ' 2 := by
  classical
  have le : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 := fun _ u => AbelianHeightsNs16.matrix_linear_iff_lem_886 lv (AbelianHeightsNs16.polynomial_rings_eq_lem_90 lv u)
  obtain ⟨d, d0, derivDef_58, up, deriv_norm_integral_le_lem_2⟩ := AbelianHeightsNs16.MatrixLinearNs1644.artin_galois_iff_lem_538 lv fr ho le
  obtain ⟨⟨𝒯, b, one⟩, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_96, -, full⟩ := bs
  obtain ⟨m, hm⟩ : ∃ m : {t : Fin n // {t} ∈ 𝒯} → MvPolynomial (Fin n) ℂ, ∀ p, m p = X p.1 := ⟨_, fun _ => rfl⟩
  have IsMatrixLinearLePred76 : ∀ y ∈ D.X, ∃ p, eval (θ y) (m p) ≠ 0 := fun y u => by
    obtain ⟨T, a, z⟩ := b.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y u
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 (one T a)
    exact ⟨⟨t, a⟩, by simpa [hm] using z⟩
  have mp : ∀ p, (m p).IsHomogeneous 1 ∧ (∀ K, m p ∈ ArtinGaloisNs2824 (Fin n) K) ∧
      (∃ Q, ∀ u, eval u (m p) = (∏ i ∈ {p.1}, u i) * eval u Q) ∧ ∀ u, eval u (m p) ≠ 0 → u ≠ 0 := fun p => by
    rw [hm]
    exact ⟨isHomogeneous_X _ _, fun _ => mvpoly_poly_coeff_mem_lem_22 _, ⟨1, by simp⟩, fun u h z => h (by simp [z])⟩
  obtain ⟨r, matrix_linear_le_lem_1950, ⟨e⟩⟩ : ∃ r ≤ R, Nonempty (Fin r ≃ {t : Fin n // {t} ∈ 𝒯} × Fin n) := ⟨_, (Fintype.card_prod _ _).le.trans
    ((Nat.mul_le_mul ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n)) (Fintype.card_fin n).le).trans matrix_linear_le_lem_238),
    ⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin r → MvPolynomial (Fin n) ℂ, ∀ s, μ s = m (e s).1 * X (e s).2 := ⟨_, fun _ => rfl⟩
  have h_step_hyp_48572 : ∀ s, (μ s).IsHomogeneous 2 := fun s => by rw [hμ]; exact (mp _).1.mul (isHomogeneous_X _ _)
  have h_mem_hyp_516 : ∀ K s, μ s ∈ ArtinGaloisNs2824 (Fin n) K := fun K s => by rw [hμ]; exact mul_mem ((mp _).2.1 K) (mvpoly_poly_coeff_mem_lem_22 _)
  obtain ⟨g, hg⟩ : ∃ g : {t : Fin n // {t} ∈ 𝒯} → Fin n → Fin r, ∀ p i, e (g p i) = (p, i) := ⟨fun p i => e.symm (p, i), fun _ _ => e.apply_symm_apply _⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ, ∀ y s, Θ y s = eval (θ y) (μ s) := ⟨_, fun _ _ => rfl⟩
  have res : ∀ y (t : ℂ) p, (t • Θ y) ∘ g p = (t * eval (θ y) (m p)) • θ y := fun y t p => funext fun i => by
    simp only [Function.comp, Pi.smul_apply, smul_eq_mul, hΘ, hμ, hg, map_mul, eval_X, mul_assoc]
  have core_arithmetic_eq_lem_22754 : ∀ y (t : ℂ) p {j} {P : MvPolynomial (Fin n) ℂ}, P.IsHomogeneous j →
      eval (t • Θ y) (rename (g p) P) = (t * eval (θ y) (m p)) ^ j * eval (θ y) P := fun y t p j P h => by
    rw [eval_rename, res, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 h]
  have IsMvpolyPolyCardExistsPred10 : ∀ y P, eval (θ y) (bind₁ μ P) = eval (Θ y) P := fun y P =>
    (OptimalSubvarieties.matrix_linear_eq_lem_13820 _ _ _).trans (congrArg (eval · P) (funext fun s => (hΘ y s).symm))
  have nz : ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → ∃ p, eval (t • Θ y) (rename (g p) (m p)) ≠ 0 := fun y u t t0 => (IsMatrixLinearLePred76 y u).imp fun p n =>
    (core_arithmetic_eq_lem_22754 y t p (mp p).1).trans_ne (mul_ne_zero (pow_ne_zero _ (mul_ne_zero t0 n)) n)
  have : ∀ s, ∃ f, IsForm D.L D.y₀ (D.core_arithmetic_eq_of_matrix_lem_476 M) (k * 2) f ∧
      ∀ y F, IsFrame D.L D.y₀ y F → f F = Θ y s / d F ^ (k * 2) := fun s => by
    have polynomial_rings_iff_lem_218 : D.ArtinGaloisNs1316 M (k * 2) (Θ · s) := by
      simp only [hΘ]
      exact ⟨AbelianHeightsNs16.mvpoly_poly_mem_lem_102 b.artin_galois_prop_lem_1672 _, fun γ u y v => (congrArg (eval · (μ s)) (funext fun i => (linear_recurrence_eq_lem_96 i).2 γ u y v)).trans
        ((OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (h_step_hyp_48572 s) _ (θ y)).trans (congrArg (· * _) (pow_mul _ _ _).symm))⟩
    obtain ⟨Q, hQ⟩ := (mp (e s).1).2.2.1
    exact deriv_norm_integral_le_lem_2 _ _ polynomial_rings_iff_lem_218.1.1 polynomial_rings_iff_lem_218.2 (AbelianHeightsNs16.MatrixLinearNs1644.matrix_linear_le_of_mvpoly_poly_lem_2 lv ch nu M0 b (e s).1.2 (AbelianHeightsNs16.mvpoly_poly_mem_lem_102 b.artin_galois_prop_lem_1672 (Q * X (e s).2)).2 polynomial_rings_iff_lem_218.2 fun y => by
      simp only [hΘ, hμ, map_mul, hQ, mul_assoc])
  choose θ' f1 f2 using this
  have polynomial_rings_lt_lem_158 := fun y F h => pow_ne_zero (k * 2) (d0 y F h)
  have linear_recurrence_eq_lem_228 : ∀ y F, IsFrame D.L D.y₀ y F → (θ' · F) = (d F ^ (k * 2))⁻¹ • Θ y := fun y F h =>
    funext fun s => (f2 s y F h).trans (div_eq_inv_mul _ _)
  have cn : ∀ W x, x ∈ cone_2 D.L D.y₀ θ' W ↔ ∃ y ∈ W, y ∈ D.X ∧ ∃ t : ℂ, t ≠ 0 ∧ x = t • Θ y := fun W x =>
    ⟨fun ⟨y, a, F, h, s, s0, e⟩ => ⟨y, a, h.1, _, mul_ne_zero s0 (inv_ne_zero (polynomial_rings_lt_lem_158 y F h)), by rw [mul_smul, ← linear_recurrence_eq_lem_228 y F h]; exact e⟩,
      fun ⟨y, a, u, t, t0, e⟩ => (derivDef_58 y u).elim fun F h => ⟨y, a, F, h, _, mul_ne_zero t0 (polynomial_rings_lt_lem_158 y F h), funext fun s => by
        rw [e, f2 s y F h, mul_assoc, mul_div_cancel₀ _ (polynomial_rings_lt_lem_158 y F h)]; rfl⟩⟩
  have c1 : ∀ J ∈ D.X, ∀ P, (∀ x ∈ cone_2 D.L D.y₀ θ' {J}, eval x P = 0) ↔ ∀ t : ℂ, t ≠ 0 → eval (t • Θ J) P = 0 := fun J u P =>
    ⟨fun h t t0 => h _ ((cn _ _).2 ⟨J, rfl, u, t, t0, rfl⟩), fun h x hx => by
      obtain ⟨_, rfl, -, t, t0, rfl⟩ := (cn _ _).1 hx
      exact h t t0⟩
  have gi : ∀ p, Function.Injective (g p) := fun p i j h => (Prod.ext_iff.1 ((hg p i).symm.trans ((congrArg e h).trans (hg p j)))).2
  choose H2 r2 h2 using fun p => combinatoricsGraphDef_88 _ (rename (g p) (m p)) (by rw [hm, rename_X]; exact mvpoly_poly_eq_lem_2430 (one_le_two.trans c2) _)
  refine ⟨r, θ', ⟨matrix_linear_le_lem_1950, ⟨_, mul_pos linear_recurrence_eq_lem_476 two_pos, val_fld_864, f1, fun j f hf x hx => ?_⟩, fun h => ?_, fun J a J' a' h => ?_, artin_galois_eq_zero_lem_728 al,
    {H | MatrixLinearNs466 R H ∧ ∀ y ∈ D.X, ∀ t : ℂ, t ≠ 0 → aeval (fun o => o.elim ζ' (t • Θ y)) H = 0}, Set.range H2, ?_,
    Set.ext fun x => (cn _ x).trans ⟨?_, ?_⟩⟩, fun K _ δ V => ⟨?_, ?_⟩⟩
  · obtain ⟨y, -, u, t, t0, rfl⟩ := (cn _ _).1 hx
    obtain ⟨p, n⟩ := nz y u t t0
    obtain ⟨φ, a, c⟩ := up f _ hf
    obtain ⟨P, h, coreArithmeticDef_660⟩ := full (1 * j + j) φ ⟨(mvpolyPolyIdealDef_138 D _ le).1 ⟨_, a⟩, by
      rw [show k * (1 * j + j) = k * 2 * j by ring]; exact a.2.1⟩
    refine ⟨1 * j, rename (g p) P, rename (g p) (m p) ^ j, h.rename_isHomogeneous, (mp p).1.rename_isHomogeneous.pow j,
      by rw [map_pow]; exact pow_ne_zero _ n, fun J F hF => ?_⟩
    rw [linear_recurrence_eq_lem_228 J F hF, map_pow, core_arithmetic_eq_lem_22754 _ _ _ h, core_arithmetic_eq_lem_22754 _ _ _ (mp p).1, ← coreArithmeticDef_660 J hF.1, ← c J F hF, pow_mul (d F) (k * 2) j]
    have w := polynomial_rings_lt_lem_158 J F hF
    generalize d F ^ (k * 2) = v at w ⊢
    generalize eval (θ J) (m p) = a
    obtain ⟨b, rfl⟩ : ∃ b, a = v * b := ⟨_, (mul_inv_cancel_left₀ w a).symm⟩
    rw [inv_mul_cancel_left₀ w]
    ring
  · obtain ⟨y, -, u, t, t0, e0⟩ := (cn _ _).1 h
    obtain ⟨p, n⟩ := nz y u t t0
    rw [eval_rename, ← e0] at n
    exact (mp p).2.2.2 _ n rfl
  · obtain ⟨y, hy, -, t, t0, e1⟩ := (cn _ _).1 (h.ge ((cn _ _).2 ⟨J', rfl, a', 1, one_ne_zero, rfl⟩))
    rw [show y = J from hy] at e1
    obtain ⟨p, n⟩ := IsMatrixLinearLePred76 J' a'
    have q := (res J' 1 p).symm.trans ((congrArg (· ∘ g p) e1).trans (res J t p))
    rw [one_mul] at q
    exact (b.sep J a J' a').1 ⟨_, mul_ne_zero (inv_ne_zero n) (left_ne_zero_of_smul
      (q.symm.trans_ne (smul_ne_zero n (b.model.ne J' a')))), by rw [mul_smul, ← q, inv_smul_smul₀ n]⟩
  · rintro _ (h | ⟨i, rfl⟩)
    exacts [h.1, r2 i]
  · rintro ⟨y, -, u, t, t0, rfl⟩
    exact ⟨fun H h => h.2 y u t t0, (nz y u t t0).elim fun p n => ⟨_, ⟨p, rfl⟩, (h2 p _).not.2 n⟩⟩
  · rintro ⟨h, _, ⟨p, rfl⟩, n⟩
    replace n : eval (x ∘ g p) (m p) ≠ 0 := (eval_rename _ _ _).symm.trans_ne ((h2 p _).not.1 n)
    replace h : ∀ G, PolynomialRingsNs8 c G → (∀ y ∈ D.X, ∀ t : ℂ, eval (t • Θ y) G = 0) → eval x G = 0 := fun G a v =>
      let ⟨H, s, e⟩ := combinatoricsGraphDef_88 _ G a
      (e x).1 (h H ⟨s, fun y u t _ => (e _).2 (v y u t)⟩)
    obtain ⟨Q, hQ⟩ := (mp p).2.2.1
    obtain ⟨y, u, l, convexMeasureDef_642, el⟩ := b.model.image (x ∘ g p) ((mp p).2.2.2 _ n) ⟨_, p.2, left_ne_zero_of_mul ((hQ _).symm.trans_ne n)⟩
      (g2 _ fun G a v => (eval_rename _ _ _).symm.trans (h _ (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 (one_le_two.trans c2) (gi p) a) fun y u t => by
        rw [eval_rename, res]; exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_64 (v y u) _))
    refine ⟨y, u, u, _, div_ne_zero (pow_ne_zero 2 convexMeasureDef_642) n, funext fun s => ?_⟩
    have : eval x (X s * rename (g p) (m p) - rename (g p) (μ s)) = 0 := h _
      (by simp only [hμ, hm, map_mul, rename_X]; exact mvpoly_poly_tot_deg_eq_lem_30 c2 _ _ _ _) fun y u t => by
        rw [map_sub, map_mul, eval_X, core_arithmetic_eq_lem_22754 _ _ _ (mp p).1, core_arithmetic_eq_lem_22754 _ _ _ (h_step_hyp_48572 s), ← hΘ, Pi.smul_apply, smul_eq_mul]
        ring
    rw [map_sub, map_mul, eval_X, eval_rename, eval_rename, sub_eq_zero] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, this, el, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (h_step_hyp_48572 s), hΘ]
  · rintro ⟨𝒮, h, rfl⟩
    refine ⟨{Q | ∃ P ∈ 𝒮, ∃ n ≤ P.totalDegree, Q = bind₁ μ (homogeneousComponent n P)}, ?_, Set.ext fun J => and_congr_right fun u =>
      ⟨fun w => ?_, fun w P a => (c1 J u P).2 ((poly_eq_lem_2 P _).2 fun n l => (IsMvpolyPolyCardExistsPred10 J _).symm.trans (w _ ⟨P, a, n, l, rfl⟩))⟩⟩ <;>
      rintro _ ⟨P, a, n, l, rfl⟩
    · exact ⟨⟨_, Nat.mul_le_mul_left _ (l.trans (Nat.cast_le.1 (h P a).1)), (homogeneousComponent_isHomogeneous n P).aeval _ h_step_hyp_48572⟩,
        coeff_iff_lem_32.1 (artin_galois_prop_of_mvpoly_poly_lem_28 (coeff_mem_lem_120 n (coeff_iff_lem_32.2 (h P a).2)) (h_mem_hyp_516 K))⟩
    · exact (IsMvpolyPolyCardExistsPred10 J _).trans ((poly_eq_lem_2 P _).1 ((c1 J u P).1 (w P a)) n l)
  · rintro ⟨𝒮, h, rfl⟩
    refine ⟨{Q | ∃ P ∈ 𝒮, ∃ p, Q = rename (g p) P}, ?_, Set.ext fun J => and_congr_right fun u => ⟨fun w => ?_, fun w P a => ?_⟩⟩
    · rintro _ ⟨P, a, p, rfl⟩
      obtain ⟨⟨n, l, v⟩, o⟩ := h P a
      exact ⟨Nat.cast_le.2 (v.rename_isHomogeneous.totalDegree_le.trans (l.trans (Nat.le_mul_of_pos_left δ two_pos))),
        coeff_iff_lem_32.1 (artin_galois_eq_of_mvpoly_poly_lem_174 _ (coeff_iff_lem_32.2 o))⟩
    · rintro _ ⟨P, a, p, rfl⟩
      obtain ⟨⟨n, -, v⟩, -⟩ := h P a
      exact (c1 J u _).2 fun t _ => (core_arithmetic_eq_lem_22754 _ _ _ v).trans (mul_eq_zero_of_right _ (w P a))
    · obtain ⟨⟨n, -, v⟩, -⟩ := h P a
      obtain ⟨p, q⟩ := IsMatrixLinearLePred76 J u
      exact (mul_eq_zero.1 ((core_arithmetic_eq_lem_22754 J 1 p v).symm.trans ((c1 J u _).1 (w _ ⟨P, a, p, rfl⟩) 1 one_ne_zero))).resolve_left
        (pow_ne_zero _ (mul_ne_zero one_ne_zero q))

attribute [local irreducible] A
theorem submodule_matrix_le_lem (D : PolynomialRingsNs280) : MatrixLinearNs898 D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.submoduleDef_14 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [submoduleMatrixMatrixDef_2, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
theorem artin_galois_prop_lem_1646 {G : ℕ → ℕ} {S : WittSubspaceNs1120} (nm : ExplicitInequalities G S) {D : PolynomialRingsNs280} {M R : ℕ} (sd : ArtinGaloisNs818 D R) (l : ConvexMeasureSitesNs M R) :
    IsArtinGaloisEqPred1512 (G R) (IsPolynomialRingsExistsPred280 D.X ((S.C D).θ M) ((S.C D).θ M)) := by
  have ArtinGaloisNs1956 : 1 ≤ R := l.1.trans_le l.2.2
  have z : PolynomialRingsNs410 R (0 : ℝ) := poly_coeff_eq_of_abs_lem (n := 0) ArtinGaloisNs1956 zero_le_one Int.cast_zero.symm
  have d := nm.matrixLinearDef_1292 D D 1 0 M M R sd sd l l (fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [poly_coeff_eq_of_abs_lem (n := 1) ArtinGaloisNs1956 le_rfl Int.cast_one.symm, poly_coeff_eq_of_abs_lem (n := 0) ArtinGaloisNs1956 zero_le_one Int.cast_zero.symm]) (fun _ => z) (submodule_matrix_le_lem D)
  simpa only [submoduleMatrixMatrixDef_2, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero] using d
theorem artin_galois_le_lem_1798 {K α : Type} [Field K] [MatrixLinearNs44 K α] {T : CoreArithmeticNs1748 K} {S : T.W → α → Prop} {b c : ℕ} (h : IsArtinGaloisEqPred256 T b S) (l : b ≤ c) : IsArtinGaloisEqPred256 T c S :=
  fun w a w' a' e => h w a w' a' fun P Q p q => e P Q (mvpoly_poly_inj_le_lem p l) (mvpoly_poly_inj_le_lem q l)
theorem prod_eq_lem_8 {K α β : Type} [Field K] [MatrixLinearNs44 K α] [MatrixLinearNs44 K β] {b : ℕ} (l : 1 ≤ b) : MatrixLinearNs2040 K b fun a : α × β => (a.2, a.2) := by
  rintro (j | j) <;> refine ⟨X (.inr j), mvpoly_poly_eq_lem_2430 l _, fun a => ?_⟩ <;> rw [ev, eval_X] <;> rfl
theorem artin_galois_eq_zero_of_mvpoly_poly_lem_72 (core_arithmetic_eq_lem_16174 : K.IsMvpolyPolyDerivIffPred2 ℂ) (polyIdealPrimeDef : K.CardStruct106) {α : Type} {Y : Set α} {n b b₀ : ℕ} {θ : α → Fin n → ℂ} (B : ContainsSpecialLinear b) (f : b₀ ≤ b)
    (r1 : n ≤ b) (d : IsArtinGaloisEqPred1512 b₀ (IsPolynomialRingsExistsPred280 Y θ θ)) (u : Fin n → ℂ)
    (hu : ∀ G, PolynomialRingsNs8 (A 11 b) G → (∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) G = 0) → eval u G = 0)
    (j : ℕ) (P : MvPolynomial (Fin n) ℂ) (p : P.IsHomogeneous j) (v : ∀ y ∈ Y, eval (θ y) P = 0) : eval u P = 0 := by
  have c0 : diff_deriv_eq_lem ℂ Unit = 0 := by
    unfold diff_deriv_eq_lem
    exact (Fintype.card_congr (β := Empty) (Equiv.refl _)).trans (by simp)
  have c1 : diff_deriv_eq_lem ℂ (Unit × (Fin n → ℂ)) = n := by
    unfold diff_deriv_eq_lem
    exact (Fintype.card_congr (β := (Empty ⊕ Fin n × Unit)) (Equiv.refl _)).trans (by simp)
  have c2 : diff_deriv_eq_lem ℂ ((Fin n → ℂ) × (Fin n → ℂ)) = n + n := by
    unfold diff_deriv_eq_lem
    exact (Fintype.card_congr (β := (Fin n × Unit ⊕ Fin n × Unit)) (Equiv.refl _)).trans (by simp)
  have d0 : IsArtinGaloisEqPred1512 (A 1 b) (IsPolynomialRingsExistsPred280 Y θ θ) := artin_galois_le_lem_1798 d (ArtinGaloisNs2270.IsIdealAbsExistsPred f)
  have q : MatrixLinearNs2040 ℂ (A 1 b) fun a : Unit × (Fin n → ℂ) => (a.2, a.2) := prod_eq_lem_8 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))
  have d' : IsArtinGaloisEqPred1512 (A 1 (A 1 b)) fun a : Unit × (Fin n → ℂ) => IsPolynomialRingsExistsPred280 Y θ θ (a.2, a.2) :=
    (core_arithmetic_eq_lem_16174 _ _ (A 1 b) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (c1.le.trans (ArtinGaloisNs2270.IsIdealAbsExistsPred r1)) (c2.le.trans (ArtinGaloisNs2270.ad (j := 0) B (ArtinGaloisNs2270.IsIdealAbsExistsPred r1) (ArtinGaloisNs2270.IsIdealAbsExistsPred r1)))).2.2.2.2.2.2
      artinGaloisDef_1422 _ _ q d0
  have I : vanishingIdeal ℂ {x | IsPolynomialRingsExistsPred280 Y θ θ (x, x)} =
      Ideal.span {G ∈ vanishingIdeal ℂ {x | IsPolynomialRingsExistsPred280 Y θ θ (x, x)} | PolynomialRingsNs8 (A 9 (A 1 (A 1 b))) G} :=
    ((polyIdealPrimeDef Unit (Fin n) _ _ () (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B)) (c0.le.trans (Nat.zero_le _))
      ((Fintype.card_fin n).le.trans (ArtinGaloisNs2270.IsIdealAbsExistsPred (ArtinGaloisNs2270.IsIdealAbsExistsPred r1))) d').2 _ (Set.mem_insert _ _)).2 fun j => j.elim
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860, ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at I
  have mem : ∀ P, P ∈ vanishingIdeal ℂ {x | IsPolynomialRingsExistsPred280 Y θ θ (x, x)} ↔ ∀ y ∈ Y, ∀ s : ℂ, s ≠ 0 → eval (s • θ y) P = 0 := fun P =>
    ⟨fun h y u s s0 => h _ ⟨y, u, s, s, s0, s0, rfl⟩, fun h x ⟨y, u, s, _, s0, _, e⟩ =>
      (congrArg (eval · P) (congrArg Prod.fst e)).trans (h y u s s0)⟩
  exact (Ideal.span_le (I := RingHom.ker (eval u))).2 (fun G q => hu G q.2 ((mem G).1 q.1))
    (I.le ((mem P).2 fun y w s _ => (OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 p s _).trans (mul_eq_zero_of_right _ (v y w))))
theorem artin_galois_prop_lem_2632 (lv : PureShimura.F.CanonicalHeights) (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (ch : AbelianHeightsNs16.IsDiffExistsPred10) (nu : AbelianHeightsNs16.CoreArithmeticNs938) (mvpolyPolyIdealDef_138 : AbelianHeightsNs16.IsComplexAnalyticIffPred14) (norm_le_lem_130 : K.IsNormAbsNeZeroPred) (fl : K.IsPolyDiscrFinrankExistsPred2)
    (core_arithmetic_eq_lem_16174 : K.IsMvpolyPolyDerivIffPred2 ℂ) (polyIdealPrimeDef : K.CardStruct106) (F : ℕ → ℕ) (g : ArtinGaloisStruct594 F) : PureShimuraBounds.IsArtinGaloisExistsPred554 (IsCombinatoricsGraphLePred60 F) := fun D C M R sd core_arithmetic_le_lem_4224 l => by
  obtain ⟨S, nm, rfl, -⟩ := core_arithmetic_le_lem_4224.matrix_linear_ne_zero_lem_22 core_arithmetic_le_lem_4224
  obtain ⟨r1, ⟨k, linear_recurrence_eq_lem_486, bs⟩, -, matrix_linear_mem_lem_1776, -⟩ := nm.nm D M R sd l
  have d := artin_galois_prop_lem_1646 nm sd l
  have f := g.linear_recurrence_eq_lem_96 R
  have B : ContainsSpecialLinear (F R) := le_trans (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 9) sd.1) (g.le R)
  have N : A (15 + 1) (F R) ≤ IsCombinatoricsGraphLePred60 F R := ArtinGaloisNs2270.core_arithmetic_le_lem_4370 g.toPolynomialRingsNs712 (by decide)
  generalize artinGaloisDef_144 R = b₀ at d f r1 linear_recurrence_eq_lem_486 matrix_linear_mem_lem_1776
  generalize IsCombinatoricsGraphLePred60 F R = R' at N ⊢
  generalize F R = b at f B N
  replace r1 := r1.trans f
  obtain ⟨-, -, ζ', a1, -, a2, a3, -⟩ := fl (A 11 b) {z | PolynomialRingsNs410 (A 11 b) z} (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) fun _ h => h
  have e : A 1 (A 11 b) ≤ A 14 b := ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le.trans (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide))
  obtain ⟨r, θ', h⟩ := artin_galois_eq_lem_2904 lv fr ho ch nu mvpolyPolyIdealDef_138 l.1 bs (ArtinGaloisNs2270.IsAbelianHeightsLePred24 (j := 11) B (by decide)) ((ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred r1) (ArtinGaloisNs2270.IsIdealAbsExistsPred r1)).trans N)
    ((ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred (linear_recurrence_eq_lem_486.trans f)) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))).trans N) (matrix_linear_le_lem_554 a1 ((ArtinGaloisNs2270.up e).trans N))
    (fun _ _ => combinatoricsGraphDef_88 norm_le_lem_130 a3 ((ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.up e) (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide))).trans N) ((ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B e) (ArtinGaloisNs2270.up e)).trans N))
    (artin_galois_eq_zero_of_mvpoly_poly_lem_72 core_arithmetic_eq_lem_16174 polyIdealPrimeDef B f r1 d)
  exact ⟨_, (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)).trans N, r, θ', ζ', a2.ge (IntermediateField.subset_adjoin _ _ (matrix_linear_le_lem_554 matrix_linear_mem_lem_1776 (ArtinGaloisNs2270.IsIdealAbsExistsPred f))), h⟩
end PureShimuraBounds.F
