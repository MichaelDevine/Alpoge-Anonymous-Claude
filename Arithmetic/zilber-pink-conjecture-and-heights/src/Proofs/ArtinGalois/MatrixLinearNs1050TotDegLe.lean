import Proofs.MatrixLinear.MatrixLinearNs1050PrimeExistsIdeal
import Proofs.PolynomialRings.ComplexAnalyticNs76CoeffEq6
import Proofs.PolynomialRings.HPolynomialRings988
import Proofs.ArtinGalois.ComplexAnalyticNs76ArtinGaloisLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3718.MatrixLinearNs1050
open PureShimura MvPolynomial TensorLiouvilleNs194 PureShimuraBounds.MatrixLinearNs1644 PureShimuraBounds.K ArtinGaloisNs2270 Q.H
open PolynomialRingsNs2102.ComplexAnalyticNs76 (polynomial_rings_eq_lem_2038 polynomial_rings_exists_lem_12)

theorem tot_deg_le_of_mvpoly_poly_lem_286 {σ τ : Type} {R : ℕ} {P : σ → MvPolynomial τ ℂ} (h : ∀ i, (P i).totalDegree ≤ R) (H : MvPolynomial σ ℂ) :
    (bind₁ P H).totalDegree ≤ R * H.totalDegree := by
  conv_lhs => rw [H.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun d m => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finset_prod _ _).trans (le_trans (Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i))) ?_)
  rw [← Finset.sum_mul, mul_comm]
  exact Nat.mul_le_mul_left _ (le_totalDegree m)
theorem abs_ne_zero_lem_140 (x : ℕ) : A 9 (ackermannBound x) ≤ ackermannBound (x + 1) := by
  have : ∀ j m y, ack m (y + j) ≤ ack (m + j) y := fun j => j.rec (fun _ _ => le_rfl) fun j i m y =>
    (ack_succ_right_le_ack_succ_left m (y + j)).trans ((i _ y).trans_eq (by rw [Nat.add_right_comm, Nat.add_assoc m j]))
  exact (J.polynomial_rings_le_lem_856 6 9 _).trans ((this 9 7 _).trans ((ack_mono_left _ (by decide)).trans_eq (ack_succ_succ 19 (x + 9)).symm))
theorem coreArithmeticDef_26 {x y : ℕ} (h : x < y) : ackermannBound x + 1 ≤ ackermannBound y := ack_strictMono_right 20 (Nat.add_lt_add_right h 9)
attribute [local irreducible] A ackermannBound
variable (lv : PureShimura.F.CanonicalHeights) (fr : AbelianHeightsNs16.IsMatrixLinearExistsPred404) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (polynomial_rings_iff_lem_218 : AbelianHeightsNs16.MvpolyPolyCoeffStruct60) (deriv_norm_integral_le_lem : B.CombinatoricsGraphNs734) (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10)
include lv fr ho
theorem mvpolyPolyDef_42 {D : PolynomialRingsNs280} {r k : ℕ} {θ : Fin r → MatrixLinearNs718 D.L D.y₀ → ℂ} {Γ} (le : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1) (h : ∀ i, IsForm D.L D.y₀ Γ k (θ i)) :
    ∃ φ, ∀ y ∈ D.X, cone_2 D.L D.y₀ θ {y} = TensorLiouvilleNs194.ArtinGaloisNs2926 {y} φ := by
  obtain ⟨d, d0, derivDef_58, up', -⟩ := AbelianHeightsNs16.MatrixLinearNs1644.artin_galois_iff_lem_538 lv fr ho le
  choose φ _ p2 using fun i => up' _ _ (h i)
  have polynomial_rings_lt_lem_158 := fun y F h => pow_ne_zero k (d0 y F h)
  have linear_recurrence_eq_lem_228 : ∀ y F, IsFrame D.L D.y₀ y F → (φ · y) = d F ^ k • (θ · F) := fun y F h => funext fun i => (p2 i y F h).symm.trans (mul_comm _ _)
  refine ⟨fun y i => φ i y, fun y u => Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨_, rfl, F, h, s, s0, e⟩
    exact ⟨_, rfl, _, div_ne_zero s0 (polynomial_rings_lt_lem_158 _ F h), by beta_reduce; rw [linear_recurrence_eq_lem_228 _ F h, smul_smul, div_mul_cancel₀ _ (polynomial_rings_lt_lem_158 _ F h)]; exact e⟩
  · rintro ⟨_, rfl, s, s0, e⟩
    exact (derivDef_58 _ u).elim fun F h => ⟨_, rfl, F, h, _, mul_ne_zero s0 (polynomial_rings_lt_lem_158 _ F h), by beta_reduce at e; rw [e, linear_recurrence_eq_lem_228 _ F h, smul_smul]; rfl⟩
include polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem n1
theorem fin : IsMvpolyPolyMatrixEventuallyPred := fun matrix_linear_eq_lem_2250 absDef_436 artin_galois_le_lem_820 n L J M s m sl M0 LinearRecurrenceNs110 l Γ primeDef_258 r' Θ h_step_hyp_11688 m₀ => by
  obtain ⟨R, ArtinGaloisNs1956, k, B, r, θ, ζ, 𝒬, coreArithmeticDef_2634, mvpolyPolyDef_182, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := absDef_436 n L J M s m sl M0 LinearRecurrenceNs110 l Γ primeDef_258 r' Θ h_step_hyp_11688 m₀
  obtain ⟨matrixLinearDef_486, el⟩ := artin_galois_le_lem_820 n L J M R m ⟨sl.1.trans k, fun a b c => (sl.2 a b c).trans (Int.ofNat_le.2 k)⟩ M0 LinearRecurrenceNs110 (l.trans k) r θ ζ mvpolyPolyDef_182
  have m1 : core_arithmetic_eq_of_matrix_lem_476 L J M ≤ core_arithmetic_eq_of_matrix_lem_476 L J 1 := fun _ u => AbelianHeightsNs16.matrix_linear_iff_lem_886 (D := ⟨n, L, J, m⟩) lv (AbelianHeightsNs16.polynomial_rings_eq_lem_90 (M := M) lv u)
  obtain ⟨φ, c1⟩ := mvpolyPolyDef_182.form.elim fun _ u => mvpolyPolyDef_42 (D := ⟨n, L, J, m⟩) lv fr ho m1 u.2.2.1
  obtain ⟨Z, c2⟩ := coreArithmeticDef_2634.form.elim fun _ u => mvpolyPolyDef_42 (D := ⟨n, L, J, m⟩) lv fr ho (inf_le_right.trans m1) u.2.2.1
  have matrix_linear_mem_lem_1776 : ∀ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, Z y ∈ cone_2 L J Θ {y} := fun y u => (c2 y u).ge ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩
  have matrix_linear_ne_zero_lem_334 : ∀ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∀ x ∈ cone_2 L J Θ {y}, ∀ P ∈ 𝒬, ∃ t : ℂ, MatrixLinearNs98 P x = t • φ y := fun y u x w P p =>
    ((core_arithmetic_exists_lem_182 y u x w).1 P p).elim (fun e => ⟨0, e.trans (zero_smul _ _).symm⟩) fun e => by
      obtain ⟨_, rfl, t, -, e⟩ := (c1 y u).le e
      exact ⟨t, e⟩
  have hc : ∀ j (G : MvPolynomial (Fin r) ℂ), (homogeneousComponent j G).IsHomogeneous j := homogeneousComponent_isHomogeneous
  have im : ∀ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∀ G, (∀ x ∈ cone_2 L J θ {y}, eval x G = 0) ↔
      ∀ P ∈ 𝒬, ∀ j ≤ G.totalDegree, ∀ x ∈ cone_2 L J Θ {y}, eval (MatrixLinearNs98 P x) (homogeneousComponent j G) = 0 := fun y u G => by
    refine ⟨fun h P p j o x w => (matrix_linear_ne_zero_lem_334 y u x w P p).elim fun t e => ?_, fun h x w => ?_⟩
    · rw [e, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (hc j G), (poly_eq_lem_2 G _).1 (fun s z => h _ ((c1 y u).ge ⟨y, rfl, s, z, rfl⟩)) j o, mul_zero]
    obtain ⟨P, p, a⟩ := (core_arithmetic_exists_lem_182 y u _ (matrix_linear_mem_lem_1776 y u)).2
    obtain ⟨t, e⟩ := matrix_linear_ne_zero_lem_334 y u _ (matrix_linear_mem_lem_1776 y u) P p
    obtain ⟨_, rfl, s, z, rfl⟩ := (c1 y u).le w
    refine (poly_eq_lem_2 G _).2 (fun j o => ?_) s z
    have := h P p j o _ (matrix_linear_mem_lem_1776 _ u)
    rw [e, OptimalSubvarieties.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (hc j G)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (left_ne_zero_of_smul (e ▸ a)))
  have prod_exists_lem_16 : MvpolyPolyStruct254 L J Θ (Γ ⊓ core_arithmetic_eq_of_matrix_lem_476 L J M) (ackermannBound s) ζ := ⟨coreArithmeticDef_2634.card.trans ArtinGaloisNs1956.le, coreArithmeticDef_2634.form.imp fun _ u => ⟨u.1, u.2.1.trans ArtinGaloisNs1956.le, u.2.2⟩, coreArithmeticDef_2634.ne,
    coreArithmeticDef_2634.sep, coreArithmeticDef_2634.alg.imp fun _ u => ⟨u.1, polynomial_rings_eq_of_mvpoly_poly_lem_118 u.2.1 ArtinGaloisNs1956.le, u.2.2⟩, coreArithmeticDef_2634.eqn.imp fun _ => Exists.imp fun _ u => ⟨fun P p => polynomial_rings_eq_of_mvpoly_poly_lem_118 (u.1 P p) ArtinGaloisNs1956.le, u.2⟩⟩
  suffices h : _ ∧ _ from ⟨ζ, prod_exists_lem_16, h.1, h.2, polynomial_rings_eq_lem_3504 (D := ⟨n, L, J, m⟩) lv fr ho polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem n1 matrix_linear_eq_lem_2250 sl.1 M0 primeDef_258 prod_exists_lem_16 h.1 h.2⟩
  have matrix_linear_eq_lem_4104 : 65536 ≤ R := B
  refine ⟨fun V c => ⟨matrix_linear_eq_lem_2250 n L J r' Θ _ _ ζ Γ V coreArithmeticDef_2634 inf_le_left c, fun δ d e K e0 f z coreArithmeticDef_926 => ?_⟩, fun Γ' a S => ⟨fun ω c => ?_, (el Γ' a S).2⟩⟩
  · have IsCoreArithmeticLePred110 := fun P p i d => IntermediateField.adjoin_simple_le_iff.2 z ((witt_subspace_eq_lem_336 P p i).2 d)
    have IsNormLePred22 : CombinatoricsGraphNs30 L J θ (Γ ⊓ core_arithmetic_eq_of_matrix_lem_476 L J M) Θ K R := ⟨coreArithmeticDef_2634.form.imp fun _ u => ⟨u.2.1, u.2.2.1⟩, coreArithmeticDef_2634.sep, fun σ fx y u => by
      obtain ⟨𝓔, 𝓧, -, eq⟩ := coreArithmeticDef_2634.eqn
      have w := fun P x => polynomial_rings_exists_lem_12 (ι := Fin r') σ (fx ζ z) x P
      obtain ⟨y₀, a, b⟩ := matrix_linear_mem_lem_1776 y u
      have h0 := eq.le ⟨y₀, Set.singleton_subset_iff.2 u a, b⟩
      obtain ⟨y', u', b'⟩ : σ ∘ Z y ∈ cone_2 L J Θ (matrix_linear_prop_of_mvpoly_poly_lem_2 L J) := eq.ge ⟨fun P p => (w P _).trans (by rw [h0.1 P p, map_zero]),
        h0.2.imp fun P p => ⟨p.1, (w P _).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
      obtain ⟨x, hx, t, t0, e⟩ : σ ∘ Z y ∈ TensorLiouvilleNs194.ArtinGaloisNs2926 {y'} Z := (c2 y' u').le ⟨y', rfl, b'⟩
      rw [show x = y' from hx] at e
      obtain ⟨P, p, o⟩ := (core_arithmetic_exists_lem_182 y u _ (matrix_linear_mem_lem_1776 y u)).2
      obtain ⟨a, e1⟩ := matrix_linear_ne_zero_lem_334 y u _ (matrix_linear_mem_lem_1776 y u) P p
      obtain ⟨b, e2⟩ := matrix_linear_ne_zero_lem_334 y' u' _ ⟨y', rfl, b'⟩ P p
      have matrix_linear_eq_lem_9940 : MatrixLinearNs98 P (σ ∘ Z y) = σ ∘ MatrixLinearNs98 P (Z y) := funext fun i => by
        have : MvPolynomial.map σ.toRingHom (P i) = P i := MvPolynomial.ext _ _ fun d => (coeff_map _ _ _).trans (fx _ (IsCoreArithmeticLePred110 P p i d))
        exact (congrArg (eval (σ ∘ Z y)) this.symm).trans ((eval_map _ _ _).trans (eval₂_comp σ.toRingHom (Z y) (P i)).symm)
      have a0 := (map_ne_zero σ).2 (left_ne_zero_of_smul (e1 ▸ o))
      have matrix_linear_eq_lem_4104 : b ≠ 0 := fun v => o (_root_.funext fun i => σ.injective ((congrFun (matrix_linear_eq_lem_9940.symm.trans e2) i).trans (by simp [v])))
      refine ⟨_, u', (congrArg _ (c1 _ u)).trans ((polynomial_rings_eq_lem_2038 σ (div_ne_zero matrix_linear_eq_lem_4104 a0) (_root_.funext fun i => ?_)).trans (c1 _ u').symm),
        (congrArg _ (c2 _ u)).trans ((polynomial_rings_eq_lem_2038 σ t0 e).trans (c2 _ u').symm)⟩
      have := congrFun (matrix_linear_eq_lem_9940.symm.trans e2) i
      rw [e1] at this
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff a0, mul_comm]
      exact (map_mul σ _ _).symm.trans this⟩
    obtain ⟨a1, a2, a3⟩ := AbelianHeightsNs516.ComplexAnalyticNs76.artin_galois_prop_lem_1860 matrixLinearDef_486 (lt_of_lt_of_le (by omega) (artin_galois_le_lem_36 R)) (mvpoly_poly_eq_zero_of_prime_val_lem.mono ArtinGaloisNs1956.le) Γ
      ⟨primeDef_258.1, primeDef_258.2.imp fun _ t => ⟨t.1.trans k, t.2⟩⟩ V c r' Θ δ d e K e0 f z IsNormLePred22 coreArithmeticDef_926
    have matrix_linear_le_lem_2040 : ∀ e, (R : ℝ) * towerBound n (ackermannBound R) δ e ≤ towerBound n (ackermannBound (ackermannBound s)) δ e := fun e => by
      exact_mod_cast AbelianHeightsNs516.ComplexAnalyticNs76.artin_galois_le_lem_3442 n δ e (artin_galois_le_lem_36 R) le_rfl (coreArithmeticDef_26 ArtinGaloisNs1956)
    have polynomial_rings_le_lem_1078 : ∀ e, (towerBound n (ackermannBound R) δ e : ℝ) ≤ towerBound n (ackermannBound (ackermannBound s)) δ e := fun e =>
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.2 (by omega))).trans (matrix_linear_le_lem_2040 e)
    have d0 := Real.rpow_nonneg d.cast_nonneg (1 / (e : ℝ))
    refine ⟨a1, a2.trans (mul_le_mul_of_nonneg_right (polynomial_rings_le_lem_1078 e) d0), fun W o => ⟨?_, (a3 W o).2.imp fun _ s => ⟨s.1, s.2.imp fun _ q =>
      ⟨fun x m i => (q.1 x m i).trans (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) d.cast_nonneg) (mul_le_mul_of_nonneg_right (polynomial_rings_le_lem_1078 1) d.cast_nonneg) _), q.2⟩⟩⟩⟩
    obtain ⟨Y, ⟨𝒢, g1, g2⟩, c⟩ := (a3 W o).1
    refine ⟨Y, ⟨{H | ∃ G ∈ 𝒢, ∃ P ∈ 𝒬, ∃ j ≤ G.totalDegree, H = bind₁ P (homogeneousComponent j G)}, ?_, g2.trans (Set.ext fun y =>
      and_congr_right fun u => ⟨fun h => ?_, fun h G g => (im y u G).2 fun P p j o x w =>
        (OptimalSubvarieties.matrix_linear_eq_lem_13820 _ _ _).symm.trans (h _ ⟨G, g, P, p, j, o, rfl⟩ x w)⟩)⟩, c⟩ <;> rintro _ ⟨G, g, P, p, j, o, rfl⟩
    · refine ⟨(Nat.cast_le.2 ((tot_deg_le_of_mvpoly_poly_lem_286 (fun i => (witt_subspace_eq_lem_336 P p i).1.1) _).trans (Nat.mul_le_mul_left _ ((hc j G).totalDegree_le.trans o)))).trans ?_,
        coeff_iff_lem_32.1 (artin_galois_prop_of_mvpoly_poly_lem_28 (coeff_mem_lem_120 j (coeff_iff_lem_32.2 (g1 G g).2)) fun i => coeff_iff_lem_32.2 (IsCoreArithmeticLePred110 P p i))⟩
      rw [Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_left (g1 G g).1 R.cast_nonneg).trans ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (matrix_linear_le_lem_2040 e) d0))
    · exact fun x w => (OptimalSubvarieties.matrix_linear_eq_lem_13820 _ _ _).trans ((im y u G).1 (h G g) P p j o x w)
  obtain ⟨η, ⟨P₀, p⟩, 𝓔, x, y⟩ := (el Γ' a S).1 ω c
  have E : A 9 (ackermannBound (ω + R)) ≤ ackermannBound (ω + ackermannBound s) := (abs_ne_zero_lem_140 _).trans (mvpoly_poly_eq_zero_of_prime_val_lem.mono (by omega))
  have IsInjExistsPred16 : R ≤ ackermannBound (ω + R) := le_add_self.trans (artin_galois_le_lem_36 _)
  beta_reduce at p x ⊢
  generalize ackermannBound (ω + R) = N, ackermannBound (ω + ackermannBound s) = E' at E IsInjExistsPred16 p x ⊢
  have BN : ContainsSpecialLinear N := B.trans IsInjExistsPred16
  have B' := matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 4) BN
  obtain ⟨-, -, ξ, a1, -, -, a3, -⟩ := CoreArithmeticNs186.polynomialRingsDef_528 _ {z | PolynomialRingsNs410 (A 4 N) z} B' fun _ h => h
  have e : A 1 (A 4 N) ≤ A 1 (A 4 N) := le_rfl
  have e' : A 5 (A 4 N) ≤ E' := core_arithmetic_le_lem_2860.le.trans E
  refine ⟨ξ, artin_galois_eq_zero_lem_728 (PolynomialRingsNs274.polynomial_rings_le_lem_1476 a1 ((ArtinGaloisNs2270.up e).trans e')), {H | MatrixLinearNs466 E' H ∧ ∀ v ∈ abelian_heights_le_lem_94 (core_arithmetic_eq_of_matrix_lem_476 L J M) S, ∀ x ∈ cone_2 L J Θ {v},
    aeval (fun o => o.elim ξ x) H = 0}, fun _ => And.left, Set.ext fun v => ⟨fun h => ⟨(y.le h).1, fun H g => g.2 v h⟩, fun h =>
      y.ge ⟨h.1, fun G g => ?_⟩⟩⟩
  obtain ⟨G', g1, g2⟩ := IsZmodZmodExistsPred BN (mvpolyPolyDef_182.card.trans IsInjExistsPred16) (TensorLiouvilleNs194.PolynomialRingsNs1908.polynomial_rings_eq_of_mvpoly_poly_lem_444 BN p.1 p.2.1 p.2.2) (x G g)
  refine fun x₁ o₁ => (g2 x₁).symm.trans ((im v h.1 G').2 (fun P p' j o w w' => ?_) x₁ o₁)
  obtain ⟨Q, s1, s2⟩ := prime_exists_of_ideal_lem_2 (matrix_linear_mem_of_mvpoly_poly_lem_134 (j := 3) BN) ((Fintype.card_fin r').trans_le (IsIdealAbsExistsPred (coreArithmeticDef_2634.card.trans IsInjExistsPred16)))
    ((Fintype.card_fin r).trans_le (IsIdealAbsExistsPred (mvpolyPolyDef_182.card.trans IsInjExistsPred16))) (fun i => mvpoly_poly_inj_le_lem (witt_subspace_eq_lem_336 P p' i).1 (IsIdealAbsExistsPred IsInjExistsPred16)) (H := homogeneousComponent j G')
    ⟨(hc j G').totalDegree_le.trans (o.trans g1.1), fun d => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [g1.2 d, PolynomialRingsNs274.polynomial_rings_le_lem_102 (IsAbelianHeightsLePred24 BN (by decide))]⟩
  obtain ⟨H, h1, h2⟩ := combinatoricsGraphDef_88 CoreArithmeticNs186.norm_le_lem_130 a3 (R := E') ((ArtinGaloisNs2270.up (ArtinGaloisNs2270.ad B' e (IsIdealAbsExistsPred le_rfl))).trans e') ((ArtinGaloisNs2270.up (core_arithmetic_le_lem_90 B' (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 B' e) (ArtinGaloisNs2270.up e))).trans e')
    (mvpoly_poly_inj_le_lem s1 core_arithmetic_le_lem_2860.le)
  exact (s2 w).symm.trans ((h2 w).1 (h.2 H ⟨h1, fun t u z z' => (h2 z).2 ((s2 z).trans ((im t (y.le u).1 G').1
    (fun x o => (g2 x).trans ((y.le u).2 G g x o)) P p' j o z z'))⟩ w w'))
end PureShimuraBounds.CoreArithmeticNs3718.MatrixLinearNs1050
