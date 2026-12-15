import Proofs.WittSubspace.KAbs16
import Proofs.LinearRecurrence.LinearRecurrenceNs124LinearRecurrenceMvpoly
import Proofs.MatrixLinear.MatrixLinearNs2280MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.PolynomialRingsNs1156
open Matrix MvPolynomial PureShimura.W.PolynomialRingsNs1122 PureShimura.PolynomialRingsNs1568.K
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 CombinatoricsGraphNs12 CoreArithmeticNs146 CoreArithmeticNs1166)
variable {A κ : Type} {Y : Set A} {k k' : ℕ} {a : A → κ → ℂ} {f : A → ℂ}

def artinGaloisDef_34 (Y : Set A) (k : ℕ) (f : A → ℂ) : Y → Polynomial ℂ := fun y => Polynomial.X ^ k * Polynomial.C (f y)
theorem polynomial_rings_prop_of_has_deriv_lem (h : W.Int Y Set.univ k f a) : IsIntegral (cone_2 Y 1 a).range (artinGaloisDef_34 Y k f) :=
  let ⟨P, m, e⟩ := mvpoly_poly_eq_zero_lem_222 h; ⟨P.map (cone_2 Y 1 a).rangeRestrict.toRingHom, m.map _, (Polynomial.eval₂_map _ _ _).trans e⟩
theorem deriv_coeff_eq_zero_of_diff_has_deriv_lem (h : IsIntegral (cone_2 Y 1 a).range (artinGaloisDef_34 Y k f)) : W.Int Y Set.univ k f a := by
  obtain ⟨p, hp, he⟩ := h
  choose q hq using fun m => (p.coeff m).2
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul, Finset.sum_range] at he
  generalize p.natDegree = N at he
  have lt := Polynomial.degree_sum_fin_lt fun m : Fin N => homogeneousComponent ((N - m) * k) (q m)
  refine ⟨_, Polynomial.monic_X_pow_add lt, fun m => ⟨?_, fun _ => trivial⟩, fun y hy => ?_⟩
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]), Polynomial.natDegree_X_pow, Polynomial.coeff_add,
      Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow]
    refine .add ?_ (.sum _ _ _ fun i _ => ?_)
    · split_ifs with e
      exacts [by simpa [e] using isHomogeneous_one κ ℂ, isHomogeneous_zero _ _ _]
    · rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with e
      exacts [e ▸ homogeneousComponent_isHomogeneous _ _, isHomogeneous_zero _ _ _]
  · have := congrArg (fun F : Y → Polynomial ℂ => (F ⟨y, hy⟩).coeff (N * k)) he
    simp only [Pi.add_apply, Finset.sum_apply, Polynomial.coeff_add, Polynomial.finset_sum_coeff, Pi.mul_apply, Pi.pow_apply, artinGaloisDef_34, mul_pow,
      ← pow_mul, ← Polynomial.C_pow, ← mul_assoc, Polynomial.coeff_mul_C, mul_comm k, Polynomial.coeff_X_pow_self, one_mul] at this
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    refine (add_comm _ _).trans (Eq.trans (congrArg (· + _) (Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_)) this)
    rw [show N * k = (N - m) * k + m * k by rw [← add_mul, Nat.sub_add_cancel m.2.le], Polynomial.coeff_mul_X_pow]
    exact (matrix_linear_prop_of_zmod_lem_10 Y 1 a (q m) ⟨y, hy⟩ _).symm.trans (congrArg (fun F : Y → Polynomial ℂ => (F ⟨y, hy⟩).coeff _) (hq m))
theorem polynomial_rings_prop_lem_1876 {r : ℕ} {u : A → Fin r → ℂ} (h : ∀ l, W.Int Y Set.univ k (u · l) a) {c : ℂ} (c0 : c ≠ 0) {x} (e : ∀ y ∈ Y, c * f y = x ⬝ᵥ u y) :
    W.Int Y Set.univ k f a := deriv_coeff_eq_zero_of_diff_has_deriv_lem <| by
  convert IsIntegral.sum (s := Finset.univ) _ fun l _ => (polynomial_rings_prop_of_has_deriv_lem (h l)).smul (c⁻¹ * x l) using 1
  funext y
  simp only [artinGaloisDef_34, (eq_inv_mul_iff_mul_eq₀ c0).2 (e y y.2), dotProduct, Finset.mul_sum, map_sum, Finset.sum_apply, Pi.smul_apply,
    Polynomial.smul_eq_C_mul, map_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem polynomial_rings_eq_lem_942 (h : W.Int Y Set.univ k f a) {ρ : ℂ} (n : ρ ≠ 0) : W.Int Y Set.univ k f fun y => ρ • a y := by
  obtain ⟨P, m, h, e⟩ := h
  refine ⟨P.map (aeval fun o => C ρ⁻¹ * X o : MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial κ ℂ).toRingHom, m.map _, fun j => ⟨?_, fun _ => trivial⟩, fun y u => ?_⟩
  · rw [m.natDegree_map, Polynomial.coeff_map]
    exact one_mul (_ * k) ▸ (h j).1.aeval _ fun o => isHomogeneous_C_mul_X _ o
  · rw [Polynomial.eval₂_map, ← e y u]
    congr 1
    exact ringHom_ext (by simp) (by simp [n])
theorem polynomial_rings_eq_zero_lem_48 (h : W.Int Y Set.univ k f a) (linear_recurrence_eq_lem_476 : 0 < k) {y : A} (u : y ∈ Y) (z : a y = 0) : f y = 0 := by
  obtain ⟨P, m, h, e⟩ := h
  have := e y u
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m.coeff_natDegree, map_one, one_mul, z, Finset.sum_eq_zero fun j l =>
    mul_eq_zero_of_left ((RingHom.congr_fun eval_zero _).trans ((h j).1.coeff_eq_zero (by
      rw [map_zero]; exact (Nat.mul_pos (Nat.sub_pos_of_lt (Finset.mem_range.1 l)) linear_recurrence_eq_lem_476).ne))) _, zero_add] at this
  exact pow_eq_zero_iff'.1 this |>.1
theorem IsCoreArithmeticExistsPred22 {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R] {e : ℕ} {x : κ → R} {F : Fin e → R} (i : AlgebraicIndependent ℂ F)
    (h : ∀ r : R, IsIntegral (Algebra.adjoin ℂ (Set.range x)) r) : ∃ J : Fin e → κ, AlgebraicIndependent ℂ fun j => x (J j) := by
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range x)) R := ⟨fun r => (h r).isAlgebraic⟩
  obtain ⟨t, core_arithmetic_eq_lem_17954, ht⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range x)
  obtain ⟨ι⟩ := (Cardinal.le_def _ _).1 (i.cardinalMk_le_trdeg.trans ht.cardinalMk_eq_trdeg.ge)
  choose J matrix_eq_zero_lem_168 using fun j => core_arithmetic_eq_lem_17954 (ι j).2
  exact ⟨J, (funext matrix_eq_zero_lem_168).symm ▸ ht.1.comp ι ι.injective⟩
theorem propIndicator {e : ℕ} {b : A → Fin e → ℂ} (linear_recurrence_eq_lem_476 : 0 < k) (h_step_hyp_51258 : 0 < k') (ne : Y.Nonempty)
    (ir : IsMvpolyPolyEqZeroPred22 Y (Sum.elim 1 fun _ => k') fun y => Sum.elim (a y) fun j => b y j ^ k) (hb : CoreArithmeticNs146 Y b)
    (hi : ∀ j, W.Int Y Set.univ k' (b · j ^ k) a) : ∃ J : Fin e → κ, CoreArithmeticNs146 Y fun y => a y ∘ J := by
  haveI := W.PolynomialRingsNs1122.matrix_linear_prop_of_mvpoly_poly_lem_2 ir ne
  set φ := cone_2 Y (Sum.elim 1 fun _ => k') fun y => Sum.elim (a y) fun j => b y j ^ k with h_step_hyp_38766
  have ev : ∀ {τ : Type} (g : τ → κ ⊕ Fin e) P, (aeval (fun o => φ.rangeRestrict (X (g o))) P).1 = cone_2 Y (Sum.elim 1 (fun _ => k') ∘ g)
      (fun y => Sum.elim (a y) (fun j => b y j ^ k) ∘ g) P := fun g P =>
    (comp_aeval_apply (fun o => φ.rangeRestrict (X (g o))) φ.range.val P).trans (congrArg (aeval · P) (funext fun o => aeval_X _ (g o)))
  have h_step_hyp_48996 : AlgebraicIndependent ℂ fun j => φ.rangeRestrict (X (.inr j)) := algebraicIndependent_iff.2 fun P z => by
    have z : cone_2 Y (fun _ => k') (fun y j => b y j ^ k) P = 0 := (ev .inr P).symm.trans (congrArg _ z)
    have c : ∀ y P, Polynomial.expand ℂ k' (cone_2 Y 1 b (expand k P) y) = Polynomial.expand ℂ k (cone_2 Y (fun _ => k') (fun y j => b y j ^ k) P y) :=
      fun y P => by
        induction P using MvPolynomial.induction_on with
        | C c => simp [cone_2]
        | add _ _ i i' => simp only [map_add, Pi.add_apply, i, i']
        | mul_X _ j i => simp only [map_mul, Pi.mul_apply, i]; refine congrArg _ ?_; simp only [cone_2, expand_X, map_pow, aeval_X, Pi.pow_apply, map_mul,
            Polynomial.expand_X, Polynomial.expand_C, Pi.one_apply]; ring
    refine expand_injective linear_recurrence_eq_lem_476 ((sum_homogeneousComponent _).symm.trans ((Finset.sum_eq_zero fun j _ => hb j _
      (homogeneousComponent_isHomogeneous _ _) fun y u => (matrix_linear_prop_of_zmod_lem_10 Y 1 b _ ⟨y, u⟩ j).symm.trans ?_).trans (map_zero _).symm))
    rw [(Polynomial.expand_eq_zero h_step_hyp_51258).1 ((c ⟨y, u⟩ P).trans (by rw [z, Pi.zero_apply, map_zero])), Polynomial.coeff_zero]
  set s := Set.range fun i => φ.rangeRestrict (X (.inl i))
  have it : ∀ x : φ.range, IsIntegral (Algebra.adjoin ℂ s) x := fun x => by
    obtain ⟨P, rfl⟩ := φ.rangeRestrict_surjective x
    induction P using MvPolynomial.induction_on with
    | C c => exact (φ.rangeRestrict.commutes c).symm ▸ isIntegral_algebraMap (x := algebraMap ℂ (Algebra.adjoin ℂ s) c)
    | add _ _ i i' => exact map_add φ.rangeRestrict _ _ ▸ i.add i'
    | mul_X _ o i =>
      rw [map_mul]
      refine i.mul ?_
      rcases o with o | o
      · exact isIntegral_algebraMap (x := (⟨_, Algebra.subset_adjoin ⟨o, rfl⟩⟩ : Algebra.adjoin ℂ s))
      · obtain ⟨P, m, z⟩ := mvpoly_poly_eq_zero_lem_222 (hi o)
        refine ⟨P.map (aeval fun i => ⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : _ →ₐ[ℂ] Algebra.adjoin ℂ s).toRingHom, m.map _, Subtype.ext ?_⟩
        rw [Polynomial.eval₂_map]
        refine (Polynomial.hom_eval₂ _ _ φ.range.val.toRingHom _).trans (Eq.trans ?_ z)
        congr 1
        · exact RingHom.ext fun Q => (congrArg Subtype.val (comp_aeval_apply _ (Algebra.adjoin ℂ s).val Q)).trans (ev .inl Q)
        · exact aeval_X _ _
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := IsCoreArithmeticExistsPred22 h_step_hyp_48996 it
  refine ⟨J, fun j P h z => algebraicIndependent_iff.1 matrix_eq_zero_lem_168 P ?_⟩
  exact Subtype.ext ((ev (.inl ∘ J) P).trans (funext fun y => (poly_eq_of_mvpoly_lem_60 Y 1 (fun y => a y ∘ J) h y).trans (by rw [z y y.2]; simp)))
theorem tensorLiouvilleDef_6 [Fintype κ] {ι : Type} [Fintype ι] {d : ι → ℂ} {U T : ℝ} (IsArtinGaloisEqPred1428 : 0 ≤ U) (l : Fintype.card ι ≤ T) (h : ∀ o, CombinatoricsGraphNs186 U (d o)) :
    CombinatoricsGraphNs186 (T * U) (∏ o, d o) ∧ ∀ o, CombinatoricsGraphNs12 Y U k (fun y => d o * f y) a → CombinatoricsGraphNs12 Y (U + T * U) k (fun y => (∏ o, d o) * f y) a := by
  classical
  have p : ∀ s : Finset ι, CombinatoricsGraphNs186 (T * U) (∏ o ∈ s, d o) := fun s => W.MatrixLinearNs852.mono (W.MatrixLinearNs852.sum_prod_mem_of_mvpoly_poly_lem s d _ fun o _ => h o) (by
    rw [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 s.card_le_univ).trans l) IsArtinGaloisEqPred1428)
  refine ⟨p _, fun o u => ?_⟩
  simpa only [← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ o)] using
    (W.LinearRecurrenceNs124.exp_norm_le_lem_38 _ _ κ _ _ _ _ 1 _ _ 0 one_pos u).2.2.2.1 _ (p (Finset.univ.erase o))

theorem tensor_liouville_le_lem_2 : IsPolynomialRingsEqPred1290 := fun matrix_linear_le_of_matrix_lem_2 li n => by
  obtain ⟨c₁, li⟩ := li n
  choose c₂ matrix_linear_iff_lem_120 using rel
  obtain ⟨c, hc⟩ := PolynomialRingsNs606.PolynomialRingsNs1072.poly_abs_le_lem_8 ((1 + .X) * (4 * ((2 * .X ^ 2 + 2 * .X) ^ c₁ + .X + .X ^ (1 + n ^ 2 + 2 * n)) + .X) ^ ∑ e ∈ Finset.range (n + 1), c₂ e +
    (.X * (.X ^ (1 + n ^ 2 + 2 * n) + .X) ^ ∑ e ∈ Finset.range (n + 1), c₂ e + 2 * .X ^ 2))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] at hc
  refine ⟨c, fun D r M w z Δ deriv_norm_integral_le_lem_2 h_step_hyp_56924 E k k' m m' r' a b u S B constantZero linear_recurrence_eq_lem_476 h_step_hyp_51258 h_step_hyp_52758 polynomial_rings_eq_lem_2330 fa fb val_eq_of_prime_lem_22 sp it ⟨I, ib⟩ matrix_linear_eq_lem_4104 hS => ?_⟩
  obtain ⟨β, hβ⟩ := (matrix_linear_le_of_matrix_lem_2 D).1
  obtain ⟨cd, ch⟩ := ex matrix_linear_le_of_matrix_lem_2 hβ
  have M0 := E.pos.2.1
  have sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have en : W.deriv_eq_zero_lem D ≤ n := ((Fintype.card_fin _).symm.trans_le (hβ.1.fintype_card_le_finrank.trans_eq (Module.finrank_fin_fun ℂ))).trans deriv_norm_integral_le_lem_2
  have cl := Finset.single_le_sum (f := c₂) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le en))
  have IsConvexMeasureExistsPred82 : ∀ j ≤ (Δ + 2) ^ 2, Δ * M ^ D.n ^ 2 * j ^ W.deriv_eq_zero_lem D ≤ (Δ + 2) ^ (1 + n ^ 2 + 2 * n) := fun j l => by
    rw [pow_add, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left deriv_norm_integral_le_lem_2 2)))) ((Nat.pow_le_pow_left l _).trans (Nat.pow_le_pow_right (by positivity) en))
  generalize ∑ e ∈ Finset.range (n + 1), c₂ e = c₃ at hc cl
  generalize 1 + n ^ 2 + 2 * n = g at hc IsConvexMeasureExistsPred82
  have d0 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have h0 : (Δ + 2) * ((Δ + 2) ^ g + (Δ + 2)) ^ c₃ + 2 * (Δ + 2) ^ 2 ≤ (Δ + 2) ^ c := by
    exact_mod_cast (le_add_of_nonneg_left (by positivity)).trans (hc (Δ + 2) (by linarith))
  have h1 := (le_add_of_nonneg_right (by positivity)).trans (hc (Δ + B + 2) (by linarith))
  have sqrtDef_2 : (Δ + 2 : ℝ) ≤ Δ + B + 2 := by linarith
  have h_mem_hyp_196 : B ≤ Δ + B + 2 := by linarith
  generalize Δ + B + 2 = T at h1 sqrtDef_2 h_mem_hyp_196 ⊢
  have MatrixLinearNs2180 : 0 ≤ T := constantZero.trans h_mem_hyp_196
  have coreArithmeticDef_1264 : (((Δ + 2) ^ g : ℕ) : ℝ) ≤ T ^ g := by push_cast; gcongr
  have IsCoreArithmeticLePred110 : k * k' + 1 ≤ (Δ + 2) ^ 2 := by have := Nat.mul_le_mul (show k ≤ Δ by omega) (show k' ≤ Δ by omega); nlinarith
  have matrixLinearDef_580 : ∀ l, D.ArtinGaloisNs1316 M (k * k') (u · l) := fun l => (sp _).2 ⟨Pi.single l 1, by simp⟩
  have h_le_hyp_4554 : (r' : ℝ) ≤ T ^ g := (Nat.cast_le.2 ((E.dim M _ r' (fun l y => u y l) M0 matrixLinearDef_580 val_eq_of_prime_lem_22).trans (IsConvexMeasureExistsPred82 _ IsCoreArithmeticLePred110))).trans coreArithmeticDef_1264
  have p1 : 0 ≤ (2 * T ^ 2 + 2 * T) ^ c₁ := by positivity
  have p2 : 0 ≤ T ^ g := by positivity
  have line : ∀ k₁ k₂ m (a : _ → Fin m → ℂ), k₂ * k₁ = k * k' → k₂ + m ≤ Δ → (∀ i, D.ArtinGaloisNs1316 M k₁ (a · i)) → (∀ y ∈ D.X, a y ≠ 0) →
      (∀ y ∈ S, CoreArithmeticNs86 B (a y)) → ∃ (l : ℂ) (α : Fin m → Fin r' → ℂ), l ≠ 0 ∧ (∀ j i, CombinatoricsGraphNs186 ((2 * T ^ 2 + 2 * T) ^ c₁) (α j i)) ∧
        ∀ y ∈ D.X, ∀ j, l * a y j ^ k₂ = α j ⬝ᵥ u y := fun k₁ k₂ m a e l fa a0 hp => by
    have n : ∀ y ∈ D.X, (fun j => a y j ^ k₂) ≠ 0 := fun y v z => a0 y v (funext fun j => (pow_eq_zero_iff'.1 (congrFun z j)).1)
    have l : (k₂ + m : ℝ) ≤ Δ := by exact_mod_cast l
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have m1 : (0 : ℝ) ≤ k₂ := k₂.cast_nonneg
    obtain ⟨c, α, c0, h, q⟩ := li D r M w z Δ deriv_norm_integral_le_lem_2 h_step_hyp_56924 E _ r' m u (fun y j => a y j ^ k₂) (fun y j => a y j ^ k₂) (k * k') S (T * T) (by positivity)
      ⟨polynomial_rings_eq_lem_2330.1, fun j v => polynomial_rings_eq_lem_2330.2 j (by omega)⟩ matrixLinearDef_580 val_eq_of_prime_lem_22 (fun j => ⟨e ▸ mvpoly_poly_weighted_homog_eq_lem_16 (fa j) k₂, (sp _).1 (e ▸ mvpoly_poly_weighted_homog_eq_lem_16 (fa j) k₂)⟩)
      (fun y v => ⟨n y v, 1, (one_smul _ _).symm⟩) ⟨_, sumDef_200, n _ sumDef_200⟩ fun y v => ⟨(hS y v).2.2.imp_right (.imp fun _ h => h.imp_right fun h i =>
        W.MatrixLinearNs852.mono (h i) (by nlinarith)), fun z => ⟨z, (hp y v).2.elim fun s h => ⟨s ^ k₂, pow_ne_zero _ h.1, fun i =>
          W.MatrixLinearNs852.mono (mul_pow s _ _ ▸ W.MatrixLinearNs852.pow (h.2 i) k₂) (mul_le_mul (by linarith) h_mem_hyp_196 constantZero MatrixLinearNs2180)⟩⟩⟩
    have : ((k * k' : ℕ) : ℝ) ≤ T ^ 2 := (Nat.cast_le.2 (Nat.le_of_succ_le IsCoreArithmeticLePred110)).trans (by push_cast; gcongr)
    exact ⟨c, α, c0, fun j i => W.MatrixLinearNs852.mono (h j i) (pow_le_pow_left₀ (by positivity) (by linarith [pow_two T]) _), q⟩
  obtain ⟨l, γ, convexMeasureDef_642, hγ, eγ⟩ := line k' k m' b rfl (by omega) fb matrix_linear_eq_lem_4104 fun y v => (hS y v).2.1
  obtain ⟨l', α, h_step_hyp_50664, hα, eα⟩ := line k k' m a (mul_comm _ _) (by omega) fa (fun y v z => matrix_linear_eq_lem_4104 y v (funext fun j => (pow_eq_zero_iff'.1
    (polynomial_rings_eq_zero_lem_48 (polynomial_rings_prop_lem_1876 (fun i => (it i).1) convexMeasureDef_642 fun y v => eγ y v j) h_step_hyp_51258 v z)).1)) fun y v => (hS y v).1
  obtain ⟨ρ, h_eq_hyp_9594⟩ := IsAlgClosed.exists_pow_nat_eq (l' / l) h_step_hyp_51258
  have eα : ∀ y ∈ D.X, ∀ j, l * (ρ • a y) j ^ k' = α j ⬝ᵥ u y := fun y v j => by
    rw [← eα y v, Pi.smul_apply, smul_eq_mul, mul_pow, h_eq_hyp_9594]; field_simp
  have ia := fun i => polynomial_rings_eq_lem_942 (it i).1 (ρ := ρ) fun z => div_ne_zero h_step_hyp_50664 convexMeasureDef_642 (by rw [← h_eq_hyp_9594, z, zero_pow h_step_hyp_51258.ne'])
  have fa : ∀ i, D.ArtinGaloisNs1316 M k fun y => (ρ • a y) i := fun i => sum_mem_lem_1720 ρ (fa i)
  generalize (2 * T ^ 2 + 2 * T) ^ c₁ = V at p1 h1 hα hγ
  have det_eq_lem_278 : ∀ k k' m (f : _ → ℂ) (b : _ → Fin m → ℂ) α (γ : Fin m → Fin r' → ℂ), 0 < k → 0 < k' → k + k' + m ≤ Δ → D.ArtinGaloisNs1316 M (k' * k) f →
      (∀ j, D.ArtinGaloisNs1316 M k' (b · j)) → (∀ i, W.Int D.X Set.univ k (u · i) b) → (∃ I : Fin (W.deriv_eq_zero_lem D + 1) → _, CoreArithmeticNs146 D.X fun y => b y ∘ I) →
      (∀ i, CombinatoricsGraphNs186 V (α i)) → (∀ j i, CombinatoricsGraphNs186 V (γ j i)) → (∀ y ∈ D.X, l * f y = α ⬝ᵥ u y) → (∀ y ∈ D.X, ∀ j, l * b y j ^ k = γ j ⬝ᵥ u y) →
      ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 ((4 * (V + T + T ^ g) + T) ^ c₃) d ∧ CombinatoricsGraphNs12 D.X ((4 * (V + T + T ^ g) + T) ^ c₃) k (fun y => d * f y) b :=
    fun k k' m f b α γ linear_recurrence_eq_lem_476 h_step_hyp_51258 h_step_hyp_52758 artin_galois_prop_of_ideal_lem_22 fb it ib hα hγ eα eγ => by
    obtain ⟨d, h_finrank_le_hyp_128, h, h'⟩ := matrix_linear_iff_lem_120 _ _ _ D.X f b k ((Δ + 2) ^ g) (r' + (V + B)) (by positivity) (ch.matrix_linear_le_lem_2338 E M0 h_step_hyp_51258 (by
      rintro (_ | o); exacts [artin_galois_prop_of_ideal_lem_22, (mul_one k').symm ▸ fb o]) polynomial_rings_eq_lem_2330 (le_trans (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) cl))) (le_self_add.trans h0)) (fun y v => by
      obtain ⟨s, s0, hs⟩ := (hS y v).2.2.2
      obtain ⟨t, measurableDef_2⟩ := IsAlgClosed.exists_pow_nat_eq (s * l) linear_recurrence_eq_lem_476
      have q : ∀ x α, (∀ i, CombinatoricsGraphNs186 V (α i)) → l * x = α ⬝ᵥ u y → CombinatoricsGraphNs186 (r' + (V + B)) (t ^ k * x) := fun x α h e => by
        rw [measurableDef_2, mul_assoc, e, ← smul_eq_mul, ← dotProduct_smul]; exact MatrixLinearNs2280.sum_eq_lem_42 h hs
      refine ⟨t, fun z => mul_ne_zero s0 convexMeasureDef_642 (by rw [← measurableDef_2, z, zero_pow linear_recurrence_eq_lem_476.ne']), ?_⟩
      rintro (_ | o)
      exacts [q _ _ hα (eα y (polynomial_rings_eq_lem_2330.1 v)), MatrixLinearNs2280.matrix_linear_exists_of_poly_lem linear_recurrence_eq_lem_476 (by positivity) (by simpa [mul_pow] using q _ _ (hγ o) (eγ y (polynomial_rings_eq_lem_2330.1 v) o))])
      (IsConvexMeasureExistsPred82 _ (by nlinarith))) ib (polynomial_rings_prop_lem_1876 it convexMeasureDef_642 eα)
    have h_step_hyp_52758 : (k + k' + m : ℝ) ≤ Δ := by exact_mod_cast h_step_hyp_52758
    have le := (pow_le_pow_left₀ (by positivity) (show (((Δ + 2) ^ g : ℕ) : ℝ) + k + Fintype.card (Fin m) + (r' + (V + B)) + 2 ≤
      4 * (V + T + T ^ g) + T by rw [Fintype.card_fin]; linarith [k'.cast_nonneg (α := ℝ)]) (c₂ (W.deriv_eq_zero_lem D))).trans (pow_le_pow_right₀ (by linarith) cl)
    exact ⟨d, h_finrank_le_hyp_128, W.MatrixLinearNs852.mono h le, matrix_linear_le_lem_2452 h' le⟩
  choose d n1 h2 h3 using fun i => det_eq_lem_278 k k' m' _ b _ γ linear_recurrence_eq_lem_476 h_step_hyp_51258 (by omega) (mvpoly_poly_weighted_homog_eq_lem_16 (fa i) k') fb (fun i => (it i).2) ⟨I, ib⟩ (hα i) hγ
    (fun y v => eα y v i) eγ
  have abelianHeightsDef_16 : ∀ o, D.ArtinGaloisNs1316 M (k * Sum.elim (1 : Fin m → ℕ) (fun _ => k') o) fun y => Sum.elim (ρ • a y) (fun j => (b y ∘ I) j ^ k) o := by
    rintro (o | o); exacts [(mul_one k).symm ▸ fa o, mvpoly_poly_weighted_homog_eq_lem_16 (fb _) k]
  choose d' polynomial_rings_not_lem_24 h4 h5 using fun j => det_eq_lem_278 k' k m _ (fun y => ρ • a y) _ α h_step_hyp_51258 linear_recurrence_eq_lem_476 (by omega) (mvpoly_poly_weighted_homog_eq_lem_16 (fb j) k) fa ia (propIndicator linear_recurrence_eq_lem_476 h_step_hyp_51258 ⟨_, sumDef_200⟩
    (fun j j' P P' p p' e => ch.schemes_curves_eq_zero_of_diff_on_diff_lem (witt_subspace_eq_of_mvpoly_poly_lem_6 abelianHeightsDef_16 p).1.1 (witt_subspace_eq_of_mvpoly_poly_lem_6 abelianHeightsDef_16 p').1.1 fun y v => (map_mul _ _ _).symm.trans (e y v)) ib
      fun j => polynomial_rings_prop_lem_1876 ia convexMeasureDef_642 fun y v => eγ y v (I j)) (hγ j) hα (fun y v => eγ y v j) eα
  have IsArtinGaloisEqPred1428 : 0 ≤ (4 * (V + T + T ^ g) + T) ^ c₃ := by positivity
  have h_step_hyp_52758 : (m + m' : ℝ) ≤ Δ := by exact_mod_cast (by omega : m + m' ≤ Δ)
  have sc := fun κ [Fintype κ] k a f => @tensorLiouvilleDef_6 _ κ D.X k a f _ _ _ (Sum.elim d d') _ T IsArtinGaloisEqPred1428 (by simp; linarith) (by rintro (o | o); exacts [h2 o, h4 o])
  rw [add_mul, one_mul] at h1
  exact ⟨_, ρ, Finset.prod_ne_zero_iff.2 (by rintro (o | o) -; exacts [n1 o, polynomial_rings_not_lem_24 o]), W.MatrixLinearNs852.mono (sc _ 0 b 0).1 (by linarith),
    fun i => matrix_linear_le_lem_2452 ((sc _ _ _ _).2 (.inl i) (h3 i)) h1, fun j => matrix_linear_le_lem_2452 ((sc _ _ _ _).2 (.inr j) (h5 j)) h1⟩

end PureShimura.PolynomialRingsNs1568.PolynomialRingsNs1156
