import Proofs.PolynomialRings.KCoreArithmeticStep
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.K
open MvPolynomial Module
open PolynomialRingsNs (ArtinGaloisStruct462)
open ArtinGaloisNs3042 (polyIdealPrimeDef Over valDef_34)
open ArtinGaloisNs3042.D ArtinGaloisNs3042.PolynomialRingsNs1896 Set
variable {N L W c₀ p₀ : ℕ}
theorem polynomial_rings_le_lem_468 {W G U H u x : ℝ} (w : 2 ≤ W) (g : 1 ≤ G) (PolynomialRingsNs994 : 1 ≤ U) (h : U ≤ H) (x0 : 0 ≤ x) (core_arithmetic_le_lem_5742 : x ≤ 2) (hu : u ≤ W * H) :
    x * U + G * (U + u) ≤ G * W ^ 3 * H := by
  have a : H ≤ W * H := le_mul_of_one_le_left (by linarith) (by linarith)
  have b : W * H ≤ G * (W * H) := le_mul_of_one_le_left (by linarith) g
  have c : G * (U + u) ≤ G * (W * H + W * H) := by gcongr; linarith
  have d : 4 * (G * (W * H)) ≤ W ^ 2 * (G * (W * H)) := mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  nlinarith
theorem polynomial_rings_le_lem_48 {R n : ℕ} (r : 2 ≤ R) (h : n ≤ R + 1) : (1 + 1 / (R : ℝ)) ^ n * (n + 1) ≤ 16 * R := by
  have r' : (2 : ℝ) ≤ R := by exact_mod_cast r
  have h' : (n : ℝ) ≤ R + 1 := by exact_mod_cast h
  have a : (1 + 1 / (R : ℝ)) ^ n ≤ Real.exp 1 ^ 2 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) n).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_le_exp, mul_one_div, div_le_iff₀ (by linarith)]
    push_cast; linarith
  have b : Real.exp 1 ^ 2 ≤ 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  exact (mul_le_mul (a.trans b) (show (n : ℝ) + 1 ≤ 2 * R by linarith) (by positivity) (by norm_num)).trans_eq (by ring)
theorem polynomial_rings_le_lem_136 (matrixDetMatrixDef_20 : IsFinrankEqZeroPred4) {E D θ} (μ : ArtinGaloisNs2264 E p₀ D θ) (c ψ) (a b a' b' : Fin N → ArtinGaloisStruct462) :
    μ.artinGaloisDef_44 c ψ a b' ≤ μ.artinGaloisDef_44 c ψ a b + μ.artinGaloisDef_44 c ψ a' b + μ.artinGaloisDef_44 c ψ a' b' := by
  obtain ⟨d1, d2, -⟩ := matrixDetMatrixDef_20 E p₀ D θ μ
  exact (d2 _ _ _).trans (add_le_add ((d2 _ _ _).trans (add_le_add le_rfl (d1 _ _).le)) le_rfl)
def ArtinGaloisNs1956 {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (P : PolynomialRingsNs756 N) (k : ℕ) (ξ η : Fin N → Ω) : Prop :=
  CoreArithmeticNs146 ξ ∧ CoreArithmeticNs146 η ∧ ArtinGaloisNs2186 (PolynomialRingsNs2168 P k) (Sum.elim ξ η)
def SchemesCurvesNs116 {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (P : PolynomialRingsNs756 N) (k : ℕ) (η η' : Fin N → Ω) : Prop := ∃ ξ, ArtinGaloisNs1956 P k ξ η ∧ ArtinGaloisNs1956 P k ξ η'
theorem card_exists_lem_2 (int : MvpolyPolyTotDegStruct20) (hq : PolynomialRingsStruct318) (matrixDetMatrixDef_20 : IsFinrankEqZeroPred4) (IsSumPrimeExistsPred2 : IsMatrixDetLogNeZeroPred) (ExpStruct28 : IsCardExistsPred134) (N n₀ ρ σ : ℕ) (h_step_hyp_18308 : 1 ≤ ρ) : ∃ L k₁ k₂ : ℕ, n₀ ≤ L ∧
    ∀ W c₀ p₀ (w : ConvexMeasureNs1968 N L W c₀ p₀) (J : Type) [Fintype J] (linearRecurrenceDef_38 : J → w.μ.X → ArtinGaloisStruct462) (ψ : J → _) (P₀ : PolynomialRingsNs756 N) (T k : ℕ)
    (Ω : Type) [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [IsAlgClosed Ω], N ≤ W → ArtinGaloisNs818 w.f L W w.U → ArtinGaloisNs818 w.f' L W w.U → c₀ ≤ σ → T ≤ W ^ ρ →
    PolynomialRingsNs216 (PolynomialRingsNs2168 P₀ T) N → Fintype.card J ≤ W ^ σ → (∀ j, ∃ B, ConvexMeasureDynNs w.E (W ^ σ) (ψ j) B ∧ B ≠ 0) →
    (∀ a b, w.Dg a b → ∀ j, w.μ.artinGaloisDef_44 (linearRecurrenceDef_38 j) (ψ j) a b ≤ 0) → (∀ a b, (∃ b₀, w.Dg a b₀) → ConvexMeasureSitesNs2 w.f' 0 n₀ b →
      computable_eq_lem_34 (abelian_heights_le_lem_94 w.f' 0 b n₀) ≤ w.U + w.U → (∀ j, w.μ.artinGaloisDef_44 (linearRecurrenceDef_38 j) (ψ j) a b ≤ 1 / (W ^ σ : ℕ)) → P₀ a b) →
    (∀ q : PolynomialRingsNs244 N, q ≠ 0 → q.totalDegree ≤ W ^ k₂ → ∃ a, (∃ b, w.Dg a b) ∧ eval a q ≠ 0) →
    (∀ ξ η : Fin N → Ω, ArtinGaloisNs1956 w.Dg k ξ η → ArtinGaloisNs1940 ξ η (W ^ k₁) w.Dg) → ∀ n ≤ W ^ ρ, ∀ ξ h_eq_hyp_66 η : Fin N → Ω, ArtinGaloisNs1956 w.Dg k ξ h_eq_hyp_66 →
      PolynomialRingsNs748 (SchemesCurvesNs116 w.Dg k) n h_eq_hyp_66 η → CoreArithmeticNs146 η ∧ ArtinGaloisNs2186 (PolynomialRingsNs2168 P₀ T) (Sum.elim ξ η) ∧ CoreArithmeticStepNs2 ξ η (W ^ k₁) fun a b => (∃ b₀, w.Dg a b₀) →
        computable_eq_lem_34 b ≤ w.U + w.U ∧ ∀ j, w.μ.artinGaloisDef_44 (linearRecurrenceDef_38 j) (ψ j) a b ≤ 1 / (W ^ σ : ℕ) := by
  obtain ⟨c₃, IsSumPrimeExistsPred2⟩ := artin_galois_prop_of_finrank_lem_2 IsSumPrimeExistsPred2 N
  obtain ⟨h_step_hyp_20200, ExpStruct28⟩ := polynomial_rings_le_lem_1218 ExpStruct28 N
  obtain ⟨c₆, path⟩ := tot_deg_exists_lem int N
  obtain ⟨n', en⟩ : ∃ a, a = (σ + ρ + 2) * c₃ + n₀ := ⟨_, rfl⟩
  obtain ⟨c', mvpoly_poly_eq_lem_1066⟩ : ∃ a, a = ρ + 4 + (ρ * h_step_hyp_20200 + 3) * 3 := ⟨_, rfl⟩
  obtain ⟨L, eL⟩ : ∃ a, a = n' + (c' + 1) := ⟨_, rfl⟩
  obtain ⟨k₁, mvpolyPolyDef_862⟩ : ∃ a, a = 2 * L * h_step_hyp_20200 + 3 * L + 2 * n' * c₃ + σ + 3 := ⟨_, rfl⟩
  refine ⟨L, k₁, (k₁ + 3) * c₆, by omega, fun W c₀ p₀ w J _ linearRecurrenceDef_38 ψ P₀ T k Ω _ _ _ hN s s' hσ hT core_arithmetic_eq_lem_15176 cd matrix_linear_eq_of_matrix_lem_1076 core_arithmetic_eq_lem_20772 bas gen r1 => ?_⟩
  haveI := w.fin
  have h := s.two
  have PolynomialRingsNs994 := s.one
  have complexAnalyticDef_38 : (2 : ℝ) ≤ W := by exact_mod_cast h
  have IsZmodEqPred32 : ∀ {t}, ρ ≤ t → PolynomialRingsLemmasNs (PolynomialRingsNs2168 P₀ T) (W ^ t) := fun l _ p => p.1.trans (hT.trans (polynomial_rings_le_lem_388 h l))
  have hx : ∀ (a : Fin N → ArtinGaloisStruct462) (H : ℝ), w.U ≤ H → (∀ l, log_height_finrank_eq_lem (a l) ≤ H) → computable_eq_lem_34 a ≤ W * H := fun a H u l =>
    ((hq.2.1 N a).2.2 H l).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN) (by linarith))
  have deriv_norm_integral_le_lem_2 : ∀ {f : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N}, ArtinGaloisNs818 f L W w.U → ∀ a, ConvexMeasureSitesNs2 f 0 L a → computable_eq_lem_34 (abelian_heights_le_lem_94 f 0 a L) ≤ W * (W ^ c' * w.U) →
      computable_eq_lem_34 (abelian_heights_le_lem_94 f 0 a n') ≤ w.U + w.U := fun s a o e => s.deriv_norm_integral_le_lem_2 (c' + 1) (by omega) (o.le eL.ge) (by
        rw [← eL, pow_succ', mul_assoc]; linarith)
  have l' : 0 + n' ≤ L := by omega
  have matrix_linear_le_lem_2338 : ∀ {f : ℕ → PolynomialRingsNs.ArtinGaloisNs82 ArtinGaloisStruct462 N}, ArtinGaloisNs818 f L W w.U → ∀ a, ConvexMeasureSitesNs2 f 0 L a → computable_eq_lem_34 (abelian_heights_le_lem_94 f 0 a L) ≤ W * (W ^ c' * w.U) →
      CoreArithmeticNs3798 (mvpoly_poly_tot_deg_ne_zero_lem f 0 n') (w.U + w.U) a := fun s a o e => s.matrix_linear_le_lem_2338 l' (o.le (by omega)) (deriv_norm_integral_le_lem_2 s a o e)
  have dl : ∀ a, (∃ b, w.Dg a b) → ConvexMeasureSitesNs2 w.f 0 L a ∧ computable_eq_lem_34 (abelian_heights_le_lem_94 w.f 0 a L) ≤ w.U := fun a ⟨b, d⟩ =>
    ⟨(w.dg a b d).1, ((w.dg a b d).2.2 L le_rfl).1⟩
  obtain ⟨x, ex⟩ : ∃ x : ℝ, x = 1 + 1 / (W ^ ρ : ℕ) := ⟨_, rfl⟩
  obtain ⟨δ, h_step_hyp_21206⟩ : ∃ x : ℝ, x = 1 / (W ^ (σ + ρ + 2) : ℕ) := ⟨_, rfl⟩
  obtain ⟨G, h_le_hyp_10430⟩ : ∃ x : ℝ, x = W ^ (ρ * h_step_hyp_20200) := ⟨_, rfl⟩
  have CoreArithmeticNs3954 : 1 ≤ G := h_le_hyp_10430 ▸ one_le_pow₀ (by linarith)
  have ArtinGaloisNs2232 : (2 : ℝ) ≤ (W ^ ρ : ℕ) := by exact_mod_cast polynomial_rings_le_lem_1244 h h_step_hyp_18308
  have x1 : 1 ≤ x := ex ▸ le_add_of_nonneg_right (by positivity)
  have core_arithmetic_le_lem_5742 : x ≤ 2 := by have := (div_le_one (by linarith)).2 (one_le_two.trans ArtinGaloisNs2232); linarith
  have δ0 : 0 ≤ δ := by rw [h_step_hyp_21206]; positivity
  have h_step_hyp_59176 : ∀ n ≤ W ^ ρ, 3 * n * δ + δ ≤ 1 / (W ^ σ : ℕ) := fun n hn => by
    have : 3 * n + 1 ≤ W ^ (ρ + 2) := by have := polynomial_rings_le_lem_1244 h h_step_hyp_18308; rw [pow_add]; nlinarith [Nat.mul_le_mul h h]
    rw [← add_one_mul, h_step_hyp_21206, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast core_arithmetic_eq_lem_826 h this le_rfl (by omega)
  have n1 := fun H u => polynomial_rings_le_lem_468 (H := H) (u := u) complexAnalyticDef_38 CoreArithmeticNs3954 PolynomialRingsNs994 (x := x)
  have CoreArithmeticNs1878 : 1 ≤ G * W ^ 3 := one_le_mul_of_one_le_of_one_le CoreArithmeticNs3954 (one_le_pow₀ (by linarith))
  have polynomial_rings_not_lem_24 : ∀ n ≤ W ^ ρ + 1, x ^ n * (n + 1) * (G * W ^ 3 * (G * W ^ 3 * (G * W ^ 3 * w.U))) ≤ W ^ c' * w.U := fun n hn => by
    have : (2 : ℝ) ^ 4 ≤ W ^ 4 := pow_le_pow_left₀ (by norm_num) complexAnalyticDef_38 4
    refine (mul_le_mul_of_nonneg_right ((ex ▸ polynomial_rings_le_lem_48 (polynomial_rings_le_lem_1244 h h_step_hyp_18308) hn).trans (mul_le_mul_of_nonneg_right
      (show (16 : ℝ) ≤ W ^ 4 by linarith) (by positivity))) (by positivity)).trans_eq ?_
    rw [mvpoly_poly_eq_lem_1066, h_le_hyp_10430]; push_cast; ring
  generalize G * W ^ 3 = Q at n1 CoreArithmeticNs1878 polynomial_rings_not_lem_24
  have u1 : w.U ≤ Q * w.U := le_mul_of_one_le_left (by linarith) CoreArithmeticNs1878
  have core_arithmetic_eq_lem_20322 : Q * w.U ≤ Q * (Q * w.U) := le_mul_of_one_le_left (by linarith) CoreArithmeticNs1878
  have wittMvpolyPolyDef_84 : Q * (Q * w.U) ≤ Q * (Q * (Q * w.U)) := le_mul_of_one_le_left (by linarith) CoreArithmeticNs1878
  have u4 : w.U ≤ W * w.U := le_mul_of_one_le_left (by linarith) (by linarith)
  have contDef_48 : 0 ≤ x * w.U := by positivity
  have convexMeasureDef_106 := n1 _ _ (u1.trans core_arithmetic_eq_lem_20322) (by linarith) core_arithmetic_le_lem_5742 le_rfl
  obtain ⟨H, H0, H1, H2⟩ : ∃ H : ℕ → ℝ, (∀ n, Q * (Q * (Q * w.U)) ≤ H n) ∧ (∀ n ≤ W ^ ρ + 1, H n ≤ W ^ c' * w.U) ∧
      ∀ n, x * H n + Q * (Q * (Q * w.U)) ≤ H (n + 1) := ⟨_, fun n => le_mul_of_one_le_left (by linarith)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ x1) (by simp)), polynomial_rings_not_lem_24, fun n => by
      have := le_mul_of_one_le_left (show 0 ≤ Q * (Q * (Q * w.U)) by linarith) (one_le_pow₀ x1 (n := n + 1))
      push_cast; rw [pow_succ] at this ⊢; linarith⟩
  have h_lt_hyp_1872 := (H0 0).trans (H1 0 (by omega))
  clear polynomial_rings_not_lem_24
  generalize (W : ℝ) ^ c' * w.U = M at deriv_norm_integral_le_lem_2 matrix_linear_le_lem_2338 H1 h_lt_hyp_1872
  have h_eq_hyp_2792 : W * (Q * (Q * w.U)) ≤ W * M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_le_hyp_13770 : W * w.U ≤ W * (Q * (Q * w.U)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have MatrixLinearNs1458 : ∀ n u, u ≤ W * (Q * (Q * w.U)) → x * H n + G * (w.U + u) ≤ H (n + 1) := fun n u hu => by
    linarith [H2 n, mul_le_mul_of_nonneg_left (add_le_add (le_refl w.U) hu) (zero_le_one.trans CoreArithmeticNs3954)]
  let ArtinGaloisNs1088 : ℝ → ℝ → PolynomialRingsNs756 N := fun t β a b => (∃ b₀, w.Dg a b₀) ∧ ConvexMeasureSitesNs2 w.f' 0 L b ∧ (∀ l, log_height_finrank_eq_lem (abelian_heights_le_lem_94 w.f' 0 b L l) ≤ t) ∧
    ∀ j, w.μ.artinGaloisDef_44 (linearRecurrenceDef_38 j) (ψ j) a b ≤ β
  have d := s.abs_le_lem_1524 l'
  have d' := convex_measure_eq_lem_7308 h d.2 (b := c₃) le_rfl
  have exs : ∀ (ξ η : Fin N → Ω) (t β : ℝ), w.U ≤ t → t ≤ M → β ≤ 1 / (W ^ σ : ℕ) → CoreArithmeticNs146 ξ → CoreArithmeticNs146 η → ArtinGaloisNs1940 ξ η (W ^ k₁) (ArtinGaloisNs1088 t β) →
      ArtinGaloisNs2186 (PolynomialRingsNs2168 P₀ T) (Sum.elim ξ η) ∧ CoreArithmeticStepNs2 ξ η (W ^ k₁) fun a b => ConvexMeasureSitesNs2 w.f' 0 L b ∧
        (∀ l, log_height_finrank_eq_lem (abelian_heights_le_lem_94 w.f' 0 b L l) ≤ x * t + G * (w.U + computable_eq_lem_34 (abelian_heights_le_lem_94 w.f 0 a L))) ∧ (computable_eq_lem_34 (abelian_heights_le_lem_94 w.f 0 a L) ≤ W * M →
          (∀ l, log_height_finrank_eq_lem (abelian_heights_le_lem_94 w.f' 0 b L l) ≤ M) → ∀ j, w.μ.artinGaloisDef_44 (linearRecurrenceDef_38 j) (ψ j) a b ≤ β + δ) := fun ξ η t β t1 t2 mvpoly_poly_eq_lem_1986 i i' g => by
    have artin_galois_le_lem_2234 : ∀ a b, ArtinGaloisNs1088 t β a b → computable_eq_lem_34 (abelian_heights_le_lem_94 w.f' 0 b L) ≤ W * M := fun a b p => hx _ M (t1.trans t2) fun l => (p.2.2.1 l).trans t2
    have o := (g.mono (fun a b p => bas a b p.1 (p.2.1.le (by omega)) (s'.artin_galois_le_lem_1608 (by linarith) l' (p.2.1.le (by omega))
      (deriv_norm_integral_le_lem_2 s' b p.2.1 (artin_galois_le_lem_2234 a b p)) (by omega)) fun j => (p.2.2.2 j).trans mvpoly_poly_eq_lem_1986) (hT.trans (polynomial_rings_le_lem_388 h (by omega)))).on
    refine ⟨o, ((ExpStruct28 _ _ _ L W L ρ w.U t Ω ξ η s s' (w.polynomial_rings_ne_zero_lem_390 (by omega)) le_rfl h_step_hyp_18308 (by omega) (by linarith) (IsZmodEqPred32 le_rfl)
      (core_arithmetic_eq_lem_15176.polynomial_rings_eq_lem_882 i o) i (core_arithmetic_eq_lem_15176.eq i i' o ▸ polynomial_rings_iff_lem_288 _) (g.mono (fun a b p => ⟨(dl a p.1).1, p.2.1, (dl a p.1).2, p.2.2.1⟩)
        (polynomial_rings_le_lem_388 h (by omega)))).core_arithmetic_eq_lem_264 (IsSumPrimeExistsPred2 _ _ _ _ w.μ _ _ Ω ξ η (W ^ (σ + ρ + 2)) _ β J linearRecurrenceDef_38 ψ (polynomial_rings_le_lem_1244 h (by omega))
      ((convex_measure_eq_lem_7308 h le_rfl (by omega)).trans d.1) (w.polynomial_rings_ne_zero_lem_390 l') (w.finrank_le_fld_8.1.trans (Nat.le_self_pow (by omega) W)) (by linarith)
      (w.polynomial_rings_le_lem_644 h (by omega)) i (fun j => (matrix_linear_eq_of_matrix_lem_1076 j).imp fun B ⟨⟨A, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩, n⟩ => ⟨⟨A, a1, a2,
        a3.trans (polynomial_rings_le_lem_388 h (by omega)), polynomial_rings_le_lem_1128.trans (polynomial_rings_le_lem_388 h (by omega)), polynomial_rings_le_lem_1056⟩, mt (algebraicIndependent_iff.1 i' B) n⟩)
      (g.mono (fun a b p => ⟨matrix_linear_le_lem_2338 s a (dl a p.1).1 (by linarith [(dl a p.1).2]), matrix_linear_le_lem_2338 s' b p.2.1 (artin_galois_le_lem_2234 a b p), p.2.2.2⟩)
        (d'.trans (polynomial_rings_le_lem_388 h (by omega)))))).mono (fun a b ⟨p, q⟩ => ⟨p.2.1, by rw [ex, h_le_hyp_10430]; exact p.2.2, fun y z =>
          h_step_hyp_21206 ▸ q (matrix_linear_le_lem_2338 s a p.1 y) (matrix_linear_le_lem_2338 s' b p.2.1 (hx _ M (t1.trans t2) z))⟩) (core_arithmetic_eq_lem_15122 h le_rfl (core_arithmetic_eq_lem_826 h cd d' le_rfl) (by omega))⟩
  have matrixLinearDef_936 : ∀ (ξ η : Fin N → Ω) t β, w.U ≤ t → 0 ≤ β → ArtinGaloisNs1956 w.Dg k ξ η → ArtinGaloisNs1940 ξ η (W ^ k₁) (ArtinGaloisNs1088 t β) := fun ξ η t β a b r =>
    (r1 ξ η r).mono (fun x y p => ⟨⟨y, p⟩, (w.dg _ _ p).2.1, fun l => ((hq.2.1 N _).2.1 l).trans
      (((w.dg _ _ p).2.2 L le_rfl).2.1.trans a), fun j => (core_arithmetic_eq_lem_20772 _ _ p j).trans b⟩) le_rfl
  have e0 := fun (ξ η : Fin N → Ω) (r : ArtinGaloisNs1956 w.Dg k ξ η) => exs ξ η w.U 0 le_rfl (by linarith) (by positivity) r.1 r.2.1
    (matrixLinearDef_936 ξ η _ _ le_rfl le_rfl r)
  have main : ∀ n ≤ W ^ ρ, ∀ ξ h_eq_hyp_66 η : Fin N → Ω, ArtinGaloisNs1956 w.Dg k ξ h_eq_hyp_66 → PolynomialRingsNs748 (SchemesCurvesNs116 w.Dg k) n h_eq_hyp_66 η →
      CoreArithmeticNs146 η ∧ ArtinGaloisNs1940 ξ η (W ^ k₁) (ArtinGaloisNs1088 (H n) (3 * n * δ)) := fun n => by
    have base : ∀ n (ξ η : Fin N → Ω), ArtinGaloisNs1956 w.Dg k ξ η → CoreArithmeticNs146 η ∧ ArtinGaloisNs1940 ξ η (W ^ k₁) (ArtinGaloisNs1088 (H n) (3 * n * δ)) := fun n ξ η r =>
      ⟨r.2.1, matrixLinearDef_936 ξ η _ _ (by linarith [H0 n]) (by positivity) r⟩
    induction n with
    | zero => rintro - ξ η _ r rfl; exact base 0 ξ η r
    | succ n ih =>
      rintro hn ξ h_eq_hyp_66 η r (rfl | ⟨η₁, ⟨val_fld_48, r', r''⟩, p⟩)
      · exact base _ ξ h_eq_hyp_66 r
      obtain ⟨i, g⟩ := ih (by omega) val_fld_48 η₁ η r'' p
      obtain ⟨matrix_linear_le_lem_2040, s1⟩ := e0 ξ h_eq_hyp_66 r
      obtain ⟨polynomial_rings_le_lem_1078, s2⟩ := e0 val_fld_48 h_eq_hyp_66 r'
      obtain ⟨core_arithmetic_le_lem_1400, witt_subspace_eq_lem_2272⟩ := exs val_fld_48 η _ _ (by linarith [H0 n]) (H1 n (by omega)) (by linarith [h_step_hyp_59176 n (by omega)]) r'.1 i g
      have witt_subspace_eq_lem_3180 := (ExpStruct28 _ _ _ L W L ρ w.U w.U Ω h_eq_hyp_66 val_fld_48 s' s (w.polynomial_rings_ne_zero_lem_390 (by omega)).symm le_rfl h_step_hyp_18308 (by omega) (by linarith)
        (by rintro _ ⟨q, hq, rfl⟩; exact (totalDegree_rename_le _ _).trans (IsZmodEqPred32 le_rfl q hq)) (core_arithmetic_eq_lem_15176.polynomial_rings_eq_lem_882 r'.1 polynomial_rings_le_lem_1078).swap r.2.1
        (core_arithmetic_eq_lem_15176.eq r'.1 r.2.1 polynomial_rings_le_lem_1078 ▸ polynomial_rings_iff_lem_288 _) ((r1 _ _ r').swap.mono (fun b a p => ⟨(w.dg _ _ p).2.1, (w.dg _ _ p).1,
          ((w.dg _ _ p).2.2 L le_rfl).2.1, fun l => ((hq.2.1 N _).2.1 l).trans (dl a ⟨b, p⟩).2⟩) (polynomial_rings_le_lem_388 h (by omega)))).swap
      rw [← ex, ← h_le_hyp_10430] at witt_subspace_eq_lem_3180
      have IsCoreArithmeticLePred110 : W ^ k₁ ≤ W ^ (k₁ + 1) := polynomial_rings_le_lem_388 h (by omega)
      refine ⟨i, (path (W ^ (k₁ + 3)) (W ^ (k₁ + 1)) _ _ Ω ξ h_eq_hyp_66 val_fld_48 η _ _ _ _ (polynomial_rings_le_lem_1244 h (by omega)) (IsZmodEqPred32 (by omega))
        ((add_assoc _ _ _).trans_le (core_arithmetic_eq_lem_15122 h (core_arithmetic_eq_lem_15122 h le_rfl le_rfl (c := k₁ + 2) (by omega))
          (core_arithmetic_eq_lem_15122 h le_rfl le_rfl (c := k₁ + 2) (by omega)) (by omega))) core_arithmetic_eq_lem_15176 r.1 r.2.1 r'.1 i matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400
        (s1.mono (fun _ _ p => p) IsCoreArithmeticLePred110) ((s2.core_arithmetic_eq_lem_264 witt_subspace_eq_lem_3180).mono (fun _ _ p => p) (core_arithmetic_eq_lem_15122 h le_rfl le_rfl (by omega)))
        (witt_subspace_eq_lem_2272.mono (fun _ _ p => p) IsCoreArithmeticLePred110) fun q a b => gen q a (b.trans_eq (pow_mul _ _ _).symm)).mono
        (fun a b' ⟨D, b, a', p1, ⟨p2, matrix_linear_le_lem_512⟩, core_arithmetic_ne_zero_lem_70⟩ => ?_) le_rfl⟩
      have sumDef_200 := (dl a D).2
      have core_arithmetic_le_lem_1694 := fun l => (p1.2.1 l).trans (n1 _ _ le_rfl (by linarith) core_arithmetic_le_lem_5742 (sumDef_200.trans u4))
      have y2 := hx _ _ (u1.trans core_arithmetic_eq_lem_20322) fun l => (matrix_linear_le_lem_512.2.2 l).trans (n1 _ _ u1 (by linarith) core_arithmetic_le_lem_5742 (hx _ _ u1 core_arithmetic_le_lem_1694))
      have h_val_hyp_172 := fun l => (core_arithmetic_ne_zero_lem_70.2.1 l).trans (MatrixLinearNs1458 n _ y2)
      have IsWittSubspaceLtPred50 := fun l => (core_arithmetic_le_lem_1694 l).trans (show _ ≤ M by linarith)
      refine ⟨D, core_arithmetic_ne_zero_lem_70.1, h_val_hyp_172, fun j => (polynomial_rings_le_lem_136 matrixDetMatrixDef_20 _ _ _ a b a' b').trans ?_⟩
      have := p1.2.2 (by linarith) IsWittSubspaceLtPred50 j
      have := p2.2.2 (by linarith) IsWittSubspaceLtPred50 j
      have := core_arithmetic_ne_zero_lem_70.2.2 (by linarith) (fun l => (h_val_hyp_172 l).trans (H1 _ (by omega))) j
      push_cast; linarith
  intro n hn ξ h_eq_hyp_66 η r p
  obtain ⟨i, g⟩ := main n hn ξ h_eq_hyp_66 η r p
  obtain ⟨o, t⟩ := exs ξ η _ _ (by linarith [H0 n]) (H1 n (by omega)) (by linarith [h_step_hyp_59176 n hn]) r.1 i g
  refine ⟨i, o, t.mono (fun a b p D => ?_) le_rfl⟩
  have sumDef_200 := (dl a D).2
  have h_val_hyp_172 := fun l => (p.2.1 l).trans ((MatrixLinearNs1458 n _ (by linarith)).trans (H1 _ (by omega)))
  exact ⟨(matrix_linear_le_lem_2338 s' b p.1 (hx _ M (by linarith) h_val_hyp_172)).2.1, fun j => (p.2.2 (by linarith) h_val_hyp_172 j).trans (h_step_hyp_59176 n hn)⟩

end ArtinGaloisNs2890.K
