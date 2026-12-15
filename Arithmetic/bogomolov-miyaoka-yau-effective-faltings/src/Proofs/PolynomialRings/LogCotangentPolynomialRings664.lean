module
public import Proofs.PolynomialRings.LogCotangentPolynomialRings346
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsStruct244
public import Proofs.PolynomialRings.LogCotangentLtMvpolyPoly
public import Proofs.MatrixLinear.LogCotangentPrimePrimePart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1938
variable {G : ℕ → ℕ}

abbrev polynomialRingsDef_664 {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] (y : τ → K)
    (h : AlgebraicIndependent ℚ y) : ArtinGaloisNs758 := ⟨K, τ, y, h⟩

theorem mvpoly_poly_eq_lem_118 (hT : PolynomialRingsNs54 G) (hG : CoreArithmeticNs3170 G) {S : MatrixLinearNs708} {g : ℕ} {θ : S.k} (hA : S.PolynomialRingsNs20 g θ)
    {p q : S.G.CoreArithmeticNs62 S.E} {x y : Fin (S.r + 1) → S.E} {b b' : Fin (S.r + 1)} (hp : p.ConvexMeasureNs74 x) (hq : q.ConvexMeasureNs74 y)
    (hxb : x b ≠ 0) (hyb : y b' ≠ 0) {d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hd₀ : d₀ ∈ mvpolyPolyDef_914 S) (ha : aeval (Sum.elim x y) d₀ ≠ 0) :
    ∃ P : MvPolynomial (mvpolyPolyDef_424 S (mvpolyPolyDef_914 S)) ℤ, (((2 ^ G (G (G^[8] g))).factorial : ℕ) : S.E) =
      aeval (Sum.elim x y) d₀ * aeval (complex_analytic_eq_lem_98 S θ (mvpolyPolyDef_914 S) x y b b' (aeval (Sum.elim x y) d₀)) P := by
  classical
  obtain ⟨hS, hΛ, K₀, _, _, _, _, Z, h_eq_hyp_7248, ζ, T₀, IsConvexMeasureExistsPred82, hloc⟩ := hA
  obtain ⟨_, hD, hL⟩ := hS
  obtain ⟨hθ, ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_42264⟩, -, hr, -, -, -, -⟩ := hD
  obtain ⟨K₂, _, _, _, _, i, i', s, s', hind, hgen⟩ := PolynomialRingsStruct244 S hloc IsConvexMeasureExistsPred82.2.1 IsConvexMeasureExistsPred82.2.2.1
  have h_mem_hyp_2364 := (ArtinGaloisNs2158.polynomial_rings_prop_lem_248 S hloc S.E p).matrix_linear_ne_zero_lem_18 IsConvexMeasureExistsPred82.2.1 hp hxb
  have h_eq_hyp_624 := (ArtinGaloisNs2158.polynomial_rings_prop_lem_248 S hloc S.E q).matrix_linear_ne_zero_lem_18 IsConvexMeasureExistsPred82.2.1 hq hyb
  obtain ⟨h_step_hyp_63056, h_mem_hyp_240, hspec⟩ := hgen b b' h_mem_hyp_2364 h_eq_hyp_624
  have mvpoly_poly_submodule_exists_lem_6 := hspec p q x y hp hq hxb hyb
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap S.E K₂).injective
  set X₀ : Fin (S.r + 1) → K₂ := fun l => s * (i (ζ l) / i (ζ b))
  set Y₀ : Fin (S.r + 1) → K₂ := fun l => s' * (i' (ζ l) / i' (ζ b'))
  have ha₀ : aeval (Sum.elim X₀ Y₀) d₀ ≠ 0 := fun h0 => ha (by
    have := mvpoly_poly_submodule_exists_lem_6 (MvPolynomial.map (algebraMap S.k S.E) d₀) (by rw [aeval_map_algebraMap]; exact h0)
    rwa [aeval_map_algebraMap] at this)
  have h_ne_zero_hyp_340 : X₀ b ≠ 0 := by
    simp only [X₀, div_self ((map_ne_zero i).2 h_mem_hyp_2364), mul_one]
    exact hind.ne_zero (Sum.inl (Sum.inr ()))
  have h_ne_zero_hyp_2030 : Y₀ b' ≠ 0 := by
    simp only [Y₀, div_self ((map_ne_zero i').2 h_eq_hyp_624), mul_one]
    exact hind.ne_zero (Sum.inr (Sum.inr ()))
  have hmem := artin_galois_prop_lem S hθ (card_le_lem_684 S) h_step_hyp_63056 h_mem_hyp_240 (hΛ b) (hΛ b') h_ne_zero_hyp_340 h_ne_zero_hyp_2030 ha₀
  set artinGaloisDef_864 : (T₀ ⊕ Unit) ⊕ (T₀ ⊕ Unit) → K₂ :=
    Sum.elim (Sum.elim (fun t : T₀ => i (ζ t)) fun _ => s) (Sum.elim (fun t : T₀ => i' (ζ t)) fun _ => s')
  let MatrixLinearNs2122 := polynomialRingsDef_664 artinGaloisDef_864 (hind.restrictScalars (algebraMap ℚ S.E).injective)
  have hA := hT.1.core_arithmetic_eq_lem_13166
  have h4 : ∀ c, 4 ≤ G c := fun c => by have := polynomial_rings_le_lem_640 hG c; omega
  have h_le_hyp_13138 : g ≤ G g := (ArtinGaloisBoundsNs4.artin_galois_le_lem_1256 hG g).le
  have hθs : AlgOfSize g MatrixLinearNs2122.y (algebraMap S.k K₂ θ) := polynomial_rings_prop_lem_688 _ hμ0 h_step_hyp_38966 h_step_hyp_42264
  have h_step_hyp_46074 : ∀ (f : K₀ →ₐ[S.E] K₂) (j : T₀ → (T₀ ⊕ Unit) ⊕ (T₀ ⊕ Unit)), Function.Injective j →
      (∀ t, artinGaloisDef_864 (j t) = f (ζ t)) → ∀ (c : K₂), AlgOfSize 2 MatrixLinearNs2122.y c →
      ∀ o, ∀ l, AlgOfSize (G^[4] g) MatrixLinearNs2122.y (c * (f (ζ l) / f (ζ o))) := by
    intro f j hj h_step_hyp_25694 c hc o l
    have hz : ∀ m, AlgOfSize g MatrixLinearNs2122.y (f (ζ m)) := fun m =>
      artin_galois_eq_lem_8608 (f : K₀ →+* K₂) (w := fun t : T₀ => ζ t) j hj h_step_hyp_25694 (IsConvexMeasureExistsPred82.2.2.2 m)
    have hinv := PolynomialRingsNs10.CoreArithmeticNs1630.core_arithmetic_eq_lem_90 hA (hz o)
    have h1 := (hA MatrixLinearNs2122 (G g) _ _ ((hz l).mono h_le_hyp_13138) hinv).2.1
    have h2 := (hA MatrixLinearNs2122 (G (G g)) _ _ (hc.mono ((h4 _).trans' (by omega))) h1).2.1
    rw [div_eq_mul_inv]
    refine h2.mono ?_
    exact mono_eq_lem hG g (i := 3) (j := 4) (by omega)
  have hXs : ∀ l, AlgOfSize (G^[4] g) MatrixLinearNs2122.y (X₀ l) :=
    h_step_hyp_46074 i (fun t => Sum.inl (Sum.inl t)) (fun _ _ h => by simpa using h) (fun _ => rfl) s
      (polynomial_rings_prop_lem_346 artinGaloisDef_864 (Sum.inl (Sum.inr ()))) b
  have h_step_hyp_32108 : ∀ l, AlgOfSize (G^[4] g) MatrixLinearNs2122.y (Y₀ l) :=
    h_step_hyp_46074 i' (fun t => Sum.inr (Sum.inl t)) (fun _ _ h => by simpa using h) (fun _ => rfl) s'
      (polynomial_rings_prop_lem_346 artinGaloisDef_864 (Sum.inr (Sum.inr ()))) b'
  have hT₀ : T₀.card ≤ S.r + 1 := (Finset.card_le_univ T₀).trans (by simp)
  have hτ : Fintype.card MatrixLinearNs2122.τ ≤ G g := by
    have := polynomial_rings_le_lem_640 hG g
    simp only [MatrixLinearNs2122, polynomialRingsDef_664, Fintype.card_sum, Fintype.card_coe, Fintype.card_unit]
    omega
  obtain ⟨matrix_linear_le_lem_2438, h_step_hyp_41820⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_884 hT.1 hG S hL hr MatrixLinearNs2122 hτ hθs hXs h_step_hyp_32108 b b' hd₀
  have h_le_hyp_11674 : G g ≤ G (G^[8] g) := hG.1 ((ArtinGaloisBoundsNs4.artin_galois_le_lem_3310 hG g 8).trans' (by omega))
  obtain ⟨P, hP⟩ := mvpoly_poly_sum_exists_lem_16 hT.1 matrix_linear_le_lem_2438 (fun l => (polynomial_rings_prop_lem_346 artinGaloisDef_864 l).mono ((h4 _).trans' (by omega)))
    (hτ.trans h_le_hyp_11674) h_step_hyp_41820 ha₀ hmem
  exact ⟨P, artin_galois_eq_of_mvpoly_poly_lem_310 S θ (mvpolyPolyDef_914 S) b b' d₀ mvpoly_poly_submodule_exists_lem_6 (mul_ne_zero (mul_ne_zero hxb hyb) ha) _ P hP⟩

theorem coeff_mem_of_mvpoly_poly_lem_22 {σ k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) {θ : k}
    (hθ : algebraMap k E θ ∈ O) (q : MvPolynomial (Option σ) ℤ) (α : σ →₀ ℕ) :
    algebraMap k E ((aeval (fun o : Option σ => o.elim (C θ) X) q).coeff α) ∈ O := by
  classical
  induction q using MvPolynomial.induction_on generalizing α with
  | C a =>
    rw [aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · simp [intCast_mem]
    · rw [map_zero]; exact O.zero_mem
  | add p q hp hq => simpa [map_add] using add_mem (hp α) (hq α)
  | mul_X p o hp =>
    rcases o with _ | s
    · rw [map_mul, aeval_X, Option.elim_none, mul_comm, coeff_C_mul, map_mul]
      exact mul_mem hθ (hp α)
    · rw [map_mul, aeval_X, Option.elim_some, coeff_mul_X']
      split_ifs
      · exact hp _
      · rw [map_zero]; exact O.zero_mem

theorem mvpoly_poly_deriv_exists_lem_10 {S : MatrixLinearNs708} (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E) (p : S.G.CoreArithmeticNs62 S.E) :
    ∃ x, p.ConvexMeasureNs74 x ∧ S.CoreArithmeticNs148 O x := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (p.1.rep l)) Finset.univ_nonempty
  have coeff_ne_zero_of_val_lem : p.1.rep m ≠ 0 := by
    intro h0
    apply (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p).matrix_linear_ne_zero_lem_18
    funext l
    have := hm l (Finset.mem_univ l)
    rw [h0, map_zero] at this
    exact (map_eq_zero O.valuation).1 (le_antisymm this zero_le)
  refine ⟨(p.1.rep m)⁻¹ • p.1.rep, (PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_ne_zero_lem_292 p).smul (inv_ne_zero coeff_ne_zero_of_val_lem), fun l => ?_, m, hΛ m, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀, mul_comm]
    have h1 : O.valuation (p.1.rep m) ≠ 0 := (map_ne_zero _).2 coeff_ne_zero_of_val_lem
    calc O.valuation (p.1.rep l) * (O.valuation (p.1.rep m))⁻¹
        ≤ O.valuation (p.1.rep m) * (O.valuation (p.1.rep m))⁻¹ := mul_le_mul_left (hm l (Finset.mem_univ l)) _
      _ = 1 := mul_inv_cancel₀ h1
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, map_one]

end PolynomialRingsNs1938

open PolynomialRingsNs1938 in
theorem polynomial_rings_eq_lem_740 : PolynomialRingsNs1938 := by
  intro G G' matrix_eq_zero_lem_168 hT S g θ hA
  classical
  have hG := matrix_eq_zero_lem_168.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h_ne_zero_hyp_1368 := hA
  obtain ⟨⟨_, hD, hL⟩, hΛ, -⟩ := h_ne_zero_hyp_1368
  obtain ⟨-, ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_42264⟩, -⟩ := hD
  set R := (2 ^ G (G (G^[8] g))).factorial
  have h_step_hyp_14068 : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h_step_hyp_35234 : R ≤ G^[12] g := by
    calc R ≤ G (2 ^ G (G (G^[8] g))) := ArtinGaloisBoundsNs4.core_arithmetic_le_lem_62 hG _
      _ ≤ G (G (G (G (G^[8] g)))) := hG.1 (ArtinGaloisBoundsNs4.core_arithmetic_le_lem_770 hG _)
      _ = G^[12] g := by simp only [mvpoly_poly_card_le_lem (G := G)]
  have h12 : G^[12] g + 2 ≤ G' g := by
    have key : G^[2] (G^[12] g) ≤ G' g := by
      rw [← Function.iterate_add_apply]
      exact ArtinGaloisBoundsNs4.abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 g (by norm_num)
    change G (G (G^[12] g)) ≤ G' g at key
    have a1 := ArtinGaloisBoundsNs4.artin_galois_le_lem_1256 hG (G^[12] g)
    have a2 := ArtinGaloisBoundsNs4.artin_galois_le_lem_1256 hG (G (G^[12] g))
    omega
  have h_le_hyp_12558 : g ≤ G' g := (ArtinGaloisBoundsNs4.artin_galois_le_lem_3310 hG g 12).trans' (by omega) |>.trans (by omega)
  refine ⟨{algebraMap S.k S.E θ, (R : S.E)⁻¹}, ⟨(Finset.card_le_two).trans (by omega), fun t ht => ?_⟩,
    fun O hO => ?_⟩
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨μ, hμ0, h_step_hyp_38966.mono h_le_hyp_12558, (polynomial_rings_eq_of_mvpoly_poly_lem_440 (algebraMap S.k S.E) (fun _ => θ) μ).symm.trans
        (by rw [h_step_hyp_42264, map_zero])⟩
    · rw [Finset.mem_singleton.1 ht]
      refine ⟨C (R : ℤ) * X () - 1, fun h0 => ?_, ?_, ?_⟩
      · have := congrArg (MvPolynomial.eval fun _ : Unit => (0 : ℤ)) h0
        simp at this
      · have h1 : Bounded2 (G^[12] g) (C (R : ℤ) : MvPolynomial Unit ℤ) := mvpoly_poly_tot_deg_le_lem_60 _ (by
          have := Nat.lt_two_pow_self (n := G^[12] g)
          simp only [Int.natAbs_natCast]
          omega)
        exact (((h1.mul (mvpoly_poly_inj_le_lem_8 ())).core_arithmetic_prop_lem_12 (mvpoly_poly_eq_lem_34 _))).mono (by omega)
      · simp [h_step_hyp_14068]
  have h_mem_hyp_3204 : algebraMap S.k S.E θ ∈ O := hO _ (Finset.mem_insert_self _ _)
  have h_step_hyp_18912 : (R : S.E)⁻¹ ∈ O := hO _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have h_supp_mem_hyp_58 : O.valuation (R : S.E) = 1 := by
    have h1 := (O.valuation_le_one_iff _).2 h_step_hyp_18912
    have h2 : O.valuation (R : S.E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O R)
    have h3 := congrArg O.valuation (mul_inv_cancel₀ h_step_hyp_14068)
    rw [map_mul, map_one] at h3
    refine le_antisymm h2 ?_
    by_contra h4
    exact absurd h3 (ne_of_lt ((mul_le_of_le_one_right' h1).trans_lt (not_le.1 h4)))
  have hcoeff : ∀ j l, ∀ t ∈ (S.G.law j l).coeffs, algebraMap S.k S.E t ∈ O := by
    intro j l t ht
    obtain ⟨α, -, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 ht
    obtain ⟨q, -, e⟩ := hL j l
    rw [← e]
    exact coeff_mem_of_mvpoly_poly_lem_22 O h_mem_hyp_3204 q α
  have h_eq_hyp_1326 : ∀ (p q : S.G.CoreArithmeticNs62 S.E) x y, p.ConvexMeasureNs74 x → q.ConvexMeasureNs74 y → S.CoreArithmeticNs148 O x → S.CoreArithmeticNs148 O y →
      ∃ j, S.CoreArithmeticNs148 O fun l => aeval (Sum.elim x y) (S.G.law j l) := by
    intro p q x y hp hq hx hy
    obtain ⟨h_eq_hyp_5250, b, -, hxb⟩ := hx
    obtain ⟨h_mem_hyp_2612, b', -, hyb⟩ := hy
    have h_mem_hyp_3816 : ∀ s, Sum.elim x y s ∈ O := by rintro (s | s) <;> simp [h_eq_hyp_5250, h_mem_hyp_2612]
    have polynomial_rings_eq_lem_496 : x b ≠ 0 := fun h => by simp [h] at hxb
    have h_ne_zero_hyp_44 : y b' ≠ 0 := fun h => by simp [h] at hyb
    obtain ⟨j₁, l₁, h₁⟩ := S.G.complete _ p q x y hp hq
    obtain ⟨⟨j, l⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin S.G.n × Fin (S.r + 1) => O.valuation (aeval (Sum.elim x y) (S.G.law p.1 p.2)))
      ⟨(j₁, l₁), Finset.mem_univ _⟩
    set a := aeval (Sum.elim x y) (S.G.law j l)
    have ha : a ≠ 0 := by
      intro h0
      have h_deriv_hyp_28 : O.valuation a = 0 := by rw [h0, map_zero]
      have := hmax (j₁, l₁) (Finset.mem_univ _)
      rw [h_deriv_hyp_28] at this
      exact h₁ ((map_eq_zero O.valuation).1 (le_antisymm this zero_le))
    have h_mem_hyp_1278 : ∀ j' l', aeval (Sum.elim x y) (S.G.law j' l') ∈ O := fun j' l' =>
      MatrixLinearNs2324.artin_galois_mem_of_mvpoly_poly_lem_90 O _ (hcoeff j' l') h_mem_hyp_3816
    obtain ⟨P, hP⟩ := mvpoly_poly_eq_lem_118 hT hG hA hp hq polynomial_rings_eq_lem_496 h_ne_zero_hyp_44 (card_le_lem_684 S j l) ha
    have h_step_hyp_35052 : ∀ t : S.E, O.valuation t = 1 → t⁻¹ ∈ O := fun t ht =>
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, ht, inv_one])
    have hav : O.valuation a ≠ 0 := (map_ne_zero _).2 ha
    have h_mem_hyp_4208 : ∀ i, complex_analytic_eq_lem_98 S θ (mvpolyPolyDef_914 S) x y b b' a i ∈ O := by
      rintro (_ | _ | s | (_ | _) | d)
      · exact h_mem_hyp_1278 j l
      · exact h_mem_hyp_3204
      · exact h_mem_hyp_3816 s
      · exact h_step_hyp_35052 _ hyb
      · exact h_step_hyp_35052 _ hxb
      · obtain ⟨⟨j', l'⟩, -, hd⟩ := Finset.mem_image.1 d.2
        change aeval (Sum.elim x y) d.1 / a ∈ O
        rw [← hd, ← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 hav)]
        exact hmax (j', l') (Finset.mem_univ _)
    have h_eq_hyp_4406 : ∀ Q : MvPolynomial (mvpolyPolyDef_424 S (mvpolyPolyDef_914 S)) ℤ, aeval (complex_analytic_eq_lem_98 S θ (mvpolyPolyDef_914 S) x y b b' a) Q ∈ O := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp [intCast_mem]
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (h_mem_hyp_4208 i)
    have h1 : O.valuation (aeval (complex_analytic_eq_lem_98 S θ (mvpolyPolyDef_914 S) x y b b' a) P) ≤ 1 := (O.valuation_le_one_iff _).2 (h_eq_hyp_4406 P)
    have h2 := congrArg O.valuation hP
    rw [map_mul, h_supp_mem_hyp_58] at h2
    have h3 : O.valuation a ≤ 1 := (O.valuation_le_one_iff _).2 (h_mem_hyp_1278 j l)
    have core_arithmetic_eq_lem_15176 : O.valuation a = 1 := by
      refine le_antisymm h3 ?_
      by_contra h4
      exact absurd h2 (ne_of_lt ((mul_le_of_le_one_right' h1).trans_lt (not_le.1 h4))).symm
    exact ⟨j, fun l' => h_mem_hyp_1278 j l', l, hΛ l, core_arithmetic_eq_lem_15176⟩
  refine ⟨fun j l α => ?_, ?_, h_eq_hyp_1326⟩
  · obtain ⟨q, -, e⟩ := hL j l
    rw [← e]
    exact coeff_mem_of_mvpoly_poly_lem_22 O h_mem_hyp_3204 q α
  · obtain ⟨x, hx, hxp⟩ := mvpoly_poly_deriv_exists_lem_10 hΛ O 0
    obtain ⟨j, hj⟩ := h_eq_hyp_1326 0 0 x x hx hx hxp hxp
    have h0 := PolynomialRingsNs924.polynomial_rings_eq_lem_7002 hx hx hj
    rw [sub_self] at h0
    exact ⟨_, h0, hj⟩

end Corollaries.LogCotangent
