module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinear1008
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CardExists28
public import Proofs.CoreArithmetic.FieldZmodEq1158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618GaloisArtinGaloisEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart35
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.CoreArithmeticNs3528.ArtinGaloisNs2808
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.CoreArithmeticNs3528

namespace IsValidWittAuxiliaryPolynomial

theorem artin_galois_eq_of_inj_lem_6 {ι κ A : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [AddCommGroup A] [Fintype A] {E : towerBound → ι → A} (hE : MatrixLinearNs1134 E) {f : κ → ι}
    (hf : Function.Injective f) : MatrixLinearNs1134 (fun o γ => E o (f γ)) := by
  classical
  let φ : (ι → A) →+ (κ → A) :=
    { toFun := fun x γ => x (f γ), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y =>
    ⟨Function.extend f y 0, funext fun γ => hf.extend_apply y 0 γ⟩
  exact hE.comp (convex_measure_prop_of_surj_lem_8 φ hφ)

theorem artin_galois_eq_lem_8986 {Γ : Type} {i₁ i₂ : Fintype Γ} {E : towerBound → Γ} (h : @MatrixLinearNs1134 Γ i₁ E) : @MatrixLinearNs1134 Γ i₂ E := by
  obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
  exact h

theorem artin_galois_eq_lem_3810 {κ A : Type} [Fintype κ] [DecidableEq κ] (k₀ : κ) (hk : ∀ k, k = k₀)
    [AddCommGroup A] [Fintype A] {X : towerBound → A} (hX : MatrixLinearNs1134 X) : MatrixLinearNs1134 (fun o (_ : κ) => X o) := by
  let φ : A →+ (κ → A) := { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hφ : Function.Surjective φ := fun y => ⟨y k₀, funext fun k => by
    show y k₀ = y k
    rw [← hk k]⟩
  exact hX.comp (convex_measure_prop_of_surj_lem_8 φ hφ)

def artinGaloisDef_502 (n : ℕ) (core_arithmetic_le_lem_1142 : 0 < n) (T A : Type) [CommRing A] (s : A) :
    ((Fin n × T) ⊕ T → A) →+ (Fin n × T → A) where
  toFun x p := if (p.1 : ℕ) = 0 then x (Sum.inr p.2) + s * x (Sum.inl (⟨0, core_arithmetic_le_lem_1142⟩, p.2))
    else x (Sum.inl (⟨(p.1 : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.1.2⟩, p.2))
  map_zero' := by
    funext p
    simp
  map_add' x y := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> ring

theorem artin_galois_eq_lem_8178 {n : ℕ} (core_arithmetic_le_lem_1142 : 0 < n) {T A : Type} [CommRing A] (s : A) (x : (Fin n × T) ⊕ T → A)
    (τ : T) : artinGaloisDef_502 n core_arithmetic_le_lem_1142 T A s x (⟨0, core_arithmetic_le_lem_1142⟩, τ) = x (Sum.inr τ) + s * x (Sum.inl (⟨0, core_arithmetic_le_lem_1142⟩, τ)) := by
  simp [artinGaloisDef_502]

theorem artin_galois_eq_lem_2270 {n : ℕ} (core_arithmetic_le_lem_1142 : 0 < n) {T A : Type} [CommRing A] (s : A) (x : (Fin n × T) ⊕ T → A)
    (k : Fin n) (τ : T) (hk : (k : ℕ) ≠ 0) :
    artinGaloisDef_502 n core_arithmetic_le_lem_1142 T A s x (k, τ) = x (Sum.inl (⟨(k : ℕ) - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩, τ)) := by
  simp [artinGaloisDef_502, hk]

theorem surj_prop_lem_22 (n : ℕ) (core_arithmetic_le_lem_1142 : 0 < n) (T A : Type) [CommRing A] (s : A) :
    Function.Surjective (artinGaloisDef_502 n core_arithmetic_le_lem_1142 T A s) := by
  intro y
  refine ⟨Sum.elim (fun q => if h : (q.1 : ℕ) + 1 < n then y (⟨(q.1 : ℕ) + 1, h⟩, q.2) else 0)
    (fun τ => y (⟨0, core_arithmetic_le_lem_1142⟩, τ) - s * (if h : 0 + 1 < n then y (⟨0 + 1, h⟩, τ) else 0)), funext fun p => ?_⟩
  obtain ⟨k, τ⟩ := p
  by_cases h0 : (k : ℕ) = 0
  · have hk : k = ⟨0, core_arithmetic_le_lem_1142⟩ := Fin.ext h0
    subst hk
    rw [artin_galois_eq_lem_8178]
    simp
  · rw [artin_galois_eq_lem_2270 core_arithmetic_le_lem_1142 s _ k τ h0]
    have h1 : (k : ℕ) - 1 + 1 < n := by omega
    simp only [Sum.elim_inl, Fin.val_mk, dif_pos h1]
    exact congrArg y (Prod.ext (Fin.ext (by simp only [Fin.val_mk]; omega)) rfl)

theorem artin_galois_le_lem_2604 {d N m B Q u N₀ τ : ℝ} (hd : 0 ≤ d) (hN : 3 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (hu : 0 < u)
    (h_step_hyp_18422 : Q ≤ B) (hBN : B ≤ N₀) (h1 : 4 * N * d * m / Q ≤ τ / 8) (h2 : 8 * N * d / u ≤ τ) :
    d * m / N₀ + (d * (2 * N * m / B + N / u) + d / u) ≤ τ / 4 := by
  have val_fld_4070 : 0 ≤ N := by linarith
  have h_ne_zero_hyp_1368 : 0 ≤ d * m / Q := by positivity
  have h_le_hyp_6554 : 0 ≤ d / u := by positivity
  have h_eq_hyp_8490 : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have h2' : 8 * N * (d / u) ≤ τ := by
    rw [show 8 * N * (d / u) = 8 * N * d / u by ring]
    exact h2
  have e1 : d * m / N₀ ≤ d * m / Q :=
    div_le_div_of_nonneg_left (by positivity) hQ (h_step_hyp_18422.trans hBN)
  have e2 : d * (2 * N * m / B) ≤ 2 * N * (d * m / Q) := by
    rw [show d * (2 * N * m / B) = 2 * N * d * m / B by ring,
      show 2 * N * (d * m / Q) = 2 * N * d * m / Q by ring]
    exact div_le_div_of_nonneg_left (by positivity) hQ h_step_hyp_18422
  have matrix_linear_eq_lem_9940 : d * (N / u) = N * (d / u) := by ring
  have linear_recurrence_eq_lem_486 := mul_nonneg (sub_nonneg.2 hN) h_ne_zero_hyp_1368
  have linear_recurrence_eq_lem_500 := mul_nonneg (sub_nonneg.2 hN) h_le_hyp_6554
  rw [mul_add, matrix_linear_eq_lem_9940]
  nlinarith

theorem artin_galois_le_lem_3080 {d N m Q M τ : ℝ} (hd : 0 ≤ d) (hN : 1 ≤ N) (hm : 0 ≤ m) (hQ : 0 < Q) (h_le_hyp_2852 : Q ≤ M)
    (h1 : 4 * N * d * m / Q ≤ τ / 8) : d * m / M ≤ τ / 4 := by
  have h_ne_zero_hyp_1368 : 0 ≤ d * m / Q := by positivity
  have h_eq_hyp_8490 : 4 * N * (d * m / Q) ≤ τ / 8 := by
    rw [show 4 * N * (d * m / Q) = 4 * N * d * m / Q by ring]
    exact h1
  have e1 : d * m / M ≤ d * m / Q := div_le_div_of_nonneg_left (by positivity) hQ h_le_hyp_2852
  have linear_recurrence_eq_lem_486 := mul_nonneg (sub_nonneg.2 hN) h_ne_zero_hyp_1368
  nlinarith

theorem artin_galois_le_lem_374 {d N x Q τ : ℝ} (hd : 1 ≤ d) (hN : 1 ≤ N) (hx : 0 ≤ x) (hQ : 0 < Q) (hτ : τ ≤ 1)
    (h1 : 4 * N * d * x / Q ≤ τ / 8) : x ≤ Q := by
  have h_eq_hyp_8490 : 4 * N * d * (x / Q) ≤ τ / 8 := by
    rw [show 4 * N * d * (x / Q) = 4 * N * d * x / Q by ring]
    exact h1
  have h_ne_zero_hyp_1368 : 0 ≤ x / Q := by positivity
  have h_tot_deg_le_hyp_6 : 1 ≤ N * d := by nlinarith
  have hle : x / Q ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 h_tot_deg_le_hyp_6) h_ne_zero_hyp_1368]
  rwa [div_le_one hQ] at hle

theorem artin_galois_le_lem_3774 (sc : CoreArithmeticNs3364) : sc.τ ≤ 1 := by
  have hT : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.polynomial_rings_lt_lem_40.le hT.le
  have h1 : sc.e / sc.T ≤ 1 := by
    rw [div_le_one hT]
    have h2 : 1 / sc.T ≤ 1 := by
      rw [div_le_one hT]
      linarith [sc.artin_galois_le_lem_1846]
    linarith [sc.tot_deg_le_lem_36, sc.artin_galois_le_lem_1846]
  exact sc.prop_fld_2020.trans (pow_le_one₀ h0 h1)

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

theorem artin_galois_le_lem_1060 : (G.PolynomialRingsNs134 : ℝ) ≤ G.B₀ := by
  have h1 : (1 : ℝ) ≤ c ^ 4 := one_le_pow₀ G.law.one_le
  have h2 : (1 : ℝ) ≤ G.val_fld_1494 := G.prop_fld_2388
  have hq : (0 : ℝ) ≤ G.PolynomialRingsNs134 := Nat.cast_nonneg _
  calc (G.PolynomialRingsNs134 : ℝ) = 1 * 1 * G.PolynomialRingsNs134 := by ring
    _ ≤ c ^ 4 * G.val_fld_1494 * G.PolynomialRingsNs134 := by gcongr
    _ ≤ G.B₀ := G.prop_fld_1816

theorem artin_galois_ne_lem_86 (a : ℕ) : G.B₀ ≤ (G.q₀ : ℕ) ^ a * G.B₀ :=
  Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)

theorem artin_galois_ne_lem_94 (core_arithmetic_le_lem_1142 : 0 < G.n) :
    MatrixLinearNs1134 (G.X 0) ∧ Indep (G.X 0) (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, core_arithmetic_le_lem_1142⟩} => G.X j ω), G.Z ω)) ∧
      Loc (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, core_arithmetic_le_lem_1142⟩} => G.X j ω), G.Z ω)) := by
  classical
  have hW := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 G.deriv_norm_eventually_lem ((Equiv.prodCongr (Equiv.piSplitAt (⟨0, core_arithmetic_le_lem_1142⟩ : Fin G.n)
    (fun k : Fin G.n => convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - (k : ℕ) - 1)) * G.B₀)))
    (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  obtain ⟨hX, -, hI⟩ := (convex_measure_iff_lem_102 (E := G.X 0) (E' := fun ω =>
    ((fun j : {j : Fin G.n // j ≠ ⟨0, core_arithmetic_le_lem_1142⟩} => G.X j ω),
      (G.Z ω, G.R ω, fun j : Fin G.N => (G.CoreArithmeticNs286 j ω, G.MatrixLinearNs332 j ω))))).1 hW
  have hf : IsConvexMeasureEqPred184 (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, core_arithmetic_le_lem_1142⟩} => G.X j ω), G.Z ω)) (fun ω =>
      ((fun j : {j : Fin G.n // j ≠ ⟨0, core_arithmetic_le_lem_1142⟩} => G.X j ω),
        (G.Z ω, G.R ω, fun j : Fin G.N => (G.CoreArithmeticNs286 j ω, G.MatrixLinearNs332 j ω)))) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun x => x.2.1) h
    exact Prod.ext h1 h2
  exact ⟨hX, hI.mono (fun _ _ h => h) hf, Loc.convex_measure_eq_lem_7476 hI.2.1 hf⟩

end IsValidWittAuxiliaryPolynomial

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_eq_lem_200 (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) {c : ℕ} {g : CoreArithmeticNs2422}
    {p₀ : CoreArithmeticNs226 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (hF : G.MatrixLinearNs364 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) (core_arithmetic_le_lem_1142 : 0 < G.n) :
    ∀ P ∈ sc.ω.S, ∃ E : Fin G.n × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sc.n),
      w.IsPrimeZmodPropPred2 P sc.n (sc.τ / 4) E (fun α : Fin G.n => G.matrix_linear_mem_of_mvpoly_poly_lem_134 α) := by
  classical
  intro P hP
  have hP' : P ∈ w.IsMultiplicativeSpectrumPoint := hF.exp_eventually_lem_18.2.2.1.2.1 hP
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hQ : (0 : ℝ) < G.PolynomialRingsNs134 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hu : (0 : ℝ) < G.u := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_step_hyp_18422 := IsValidWittAuxiliaryPolynomial.artin_galois_le_lem_1060 G
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
    haveI := (w.matrix_linear_eq_of_mvpoly_poly_lem 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hh : 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / (G.PolynomialRingsNs134 : ℝ) ≤
      sc.τ / 8 := by
    rw [show ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) = ((P : ℕ) : ℝ) ^ sc.n from Nat.cast_pow _ _]
    exact hF.artin_galois_ne_lem_14 P hP
  have hN1 : (1 : ℝ) ≤ (G.n : ℝ) + 1 := by linarith [(Nat.cast_nonneg G.n : (0 : ℝ) ≤ G.n)]
  have h_le_hyp_11174 : (P : ℕ) ^ sc.n ≤ G.PolynomialRingsNs134 := by
    have h := IsValidWittAuxiliaryPolynomial.artin_galois_le_lem_374 core_arithmetic_eq_lem_3242 hN1 (Nat.cast_nonneg _) hQ (IsValidWittAuxiliaryPolynomial.artin_galois_le_lem_3774 sc) hh
    exact_mod_cast h
  have h_eq_hyp_2940 : G.PolynomialRingsNs134 ≤ G.B₀ := by exact_mod_cast h_step_hyp_18422
  have hrd : ∀ x : 𝓞 L, w.matrix_linear_exists_lem_470 P sc.n x = w.prime_zmod_mem_fld P hP' sc.n x := fun x => by
    simp only [CombinatoricsGraphNs232.matrix_linear_exists_lem_470, dif_pos hP']
    rfl
  rcases Nat.lt_or_ge G.n 2 with hn1 | hn2
  ·
    have h_eq_hyp_5400 : (P : ℕ) ^ sc.n ≤ G.M 0 := h_le_hyp_11174.trans (h_eq_hyp_2940.trans (IsValidWittAuxiliaryPolynomial.artin_galois_ne_lem_86 G _))
    have h_le_hyp_6554 := G.core_arithmetic_le_lem_5482 (Nat.zero_le G.n)
    have hUc : MatrixLinearNs1134 fun o (_ : Fin G.n) => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o) :=
      IsValidWittAuxiliaryPolynomial.artin_galois_eq_lem_3810 ⟨0, core_arithmetic_le_lem_1142⟩ (fun k => Fin.ext (by have := k.2; simp only [Fin.val_mk]; omega)) h_le_hyp_6554
    obtain ⟨E, h_step_hyp_57612, h_le_hyp_11748⟩ := w.card_zmod_eq_of_prime_lem_6 hP' sc.n (q := fun _ : Fin G.n => G.M 0) (G.M 0) h_eq_hyp_5400
      (fun _ => le_rfl) (fun _ o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)) hUc
    refine ⟨E, h_step_hyp_57612, fun α τ' => ?_⟩
    have hα : (α : ℕ) = 0 := by have := α.2; omega
    have core_arithmetic_eq_lem_15176 : ∀ o, core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)) = G.matrix_linear_mem_of_mvpoly_poly_lem_134 α o := fun o => by
      rw [hα]
      exact congrFun (G.core_arithmetic_le_lem_558 (Nat.zero_le G.n)) o
    have hM : (G.PolynomialRingsNs134 : ℝ) ≤ (G.M 0 : ℕ) := by exact_mod_cast h_eq_hyp_2940.trans (IsValidWittAuxiliaryPolynomial.artin_galois_ne_lem_86 G _)
    calc card_abs_prod_le_lem (fun o => E (α, τ') o ≠ w.matrix_linear_exists_lem_470 P sc.n (τ' • G.matrix_linear_mem_of_mvpoly_poly_lem_134 α o))
        = card_abs_prod_le_lem (fun o => E (α, τ') o ≠ w.matrix_linear_exists_lem_470 P sc.n (τ' • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.M 0) (G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)))) :=
          congrArg card_abs_prod_le_lem (funext fun o => by rw [core_arithmetic_eq_lem_15176 o])
      _ ≤ _ := h_le_hyp_11748 α τ'
      _ ≤ sc.τ / 4 := IsValidWittAuxiliaryPolynomial.artin_galois_le_lem_3080 (by positivity) hN1 (by positivity) hQ hM hh
  ·
    obtain ⟨ρ, hρ⟩ : ∃ ρ : 𝓞 L →+* ZMod ((P : ℕ) ^ sc.n), ρ = w.prime_zmod_mem_fld P hP' sc.n := ⟨_, rfl⟩
    have h_finrank_le_hyp_158 : ∀ x : 𝓞 L, w.matrix_linear_exists_lem_470 P sc.n x = ρ x := fun x => by rw [hρ]; exact hrd x
    obtain ⟨E₀, h_step_hyp_40588, hpr⟩ := G.card_exists_lem_28 (Nat.zero_le G.n) ((P : ℕ) ^ sc.n)
    have hU := IsValidWittAuxiliaryPolynomial.artin_galois_eq_of_inj_lem_6 h_step_hyp_40588 (Fin.succ_injective G.n)
    have val_fld_5684 := artin_galois_eq_of_prime_zmod_lem_28 (w.prop_fld_1344 P hP') ρ (w.matrix_linear_eq_of_mvpoly_poly_lem 1) hU
    obtain ⟨hX, hXZ, IsConvexMeasureExistsPred82⟩ := IsValidWittAuxiliaryPolynomial.artin_galois_ne_lem_94 G core_arithmetic_le_lem_1142
    have h_le_hyp_9864 : (P : ℕ) ^ sc.n ≤ (G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ :=
      h_le_hyp_11174.trans (h_eq_hyp_2940.trans (IsValidWittAuxiliaryPolynomial.artin_galois_ne_lem_86 G _))
    have ht : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L), IsConvexMeasureEqPred184 (fun ω => zmodZmodDef_198 ρ β.2 (G.matrix_linear_mem_of_mvpoly_poly_lem_134 ((β.1 : ℕ) + 1) ω))
        (fun ω => ((fun j : {j : Fin G.n // j ≠ ⟨0, core_arithmetic_le_lem_1142⟩} => G.X j ω), G.Z ω)) := by
      intro β ω ω' h
      have hX1 := congrArg Prod.fst h
      have val_fld_588 := congrArg Prod.snd h
      have hb := G.core_arithmetic_le_lem_1174 (k := (β.1 : ℕ) + 1) (by have := β.1.2; omega)
      have hb' := hb ω ω' (Prod.ext (funext fun j => congrFun hX1 ⟨j.1, fun he => by
        have h1 := j.2
        have h2 := congrArg Fin.val he
        simp only [Fin.val_mk] at h2
        omega⟩) val_fld_588)
      exact congrArg (zmodZmodDef_198 ρ β.2) hb'
    obtain ⟨E', h_step_hyp_49948, h_step_hyp_11658, h_step_hyp_26978⟩ := zmod_eq_of_bij_lem_10 IsConvexMeasureExistsPred82 h_le_hyp_9864 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodZmodDef_198 ρ)
      (bij_prop_of_prime_zmod_lem (w.prop_fld_1344 P hP') ρ (w.matrix_linear_eq_of_mvpoly_poly_lem 1)) hX hXZ ht
      (E := fun β o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodZmodDef_198 ρ) (E₀ o β.1.succ) β.2) (by convert val_fld_5684)
    have h_step_hyp_13502 : ∀ β : Fin G.n × (L ≃ₐ[ℚ] L),
        card_abs_prod_le_lem (fun o => E' (Sum.inl β) o ≠ zmodZmodDef_198 ρ β.2 (G.matrix_linear_mem_of_mvpoly_poly_lem_134 ((β.1 : ℕ) + 1) o)) ≤
          (Fintype.card w.D : ℝ) * (2 * ((G.n : ℝ) + 1) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) / G.B₀ +
            ((G.n : ℝ) + 1) / G.u) := by
      intro β
      refine le_trans (h_step_hyp_11658 β) (le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 fun o ho =>
        ⟨β.1.succ, by simp, fun heq => ho ?_⟩) hpr)
      show euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (zmodZmodDef_198 ρ) (E₀ o β.1.succ) β.2 = zmodZmodDef_198 ρ β.2 (G.matrix_linear_mem_of_mvpoly_poly_lem_134 ((β.1 : ℕ) + 1) o)
      rw [heq, artin_galois_eq_of_zmod_lem_34]
      simp [CoreArithmeticNs3528.IsCoreArithmeticLtPred26]
    have prop_fld_854 : (3 : ℝ) ≤ (G.n : ℝ) + 1 := by
      have : (2 : ℝ) ≤ G.n := by exact_mod_cast hn2
      linarith
    have hBN : (G.B₀ : ℝ) ≤ (((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ : ℕ) : ℝ) := by
      exact_mod_cast IsValidWittAuxiliaryPolynomial.artin_galois_ne_lem_86 G _
    have htop := IsValidWittAuxiliaryPolynomial.artin_galois_le_lem_2604 (by positivity) prop_fld_854 (by positivity) hQ hu h_step_hyp_18422 hBN hh hF.card_le_fld_20
    refine ⟨fun p o => IsValidWittAuxiliaryPolynomial.artinGaloisDef_502 G.n core_arithmetic_le_lem_1142 (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
      (fun i => E' i o) p, ?_, fun α τ' => ?_⟩
    · refine IsValidWittAuxiliaryPolynomial.artin_galois_eq_lem_8986 (h_step_hyp_49948.comp (convex_measure_prop_of_surj_lem_8 _
        (IsValidWittAuxiliaryPolynomial.surj_prop_lem_22 G.n core_arithmetic_le_lem_1142 (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n)))))
    · have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) * ((((P : ℕ) ^ sc.n : ℕ)) : ℝ) /
          (((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - 0 - 1)) * G.B₀ : ℕ) : ℝ) := by positivity
      have h_le_hyp_6554 : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) / G.u := by positivity
      by_cases h0 : (α : ℕ) = 0
      · have hα : α = ⟨0, core_arithmetic_le_lem_1142⟩ := Fin.ext h0
        subst hα
        refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 (B := fun o =>
          E' (Sum.inr τ') o ≠ zmodZmodDef_198 ρ τ' (core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.X 0 o)) ∨
            (E' (Sum.inl (⟨0, core_arithmetic_le_lem_1142⟩, τ')) o ≠ zmodZmodDef_198 ρ τ' (G.matrix_linear_mem_of_mvpoly_poly_lem_134 (0 + 1) o) ∨
              G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o ≠ core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.X 0 o) + (G.s : 𝓞 L) * G.matrix_linear_mem_of_mvpoly_poly_lem_134 (0 + 1) o)) fun o ho => ?_)
          ((PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_ne_lem_36
            (le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 fun o h => ⟨τ', h⟩) h_step_hyp_26978)
            (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_ne_lem_36 (h_step_hyp_13502 (⟨0, core_arithmetic_le_lem_1142⟩, τ')) (G.card_ne_lem_30 core_arithmetic_le_lem_1142))).trans htop)
        by_contra hno
        push_neg at hno
        obtain ⟨h1, h2, h3⟩ := hno
        apply ho
        show IsValidWittAuxiliaryPolynomial.artinGaloisDef_502 G.n core_arithmetic_le_lem_1142 (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i => E' i o) (⟨0, core_arithmetic_le_lem_1142⟩, τ') = w.matrix_linear_exists_lem_470 P sc.n (τ' • G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 o)
        rw [IsValidWittAuxiliaryPolynomial.artin_galois_eq_lem_8178, h1, h2, h_finrank_le_hyp_158, h3, ← artin_galois_eq_of_zmod_lem_20]
        simp only [map_add, map_mul, map_natCast]
      · have schemes_curves_mem_lem_272 : (α : ℕ) - 1 < G.n := lt_of_le_of_lt (Nat.sub_le _ _) α.2
        refine le_trans (PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72.convex_measure_iff_lem_124 (B := fun o =>
          E' (Sum.inl (⟨(α : ℕ) - 1, schemes_curves_mem_lem_272⟩, τ')) o ≠
            zmodZmodDef_198 ρ τ' (G.matrix_linear_mem_of_mvpoly_poly_lem_134 (((⟨(α : ℕ) - 1, schemes_curves_mem_lem_272⟩ : Fin G.n) : ℕ) + 1) o)) fun o ho coeff_ne_zero_of_val_lem => ho ?_)
          ((h_step_hyp_13502 (⟨(α : ℕ) - 1, schemes_curves_mem_lem_272⟩, τ')).trans (by linarith))
        show IsValidWittAuxiliaryPolynomial.artinGaloisDef_502 G.n core_arithmetic_le_lem_1142 (L ≃ₐ[ℚ] L) (ZMod ((P : ℕ) ^ sc.n)) (G.s : ZMod ((P : ℕ) ^ sc.n))
          (fun i => E' i o) (α, τ') = w.matrix_linear_exists_lem_470 P sc.n (τ' • G.matrix_linear_mem_of_mvpoly_poly_lem_134 α o)
        rw [IsValidWittAuxiliaryPolynomial.artin_galois_eq_lem_2270 core_arithmetic_le_lem_1142 _ _ α τ' h0, coeff_ne_zero_of_val_lem, h_finrank_le_hyp_158, artin_galois_eq_of_zmod_lem_20]
        have hs : (α : ℕ) - 1 + 1 = α := by omega
        simp only [Fin.val_mk, hs]

end AnalyticZeroFree.Field.CoreArithmeticNs3528.ArtinGaloisNs2808
