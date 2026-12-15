module
public import Proofs.ArtinGalois.LogCotangentCombinatoricsGraphNs148
public import Proofs.PolynomialRings.PolynomialRingsNs2204SumLeMvpoly
public import Proofs.PolynomialRings.PolynomialRingsNs2204ComplexAnalyticNs64

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs2204
open MvPolynomial

theorem val_le_lem_296 {E : Type} [Field E] (O : ValuationSubring E) (m : ℕ) :
    O.valuation (m : E) ≤ 1 :=
  (O.valuation_le_one_iff _).2 (natCast_mem O m)

theorem val_sum_le_lem_12 {E ι : Type} [Field E] [Fintype ι] (O : ValuationSubring E) {c h : ι → E}
    {γ : O.ValueGroup} (hc : ∀ i, c i ∈ O) (hh : ∀ i, O.valuation (h i) ≤ γ) :
    O.valuation (∑ i, c i * h i) ≤ γ :=
  O.valuation.map_sum_le fun i _ => by
    rw [map_mul]
    exact le_trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hc i))) (hh i)

theorem val_le_lem_228 {E : Type} [Field E] (O : ValuationSubring E) {c h : E} {γ : O.ValueGroup}
    (hc : c ∈ O) (hh : O.valuation h ≤ γ) : O.valuation (c * h) ≤ γ := by
  rw [map_mul]
  exact le_trans (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 hc)) hh

theorem val_eq_lem_284 {E : Type} [Field E] (O : ValuationSubring E) {p m : ℕ} (hp : p.Prime)
    (h_step_hyp_45388 : O.valuation (p : E) < 1) (hm : ¬ p ∣ m) : O.valuation (m : E) = 1 := by
  refine le_antisymm (val_le_lem_296 O m) (not_lt.1 fun hlt => ?_)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hm)))
  have hab' : (a : E) * (m : E) + (b : E) * (p : E) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → E) hab
  have hint : ∀ z : ℤ, O.valuation (z : E) ≤ 1 := fun z => (O.valuation_le_one_iff _).2 (intCast_mem O z)
  have : O.valuation (1 : E) < 1 := by
    rw [← hab']
    refine lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt ?_ ?_) <;> rw [map_mul]
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint a)) hlt
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint b)) h_step_hyp_45388
  simp at this

theorem artin_galois_eq_of_mvpoly_poly_lem_374 {E σ F : Type} [Field E] [Fintype σ] [CommRing F] [Algebra F E] (τ : E ≃ₐ[F] E)
    (q : MvPolynomial σ E) (hq : ∀ m, τ (q.coeff m) = q.coeff m) (x : σ → E) :
    eval (fun i => τ (x i)) q = τ (eval x q) := by
  simp only [MvPolynomial.eval_eq, map_sum, map_mul, map_prod, map_pow, hq]

structure ArtinGaloisNs70 (S : MatrixLinearNs708) (O : ValuationSubring S.E) extends ComplexAnalyticNs64 S O where
  n : ℕ
  f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E
  S₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)
  G₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E)
  n_ne_zero : n ≠ 0
  prop_fld_2340 : ∀ l, eval e (f l) = e l
  coeff_mem : ∀ l m, (f l).coeff m ∈ O
  le : S₀ ≤ G₀
  retract : ∀ p ∈ G₀, ∀ x, p.ConvexMeasureNs74 x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.CoreArithmeticNs62 S.E,
    p'.ConvexMeasureNs74 (fun l => eval x (f l)) ∧ p' - n • p ∈ S₀ ∧ ∀ s ∈ S₀, ∀ y, (p + s).ConvexMeasureNs74 y → y o = 1 →
      eval y (f o) ≠ 0 → p'.ConvexMeasureNs74 fun l => eval y (f l)

namespace ArtinGaloisNs70
variable {S : MatrixLinearNs708} {O : ValuationSubring S.E} (R : ArtinGaloisNs70 S O)

def mvpolyPolyIdealDef_66 (l : Fin (S.r + 1)) : Fin (S.r + 1) → S.E :=
  (val_sum_le_of_mvpoly_poly_lem O (R.f l) (R.coeff_mem l) R.e R.integral).choose

theorem schemes_curves_ne_zero_lem_24 (l i : Fin (S.r + 1)) : R.mvpolyPolyIdealDef_66 l i ∈ O :=
  (val_sum_le_of_mvpoly_poly_lem O (R.f l) (R.coeff_mem l) R.e R.integral).choose_spec.1 i

def matrix_linear_prop_of_mvpoly_poly_lem_16 (l i : Fin (S.r + 1)) : S.E := R.mvpolyPolyIdealDef_66 l i - R.e l * R.mvpolyPolyIdealDef_66 R.o i

theorem convex_measure_mem_lem_322 (l i : Fin (S.r + 1)) : R.matrix_linear_prop_of_mvpoly_poly_lem_16 l i ∈ O :=
  sub_mem (R.schemes_curves_ne_zero_lem_24 l i) (mul_mem (R.integral l) (R.schemes_curves_ne_zero_lem_24 R.o i))

def IsSuppAbsLePred (X : S.G.CoreArithmeticNs62 S.E) : S.G.CoreArithmeticNs62 S.E :=
  open Classical in
  if h : ∃ Y : S.G.CoreArithmeticNs62 S.E, Y.ConvexMeasureNs74 fun l => eval (R.combinatorics_graph_eq_of_finrank_lem X) (R.f l) then h.choose else 0

def abelian_heights_eq_lem_3072 (X : S.G.CoreArithmeticNs62 S.E) : O.ValueGroup := R.size (R.IsSuppAbsLePred X)

theorem approx {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (l : Fin (S.r + 1)) :
    O.valuation (eval (R.combinatorics_graph_eq_of_finrank_lem X) (R.f l) - R.e l - ∑ i, R.mvpolyPolyIdealDef_66 l i * (R.combinatorics_graph_eq_of_finrank_lem X i - R.e i)) ≤
      R.size X * R.size X := by
  have h := (val_sum_le_of_mvpoly_poly_lem O (R.f l) (R.coeff_mem l) R.e R.integral).choose_spec.2 (R.size X)
    (R.combinatorics_graph_eq_of_finrank_lem X - R.e) hX.polynomial_rings_lt_lem_192.le ((R.val_iff_lem_58 _ _).1 le_rfl)
  simpa [mvpolyPolyIdealDef_66, R.prop_fld_2340] using h

theorem val_le_lem_176 {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (l : Fin (S.r + 1)) :
    O.valuation (eval (R.combinatorics_graph_eq_of_finrank_lem X) (R.f l) - R.e l) ≤ R.size X := by
  have h1 := le_trans (R.approx hX l) (mul_le_of_le_one_left' hX.polynomial_rings_lt_lem_192.le)
  have h2 := val_sum_le_lem_12 O (R.schemes_curves_ne_zero_lem_24 l) ((R.val_iff_lem_58 X _).1 le_rfl)
  simpa using O.valuation.map_add_le h1 h2

theorem val_le_lem_278 {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) :
    O.valuation (eval (R.combinatorics_graph_eq_of_finrank_lem X) (R.f R.o) - 1) ≤ R.size X := by
  simpa [R.mvpolyPolyCardDef_18.2.1] using R.val_le_lem_176 hX R.o

theorem val_eq_lem_342 {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) :
    O.valuation (eval (R.combinatorics_graph_eq_of_finrank_lem X) (R.f R.o)) = 1 := by
  have h := lt_of_le_of_lt (R.val_le_lem_278 hX) hX.polynomial_rings_lt_lem_192
  rw [← map_one O.valuation] at h ⊢
  exact Valuation.map_eq_of_sub_lt _ h

theorem artin_galois_ne_zero_lem_814 {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) : eval (R.combinatorics_graph_eq_of_finrank_lem X) (R.f R.o) ≠ 0 := by
  intro h
  have := R.val_eq_lem_342 hX
  rw [h, map_zero] at this
  exact zero_ne_one this

theorem artin_galois_exists_lem_658 {X Y : S.G.CoreArithmeticNs62 S.E} (hY : Y.ConvexMeasureNs74 fun l => eval (R.combinatorics_graph_eq_of_finrank_lem X) (R.f l)) : R.IsSuppAbsLePred X = Y := by
  have h : ∃ Y : S.G.CoreArithmeticNs62 S.E, Y.ConvexMeasureNs74 fun l => eval (R.combinatorics_graph_eq_of_finrank_lem X) (R.f l) := ⟨Y, hY⟩
  rw [IsSuppAbsLePred, dif_pos h]
  exact PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext h.choose_spec hY

theorem artin_galois_mem_lem_738 {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (hG : X ∈ R.G₀) :
    (R.IsSuppAbsLePred X).ConvexMeasureNs74 (fun l => eval (R.combinatorics_graph_eq_of_finrank_lem X) (R.f l)) ∧ R.IsSuppAbsLePred X - R.n • X ∈ R.S₀ := by
  obtain ⟨p', hp', hsub, -⟩ := R.retract X hG _ hX.convex_measure_prop_lem_1812.1 hX.convex_measure_prop_lem_1812.2 (R.artin_galois_ne_zero_lem_814 hX)
  rw [R.artin_galois_exists_lem_658 hp']
  exact ⟨hp', hsub⟩

theorem abs_eq_lem_1142 {X X' : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (hG : X ∈ R.G₀) (hX' : R.ConvexMeasurePermNs X')
    (hs : X' - X ∈ R.S₀) : R.IsSuppAbsLePred X' = R.IsSuppAbsLePred X := by
  obtain ⟨p', hp', -, hinv⟩ := R.retract X hG _ hX.convex_measure_prop_lem_1812.1 hX.convex_measure_prop_lem_1812.2 (R.artin_galois_ne_zero_lem_814 hX)
  have h := hinv (X' - X) hs (R.combinatorics_graph_eq_of_finrank_lem X') (by simpa using hX'.convex_measure_prop_lem_1812.1) hX'.convex_measure_prop_lem_1812.2 (R.artin_galois_ne_zero_lem_814 hX')
  rw [R.artin_galois_exists_lem_658 hp', R.artin_galois_exists_lem_658 h]

theorem artin_galois_eq_lem_710 {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (hG : X ∈ R.G₀) :
    (R.IsSuppAbsLePred X).ConvexMeasureNs74 (R.combinatorics_graph_eq_of_finrank_lem (R.IsSuppAbsLePred X)) ∧ R.combinatorics_graph_eq_of_finrank_lem (R.IsSuppAbsLePred X) R.o = 1 ∧
      R.combinatorics_graph_eq_of_finrank_lem (R.IsSuppAbsLePred X) = fun l => (eval (R.combinatorics_graph_eq_of_finrank_lem X) (R.f R.o))⁻¹ * eval (R.combinatorics_graph_eq_of_finrank_lem X) (R.f l) := by
  have coeff_ne_zero_of_val_lem := R.artin_galois_ne_zero_lem_814 hX
  have hh := (R.artin_galois_mem_lem_738 hX hG).1.smul (inv_ne_zero coeff_ne_zero_of_val_lem)
  have ho : ((eval (R.combinatorics_graph_eq_of_finrank_lem X) (R.f R.o))⁻¹ • fun l => eval (R.combinatorics_graph_eq_of_finrank_lem X) (R.f l)) R.o = 1 := by
    simp [coeff_ne_zero_of_val_lem]
  have hc := R.polynomial_rings_exists_lem_54 hh ho
  refine ⟨hc ▸ hh, hc ▸ ho, ?_⟩
  rw [hc]
  rfl

theorem val_sum_le_lem {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (hG : X ∈ R.G₀) (l : Fin (S.r + 1)) :
    O.valuation (R.combinatorics_graph_eq_of_finrank_lem (R.IsSuppAbsLePred X) l - R.e l - ∑ i, R.matrix_linear_prop_of_mvpoly_poly_lem_16 l i * (R.combinatorics_graph_eq_of_finrank_lem X i - R.e i)) ≤
      R.size X * R.size X := by
  have coeff_ne_zero_of_val_lem := R.artin_galois_ne_zero_lem_814 hX
  have hvo := R.val_eq_lem_342 hX
  set γ := R.size X
  set polynomial_rings_eq_lem_4466 := eval (R.combinatorics_graph_eq_of_finrank_lem X) (R.f R.o)
  set CoreArithmeticNs2402 := eval (R.combinatorics_graph_eq_of_finrank_lem X) (R.f l)
  set al := ∑ i, R.mvpolyPolyIdealDef_66 l i * (R.combinatorics_graph_eq_of_finrank_lem X i - R.e i)
  set combinatoricsGraphDef_350 := ∑ i, R.mvpolyPolyIdealDef_66 R.o i * (R.combinatorics_graph_eq_of_finrank_lem X i - R.e i)
  have hγ : γ ≤ 1 := hX.polynomial_rings_lt_lem_192.le
  have h_le_hyp_1282 : γ * γ ≤ γ := mul_le_of_le_one_left' hγ
  have h_sum_eq_hyp_28 : O.valuation (CoreArithmeticNs2402 - R.e l - al) ≤ γ * γ := R.approx hX l
  have hro : O.valuation (polynomial_rings_eq_lem_4466 - 1 - combinatoricsGraphDef_350) ≤ γ * γ := by simpa [R.mvpolyPolyCardDef_18.2.1] using R.approx hX R.o
  have matrix_linear_ne_zero_lem_686 : O.valuation al ≤ γ := val_sum_le_lem_12 O (R.schemes_curves_ne_zero_lem_24 l) ((R.val_iff_lem_58 X _).1 le_rfl)
  have hao : O.valuation combinatoricsGraphDef_350 ≤ γ := val_sum_le_lem_12 O (R.schemes_curves_ne_zero_lem_24 R.o) ((R.val_iff_lem_58 X _).1 le_rfl)
  have h_val_hyp_32 : O.valuation (polynomial_rings_eq_lem_4466 - 1) ≤ γ := R.val_le_lem_278 hX
  have hsum : ∑ i, R.matrix_linear_prop_of_mvpoly_poly_lem_16 l i * (R.combinatorics_graph_eq_of_finrank_lem X i - R.e i) = al - R.e l * combinatoricsGraphDef_350 := by
    show ∑ i, (R.mvpolyPolyIdealDef_66 l i - R.e l * R.mvpolyPolyIdealDef_66 R.o i) * (R.combinatorics_graph_eq_of_finrank_lem X i - R.e i) =
      ∑ i, R.mvpolyPolyIdealDef_66 l i * (R.combinatorics_graph_eq_of_finrank_lem X i - R.e i) - R.e l * ∑ i, R.mvpolyPolyIdealDef_66 R.o i * (R.combinatorics_graph_eq_of_finrank_lem X i - R.e i)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key : R.combinatorics_graph_eq_of_finrank_lem (R.IsSuppAbsLePred X) l - R.e l - ∑ i, R.matrix_linear_prop_of_mvpoly_poly_lem_16 l i * (R.combinatorics_graph_eq_of_finrank_lem X i - R.e i) =
      polynomial_rings_eq_lem_4466⁻¹ * ((CoreArithmeticNs2402 - R.e l - al) - R.e l * (polynomial_rings_eq_lem_4466 - 1 - combinatoricsGraphDef_350) - (al - R.e l * combinatoricsGraphDef_350) * (polynomial_rings_eq_lem_4466 - 1)) := by
    rw [hsum, (R.artin_galois_eq_lem_710 hX hG).2.2]
    have hinv : polynomial_rings_eq_lem_4466⁻¹ * polynomial_rings_eq_lem_4466 = 1 := inv_mul_cancel₀ coeff_ne_zero_of_val_lem
    dsimp only
    linear_combination (R.e l + al - R.e l * combinatoricsGraphDef_350) * hinv
  rw [key, map_mul, map_inv₀, hvo, inv_one, one_mul]
  refine O.valuation.map_sub_le (O.valuation.map_sub_le h_sum_eq_hyp_28 (val_le_lem_228 O (R.integral l) hro)) ?_
  rw [map_mul]
  exact mul_le_mul' (O.valuation.map_sub_le matrix_linear_ne_zero_lem_686 (val_le_lem_228 O (R.integral l) hao)) h_val_hyp_32

theorem artin_galois_le_lem_1478 {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (hG : X ∈ R.G₀) :
    R.ConvexMeasurePermNs (R.IsSuppAbsLePred X) ∧ R.size (R.IsSuppAbsLePred X) ≤ R.size X := by
  have hle : ∀ l, O.valuation (R.combinatorics_graph_eq_of_finrank_lem (R.IsSuppAbsLePred X) l - R.e l) ≤ R.size X := fun l => by
    have h1 := le_trans (R.val_sum_le_lem hX hG l) (mul_le_of_le_one_left' hX.polynomial_rings_lt_lem_192.le)
    have h2 := val_sum_le_lem_12 O (R.convex_measure_mem_lem_322 l) ((R.val_iff_lem_58 X _).1 le_rfl)
    simpa using O.valuation.map_add_le h1 h2
  have hc := R.artin_galois_eq_lem_710 hX hG
  exact ⟨⟨_, hc.1, hc.2.1, fun l => lt_of_le_of_lt (hle l) hX.polynomial_rings_lt_lem_192⟩, (R.val_iff_lem_58 _ _).2 hle⟩

theorem artin_galois_mem_lem_770 {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (hG : X ∈ R.G₀) : R.IsSuppAbsLePred X ∈ R.G₀ := by
  have h := R.le (R.artin_galois_mem_lem_738 hX hG).2
  simpa using R.G₀.add_mem h (R.G₀.nsmul_mem hG R.n)

theorem matrix_linear_eq_zero_lem_250 : R.IsSuppAbsLePred 0 = 0 := by
  apply R.artin_galois_exists_lem_658
  rw [ComplexAnalyticNs64.polynomial_rings_eq_zero_lem_320]
  simpa [R.prop_fld_2340] using R.val_fld_4182

theorem artin_galois_eq_zero_lem_394 : R.abelian_heights_eq_lem_3072 0 = 0 := by
  rw [abelian_heights_eq_lem_3072, matrix_linear_eq_zero_lem_250, ComplexAnalyticNs64.polynomial_rings_eq_zero_lem_6]

theorem polynomial_rings_le_lem_502 {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (hG : X ∈ R.G₀) : R.abelian_heights_eq_lem_3072 X ≤ R.size X :=
  (R.artin_galois_le_lem_1478 hX hG).2

theorem artin_galois_eq_lem_2362 (τ : S.E ≃ₐ[S.k] S.E) {Y : S.G.CoreArithmeticNs62 S.E} {y} (hY : Y.ConvexMeasureNs74 y) (hy : y R.o = 1) :
    R.combinatorics_graph_eq_of_finrank_lem (S.arithmeticAction τ Y) = fun l => τ (y l) :=
  R.polynomial_rings_exists_lem_54 (S.G.polynomial_rings_eq_lem_3870 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hY) (by simp [hy])

theorem artin_galois_eq_of_coeff_lem_20 (τ : S.E ≃ₐ[S.k] S.E) (hτ : ∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) {X : S.G.CoreArithmeticNs62 S.E}
    (hX : R.ConvexMeasurePermNs X) (hG : X ∈ R.G₀) (hs : S.arithmeticAction τ X - X ∈ R.S₀) : S.arithmeticAction τ (R.IsSuppAbsLePred X) = R.IsSuppAbsLePred X := by
  obtain ⟨p', hp', -, hinv⟩ := R.retract X hG _ hX.convex_measure_prop_lem_1812.1 hX.convex_measure_prop_lem_1812.2 (R.artin_galois_ne_zero_lem_814 hX)
  have h_le_hyp_8702 : (S.arithmeticAction τ X).ConvexMeasureNs74 fun l => τ (R.combinatorics_graph_eq_of_finrank_lem X l) :=
    S.G.polynomial_rings_eq_lem_3870 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hX.convex_measure_prop_lem_1812.1
  have h_step_hyp_56442 : (X + (S.arithmeticAction τ X - X)).ConvexMeasureNs74 fun l => τ (R.combinatorics_graph_eq_of_finrank_lem X l) := by
    simpa using h_le_hyp_8702
  have ho : (fun l => τ (R.combinatorics_graph_eq_of_finrank_lem X l)) R.o = 1 := by simp [hX.convex_measure_prop_lem_1812.2]
  have hfo : eval (fun l => τ (R.combinatorics_graph_eq_of_finrank_lem X l)) (R.f R.o) ≠ 0 := by
    rw [artin_galois_eq_of_mvpoly_poly_lem_374 τ _ (hτ R.o)]
    exact (map_ne_zero τ).2 (R.artin_galois_ne_zero_lem_814 hX)
  have h := hinv _ hs _ h_step_hyp_56442 ho hfo
  simp only [artin_galois_eq_of_mvpoly_poly_lem_374 τ _ (hτ _)] at h
  rw [R.artin_galois_exists_lem_658 hp']
  exact PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ext (S.G.polynomial_rings_eq_lem_3870 S.homogeneous (τ : S.E →ₐ[S.k] S.E) hp') h

theorem convex_measure_exists_lem_512 (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (hG : X ∈ R.G₀) (hs : ∀ τ ∈ I, S.arithmeticAction τ X - X ∈ R.S₀) :
    ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = R.abelian_heights_eq_lem_3072 X := by
  obtain ⟨l, hl⟩ := R.val_exists_lem_82 (R.IsSuppAbsLePred X)
  have hc := R.artin_galois_eq_lem_710 hX hG
  refine ⟨R.combinatorics_graph_eq_of_finrank_lem (R.IsSuppAbsLePred X) l - R.e l, fun τ hτ => ?_, hl.symm⟩
  have h := R.artin_galois_eq_lem_2362 τ hc.1 hc.2.1
  rw [R.artin_galois_eq_of_coeff_lem_20 τ (hI τ hτ).1 hX hG (hs τ hτ)] at h
  rw [map_sub, (hI τ hτ).2 l, ← congrFun h l]

theorem matrix_linear_eq_lem_5508 {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (hG : X ∈ R.G₀) :
    R.IsSuppAbsLePred (R.n • X) = R.IsSuppAbsLePred (R.IsSuppAbsLePred X) := by
  refine R.abs_eq_lem_1142 (R.artin_galois_le_lem_1478 hX hG).1 (R.artin_galois_mem_lem_770 hX hG) (ComplexAnalyticNs64.ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_4 _ hX R.n).1 ?_
  rw [← neg_sub]
  exact R.S₀.neg_mem (R.artin_galois_mem_lem_738 hX hG).2

theorem artin_galois_ne_zero_lem_864 {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (hG : X ∈ R.G₀) : R.abelian_heights_eq_lem_3072 (R.n • X) ≤ R.abelian_heights_eq_lem_3072 X := by
  rw [abelian_heights_eq_lem_3072, abelian_heights_eq_lem_3072, R.matrix_linear_eq_lem_5508 hX hG]
  exact (R.artin_galois_le_lem_1478 (R.artin_galois_le_lem_1478 hX hG).1 (R.artin_galois_mem_lem_770 hX hG)).2

theorem artin_galois_eq_lem_9226 {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (hG : X ∈ R.G₀) {j : ℕ} (hj : j ≠ 0)
    (hper : (R.n ^ j) • X = X) : R.abelian_heights_eq_lem_3072 (R.n • X) = R.abelian_heights_eq_lem_3072 X := by
  have hk : ∀ k (Y : S.G.CoreArithmeticNs62 S.E), R.ConvexMeasurePermNs Y → Y ∈ R.G₀ → R.abelian_heights_eq_lem_3072 ((R.n ^ k) • Y) ≤ R.abelian_heights_eq_lem_3072 Y := by
    intro k
    induction k with
    | zero => intro Y _ _; simp
    | succ k ih =>
      intro Y hY h_step_hyp_59642
      rw [pow_succ, ← smul_smul]
      exact le_trans (ih _ (ComplexAnalyticNs64.ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_4 _ hY R.n).1 (R.G₀.nsmul_mem h_step_hyp_59642 _)) (R.artin_galois_ne_zero_lem_864 hY h_step_hyp_59642)
  refine le_antisymm (R.artin_galois_ne_zero_lem_864 hX hG) ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have h := hk i _ (ComplexAnalyticNs64.ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_4 _ hX R.n).1 (R.G₀.nsmul_mem hG _)
  rwa [smul_smul, ← pow_succ, hper] at h

theorem artin_galois_eq_lem_5326 {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (hG : X ∈ R.G₀) (p : ℕ) :
    R.IsSuppAbsLePred (R.n • p • X) = R.IsSuppAbsLePred (p • R.IsSuppAbsLePred X) := by
  refine R.abs_eq_lem_1142 (ComplexAnalyticNs64.ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_4 _ (R.artin_galois_le_lem_1478 hX hG).1 p).1 (R.G₀.nsmul_mem (R.artin_galois_mem_lem_770 hX hG) _)
    (ComplexAnalyticNs64.ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_4 _ (ComplexAnalyticNs64.ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_4 _ hX p).1 R.n).1 ?_
  rw [smul_comm, ← nsmul_sub, ← neg_sub]
  exact R.S₀.nsmul_mem (R.S₀.neg_mem (R.artin_galois_mem_lem_738 hX hG).2) _

theorem val_le_lem_188 {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (hG : X ∈ R.G₀) (p : ℕ) :
    R.abelian_heights_eq_lem_3072 (R.n • p • X) ≤ max (O.valuation (p : S.E)) (R.abelian_heights_eq_lem_3072 X) * R.abelian_heights_eq_lem_3072 X := by
  have hQ := (R.artin_galois_le_lem_1478 hX hG).1
  rw [abelian_heights_eq_lem_3072, R.artin_galois_eq_lem_5326 hX hG p]
  exact le_trans (R.artin_galois_le_lem_1478 (ComplexAnalyticNs64.ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_4 _ hQ p).1 (R.G₀.nsmul_mem (R.artin_galois_mem_lem_770 hX hG) _)).2 (ComplexAnalyticNs64.ConvexMeasurePermNs.val_le_lem_212 _ hQ p)

theorem val_le_lem_126 {X : S.G.CoreArithmeticNs62 S.E} (hX : R.ConvexMeasurePermNs X) (hG : X ∈ R.G₀) (p : ℕ)
    (hn : R.abelian_heights_eq_lem_3072 (R.n • X) = R.abelian_heights_eq_lem_3072 X) (hp : R.abelian_heights_eq_lem_3072 X < O.valuation (p : S.E)) :
    O.valuation (p : S.E) * R.abelian_heights_eq_lem_3072 X ≤ R.abelian_heights_eq_lem_3072 (R.n • p • X) := by
  set γ := R.abelian_heights_eq_lem_3072 X with h_step_hyp_14522
  rcases eq_or_ne γ 0 with h0 | h0
  · rw [h0, mul_zero]; exact zero_le'
  set Q := R.IsSuppAbsLePred X
  have hQ := (R.artin_galois_le_lem_1478 hX hG).1
  have h_le_hyp_2732 := R.artin_galois_mem_lem_770 hX hG
  have hpQ := (ComplexAnalyticNs64.ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_4 _ hQ p).1
  have h_eq_hyp_686 := R.G₀.nsmul_mem h_le_hyp_2732 p
  have h_coeff_hyp_50 : γ ≤ 1 := hQ.polynomial_rings_lt_lem_192.le
  have log_height_finrank_log_le_lem_8 : R.size (p • Q) ≤ γ := le_trans (ComplexAnalyticNs64.ConvexMeasurePermNs.val_le_lem_212 _ hQ p)
    (mul_le_of_le_one_left' (max_le (val_le_lem_296 O p) h_coeff_hyp_50))
  have h_ne_zero_hyp_1134 : R.size (R.IsSuppAbsLePred Q) = γ := by rw [← hn, abelian_heights_eq_lem_3072, R.matrix_linear_eq_lem_5508 hX hG]
  obtain ⟨l, hl⟩ := R.val_exists_lem_82 (R.IsSuppAbsLePred Q)
  have h1 := (ComplexAnalyticNs64.ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_4 _ hQ p).2
  have h2 := le_trans (R.val_sum_le_lem hpQ h_eq_hyp_686 l) (mul_le_mul' log_height_finrank_log_le_lem_8 log_height_finrank_log_le_lem_8)
  have h3 := R.val_sum_le_lem hQ h_le_hyp_2732 l
  have hmid : O.valuation (∑ i, R.matrix_linear_prop_of_mvpoly_poly_lem_16 l i * (R.combinatorics_graph_eq_of_finrank_lem (p • Q) i - R.e i - p * (R.combinatorics_graph_eq_of_finrank_lem Q i - R.e i))) ≤ γ * γ :=
    val_sum_le_lem_12 O (R.convex_measure_mem_lem_322 l) h1
  have coreArithmeticDef_2274 : R.combinatorics_graph_eq_of_finrank_lem (R.IsSuppAbsLePred (p • Q)) l - R.e l - p * (R.combinatorics_graph_eq_of_finrank_lem (R.IsSuppAbsLePred Q) l - R.e l) =
      (R.combinatorics_graph_eq_of_finrank_lem (R.IsSuppAbsLePred (p • Q)) l - R.e l - ∑ i, R.matrix_linear_prop_of_mvpoly_poly_lem_16 l i * (R.combinatorics_graph_eq_of_finrank_lem (p • Q) i - R.e i)) +
      ∑ i, R.matrix_linear_prop_of_mvpoly_poly_lem_16 l i * (R.combinatorics_graph_eq_of_finrank_lem (p • Q) i - R.e i - p * (R.combinatorics_graph_eq_of_finrank_lem Q i - R.e i)) -
      p * (R.combinatorics_graph_eq_of_finrank_lem (R.IsSuppAbsLePred Q) l - R.e l - ∑ i, R.matrix_linear_prop_of_mvpoly_poly_lem_16 l i * (R.combinatorics_graph_eq_of_finrank_lem Q i - R.e i)) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  have h_step_hyp_47216 : O.valuation (R.combinatorics_graph_eq_of_finrank_lem (R.IsSuppAbsLePred (p • Q)) l - R.e l - p * (R.combinatorics_graph_eq_of_finrank_lem (R.IsSuppAbsLePred Q) l - R.e l)) ≤ γ * γ := by
    rw [coreArithmeticDef_2274]
    exact O.valuation.map_sub_le (O.valuation.map_add_le h2 hmid)
      (val_le_lem_228 O (natCast_mem O p) h3)
  have h_eq_hyp_6070 : O.valuation ((p : S.E) * (R.combinatorics_graph_eq_of_finrank_lem (R.IsSuppAbsLePred Q) l - R.e l)) = O.valuation (p : S.E) * γ := by
    rw [map_mul, ← hl, h_ne_zero_hyp_1134]
  have hlt : γ * γ < O.valuation (p : S.E) * γ := mul_lt_mul_of_pos_right hp (zero_lt_iff.2 h0)
  have heq := Valuation.map_eq_of_sub_lt _ (lt_of_le_of_lt h_step_hyp_47216 (h_eq_hyp_6070 ▸ hlt))
  rw [abelian_heights_eq_lem_3072, R.artin_galois_eq_lem_5326 hX hG p, ← h_eq_hyp_6070, ← heq]
  exact Finset.le_sup' (fun l => O.valuation (R.combinatorics_graph_eq_of_finrank_lem (R.IsSuppAbsLePred (p • Q)) l - R.e l)) (Finset.mem_univ l)

end ArtinGaloisNs70

theorem card_eq_zero_lem {Γ : Type} [LinearOrder Γ] [Zero Γ] (V : ℕ → Γ) (A : Set Γ) (hA : A.Finite)
    (hmem : ∀ i, V i ≠ 0 → V i ∈ A) (h_exists_hyp_268 : ∀ i, V i ≠ 0 → V (i + 1) < V i)
    (hz : ∀ i, V i = 0 → V (i + 1) = 0) : V hA.toFinset.card = 0 := by
  classical
  by_contra hK
  set K := hA.toFinset.card
  have coeff_ne_zero_of_val_lem : ∀ i ≤ K, V i ≠ 0 := by
    intro i hi h0
    apply hK
    have h : ∀ k, V (i + k) = 0 := fun k => by
      induction k with
      | zero => exact h0
      | succ k ih => exact hz _ ih
    simpa [Nat.add_sub_cancel' hi] using h (K - i)
  have hanti : ∀ i j, i < j → j ≤ K → V j < V i := by
    intro i j hij hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | h
      · exact lt_trans (h_exists_hyp_268 j (coeff_ne_zero_of_val_lem j (by omega))) (ih h (by omega))
      · subst h; exact h_exists_hyp_268 i (coeff_ne_zero_of_val_lem i (by omega))
  have hinj : Set.InjOn V (Finset.range (K + 1) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hij'
    rcases lt_or_gt_of_ne hij' with h | h
    · exact (hanti i j h (by omega)).ne hij.symm
    · exact (hanti j i h (by omega)).ne hij
  have hcard := Finset.card_le_card_of_injOn V (s := Finset.range (K + 1)) (t := hA.toFinset)
    (by intro i hi; exact hA.mem_toFinset.2 (hmem i (coeff_ne_zero_of_val_lem i (by simp at hi; omega)))) hinj
  simp only [Finset.card_range] at hcard
  omega

theorem ArtinGaloisNs70.witt_subspace_exists_lem_6 {S : MatrixLinearNs708} {O : ValuationSubring S.E} (R : ArtinGaloisNs70 S O)
    (hunit : O.valuation (R.n : S.E) = 1) (p : ℕ) (hp : p.Prime) (h_step_hyp_45388 : O.valuation (p : S.E) < 1)
    (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (h_lt_hyp_1852 : IsArtinGaloisPropPred74 O p I) : ∃ K : ℕ, ∀ (w : S.G.CoreArithmeticNs62 S.E) (a : ℕ), w ∈ R.G₀ → R.ConvexMeasurePermNs w → p ^ a • w = 0 →
      (∀ τ ∈ I, S.arithmeticAction τ w - w ∈ R.S₀) → (R.n * p ^ K) • w ∈ R.S₀ := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  refine ⟨h_lt_hyp_1852.toFinset.card, ?_⟩
  intro w a hG hw hpa hτ
  have hpn : ¬ p ∣ R.n := by
    rintro ⟨t, ht⟩
    have h : O.valuation (R.n : S.E) < 1 := by
      rw [ht, Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (val_le_lem_296 O t)) h_step_hyp_45388
    rw [hunit] at h
    exact lt_irrefl _ h
  set X : ℕ → S.G.CoreArithmeticNs62 S.E := fun i => p ^ i • w with h_step_hyp_53260
  have h_eq_hyp_1560 : ∀ i, X i ∈ R.G₀ := fun i => R.G₀.nsmul_mem hG _
  have hXs : ∀ i, R.ConvexMeasurePermNs (X i) := fun i => (ComplexAnalyticNs64.ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_4 _ hw _).1
  have h_step_hyp_34398 : ∀ i, X (i + 1) = p • X i := fun i => by
    simp only [h_step_hyp_53260, pow_succ, smul_smul, mul_comm]
  have h_step_hyp_2660 : ∀ i, ∀ τ ∈ I, S.arithmeticAction τ (X i) - X i ∈ R.S₀ := fun i τ h_step_hyp_33114 => by
    simp only [h_step_hyp_53260, map_nsmul, ← nsmul_sub]
    exact R.S₀.nsmul_mem (hτ τ h_step_hyp_33114) _
  obtain ⟨t, ht⟩ : p ^ a ∣ R.n ^ (p ^ a).totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ R.n_ne_zero))).1
      (Nat.ModEq.pow_totient (Nat.Coprime.pow_right a
        (Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hpn)))).symm
  have hj : (p ^ a).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos a)).ne'
  have hper : ∀ i, (R.n ^ (p ^ a).totient) • X i = X i := fun i => by
    have h1 : R.n ^ (p ^ a).totient = p ^ a * t + 1 := by
      have := Nat.one_le_iff_ne_zero.2 (pow_ne_zero (p ^ a).totient R.n_ne_zero)
      omega
    rw [h1, add_nsmul, one_nsmul, mul_comm, ← smul_smul, h_step_hyp_53260]
    simp only [smul_comm (p ^ a) (p ^ i) w, hpa, smul_zero, zero_add]
  set V : ℕ → O.ValueGroup := fun i => R.abelian_heights_eq_lem_3072 (X i) with h_step_hyp_56340
  have hn : ∀ i, R.abelian_heights_eq_lem_3072 (R.n • X i) = R.abelian_heights_eq_lem_3072 (X i) := fun i => R.artin_galois_eq_lem_9226 (hXs i) (h_eq_hyp_1560 i) hj (hper i)
  have core_arithmetic_exists_lem_630 : ∀ i, V (i + 1) ≤ max (O.valuation (p : S.E)) (V i) * V i := fun i => by
    have h := R.val_le_lem_188 (hXs i) (h_eq_hyp_1560 i) p
    rw [← h_step_hyp_34398, hn (i + 1)] at h
    exact h
  have h_lt_hyp_516 : ∀ i, V i < 1 := fun i => lt_of_le_of_lt (R.polynomial_rings_le_lem_502 (hXs i) (h_eq_hyp_1560 i)) (hXs i).polynomial_rings_lt_lem_192
  have h_exists_hyp_268 : ∀ i, V i ≠ 0 → V (i + 1) < V i := fun i h0 =>
    lt_of_le_of_lt (core_arithmetic_exists_lem_630 i) (by
      simpa using mul_lt_mul_of_pos_right (max_lt h_step_hyp_45388 (h_lt_hyp_516 i)) (zero_lt_iff.2 h0))
  have hz : ∀ i, V i = 0 → V (i + 1) = 0 := fun i h0 =>
    le_antisymm (by simpa [h0] using core_arithmetic_exists_lem_630 i) zero_le'
  have IsTensorLiouvillePropPred10 : ∀ i, a ≤ i → V i = 0 := fun i hi => by
    have h_step_hyp_61424 : X i = 0 := by
      simp only [h_step_hyp_53260]
      rw [show p ^ i = p ^ (i - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel hi], ← smul_smul, hpa,
        smul_zero]
    simp only [h_step_hyp_56340, h_step_hyp_61424, R.artin_galois_eq_zero_lem_394]
  have h_val_hyp_56 : O.valuation (p : S.E) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hp.ne_zero
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i, V i ≠ 0 → O.valuation (p : S.E) ≤ V i := by
    intro i h0
    by_contra hcon
    push_neg at hcon
    have key : ∀ k, V (i + k) ≠ 0 ∧ V (i + k) < O.valuation (p : S.E) := by
      intro k
      induction k with
      | zero => exact ⟨h0, hcon⟩
      | succ k ih =>
        have hl := R.val_le_lem_126 (hXs (i + k)) (h_eq_hyp_1560 (i + k)) p (hn (i + k)) ih.2
        rw [← h_step_hyp_34398, hn (i + k + 1)] at hl
        refine ⟨fun h_step_hyp_21172 => ?_, lt_trans (h_exists_hyp_268 _ ih.1) ih.2⟩
        have : O.valuation (p : S.E) * V (i + k) = 0 := le_antisymm (h_step_hyp_21172 ▸ hl) zero_le'
        rcases mul_eq_zero.1 this with h | h
        · exact h_val_hyp_56 h
        · exact ih.1 h
    exact (key a).1 (IsTensorLiouvillePropPred10 (i + a) (by omega))
  have hmem : ∀ i, V i ≠ 0 → V i ∈ {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧
      ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ} := fun i h0 =>
    ⟨polynomial_rings_le_of_mvpoly_poly_lem_152 i h0, (h_lt_hyp_516 i).le, R.convex_measure_exists_lem_512 I hI (hXs i) (h_eq_hyp_1560 i) (h_step_hyp_2660 i)⟩
  have hK := card_eq_zero_lem V _ h_lt_hyp_1852 hmem h_exists_hyp_268 hz
  set K := h_lt_hyp_1852.toFinset.card
  have hps := R.artin_galois_le_lem_1478 (hXs K) (h_eq_hyp_1560 K)
  have h0 : R.IsSuppAbsLePred (X K) = 0 := ComplexAnalyticNs64.ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_234 _ hps.1 hK
  have h := (R.artin_galois_mem_lem_738 (hXs K) (h_eq_hyp_1560 K)).2
  rw [h0, zero_sub, neg_mem_iff] at h
  rw [← smul_smul]
  exact h

end PolynomialRingsNs2204

open PolynomialRingsNs2204 in
theorem convex_measure_eq_lem_6388 : PolynomialRingsNs2204 := by
  intro hComp h_step_hyp_57946 h_step_hyp_48472 h_step_hyp_24732 h_step_hyp_52250 S K _ _ _ _ P hP
  classical
  obtain ⟨S₀, h_eq_hyp_2056⟩ := hComp S (S.artinGaloisDef_1462 P) (h_step_hyp_57946 S K P hP).1
  obtain ⟨G₀, hG₀⟩ := hComp S ⊤ fun _ _ => trivial
  obtain ⟨o, e, he, h_ne_zero_hyp_652⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_exists_lem_808 S.homogeneous (0 : S.G.CoreArithmeticNs62 S.E)
  obtain ⟨n, f, hn, hfe, hf⟩ := h_step_hyp_48472 S K P hP S₀ G₀ h_eq_hyp_2056 hG₀ o e he h_ne_zero_hyp_652
  let B : Finset S.E := (Finset.univ.biUnion fun l => (f l).support.image (f l).coeff) ∪ Finset.univ.image e
  refine ⟨IntermediateField.adjoin S.k (B : Set S.E), insert ((n : S.E)⁻¹) B, ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  intro O h_step_hyp_58940 hT p hp h_step_hyp_45388 I hI h_lt_hyp_1852
  have hB : ∀ b ∈ B, b ∈ O := fun b hb => hT b (Finset.mem_insert_of_mem hb)
  have h_mem_hyp_2528 : ∀ l, e l ∈ O := fun l =>
    hB _ (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)))
  have hcoeff : ∀ l m, (f l).coeff m ∈ O := by
    intro l m
    by_cases hm : m ∈ (f l).support
    · exact hB _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      exact zero_mem O
  haveI := hG₀.2.1
  haveI := h_eq_hyp_2056.2.1
  set h_le_hyp_672 := (G₀.addSubgroupOf ⊤).index
  set n₀ := (S₀.addSubgroupOf (S.artinGaloisDef_1462 P)).index
  have h_ne_zero_hyp_784 : h_le_hyp_672 ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have hn₀ : n₀ ≠ 0 := AddSubgroup.FiniteIndex.index_ne_zero
  have h_measurable_hyp_90 : ∀ x, h_le_hyp_672 • x ∈ G₀ := fun x => by
    have h := AddSubgroup.nsmul_index_mem (G₀.addSubgroupOf ⊤) ⟨x, trivial⟩
    rwa [AddSubgroup.mem_addSubgroupOf] at h
  have h_step_hyp_57186 : ∀ x ∈ S.artinGaloisDef_1462 P, n₀ • x ∈ S₀ := fun x hx => by
    have h := AddSubgroup.nsmul_index_mem (S₀.addSubgroupOf (S.artinGaloisDef_1462 P)) ⟨x, hx⟩
    rwa [AddSubgroup.mem_addSubgroupOf] at h
  have hle : S₀ ≤ G₀ := fun s hs => by
    obtain ⟨s', -, rfl⟩ := h_eq_hyp_2056.2.2.1 h_le_hyp_672 h_ne_zero_hyp_784 s hs
    exact h_measurable_hyp_90 s'
  have hunit : O.valuation (n : S.E) = 1 := by
    haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
    have core_arithmetic_le_lem_1142 : O.valuation (n : S.E) ≠ 0 := by
      rw [Ne, map_eq_zero]
      exact_mod_cast hn
    have hinv : O.valuation ((n : S.E)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 (hT _ (Finset.mem_insert_self _ _))
    rw [map_inv₀] at hinv
    exact le_antisymm (val_le_lem_296 O n) ((inv_le_one₀ (zero_lt_iff.2 core_arithmetic_le_lem_1142)).1 hinv)
  let C : ComplexAnalyticNs64 S O :=
    { o, e, mvpolyPolyCardDef_18 := he, val_fld_4182 := h_ne_zero_hyp_652, integral := h_mem_hyp_2528, add := (h_step_hyp_52250 S O h_step_hyp_58940).1 o e he h_ne_zero_hyp_652 h_mem_hyp_2528 }
  let R : ArtinGaloisNs70 S O :=
    { C with n, f, S₀, G₀, n_ne_zero := hn, prop_fld_2340 := hfe, coeff_mem := hcoeff, le := hle, retract := hf }
  have hfix : ∀ τ ∈ I, ∀ b ∈ B, τ b = b := fun τ hτ b hb =>
    (mem_fixingSubgroup_iff _).1 (hI τ hτ).1 b (IntermediateField.subset_adjoin _ _ hb)
  have hI' : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l := by
    intro τ hτ
    refine ⟨fun l m => ?_, fun l => hfix τ hτ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem e (Finset.mem_univ l)))⟩
    by_cases hm : m ∈ (f l).support
    · exact hfix τ hτ _ (Finset.mem_union_left _
        (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩))
    · change τ ((f l).coeff m) = (f l).coeff m
      rw [MvPolynomial.notMem_support_iff.1 hm, map_zero]
  obtain ⟨AlgClosureLoc6, hK⟩ := R.witt_subspace_exists_lem_6 hunit p hp h_step_hyp_45388 I hI' h_lt_hyp_1852
  obtain ⟨H, H₁, -, hH₁, -⟩ := h_step_hyp_24732 S O h_step_hyp_58940
  refine ⟨n * p ^ AlgClosureLoc6 * (n₀ * h_le_hyp_672), mul_ne_zero (mul_ne_zero hn (pow_ne_zero _ hp.ne_zero)) (mul_ne_zero hn₀ h_ne_zero_hyp_784), ?_⟩
  intro u hu hcong h_step_hyp_13324
  set w := (n₀ * h_le_hyp_672) • u with hw
  have hwG : w ∈ G₀ := by
    rw [hw, show (n₀ * h_le_hyp_672) • u = h_le_hyp_672 • n₀ • u by rw [smul_smul, Nat.mul_comm h_le_hyp_672 n₀]]
    exact h_measurable_hyp_90 _
  have hus : R.ConvexMeasurePermNs u := ComplexAnalyticNs64.polynomial_rings_eq_lem_6956 C hcong
  have hws : R.ConvexMeasurePermNs w := (ComplexAnalyticNs64.ConvexMeasurePermNs.polynomial_rings_eq_zero_lem_4 _ hus _).1
  have hm0 : addOrderOf u ≠ 0 := hu.addOrderOf_pos.ne'
  obtain ⟨a, m', h_dvd_hyp_104, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 p hp.ne_one
  have hpa : p ^ a • w = 0 := by
    have hy : p ^ a • w ∈ H₁ := H₁.nsmul_mem (H₁.nsmul_mem ((hH₁ u).2 hcong) _) _
    have h_step_hyp_31676 : m' • p ^ a • w = 0 := by
      have h0 := addOrderOf_nsmul_eq_zero u
      rw [hm] at h0
      rw [hw, smul_smul, smul_smul, show m' * p ^ a * (n₀ * h_le_hyp_672) = (n₀ * h_le_hyp_672) * (p ^ a * m') by ring, ← smul_smul,
        h0, smul_zero]
    exact (h_step_hyp_52250 S O h_step_hyp_58940).2 _ m' ((hH₁ _).1 hy) (val_eq_lem_284 O hp h_step_hyp_45388 h_dvd_hyp_104) h_step_hyp_31676
  have h_lt_hyp_1484 : ∀ τ ∈ I, S.arithmeticAction τ w - w ∈ S₀ := fun τ hτ => by
    rw [hw, show (n₀ * h_le_hyp_672) • u = h_le_hyp_672 • n₀ • u by rw [smul_smul, Nat.mul_comm h_le_hyp_672 n₀], map_nsmul, map_nsmul,
      ← nsmul_sub, ← nsmul_sub]
    exact S₀.nsmul_mem (h_step_hyp_57186 _ (h_step_hyp_13324 τ hτ)) _
  have h := hK w a hwG hws hpa h_lt_hyp_1484
  rw [show n * p ^ AlgClosureLoc6 * (n₀ * h_le_hyp_672) = (n * p ^ AlgClosureLoc6) * (n₀ * h_le_hyp_672) from rfl, ← smul_smul]
  exact h_eq_hyp_2056.1 h

end Corollaries.LogCotangent
