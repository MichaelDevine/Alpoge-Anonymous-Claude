module
public import Proofs.PolynomialRings.CurveReductionPolynomialRingsNs822
public import Proofs.MatrixLinear.CurveReductionAbelianHeightsExists
public import Proofs.WittSubspace.CurveReductionWittSubspace332
public import Proofs.ArtinGalois.CurveReductionDerivNatDeg
public import Proofs.ArtinGalois.CurveReductionLeMvpolyPolyPart2
public import Proofs.ArtinGalois.CurveReductionArtinGaloisEqPart25
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticNs3424

@[expose] public section

noncomputable section

open NumberField Polynomial ArtinGaloisNs1868.V ArtinGaloisNs2170
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

namespace PolynomialRingsNs822

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

theorem val_ne_zero_lem (q : ℚ) : (fun o => (q : F o)) ∈ PolynomialRingsNs822 F H := by
  have h1 := intCast_mem (PolynomialRingsNs822 F H) q.num
  have h2 := convex_measure_mem_lem_6 (_root_.natCast_mem (PolynomialRingsNs822 F H) q.den)
  convert (PolynomialRingsNs822 F H).mul_mem h1 h2 using 1
  funext o
  simp [Rat.cast_def, div_eq_mul_inv]

theorem mvpoly_poly_mem_lem_324 {ι : Type} (b : ι → ∀ o, F o) (hb : ∀ i, b i ∈ PolynomialRingsNs822 F H) (p : MvPolynomial ι ℚ) :
    (fun o => MvPolynomial.aeval (fun i => b i o) p) ∈ PolynomialRingsNs822 F H := by
  induction p using MvPolynomial.induction_on with
  | C q =>
    convert val_ne_zero_lem (F := F) (H := H) q using 1
    funext o
    simp
  | add p q hp hq =>
    convert (PolynomialRingsNs822 F H).add_mem hp hq using 1
    funext o
    simp
  | mul_X p i hp =>
    convert (PolynomialRingsNs822 F H).mul_mem hp (hb i) using 1
    funext o
    simp

theorem coeff_mem_lem_152 (D : (PolynomialRingsNs822 F H)[X]) (N i : ℕ) :
    (fun o => (natDegDef_2 N (D.map (value_2 o))).coeff i) ∈ PolynomialRingsNs822 F H := by
  refine polynomial_rings_mem_lem_540 (α := Fin (D.natDegree + 1) × Fin (D.natDegree + 1))
    (fun matrixLinearDef_184 => ⟨fun o => (D.coeff matrixLinearDef_184.1).1 o * ((D.coeff matrixLinearDef_184.2).1 o)⁻¹,
      (PolynomialRingsNs822 F H).mul_mem (D.coeff matrixLinearDef_184.1).2 (convex_measure_mem_lem_6 (D.coeff matrixLinearDef_184.2).2)⟩) fun o => ?_
  rw [natDegDef_2, coeff_X_pow_mul', coeff_mul_C]
  split_ifs with h
  · by_cases hk : i - (N - (D.map (value_2 o)).natDegree) ≤ D.natDegree
    · refine Or.inr ⟨(⟨_, Nat.lt_succ_of_le hk⟩,
        ⟨(D.map (value_2 o)).natDegree, Nat.lt_succ_of_le natDegree_map_le⟩), ?_⟩
      rw [leadingCoeff, coeff_map, coeff_map]
      rfl
    · refine Or.inl ?_
      rw [coeff_eq_zero_of_natDegree_lt (natDegree_map_le.trans_lt (not_le.1 hk)), zero_mul]
  · exact Or.inl rfl

theorem coeff_mem_of_nat_deg_lem {r : ℕ} (B : ∀ o, (F o)[X]) (hB : ∀ o, (B o).Monic) (hr : ∀ o, (B o).natDegree = r)
    (hc : ∀ i, (fun o => (B o).coeff i) ∈ PolynomialRingsNs822 F H) :
    (∀ j, (fun o => (absDef_494 r (B o)).coeff j) ∈ PolynomialRingsNs822 F H) ∧
      ∀ i, (fun o => absDef_94 r (B o) i) ∈ PolynomialRingsNs822 F H := by
  obtain ⟨p, a, hpa⟩ := mvpoly_poly_coeff_exists_lem_68 r
  refine ⟨fun j => ?_, fun i => ?_⟩
  · convert mvpoly_poly_mem_lem_324 (fun i : Fin r => fun o => (B o).coeff i) (fun i => hc i) (p j) using 1
    funext o
    exact (hpa (F o) (B o) (hB o) (hr o)).1 j
  · convert mvpoly_poly_mem_lem_324 (fun i : Fin r => fun o => (B o).coeff i) (fun i => hc i) (a i) using 1
    funext o
    exact (hpa (F o) (B o) (hB o) (hr o)).2 i

end PolynomialRingsNs822

theorem inj_iff_lem_30 {N : ℕ} (p : Fin N → Fin N → Prop) :
    ∃ (r : ℕ) (first : Fin r → Fin N), ∀ (K : Type) (v : Fin N → K), (∀ i j, p i j ↔ v i = v j) →
      Function.Injective (fun k => v (first k)) ∧ ∀ i, ∃ k, v (first k) = v i := by
  classical
  set T : Finset (Fin N) := Finset.univ.filter fun i => ∀ j, p j i → i ≤ j
  refine ⟨T.card, fun k => (T.equivFin.symm k).1, fun K v core_arithmetic_eq_lem_15176 => ⟨fun k k' h_le_hyp_916 => ?_, fun i => ?_⟩⟩
  · have h1 := (Finset.mem_filter.1 (T.equivFin.symm k).2).2
    have h2 := (Finset.mem_filter.1 (T.equivFin.symm k').2).2
    have hle := h2 _ ((core_arithmetic_eq_lem_15176 _ _).2 h_le_hyp_916)
    have IsSumExistsPred28 := h1 _ ((core_arithmetic_eq_lem_15176 _ _).2 h_le_hyp_916.symm)
    exact T.equivFin.symm.injective (Subtype.ext (le_antisymm IsSumExistsPred28 hle))
  · have coeff_ne_zero_of_val_lem : (Finset.univ.filter fun j => p j i).Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (core_arithmetic_eq_lem_15176 i i).2 rfl⟩⟩
    set j := (Finset.univ.filter fun j => p j i).min' coeff_ne_zero_of_val_lem
    have hj : p j i := (Finset.mem_filter.1 (Finset.min'_mem _ coeff_ne_zero_of_val_lem)).2
    have h_step_hyp_26426 : j ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun j' hj' => Finset.min'_le (Finset.univ.filter fun j => p j i) j'
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (core_arithmetic_eq_lem_15176 _ _).2 (((core_arithmetic_eq_lem_15176 _ _).1 hj').trans ((core_arithmetic_eq_lem_15176 _ _).1 hj))⟩)⟩
    refine ⟨T.equivFin ⟨j, h_step_hyp_26426⟩, ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact (core_arithmetic_eq_lem_15176 _ _).1 hj

namespace SchemesCurvesNs262

variable {g d c : ℕ} {X : SchemesCurvesNs262 g d} {α : Type} [Fintype α] {e : α → X.K} {la : Fin 3 → α → Fin (c + 1)}
  {G : X.F[X][Y]}

theorem PolynomialRingsNs2092.nat_deg_eq_lem_204 (hg : 2 ≤ g) (h : X.PolynomialRingsNs2092 e la G) :
    (natDegDef_2 (2 * (8 * g - 8) ^ 2) (derivDef_84 (8 * g - 8) G)).Monic ∧
      (natDegDef_2 (2 * (8 * g - 8) ^ 2) (derivDef_84 (8 * g - 8) G)).natDegree = 2 * (8 * g - 8) ^ 2 := by
  have hc : ArtinGaloisNs2528 _ _ _ := h
  obtain ⟨-, val_fld_3706, h_step_hyp_16512, -⟩ := hc.CombinatoricsGraphNs350.artin_galois_eq_of_nat_deg_lem_22 (h.coeff_nat_deg_eq_lem hg) (h.coeff_nat_deg_le_lem_88 hg) rfl
  exact ⟨val_fld_3706, h_step_hyp_16512⟩

theorem PolynomialRingsNs2092.polynomial_rings_eq_lem_5074 (hg : 2 ≤ g) (h : X.PolynomialRingsNs2092 e la G) {ι : Type} {a : ι → X.F}
    (ha : ∀ i, ∃ k, a k = absDef_94 (2 * (8 * g - 8) ^ 2)
      (natDegDef_2 (2 * (8 * g - 8) ^ 2) (derivDef_84 (8 * g - 8) G)) i) :
    CoreArithmeticNs3424 (2 * (8 * g - 8) ^ 2).factorial
        (absDef_494 (2 * (8 * g - 8) ^ 2) (natDegDef_2 (2 * (8 * g - 8) ^ 2) (derivDef_84 (8 * g - 8) G))) ∧
      ∀ t : X.L, t = algebraMap X.K X.L (aeval (artinGaloisDef_278 (artinGaloisDef_1340 e la))
        (absDef_494 (2 * (8 * g - 8) ^ 2) (natDegDef_2 (2 * (8 * g - 8) ^ 2) (derivDef_84 (8 * g - 8) G)))) →
      ∀ P : CoreArithmeticNs226 X.convex_measure_eq_lem_122 X.L, P.1 (algebraMap X.K X.L (artinGaloisDef_278 (artinGaloisDef_1340 e la))) ≤ 1 →
        (∀ i, P.ev t ≠ algebraMap X.F X.convex_measure_eq_lem_122 (a i)) → P.nat_deg_exists_lem (t - algebraMap X.convex_measure_eq_lem_122 X.L (P.ev t)) = 1 := by
  have hc : ArtinGaloisNs2528 _ _ _ := h
  have hp := hc.CombinatoricsGraphNs350
  rw [show artinGaloisDef_278 (fun i => algebraMap X.K X.L (artinGaloisDef_1340 e la i)) = algebraMap X.K X.L (artinGaloisDef_278 (artinGaloisDef_1340 e la))
      from (map_div₀ _ _ _).symm,
    show artinGaloisDef_1564 (fun i => algebraMap X.K X.L (artinGaloisDef_1340 e la i)) = algebraMap X.K X.L (artinGaloisDef_1564 (artinGaloisDef_1340 e la))
      from (map_div₀ _ _ _).symm] at hp
  obtain ⟨-, -, -, h_step_hyp_1450, h_eq_hyp_4996, hspec⟩ := hp.artin_galois_eq_of_nat_deg_lem_22 (h.coeff_nat_deg_eq_lem hg) (h.coeff_nat_deg_le_lem_88 hg) rfl
  refine ⟨coeff_nat_deg_eq_lem_26 h_step_hyp_1450 h_eq_hyp_4996, fun t ht P hx ha' => ?_⟩
  have h_step_hyp_55716 : (G.map (mapRingHom (algebraMap X.F X.convex_measure_eq_lem_122))).natDegree = 8 * g - 8 := by
    rw [natDegree_map_eq_of_injective (map_injective _ (algebraMap X.F X.convex_measure_eq_lem_122).injective), h.coeff_nat_deg_eq_lem hg]
  have hae : aeval (algebraMap X.K X.L (artinGaloisDef_278 (artinGaloisDef_1340 e la)))
      ((absDef_494 (2 * (8 * g - 8) ^ 2) (natDegDef_2 (2 * (8 * g - 8) ^ 2) (derivDef_84 (8 * g - 8) G))).map
        (algebraMap X.F X.convex_measure_eq_lem_122)) = t := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, ht]
  have key := hp.deriv_eq_of_nat_deg_lem (a := fun i => algebraMap X.F X.convex_measure_eq_lem_122
    (absDef_94 (2 * (8 * g - 8) ^ 2) (natDegDef_2 (2 * (8 * g - 8) ^ 2) (derivDef_84 (8 * g - 8) G)) i))
    (fun b hb => hspec b (by rwa [h_step_hyp_55716] at hb)) hx (fun i => by
      obtain ⟨k, hk⟩ := ha i
      rw [hae, ← hk]
      exact ha' k)
  rw [hae] at key
  exact key.2.2

end SchemesCurvesNs262

theorem SchemesCurvesNs262.polynomial_rings_prop_lem_694 {s : ArtinGaloisNs502} {d : ℕ} {X : SchemesCurvesNs262 s.σ.g d}
    {e : Fin (abelianHeightsDef_646 s.σ.g d) → X.K} (γ : s.σ.Γ → CoreArithmeticNs2422 s.σ.g d) (h_step_hyp_260 : ∀ c, ∃ G, X.PolynomialRingsNs2092 e (γ c) G)
    {G₀ G₁ : X.F[X][Y]} (h₀ : X.PolynomialRingsNs2092 e (γ s.σ.polynomial_rings_eq_lem_6236) G₀) (h₁ : X.PolynomialRingsNs2092 e (γ (s.σ.base 1)) G₁)
    (hcov : X.CoreArithmeticNs150 e (γ (s.σ.base 0)) (γ (s.σ.base 1)) G₀ G₁)
    (h_step_hyp_37360 : ∀ P : CoreArithmeticNs226 X.convex_measure_eq_lem_122 X.L,
      P.nat_deg_exists_lem (algebraMap X.K X.L (artinGaloisDef_1340 e (γ s.σ.polynomial_rings_eq_lem_6236) 0)) + X.abelian_heights_exists_lem_138 P ≤ 1)
    (hd : s.β.d = (2 * (8 * s.σ.g - 8) ^ 2).factorial) (hr : 2 ≤ s.β.r) {a : Fin s.β.r → X.F}
    (ha : Function.Injective a)
    (zmodDef_48 : ∀ i, ∃ k, a k = absDef_94 (2 * (8 * s.σ.g - 8) ^ 2)
      (natDegDef_2 (2 * (8 * s.σ.g - 8) ^ 2) (derivDef_84 (8 * s.σ.g - 8) G₀)) i)
    (h_step_hyp_23306 : ∀ l (hl : l ∉ X.S), ∃ c c' : s.σ.Γ, X.IsPrimeSpectrumPropPred34 e (X.place l hl) (γ c) (γ c')) :
    ∃ C : ArtinGaloisNs1470 γ X e, C.π = absDef_494 (2 * (8 * s.σ.g - 8) ^ 2)
      (natDegDef_2 (2 * (8 * s.σ.g - 8) ^ 2) (derivDef_84 (8 * s.σ.g - 8) G₀)) ∧ C.a = a := by
  classical
  choose G hG using h_step_hyp_260
  have hG₀ : G (s.σ.base 0) = G₀ := (hG _).artin_galois_eq_lem_3658.convex_measure_mem_lem_14 h₀.artin_galois_eq_lem_3658
  have hG₁ : G (s.σ.base 1) = G₁ := (hG _).artin_galois_eq_lem_3658.convex_measure_mem_lem_14 h₁.artin_galois_eq_lem_3658
  obtain ⟨h_step_hyp_18768, h_step_hyp_47926⟩ := h₀.polynomial_rings_eq_lem_5074 s.σ.two_le zmodDef_48
  refine ⟨⟨G, absDef_494 (2 * (8 * s.σ.g - 8) ^ 2)
      (natDegDef_2 (2 * (8 * s.σ.g - 8) ^ 2) (derivDef_84 (8 * s.σ.g - 8) G₀)), a,
    fun l => if hl : l ∈ X.S then (s.σ.polynomial_rings_eq_lem_6236, s.σ.polynomial_rings_eq_lem_6236) else
      ((h_step_hyp_23306 l hl).choose, (h_step_hyp_23306 l hl).choose_spec.choose), hG, ?_, h_step_hyp_37360, ?_, hr, ha, h_step_hyp_47926, fun l hl => ?_⟩,
    rfl, rfl⟩
  · rw [hG₀, hG₁]
    exact hcov
  · rw [hd]
    exact h_step_hyp_18768
  · simp only [hl, ↓reduceDIte]
    exact (h_step_hyp_23306 l hl).choose_spec.choose_spec

end Arithmetic2.CurveReduction
