module
public import Proofs.ArtinGalois.RelativeFormArtinGaloisExists

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open Neron _root_.Arithmetic2.AbelianHeights.Dual CoreArithmeticNs2408 NumberField IsDedekindDomain Module Polynomial IntermediateField
open scoped NNReal ENNReal

namespace ArtinGaloisNs2098

theorem artin_galois_le_of_sum_lem_16 {K N : Type} [Field K] [Field N] [Algebra K N] [Algebra N ℂ] [Algebra K ℂ]
    [IsScalarTower K N ℂ] (w : Valuation ℂ ℝ≥0) (D : Derivation K ℂ ℂ) {β : ℝ≥0} {g : ℕ} (t : Fin g → N)
    (y : N) (a : Fin g → N) (ha : ∀ i, w (algebraMap N ℂ (a i)) ≤ 1)
    (hβ : ∀ i, w (D (algebraMap N ℂ (t i))) ≤ β)
    (hD : KaehlerDifferential.D K N y = ∑ i, a i • KaehlerDifferential.D K N (t i)) :
    w (D (algebraMap N ℂ y)) ≤ β := by
  have key := congrArg (D.compAlgebraMap N).liftKaehlerDifferential hD
  simp only [Derivation.liftKaehlerDifferential_comp_D, map_sum, map_smul,
    Derivation.compAlgebraMap_apply] at key
  rw [key]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, ← one_mul β]
  exact mul_le_mul' (ha i) (hβ i)

theorem artin_galois_finite_lem_36 {K E N : Type} [Field K] [Field E] [Field N] [Algebra K N] [Algebra E N]
    [FiniteDimensional E N] (F : IntermediateField K N) (h : ∀ z, algebraMap E N z ∈ F) : FiniteDimensional F N := by
  let : Algebra E F := ((algebraMap E N).codRestrict F h).toAlgebra
  have : IsScalarTower E F N := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite E F N

theorem convex_measure_prop_lem_20 {E N : Type} [Field E] [Field N] [Algebra E N] [Algebra N ℂ] [Algebra E ℂ]
    [IsScalarTower E N ℂ] (w : Valuation ℂ ℝ≥0) (x : N) (q : ℂ[X])
    (hq : ∀ i, q.coeff i ∈ Set.range (algebraMap E ℂ) ∧ w (q.coeff i) ≤ 1)
    (h₀ : w (q.eval (algebraMap N ℂ x)) < 1) (h₁ : w (q.derivative.eval (algebraMap N ℂ x)) = 1) :
    ∃ p : E[X], (∀ i, w (algebraMap N ℂ (algebraMap E N (p.coeff i))) ≤ 1) ∧
      w (algebraMap N ℂ ((p.map (algebraMap E N)).eval x)) < 1 ∧
      w (algebraMap N ℂ ((p.map (algebraMap E N)).derivative.eval x)) = 1 := by
  obtain ⟨p, rfl⟩ : ∃ p : E[X], p.map (algebraMap E ℂ) = q := (lifts_iff_coeff_lifts q).2 fun i => (hq i).1
  have ev : ∀ r : E[X], algebraMap N ℂ ((r.map (algebraMap E N)).eval x) = (r.map (algebraMap E ℂ)).eval
      (algebraMap N ℂ x) := fun r => by
    rw [eval_map_algebraMap, eval_map_algebraMap, aeval_algebraMap_apply]
  refine ⟨p, fun i => ?_, by rwa [ev], by rwa [derivative_map, ev, ← derivative_map]⟩
  have := (hq i).2
  rwa [coeff_map, IsScalarTower.algebraMap_apply E N ℂ] at this

theorem val_iff_lem_4 {N : Type} [Field N] (v : Valuation N ℝ≥0) (x : N) :
    v.valuationSubring.valuation x < 1 ↔ v x < 1 := by
  simpa using ((Valuation.isEquiv_valuation_valuationSubring v).lt_iff_lt (x := x) (y := 1)).symm

theorem val_iff_lem_6 {N : Type} [Field N] (v : Valuation N ℝ≥0) (x : N) :
    v.valuationSubring.valuation x = 1 ↔ v x = 1 := by
  simpa using ((Valuation.isEquiv_valuation_valuationSubring v).eq_iff (r := x) (s := 1)).symm

variable [Algebra ArtinGaloisStruct462 ℂ] {K : Ground} {J : Type} {s : ArtinGaloisDefsNs6} {w : Valuation ℂ ℝ≥0} {T : J → ℂ}

theorem mvpoly_poly_supp_eq_lem (hG : IsMvpolyPolySuppEqPred s w T) (P : MvPolynomial J K) : w (MvPolynomial.aeval T P) =
    (P.map (algebraMap K ArtinGaloisStruct462)).support.sup fun d => s.v ((P.map (algebraMap K ArtinGaloisStruct462)).coeff d) := by
  rw [← hG, MvPolynomial.aeval_map_algebraMap]

theorem mvpoly_poly_coeff_iff_lem_10 (hG : IsMvpolyPolySuppEqPred s w T) (P : MvPolynomial J K) :
    w (MvPolynomial.aeval T P) ≤ 1 ↔ ∀ d, s.v (algebraMap K ArtinGaloisStruct462 (P.coeff d)) ≤ 1 := by
  rw [mvpoly_poly_supp_eq_lem hG, Finset.sup_le_iff]
  refine ⟨fun h d => ?_, fun h d _ => ?_⟩
  · by_cases hd : d ∈ (P.map (algebraMap K ArtinGaloisStruct462)).support
    · simpa [MvPolynomial.coeff_map] using h d hd
    · rw [MvPolynomial.notMem_support_iff, MvPolynomial.coeff_map] at hd
      simp [hd]
  · rw [MvPolynomial.coeff_map]
    exact h d

theorem mvpoly_poly_eq_of_matrix_lem_10 (hG : IsMvpolyPolySuppEqPred s w T) (P : MvPolynomial J K) :
    ∃ c : K, w (MvPolynomial.aeval T P) = s.v (algebraMap K ArtinGaloisStruct462 c) := by
  rw [mvpoly_poly_supp_eq_lem hG]
  rcases (P.map (algebraMap K ArtinGaloisStruct462)).support.eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ h fun d => s.v ((P.map (algebraMap K ArtinGaloisStruct462)).coeff d)
    exact ⟨P.coeff d, by rw [hd, MvPolynomial.coeff_map]⟩

theorem artin_galois_eq_lem_5658 (hG : IsMvpolyPolySuppEqPred s w T) {z : ℂ} (hz : z ∈ adjoin K (Set.range T)) :
    ∃ c : K, w z = s.v (algebraMap K ArtinGaloisStruct462 c) := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_range_iff (F := K) (i := T) (x := z)).1 hz
  obtain ⟨c₁, h₁⟩ := mvpoly_poly_eq_of_matrix_lem_10 hG r
  obtain ⟨c₂, h₂⟩ := mvpoly_poly_eq_of_matrix_lem_10 hG q
  exact ⟨c₁ / c₂, by rw [map_div₀, h₁, h₂, map_div₀, map_div₀]⟩

theorem mvpoly_poly_coeff_iff_lem (hG : IsMvpolyPolySuppEqPred s w T) {g : ℕ} (e : J ≃ Fin g) (P : MvPolynomial (Fin g) K) :
    w (MvPolynomial.aeval (T ∘ e.symm) P) ≤ 1 ↔ ∀ d, s.v (algebraMap K ArtinGaloisStruct462 (P.coeff d)) ≤ 1 := by
  rw [← MvPolynomial.aeval_rename, mvpoly_poly_coeff_iff_lem_10 hG]
  refine ⟨fun h d => ?_, fun h d => ?_⟩
  · simpa [MvPolynomial.coeff_rename_mapDomain _ e.symm.injective] using h (d.mapDomain e.symm)
  · have hd : d = (d.mapDomain e).mapDomain e.symm := by
      rw [← Finsupp.mapDomain_comp, e.symm_comp_self, Finsupp.mapDomain_id]
    rw [hd, MvPolynomial.coeff_rename_mapDomain _ e.symm.injective]
    exact h _


theorem polynomial_rings_prop_of_inj_lem_22 (hT : AlgebraicIndependent ArtinGaloisStruct462 T) {g : ℕ} (e : J ≃ Fin g) :
    AlgebraicIndependent K (T ∘ e.symm) :=
  (hT.comp _ e.symm.injective).restrictScalars (algebraMap K ArtinGaloisStruct462).injective

theorem artin_galois_prop_lem_20 {K : Ground} {E' : IntermediateField K ℂ} (N : IntermediateField E' ℂ) :
    IsScalarTower K N ℂ :=
  .of_algebraMap_eq fun _ => rfl

theorem artin_galois_prop_of_prime_spectrum_val_lem (k : CoreArithmeticStruct526) {K : Ground} [NumberField K] {N : Type} [Field N] [Algebra K N] [Algebra N ℂ]
    [IsScalarTower K N ℂ] (w : Valuation ℂ ℝ≥0) (wK : HeightOneSpectrum (𝓞 K)) (O : ValuationSubring N)
    (hO : ∀ x, x ∈ O ↔ w (algebraMap N ℂ x) ≤ 1) {g : ℕ} (t : Fin g → N) (hind : AlgebraicIndependent K t)
    (hfin : FiniteDimensional (adjoin K (Set.range t)) N) (h_step_hyp_43754 : IsPrimeSpectrumPropPred20 wK t O)
    (zmodDef_48 : ∀ x : N, ∃ c : K, O.valuation x = O.valuation (algebraMap K N c))
    (hres : ∀ x ∈ O, ∃ q : N[X], (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ adjoin K (Set.range t)) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1)
    (D : Derivation ArtinGaloisStruct462 ℂ ℂ) {β : ℝ≥0} (hβ : ∀ i, w (D (algebraMap N ℂ (t i))) ≤ β) (y : N)
    (hy : w (algebraMap N ℂ y) ≤ 1) : w (D (algebraMap N ℂ y)) ≤ β := by
  obtain ⟨O', h_eq_hyp_4800, h_step_hyp_260⟩ := k.core_arithmetic_eq_lem_972 K N g wK O t hind hfin h_step_hyp_43754 zmodDef_48 hres
  have mem : ∀ x, x ∈ O' ↔ w (algebraMap N ℂ x) ≤ 1 := fun x => by
    rw [← SetLike.mem_coe, h_eq_hyp_4800, SetLike.mem_coe, hO]
  obtain ⟨a, ha, hD⟩ := h_step_hyp_260.span y ((mem y).2 hy)
  exact artin_galois_le_of_sum_lem_16 w (D.restrictScalars K) t y a (fun i => (mem _).1 (ha i)) hβ hD

end ArtinGaloisNs2098

open ArtinGaloisNs2098 in
theorem artin_galois_eq_lem_3366 : CoreArithmeticStruct526 → IsArtinGaloisExistsPred558 → IsArtinGaloisLePred12 := by
  intro k gp _ K _ J _ s w T E M hG hE h_step_hyp_51080 hM D β hβ y h_step_hyp_10622 hy
  subst hE
  have h_eq_hyp_2758 := (gp s J).2 w T hG
  obtain ⟨g, ⟨e⟩⟩ : ∃ g, Nonempty (J ≃ Fin g) := ⟨Nat.card J, ⟨Finite.equivFin J⟩⟩
  let E' : IntermediateField K ℂ := adjoin K (Set.range T)
  have h_submodule_mem_hyp_62 : IsIntegral E' y := (hM y h_step_hyp_10622).1.isIntegral
  let N : IntermediateField E' ℂ := E'⟮y⟯
  have : FiniteDimensional E' N := adjoin.finiteDimensional h_submodule_mem_hyp_62
  have := artin_galois_prop_lem_20 N
  let f : N →ₐ[K] ℂ := IsScalarTower.toAlgHom K N ℂ
  obtain ⟨wK, hwK⟩ := (k.core_arithmetic_eq_lem_21558 K (algebraMap K ArtinGaloisStruct462)).2.1 s
  let h_step_hyp_3438 : Fin g → N := fun i => algebraMap E' N ⟨T (e.symm i), subset_adjoin K _ ⟨_, rfl⟩⟩
  have h_le_hyp_10528 : ∀ i, algebraMap N ℂ (h_step_hyp_3438 i) = T (e.symm i) := fun i => by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  have h_prime_spectrum_val_lt_hyp : (fun i => f (h_step_hyp_3438 i)) = T ∘ e.symm := funext h_le_hyp_10528
  let F : IntermediateField K N := adjoin K (Set.range h_step_hyp_3438)
  have polynomial_rings_eq_lem_6720 : ∀ z : E', algebraMap E' N z ∈ F := by
    intro z
    have hle : E' ≤ F.map f := by
      refine adjoin_le_iff.2 ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨h_step_hyp_3438 (e j), subset_adjoin K _ ⟨e j, rfl⟩, congrArg T (e.symm_apply_apply j)⟩
    obtain ⟨u, hu, h_eq_hyp_7570⟩ := hle z.2
    have : u = algebraMap E' N z := Subtype.ext h_eq_hyp_7570
    exact this ▸ hu
  have hfin : FiniteDimensional F N := artin_galois_finite_lem_36 F polynomial_rings_eq_lem_6720
  let v : Valuation N ℝ≥0 := w.comap (algebraMap N ℂ)
  let O := v.valuationSubring
  have hO : v.IsEquiv O.valuation := Valuation.isEquiv_valuation_valuationSubring v
  have combinatoricsGraphDef_78 : ∀ x : N, (x : ℂ) ∈ M := by
    let M' : IntermediateField E' ℂ := { M with algebraMap_mem' := fun z => h_step_hyp_51080 z.2 }
    have hNM : N ≤ M' := adjoin_simple_le_iff.2 h_step_hyp_10622
    exact fun x => hNM x.2
  have val_eq_lem_266 : ∀ x : N, ∃ c : K, O.valuation x = O.valuation (algebraMap K N c) := by
    intro x
    obtain ⟨z, hz, hxz⟩ := (hM _ (combinatoricsGraphDef_78 x)).2.1
    obtain ⟨c, hc⟩ := artin_galois_eq_lem_5658 hG hz
    refine ⟨c, hO.eq_iff.1 ?_⟩
    change w (x : ℂ) = w (algebraMap K ℂ c)
    rw [hxz, hc, ← h_eq_hyp_2758.2.1]
    rfl
  have IsPrimeZmodLePred6 : ∀ x ∈ O, ∃ q : N[X], (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ F) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    obtain ⟨q, hq, hq₀, hq₁⟩ := (hM _ (combinatoricsGraphDef_78 x)).2.2 ((Valuation.mem_valuationSubring_iff v x).1 hx)
    obtain ⟨p, hp, hp₀, hp₁⟩ := convex_measure_prop_lem_20 (E := E') w x q (fun i => ⟨⟨⟨_, (hq i).1⟩, rfl⟩, (hq i).2⟩) hq₀ hq₁
    refine ⟨p.map (algebraMap E' N), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [coeff_map]
      exact (Valuation.mem_valuationSubring_iff v _).2 (hp i)
    · rw [coeff_map]
      exact polynomial_rings_eq_lem_6720 _
    · exact (val_iff_lem_4 v _).2 hp₀
    · exact (val_iff_lem_6 v _).2 hp₁
  have h_step_hyp_35926 : IsPrimeSpectrumPropPred20 wK h_step_hyp_3438 O := by
    intro P
    rw [Valuation.mem_valuationSubring_iff]
    change w (f (MvPolynomial.aeval h_step_hyp_3438 P)) ≤ 1 ↔ _
    rw [MvPolynomial.comp_aeval_apply, h_prime_spectrum_val_lt_hyp, mvpoly_poly_coeff_iff_lem hG e]
    exact forall_congr' fun d => hwK _
  have hind : AlgebraicIndependent K h_step_hyp_3438 := by
    have h_step_hyp_52272 : ⇑f ∘ h_step_hyp_3438 = T ∘ e.symm := h_prime_spectrum_val_lt_hyp
    exact AlgebraicIndependent.of_comp f (h_step_hyp_52272 ▸ polynomial_rings_prop_of_inj_lem_22 h_eq_hyp_2758.1 e)
  have h_le_hyp_5110 : algebraMap N ℂ ⟨y, mem_adjoin_simple_self E' y⟩ = y := rfl
  have := artin_galois_prop_of_prime_spectrum_val_lem k w wK O (fun x => Valuation.mem_valuationSubring_iff v x) h_step_hyp_3438 hind hfin h_step_hyp_35926 val_eq_lem_266 IsPrimeZmodLePred6 D
    (fun i => (h_le_hyp_10528 i).symm ▸ hβ (e.symm i)) ⟨y, mem_adjoin_simple_self E' y⟩ (h_le_hyp_5110.symm ▸ hy)
  rwa [h_le_hyp_5110] at this

end Arithmetic2.AbelianHeights.RelativeForm
