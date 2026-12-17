module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open AuxNs4886 _root_.aux_sym_5167.aux_sym_6953.Dual AuxNs4104 NumberField IsDedekindDomain Module Polynomial IntermediateField
open scoped NNReal ENNReal

namespace IntermediateFieldNumberFieldNs29

theorem alg_hom_complex_le_of_valuation_lem_8 {K N : Type} [Field K] [Field N] [Algebra K N] [Algebra N ℂ] [Algebra K ℂ]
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

theorem of_intermediate_field_alg_hom_lem_7 {K E N : Type} [Field K] [Field E] [Field N] [Algebra K N] [Algebra E N]
    [FiniteDimensional E N] (F : IntermediateField K N) (h : ∀ z, algebraMap E N z ∈ F) : FiniteDimensional F N := by
  let : Algebra E F := ((algebraMap E N).codRestrict F h).toAlgebra
  have : IsScalarTower E F N := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite E F N

theorem aux_lem_477 {E N : Type} [Field E] [Field N] [Algebra E N] [Algebra N ℂ] [Algebra E ℂ]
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

theorem aux_iff_lem_27 {N : Type} [Field N] (v : Valuation N ℝ≥0) (x : N) :
    v.valuationSubring.valuation x < 1 ↔ v x < 1 := by
  simpa using ((Valuation.isEquiv_valuation_valuationSubring v).lt_iff_lt (x := x) (y := 1)).symm

theorem aux_iff_lem_38 {N : Type} [Field N] (v : Valuation N ℝ≥0) (x : N) :
    v.valuationSubring.valuation x = 1 ↔ v x = 1 := by
  simpa using ((Valuation.isEquiv_valuation_valuationSubring v).eq_iff (r := x) (s := 1)).symm

variable [Algebra aux_sym_7787 ℂ] {K : aux_decl_563} {J : Type} {s : aux_sym_3292} {w : Valuation ℂ ℝ≥0} {T : J → ℂ}

theorem aeval_of_mvpoly_lem (hG : valuationMvpolyComplexDef s w T) (P : MvPolynomial J K) : w (MvPolynomial.aeval T P) =
    (P.map (algebraMap K aux_sym_7787)).support.sup fun d => s.v ((P.map (algebraMap K aux_sym_7787)).coeff d) := by
  rw [← hG, MvPolynomial.aeval_map_algebraMap]

theorem mvpoly_alg_hom_iff_lem_4 (hG : valuationMvpolyComplexDef s w T) (P : MvPolynomial J K) :
    w (MvPolynomial.aeval T P) ≤ 1 ↔ ∀ d, s.v (algebraMap K aux_sym_7787 (P.coeff d)) ≤ 1 := by
  rw [aeval_of_mvpoly_lem hG, Finset.sup_le_iff]
  refine ⟨fun h d => ?_, fun h d _ => ?_⟩
  · by_cases hd : d ∈ (P.map (algebraMap K aux_sym_7787)).support
    · simpa [MvPolynomial.coeff_map] using h d hd
    · rw [MvPolynomial.notMem_support_iff, MvPolynomial.coeff_map] at hd
      simp [hd]
  · rw [MvPolynomial.coeff_map]
    exact h d

theorem aeval_lem_21 (hG : valuationMvpolyComplexDef s w T) (P : MvPolynomial J K) :
    ∃ c : K, w (MvPolynomial.aeval T P) = s.v (algebraMap K aux_sym_7787 c) := by
  rw [aeval_of_mvpoly_lem hG]
  rcases (P.map (algebraMap K aux_sym_7787)).support.eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ h fun d => s.v ((P.map (algebraMap K aux_sym_7787)).coeff d)
    exact ⟨P.coeff d, by rw [hd, MvPolynomial.coeff_map]⟩

theorem alg_hom_eq_of_complex_lem_3 (hG : valuationMvpolyComplexDef s w T) {z : ℂ} (hz : z ∈ adjoin K (Set.range T)) :
    ∃ c : K, w z = s.v (algebraMap K aux_sym_7787 c) := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_range_iff (F := K) (i := T) (x := z)).1 hz
  obtain ⟨c₁, h₁⟩ := aeval_lem_21 hG r
  obtain ⟨c₂, h₂⟩ := aeval_lem_21 hG q
  exact ⟨c₁ / c₂, by rw [map_div₀, h₁, h₂, map_div₀, map_div₀]⟩

theorem mvpoly_alg_hom_iff_lem_2 (hG : valuationMvpolyComplexDef s w T) {g : ℕ} (e : J ≃ Fin g) (P : MvPolynomial (Fin g) K) :
    w (MvPolynomial.aeval (T ∘ e.symm) P) ≤ 1 ↔ ∀ d, s.v (algebraMap K aux_sym_7787 (P.coeff d)) ≤ 1 := by
  rw [← MvPolynomial.aeval_rename, mvpoly_alg_hom_iff_lem_4 hG]
  refine ⟨fun h d => ?_, fun h d => ?_⟩
  · simpa [MvPolynomial.coeff_rename_mapDomain _ e.symm.injective] using h (d.mapDomain e.symm)
  · have hd : d = (d.mapDomain e).mapDomain e.symm := by
      rw [← Finsupp.mapDomain_comp, e.symm_comp_self, Finsupp.mapDomain_id]
    rw [hd, MvPolynomial.coeff_rename_mapDomain _ e.symm.injective]
    exact h _


theorem aux_lem_10196 (hT : AlgebraicIndependent aux_sym_7787 T) {g : ℕ} (e : J ≃ Fin g) :
    AlgebraicIndependent K (T ∘ e.symm) :=
  (hT.comp _ e.symm.injective).restrictScalars (algebraMap K aux_sym_7787).injective

theorem complex_of_intermediate_field_lem {K : aux_decl_563} {E' : IntermediateField K ℂ} (N : IntermediateField E' ℂ) :
    IsScalarTower K N ℂ :=
  .of_algebraMap_eq fun _ => rfl

theorem aux_lem_32022 (k : AuxStruct341) {K : aux_decl_563} [NumberField K] {N : Type} [Field N] [Algebra K N] [Algebra N ℂ]
    [IsScalarTower K N ℂ] (w : Valuation ℂ ℝ≥0) (wK : HeightOneSpectrum (𝓞 K)) (O : ValuationSubring N)
    (hO : ∀ x, x ∈ O ↔ w (algebraMap N ℂ x) ≤ 1) {g : ℕ} (t : Fin g → N) (hind : AlgebraicIndependent K t)
    (hfin : FiniteDimensional (adjoin K (Set.range t)) N) (h_step_38659 : numberFieldMvpolyCoeffDef_3 wK t O)
    (aux_sym_1515 : ∀ x : N, ∃ c : K, O.valuation x = O.valuation (algebraMap K N c))
    (hres : ∀ x ∈ O, ∃ q : N[X], (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ adjoin K (Set.range t)) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1)
    (D : Derivation aux_sym_7787 ℂ ℂ) {β : ℝ≥0} (hβ : ∀ i, w (D (algebraMap N ℂ (t i))) ≤ β) (y : N)
    (hy : w (algebraMap N ℂ y) ≤ 1) : w (D (algebraMap N ℂ y)) ≤ β := by
  obtain ⟨O', h_step_27837, h_step_206⟩ := k.aux_sym_683 K N g wK O t hind hfin h_step_38659 aux_sym_1515 hres
  have mem : ∀ x, x ∈ O' ↔ w (algebraMap N ℂ x) ≤ 1 := fun x => by
    rw [← SetLike.mem_coe, h_step_27837, SetLike.mem_coe, hO]
  obtain ⟨a, ha, hD⟩ := h_step_206.span y ((mem y).2 hy)
  exact alg_hom_complex_le_of_valuation_lem_8 w (D.restrictScalars K) t y a (fun i => (mem _).1 (ha i)) hβ hD

end IntermediateFieldNumberFieldNs29

open IntermediateFieldNumberFieldNs29 in
theorem aux_lem_10983 : AuxStruct341 → algHomComplexDef_22 → derivationComplexNnrealDef := by
  intro k gp _ K _ J _ s w T E M hG hE h_step_45233 hM D β hβ y h_step_9341 hy
  subst hE
  have h_step_15831 := (gp s J).2 w T hG
  obtain ⟨g, ⟨e⟩⟩ : ∃ g, Nonempty (J ≃ Fin g) := ⟨Nat.card J, ⟨Finite.equivFin J⟩⟩
  let E' : IntermediateField K ℂ := adjoin K (Set.range T)
  have h_step_40408 : IsIntegral E' y := (hM y h_step_9341).1.isIntegral
  let N : IntermediateField E' ℂ := E'⟮y⟯
  have : FiniteDimensional E' N := adjoin.finiteDimensional h_step_40408
  have := complex_of_intermediate_field_lem N
  let f : N →ₐ[K] ℂ := IsScalarTower.toAlgHom K N ℂ
  obtain ⟨wK, hwK⟩ := (k.aux_sym_9273 K (algebraMap K aux_sym_7787)).2.1 s
  let h_step_3003 : Fin g → N := fun i => algebraMap E' N ⟨T (e.symm i), subset_adjoin K _ ⟨_, rfl⟩⟩
  have h_step_37502 : ∀ i, algebraMap N ℂ (h_step_3003 i) = T (e.symm i) := fun i => by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  have h_step_48527 : (fun i => f (h_step_3003 i)) = T ∘ e.symm := funext h_step_37502
  let F : IntermediateField K N := adjoin K (Set.range h_step_3003)
  have aux_sym_9985 : ∀ z : E', algebraMap E' N z ∈ F := by
    intro z
    have hle : E' ≤ F.map f := by
      refine adjoin_le_iff.2 ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨h_step_3003 (e j), subset_adjoin K _ ⟨e j, rfl⟩, congrArg T (e.symm_apply_apply j)⟩
    obtain ⟨u, hu, h_step_43379⟩ := hle z.2
    have : u = algebraMap E' N z := Subtype.ext h_step_43379
    exact this ▸ hu
  have hfin : FiniteDimensional F N := of_intermediate_field_alg_hom_lem_7 F aux_sym_9985
  let v : Valuation N ℝ≥0 := w.comap (algebraMap N ℂ)
  let O := v.valuationSubring
  have hO : v.IsEquiv O.valuation := Valuation.isEquiv_valuation_valuationSubring v
  have aux_sym_941 : ∀ x : N, (x : ℂ) ∈ M := by
    let M' : IntermediateField E' ℂ := { M with algebraMap_mem' := fun z => h_step_45233 z.2 }
    have hNM : N ≤ M' := adjoin_simple_le_iff.2 h_step_9341
    exact fun x => hNM x.2
  have aux_sym_6251 : ∀ x : N, ∃ c : K, O.valuation x = O.valuation (algebraMap K N c) := by
    intro x
    obtain ⟨z, hz, hxz⟩ := (hM _ (aux_sym_941 x)).2.1
    obtain ⟨c, hc⟩ := alg_hom_eq_of_complex_lem_3 hG hz
    refine ⟨c, hO.eq_iff.1 ?_⟩
    change w (x : ℂ) = w (algebraMap K ℂ c)
    rw [hxz, hc, ← h_step_15831.2.1]
    rfl
  have aux_sym_6320 : ∀ x ∈ O, ∃ q : N[X], (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ F) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    obtain ⟨q, hq, hq₀, hq₁⟩ := (hM _ (aux_sym_941 x)).2.2 ((Valuation.mem_valuationSubring_iff v x).1 hx)
    obtain ⟨p, hp, hp₀, hp₁⟩ := aux_lem_477 (E := E') w x q (fun i => ⟨⟨⟨_, (hq i).1⟩, rfl⟩, (hq i).2⟩) hq₀ hq₁
    refine ⟨p.map (algebraMap E' N), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [coeff_map]
      exact (Valuation.mem_valuationSubring_iff v _).2 (hp i)
    · rw [coeff_map]
      exact aux_sym_9985 _
    · exact (aux_iff_lem_27 v _).2 hp₀
    · exact (aux_iff_lem_38 v _).2 hp₁
  have h_step_31692 : numberFieldMvpolyCoeffDef_3 wK h_step_3003 O := by
    intro P
    rw [Valuation.mem_valuationSubring_iff]
    change w (f (MvPolynomial.aeval h_step_3003 P)) ≤ 1 ↔ _
    rw [MvPolynomial.comp_aeval_apply, h_step_48527, mvpoly_alg_hom_iff_lem_2 hG e]
    exact forall_congr' fun d => hwK _
  have hind : AlgebraicIndependent K h_step_3003 := by
    have h_step_46267 : ⇑f ∘ h_step_3003 = T ∘ e.symm := h_step_48527
    exact AlgebraicIndependent.of_comp f (h_step_46267 ▸ aux_lem_10196 h_step_15831.1 e)
  have h_step_18367 : algebraMap N ℂ ⟨y, mem_adjoin_simple_self E' y⟩ = y := rfl
  have := aux_lem_32022 k w wK O (fun x => Valuation.mem_valuationSubring_iff v x) h_step_3003 hind hfin h_step_31692 aux_sym_6251 aux_sym_6320 D
    (fun i => (h_step_37502 i).symm ▸ hβ (e.symm i)) ⟨y, mem_adjoin_simple_self E' y⟩ (h_step_18367.symm ▸ hy)
  rwa [h_step_18367] at this

end aux_sym_5167.aux_sym_6953.AuxNs108
