module
public import Proofs.CoreArithmetic.AbelianHeightsNs98CoeffEq342
public import Proofs.ArtinGalois.AbelianHeightsNs98ArtinGaloisInj
public import Proofs.AbelianHeights.AbelianHeightsNs98CoreArithmeticEq
public import Proofs.MatrixLinear.AbelianHeightsNs98MatrixLinearEq

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open Arithmetic2.AbelianHeights.Neron Arithmetic2.AbelianHeights.Dual Arithmetic2.AbelianHeights.CoreArithmeticNs2408 AbelianHeightsNs98

public theorem artin_galois_eq_lem_10538 : CoreArithmeticStruct526 → PolynomialRingsNs1502 → SchemesCurvesNs258 → IsArtinGaloisExistsPred560 → ArtinGaloisNs10 := by
  intro k h_step_hyp_12012 hV hX K _ A m hm hg
  obtain ⟨F, _, _, ψ, hψ, hcov, hreg, hsum⟩ := prime_val_lt_lem_2 k K A m hm hg
  have hbase : ∀ {Ω Ω' : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] [Field Ω'] [Algebra ArtinGaloisStruct462 Ω'] (l : Ω →ₐ[ArtinGaloisStruct462] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap ArtinGaloisStruct462 Ω).comp (algebraMap K ArtinGaloisStruct462)) =
        (algebraMap ArtinGaloisStruct462 Ω').comp (algebraMap K ArtinGaloisStruct462) := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  refine ⟨F, _, _, ψ, hψ, hcov, fun {_} => ⟨fun P χ hP => ?_, fun P R χ χ' B hP hR hB hind => ?_⟩⟩
  · obtain ⟨b, hb, hbv⟩ := hX K A.SchemesCurvesStruct8 F (algebraMap K ArtinGaloisStruct462) ψ hψ χ
      ((k.core_arithmetic_eq_lem_4442 K ℂ A (ArtinGaloisStruct12 K)).2.1 P χ hP).1
    obtain ⟨-, ι, P₁, h₁, h₂⟩ := hsum
    have e : A.schemesCurvesDef_530 (b : F →+* ℂ) (hbase b) P₁ = P := by
      have := ((k.core_arithmetic_eq_lem_4442 K F A _).2.2.2 ℂ _ _ (hbase b)).2 _ _ h₁
      rw [hb] at this
      exact ((k.core_arithmetic_eq_lem_4442 K ℂ A (ArtinGaloisStruct12 K)).1 χ ((k.core_arithmetic_eq_lem_4442 K ℂ A (ArtinGaloisStruct12 K)).2.1 P χ hP).1).unique this hP
    have := ((k.core_arithmetic_eq_lem_4442 K F A _).2.2.2 ℂ _ _ (hbase b)).2 _ _ h₂
    rw [map_neg, e] at this
    exact ⟨_, this, fun y => hbv _⟩
  have hχ := ((k.core_arithmetic_eq_lem_4442 K ℂ A (ArtinGaloisStruct12 K)).2.1 P χ hP).1
  have hχ' := ((k.core_arithmetic_eq_lem_4442 K ℂ A (ArtinGaloisStruct12 K)).2.1 R χ' hR).1
  obtain ⟨b, hb, hbv⟩ := hX K A.SchemesCurvesStruct8 F (algebraMap K ArtinGaloisStruct462) ψ hψ χ hχ
  obtain ⟨b', hb', h_submodule_mem_hyp_68⟩ := hX K A.SchemesCurvesStruct8 F (algebraMap K ArtinGaloisStruct462) ψ hψ χ' hχ'
  have hdis : PolynomialRingsNs102 b b' := by
    refine artin_galois_prop_lem_224 k.core_arithmetic_eq_lem_14234 hreg.1 b b' ?_
    have := artin_galois_prop_lem_338 (b' : F →+* ℂ) B
      (fun e => IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨y, rfl⟩; exact hB y) (h_submodule_mem_hyp_68 e)) hind
    rw [← hb] at this
    exact this
  obtain ⟨Φ, _, _, i₁, i₂, μ, P₀, Q₀, mvpoly_poly_tot_deg_le_lem_206, h₁, h₂, h₃, sumDef_264⟩ := mvpoly_poly_eq_lem_28 k hψ hreg hsum
  obtain ⟨l, hl₁, hl₂⟩ := ((k.core_arithmetic_eq_lem_20940 F F).2 ℂ b b').2.2 Φ i₁ i₂ mvpoly_poly_tot_deg_le_lem_206 hdis
  have htop := (((k.core_arithmetic_eq_lem_20940 F F).2 Φ i₁ i₂).2.1.1 mvpoly_poly_tot_deg_le_lem_206).2
  have c₁ : (l : Φ →+* ℂ).comp ((i₁ : F →+* Φ).comp ψ) = χ := by
    rw [← hb]; ext y; exact congrArg (fun f : F →ₐ[ArtinGaloisStruct462] ℂ => f (ψ y)) hl₁
  have c₂ : (l : Φ →+* ℂ).comp ((i₂ : F →+* Φ).comp ψ) = χ' := by
    rw [← hb']; ext y; exact congrArg (fun f : F →ₐ[ArtinGaloisStruct462] ℂ => f (ψ y)) hl₂
  have push := ((k.core_arithmetic_eq_lem_4442 K Φ A _).2.2.2 ℂ (l : Φ →+* ℂ) _ (hbase l)).2
  have e₁ : A.schemesCurvesDef_530 (l : Φ →+* ℂ) (hbase l) P₀ = P := by
    have := push _ _ h₁
    rw [c₁] at this
    exact ((k.core_arithmetic_eq_lem_4442 K ℂ A (ArtinGaloisStruct12 K)).1 χ hχ).unique this hP
  have e₂ : A.schemesCurvesDef_530 (l : Φ →+* ℂ) (hbase l) Q₀ = R := by
    have := push _ _ h₂
    rw [c₂] at this
    exact ((k.core_arithmetic_eq_lem_4442 K ℂ A (ArtinGaloisStruct12 K)).1 χ' hχ').unique this hR
  have matrix_linear_exists_lem_288 := push _ _ h₃
  rw [map_add, e₁, e₂] at matrix_linear_exists_lem_288
  have hsub : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range (l.comp i₁) ∪ Set.range (l.comp i₂)) ≤
      IntermediateField.adjoin ArtinGaloisStruct462 (Set.range χ ∪ Set.range χ') := by
    rw [hl₁, hl₂, IntermediateField.adjoin_le_iff]
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact IntermediateField.adjoin_le_iff.2 (Set.subset_union_left.trans (IntermediateField.subset_adjoin _ _)) (hbv z)
    · exact IntermediateField.adjoin_le_iff.2 (Set.subset_union_right.trans (IntermediateField.subset_adjoin _ _)) (h_submodule_mem_hyp_68 z)
  refine ⟨_, matrix_linear_exists_lem_288, fun y => hsub (matrix_linear_mem_lem_1868 i₁ i₂ l htop _), fun D hD => ?_⟩
  have h_inj_hyp_40 : AlgebraicIndependent ArtinGaloisStruct462 (χ' ∘ fun j => (m.coord j : A.SchemesCurvesStruct8)) := by
    rw [← hb']
    exact hreg.1.1.map' (f := b') b'.toRingHom.injective
  choose E _ hE using fun i : Fin A.dim => (h_step_hyp_12012 (Fin A.dim) _).1 ⊥ (fun j => if i = j then 1 else 0)
    (artin_galois_prop_lem_1724 h_inj_hyp_40)
  have hz : ∀ i j, D i ((l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j)))) = 0 := fun i j => by
    rw [show (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j))) = χ' (m.coord j) from RingHom.congr_fun c₂ _]
    exact hD i _
  have hz' : ∀ i j, E i ((l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j)))) = if i = j then 1 else 0 := fun i j => by
    rw [show (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ (m.coord j))) = χ' (m.coord j) from RingHom.congr_fun c₂ _]
    exact hE i j
  have h_step_hyp_14332 : ∀ i c, Fin.append D E i ((l : Φ →+* ℂ) (algebraMap ArtinGaloisStruct462 Φ c)) = 0 := fun i c => by
    rw [show (l : Φ →+* ℂ) (algebraMap ArtinGaloisStruct462 Φ c) = algebraMap ArtinGaloisStruct462 ℂ c from l.commutes c]
    exact Derivation.map_algebraMap _ _
  have h_subset_hyp_122 : ∀ (φ₁ φ' : Φ) (x₁ x' : Fin (A.dim + A.dim) → Φ), sum_eq_lem_32 ArtinGaloisStruct462 φ₁ x₁ = sum_eq_lem_32 ArtinGaloisStruct462 φ' x' →
      value_2 φ₁ x₁ (l : Φ →+* ℂ) (Fin.append D E) = value_2 φ' x' (l : Φ →+* ℂ) (Fin.append D E) :=
    fun φ₁ φ' x₁ x' => ((hV ArtinGaloisStruct462 Φ (A.dim + A.dim) φ₁ x₁ (l : Φ →+* ℂ) (Fin.append D E) 1 0).1 h_step_hyp_14332).1 φ' x'
  have coeff_ne_zero_of_val_lem : (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 hreg.2.1)
  have e₁ : value_2 (μ (ψ m.coeff) * i₂ (ψ m.coeff))
      (Fin.append (μ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) (l : Φ →+* ℂ) (Fin.append D E) =
      (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) *
        value_2 (m.coeff : A.SchemesCurvesStruct8) (fun j => m.coord j) ((l : Φ →+* ℂ).comp ((μ : F →+* Φ).comp ψ)) D :=
    matrix_linear_eq_lem_5512 _ _ _ _ _ _ _ hz hz'
  have e₂ : ∀ f : Φ, value_2 (f * i₂ (ψ m.coeff))
      (Fin.append (i₁ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) (l : Φ →+* ℂ) (Fin.append D E) =
      (l : Φ →+* ℂ) ((i₂ : F →+* Φ) (ψ m.coeff)) * value_2 f (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D :=
    fun f => matrix_linear_eq_lem_5512 _ _ _ _ _ _ _ hz hz'
  have v₁ : value_2 (i₁ (ψ m.coeff)) (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D =
      value_2 (m.coeff : A.SchemesCurvesStruct8) (fun j => m.coord j) χ D := by
    rw [← c₁]; rfl
  rcases sumDef_264 with h | h
  · left
    have := e₁.symm.trans ((h_subset_hyp_122 _ _ _ _ h).trans (e₂ _))
    rw [v₁] at this
    exact mul_left_cancel₀ coeff_ne_zero_of_val_lem this
  · right
    have h' : IsMatrixMatrixExistsPred26 μ i₂ (ψ m.coeff) (fun j => ψ (m.coord j)) = sum_eq_lem_32 ArtinGaloisStruct462
        (-i₁ (ψ m.coeff) * i₂ (ψ m.coeff))
        (Fin.append (i₁ ∘ fun j => ψ (m.coord j)) (i₂ ∘ fun j => ψ (m.coord j))) := by
      rw [h]; simp only [IsMatrixMatrixExistsPred26, sum_eq_lem_32, neg_mul, neg_smul]
    have := e₁.symm.trans ((h_subset_hyp_122 _ _ _ _ h').trans (e₂ _))
    have v₂ : value_2 (-i₁ (ψ m.coeff)) (i₁ ∘ fun j => ψ (m.coord j)) (l : Φ →+* ℂ) D =
        -value_2 (m.coeff : A.SchemesCurvesStruct8) (fun j => m.coord j) χ D := by
      rw [← v₁]; simp only [value_2, map_neg, neg_mul]
    rw [v₂] at this
    exact mul_left_cancel₀ coeff_ne_zero_of_val_lem this

end Arithmetic2.AbelianHeights.RelativeForm
