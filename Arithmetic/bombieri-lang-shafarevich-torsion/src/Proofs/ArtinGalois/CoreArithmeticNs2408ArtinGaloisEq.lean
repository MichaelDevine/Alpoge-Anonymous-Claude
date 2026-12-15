module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual

namespace PolynomialRingsNs112

variable {F Φ Ω : Type} [Field F] [Algebra ArtinGaloisStruct462 F] [Field Φ] [Algebra ArtinGaloisStruct462 Φ] [Field Ω] [Algebra ArtinGaloisStruct462 Ω] {g : ℕ}

theorem artin_galois_eq_lem_1156 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] {n : ℕ} (u ψ : K) (y : Fin n → K) :
    sum_eq_lem_32 ArtinGaloisStruct462 (u * ψ) y = u • sum_eq_lem_32 ArtinGaloisStruct462 ψ y :=
  mul_smul _ _ _

theorem matrix_linear_ne_zero_lem_174 (hB : MatrixLinearRelationsNs) {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] {n : ℕ} {ψ : K} {y : Fin n → K}
    (hy : AlgebraicIndependent ArtinGaloisStruct462 y) (hψ : ψ ≠ 0) : sum_eq_lem_32 ArtinGaloisStruct462 ψ y ≠ 0 := by
  rw [← mul_one ψ, artin_galois_eq_lem_1156]
  exact smul_ne_zero hψ ((hB ArtinGaloisStruct462 K n y).2.1.1 hy)

theorem abelian_heights_eq_lem_336 (hM : SchemesCurvesNs386) (l : Φ →ₐ[ArtinGaloisStruct462] Ω) {n : ℕ} {ψ₁ ψ₂ : Φ} {y₁ y₂ : Fin n → Φ}
    (h : sum_eq_lem_32 ArtinGaloisStruct462 ψ₁ y₁ = sum_eq_lem_32 ArtinGaloisStruct462 ψ₂ y₂) : sum_eq_lem_32 ArtinGaloisStruct462 (l ψ₁) (l ∘ y₁) = sum_eq_lem_32 ArtinGaloisStruct462 (l ψ₂) (l ∘ y₂) := by
  have h0 : ∑ j, sum_eq_lem_32 ArtinGaloisStruct462 ((![ψ₁, -ψ₂] : Fin 2 → Φ) j) ((![y₁, y₂] : Fin 2 → Fin n → Φ) j) = 0 := by
    rw [Fin.sum_univ_two]
    change sum_eq_lem_32 ArtinGaloisStruct462 ψ₁ y₁ + sum_eq_lem_32 ArtinGaloisStruct462 (-ψ₂) y₂ = 0
    rw [h]
    unfold sum_eq_lem_32
    rw [neg_smul, add_neg_cancel]
  have := (hM ArtinGaloisStruct462 Φ ArtinGaloisStruct462 Ω (RingHom.id ArtinGaloisStruct462) (l : Φ →+* Ω) n 2 ![ψ₁, -ψ₂] ![y₁, y₂]
    (RingHom.ext fun c => by simp)).1 h0
  rw [Fin.sum_univ_two] at this
  change sum_eq_lem_32 ArtinGaloisStruct462 (l ψ₁) (l ∘ y₁) + sum_eq_lem_32 ArtinGaloisStruct462 (l (-ψ₂)) (l ∘ y₂) = 0 at this
  unfold sum_eq_lem_32 at this ⊢
  rwa [map_neg, neg_smul, add_neg_eq_zero] at this

theorem artin_galois_eq_lem_7764 (hM : SchemesCurvesNs386) (l : Φ →ₐ[ArtinGaloisStruct462] Ω) {n : ℕ} {ψ₁ ψ₂ : Φ} {y₁ y₂ : Fin n → Φ} (c : ArtinGaloisStruct462)
    (h : sum_eq_lem_32 ArtinGaloisStruct462 ψ₁ y₁ = sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap ArtinGaloisStruct462 Φ c * ψ₂) y₂) :
    sum_eq_lem_32 ArtinGaloisStruct462 (l ψ₁) (l ∘ y₁) = algebraMap ArtinGaloisStruct462 Ω c • sum_eq_lem_32 ArtinGaloisStruct462 (l ψ₂) (l ∘ y₂) := by
  rw [abelian_heights_eq_lem_336 hM l h, map_mul, AlgHom.commutes, artin_galois_eq_lem_1156]

theorem artin_galois_eq_lem_7810 (l : Φ →ₐ[ArtinGaloisStruct462] Ω) (a b : F →ₐ[ArtinGaloisStruct462] Φ) (φ : F) (x : Fin g → F) :
    IsMatrixMatrixExistsPred26 (l.comp a) (l.comp b) φ x = sum_eq_lem_32 ArtinGaloisStruct462 (l (a φ * b φ)) (l ∘ Fin.append (a ∘ x) (b ∘ x)) := by
  have e : l ∘ Fin.append (a ∘ x) (b ∘ x) = Fin.append ((l.comp a) ∘ x) ((l.comp b) ∘ x) := by
    funext n
    refine Fin.addCases (fun k => ?_) (fun k => ?_) n
    · simp only [Function.comp_apply, Fin.append_left]; rfl
    · simp only [Function.comp_apply, Fin.append_right]; rfl
  rw [e, map_mul]
  rfl

def artinGaloisDef_52 (g : ℕ) : Fin (g + g) ≃ Bool × Fin g :=
  finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum (Fin g)).symm

theorem artin_galois_eq_lem_1748 (a b : F →ₐ[ArtinGaloisStruct462] Φ) (u v : Fin g → F) :
    (fun n => (cond (artinGaloisDef_52 g n).1 b a) (cond (artinGaloisDef_52 g n).1 v u (artinGaloisDef_52 g n).2)) =
      Fin.append (a ∘ u) (b ∘ v) := by
  funext n
  refine Fin.addCases (fun k => ?_) (fun k => ?_) n
  · simp only [artinGaloisDef_52, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Fin.append_left,
      Function.comp_apply]
    rfl
  · simp only [artinGaloisDef_52, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Function.comp_apply]
    rfl

theorem artin_galois_eq_lem_1874 (a b : F →ₐ[ArtinGaloisStruct462] Φ) (x : Fin g → F) :
    (fun n => (cond (artinGaloisDef_52 g n).1 b a) (x (artinGaloisDef_52 g n).2)) = Fin.append (a ∘ x) (b ∘ x) := by
  funext n
  refine Fin.addCases (fun k => ?_) (fun k => ?_) n
  · simp only [artinGaloisDef_52, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Fin.append_left,
      Function.comp_apply]
    rfl
  · simp only [artinGaloisDef_52, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Function.comp_apply]
    rfl

theorem artin_galois_prop_lem_1160 {a : F →ₐ[ArtinGaloisStruct462] Φ} {b : F →ₐ[ArtinGaloisStruct462] Φ} (ι : F →ₐ[ArtinGaloisStruct462] F) (h : PolynomialRingsNs102 a b) :
    PolynomialRingsNs102 (a.comp ι) b := fun n y hy =>
  h n (ι ∘ y) (hy.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 (ι : F →+* F).injective))

theorem lin_indep_prop_lem_4 {a b : F →ₐ[ArtinGaloisStruct462] Φ} (h : PolynomialRingsNs102 a b) {n : ℕ} {y : Fin n → F}
    (hy : LinearIndependent ArtinGaloisStruct462 y) :
    LinearIndependent (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range b)) (a ∘ y) := by
  letI := (b : F →+* Φ).toAlgebra
  have h' := h n y hy
  rw [Fintype.linearIndependent_iff] at h' ⊢
  intro c hc i
  have hle : IntermediateField.adjoin ArtinGaloisStruct462 (Set.range b) ≤ b.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact AlgHom.mem_fieldRange.2 ⟨z, rfl⟩)
  choose f hf using fun j => AlgHom.mem_fieldRange.1 (hle (c j).2)
  have core_arithmetic_eq_zero_lem_46 := h' f (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf] using hc)
  have hi := congrArg b (core_arithmetic_eq_zero_lem_46 i)
  rw [map_zero, hf i] at hi
  exact Subtype.ext hi

theorem artin_galois_prop_lem_8 (hPL : ConvexMeasurePiNs) {a b : F →ₐ[ArtinGaloisStruct462] Φ} (h : IsArtinGaloisPropPred150 a b) :
    PolynomialRingsNs88 (E := fun _ : Bool => F) fun j => cond j b a := by
  have hd : PolynomialRingsNs102 a b := (((hPL F F).2 Φ a b).2.1.1 h).1
  have hd' : PolynomialRingsNs102 b a := ((hPL F F).2 Φ a b).1 hd
  intro j n y hy
  dsimp only
  cases j
  · have e : (⋃ (j' : Bool) (_ : j' ≠ false), Set.range ⇑(cond j' b a)) = Set.range b := by ext; simp
    rw [e]
    exact lin_indep_prop_lem_4 hd hy
  · have e : (⋃ (j' : Bool) (_ : j' ≠ true), Set.range ⇑(cond j' b a)) = Set.range a := by ext; simp
    rw [e]
    exact lin_indep_prop_lem_4 hd' hy

theorem artin_galois_eq_lem_5068 (hPL : ConvexMeasurePiNs) {a b : F →ₐ[ArtinGaloisStruct462] Φ} (h : IsArtinGaloisPropPred150 a b) :
    IntermediateField.adjoin ArtinGaloisStruct462 (⋃ j : Bool, Set.range ⇑(cond j b a)) = ⊤ := by
  have e : (⋃ j : Bool, Set.range ⇑(cond j b a)) = Set.range a ∪ Set.range b := by
    ext; simp [Bool.exists_bool]
  rw [e]
  exact (((hPL F F).2 Φ a b).2.1.1 h).2

theorem artin_galois_prop_lem_1248 (hb : ArtinGaloisNs2996) (ha : ArtinGaloisNs1040) (hPL : ConvexMeasurePiNs) {a b : F →ₐ[ArtinGaloisStruct462] Φ}
    (h : IsArtinGaloisPropPred150 a b) {φ : F} {x : Fin g → F} (hr : LinearRecurrenceNs φ x) :
    LinearRecurrenceNs (a φ * b φ) (Fin.append (a ∘ x) (b ∘ x)) := by
  obtain ⟨hx, hφ, hσ⟩ := hr
  have hB : LinearRecurrenceNs4 ArtinGaloisStruct462 (fun n => (cond (artinGaloisDef_52 g n).1 b a) (x (artinGaloisDef_52 g n).2)) :=
    hb Bool (fun _ => F) Φ (fun j => cond j b a) g (g + g) (artinGaloisDef_52 g) (fun _ => φ) (fun _ => x)
      (artin_galois_prop_lem_8 hPL h) (artin_galois_eq_lem_5068 hPL h) (fun _ => hx) (fun _ => hφ)
  have hA : ∀ σ : ArtinGaloisStruct462 →+* ℂ, (∀ _ : Bool, IsCoeffEqPred6 σ φ x < ⊤) →
      IsCoeffEqPred6 σ (∏ j : Bool, (cond j b a) φ) (fun n => (cond (artinGaloisDef_52 g n).1 b a) (x (artinGaloisDef_52 g n).2)) =
        ∏ _j : Bool, IsCoeffEqPred6 σ φ x :=
    ha Bool (fun _ => F) Φ (fun j => cond j b a) g (g + g) (artinGaloisDef_52 g) (fun _ => φ) (fun _ => x)
      (artin_galois_prop_lem_8 hPL h) (artin_galois_eq_lem_5068 hPL h) (fun _ => hx) (fun _ => hφ)
  rw [artin_galois_eq_lem_1874] at hB hA
  have e : a φ * b φ = ∏ j : Bool, (cond j b a) φ := by simp [Fintype.prod_bool, mul_comm]
  refine ⟨hB, mul_ne_zero ((map_ne_zero a).2 hφ) ((map_ne_zero b).2 hφ), fun σ => ?_⟩
  rw [e, hA σ fun _ => (hσ σ).2, Fintype.prod_bool]
  exact ⟨ENNReal.mul_pos (hσ σ).1.ne' (hσ σ).1.ne', ENNReal.mul_lt_top (hσ σ).2 (hσ σ).2⟩

theorem artin_galois_eq_lem_9458 (h_step_hyp_12104 : SchemesCurvesNs56) {φ : F} {x : Fin g → F} (hx : LinearRecurrenceNs4 ArtinGaloisStruct462 x) (hφ : φ ≠ 0)
    {ι : F →ₐ[ArtinGaloisStruct462] F} {k : F} (hk : sum_eq_lem_32 ArtinGaloisStruct462 (ι φ) (ι ∘ x) = sum_eq_lem_32 ArtinGaloisStruct462 k x) (α β : F →ₐ[ArtinGaloisStruct462] Φ) :
    IsMatrixMatrixExistsPred26 α (β.comp ι) φ x = β (k / φ) • IsMatrixMatrixExistsPred26 α β φ x := by
  have hP : sum_eq_lem_32 ArtinGaloisStruct462 (∏ j : Bool, (cond j β α) (cond j k φ))
      (fun n => (cond (artinGaloisDef_52 g n).1 β α) (x (artinGaloisDef_52 g n).2)) =
      sum_eq_lem_32 ArtinGaloisStruct462 (∏ j : Bool, (cond j β α) (cond j (ι φ) φ))
        (fun n => (cond (artinGaloisDef_52 g n).1 β α) (cond (artinGaloisDef_52 g n).1 (ι ∘ x) x (artinGaloisDef_52 g n).2)) :=
    h_step_hyp_12104 Bool (fun _ => F) Φ (fun j => cond j β α) g (g + g) (artinGaloisDef_52 g) (fun j => cond j k φ)
      (fun j => cond j (ι φ) φ) (fun _ => x) (fun j => cond j (ι ∘ x) x) (fun _ => hx)
      (fun j => by cases j; exacts [rfl, hk.symm])
  rw [artin_galois_eq_lem_1874, artin_galois_eq_lem_1748] at hP
  simp only [Fintype.prod_bool, cond_true, cond_false] at hP
  have hβ : β k = β (k / φ) * β φ := by rw [← map_mul, div_mul_cancel₀ k hφ]
  change sum_eq_lem_32 ArtinGaloisStruct462 (α φ * β (ι φ)) (Fin.append (α ∘ x) (β ∘ (ι ∘ x))) = _
  rw [mul_comm, ← hP, hβ, IsMatrixMatrixExistsPred26, ← artin_galois_eq_lem_1156]
  congr 1
  ring

end PolynomialRingsNs112

open PolynomialRingsNs112 in
public theorem artin_galois_eq_lem_5588 : IsCoreArithmeticEqPred1314 := by
  intro hF hPL hT F _ _ G s g φ x Φ _ _ i₁ i₂ φ' x' hr mvpoly_poly_tot_deg_le_lem_206 hS
  have hx : LinearRecurrenceNs4 ArtinGaloisStruct462 x := hr.1
  have hφ : φ ≠ 0 := hr.2.1
  have hB := hF.core_arithmetic_eq_lem_16476
  have hM := hF.core_arithmetic_eq_lem_5192
  obtain ⟨τ, -, hμ, h_step_hyp_56212⟩ := hT F G s g x F Φ i₁ i₂ (AlgHom.id ArtinGaloisStruct462 F) hx mvpoly_poly_tot_deg_le_lem_206
  rw [AlgHom.comp_id] at h_step_hyp_56212
  generalize (τ : Φ →ₐ[ArtinGaloisStruct462] Φ).comp i₁ = μ at hμ h_step_hyp_56212
  have R₁ := artin_galois_prop_lem_1248 hF.core_arithmetic_eq_lem_3488 hF.core_arithmetic_eq_lem_10178 hPL mvpoly_poly_tot_deg_le_lem_206 hr
  have R₂ := artin_galois_prop_lem_1248 hF.core_arithmetic_eq_lem_3488 hF.core_arithmetic_eq_lem_10178 hPL hμ hr
  obtain ⟨c₁, hc₁⟩ := (hS.2.2 _ _).1 R₁
  obtain ⟨c₂, hc₂⟩ := (hS.2.2 _ _).1 R₂
  have P₁ : sum_eq_lem_32 ArtinGaloisStruct462 (i₁ φ * i₂ φ) (Fin.append (i₁ ∘ x) (i₂ ∘ x)) ≠ 0 := matrix_linear_ne_zero_lem_174 hB R₁.1.1 R₁.2.1
  have h_ne_zero_hyp_634 : c₁ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, ← zero_mul (0 : Φ), artin_galois_eq_lem_1156 (0 : Φ), zero_smul] at hc₁
    exact P₁ hc₁
  have h_step_hyp_33166 : sum_eq_lem_32 ArtinGaloisStruct462 (μ φ * i₂ φ) (Fin.append (μ ∘ x) (i₂ ∘ x)) =
      sum_eq_lem_32 ArtinGaloisStruct462 (algebraMap ArtinGaloisStruct462 Φ (c₂ / c₁) * (i₁ φ * i₂ φ)) (Fin.append (i₁ ∘ x) (i₂ ∘ x)) := by
    rw [hc₂, artin_galois_eq_lem_1156 (algebraMap ArtinGaloisStruct462 Φ c₂), artin_galois_eq_lem_1156 (algebraMap ArtinGaloisStruct462 Φ (c₂ / c₁)), hc₁,
      artin_galois_eq_lem_1156 (algebraMap ArtinGaloisStruct462 Φ c₁), smul_smul, ← map_mul, div_mul_cancel₀ c₂ h_ne_zero_hyp_634]
  have carry : ∀ {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] (a b c : F →ₐ[ArtinGaloisStruct462] Ω), PolynomialRingsNs102 a b →
      G.pt c = G.pt a + G.pt b → IsMatrixMatrixExistsPred26 c b φ x = algebraMap ArtinGaloisStruct462 Ω (c₂ / c₁) • IsMatrixMatrixExistsPred26 a b φ x := by
    intro Ω _ _ a b c hd hc
    obtain ⟨l, rfl, rfl⟩ := ((hPL F F).2 Ω a b).2.2 Φ i₁ i₂ mvpoly_poly_tot_deg_le_lem_206 hd
    have polynomial_rings_eq_lem_148 : c = l.comp μ := G.injective _ _ (by
      rw [hc, ← G.map_pt l i₁, ← G.map_pt l i₂, ← G.map_pt l μ, h_step_hyp_56212, map_add])
    subst polynomial_rings_eq_lem_148
    rw [artin_galois_eq_lem_7810 l μ i₂ φ x, artin_galois_eq_lem_7810 l i₁ i₂ φ x]
    exact artin_galois_eq_lem_7764 hM l _ h_step_hyp_33166
  obtain ⟨ι, hι⟩ := G.neg
  obtain ⟨k, hk, -⟩ := ((hB ArtinGaloisStruct462 F g x).2.2 hx).1 (sum_eq_lem_32 ArtinGaloisStruct462 (ι φ) (ι ∘ x))
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rintro rfl
    rw [← zero_mul (0 : F), artin_galois_eq_lem_1156 (0 : F), zero_smul] at hk
    exact matrix_linear_ne_zero_lem_174 hB (hx.1.map' (ι : F →+* F).injective) ((map_ne_zero ι).2 hφ) hk
  have h_step_hyp_1354 : PolynomialRingsNs102 μ i₂ := (((hPL F F).2 Φ μ i₂).2.1.1 hμ).1
  have hd' : PolynomialRingsNs102 μ (i₂.comp ι) :=
    ((hPL F F).2 Φ (i₂.comp ι) μ).1 (artin_galois_prop_lem_1160 ι (((hPL F F).2 Φ μ i₂).1 h_step_hyp_1354))
  have h_step_hyp_36812 : G.pt i₁ = G.pt μ + G.pt (i₂.comp ι) := by
    rw [h_step_hyp_56212, ← G.map_pt i₂ ι, hι, map_neg, G.map_pt i₂ (AlgHom.id ArtinGaloisStruct462 F), AlgHom.comp_id, add_neg_cancel_right]
  have K := carry μ (i₂.comp ι) i₁ hd' h_step_hyp_36812
  rw [artin_galois_eq_lem_9458 hF.core_arithmetic_eq_lem_23826 hx hφ hk i₁ i₂, artin_galois_eq_lem_9458 hF.core_arithmetic_eq_lem_23826 hx hφ hk μ i₂]
    at K
  have key₁ : IsMatrixMatrixExistsPred26 μ i₂ φ x = algebraMap ArtinGaloisStruct462 Φ (c₂ / c₁) • IsMatrixMatrixExistsPred26 i₁ i₂ φ x :=
    h_step_hyp_33166.trans (artin_galois_eq_lem_1156 _ _ _)
  rw [key₁, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at K
  have hu : i₂ (k / φ) ≠ 0 := (map_ne_zero i₂).2 (div_ne_zero core_arithmetic_exists_lem_758 hφ)
  have hε : c₂ / c₁ * (c₂ / c₁) = 1 := by
    have h0 := (smul_eq_zero.1 K).resolve_right P₁
    have h1 : i₂ (k / φ) * (1 - algebraMap ArtinGaloisStruct462 Φ (c₂ / c₁ * (c₂ / c₁))) = 0 := by
      rw [map_mul, ← h0]; ring
    have h2 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hu)
    exact (algebraMap ArtinGaloisStruct462 Φ).injective (by rw [← h2, map_one])
  refine ⟨hx, hφ, ?_⟩
  intro Ω _ _ a b c hab hc
  show IsMatrixMatrixExistsPred26 c b φ x = IsMatrixMatrixExistsPred26 a b φ x ∨ IsMatrixMatrixExistsPred26 c b φ x = -IsMatrixMatrixExistsPred26 a b φ x
  rw [carry a b c (((hPL F F).2 Ω a b).2.1.1 hab).1 hc]
  rcases mul_self_eq_one_iff.1 hε with h | h
  · left; rw [h, map_one, one_smul]
  · right; rw [h, map_neg, map_one, neg_one_smul]

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
