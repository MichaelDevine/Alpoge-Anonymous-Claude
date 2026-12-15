module
public import Proofs.ArtinGalois.LocMvpolyPolyPrime
public import Proofs.WittSubspace.WittSubspaceNs482WittSubspaceNs778
public import Proofs.ArtinGalois.LocArtinGaloisEqPart2
public import Proofs.WittSubspace.LocWittSubspaceEq
public import Proofs.PolynomialRings.LocAgreeArtinGaloisEq

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.Loc
open Polynomial NumberField Arithmetic2.WittSubspaceWeightNs10.Core

def IsGaloisCardNeZeroPred2 (δ k₁ k₂ cN : ℕ) : Prop :=
  ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : ArtinGaloisNs950 ℚ η ζ)
    (S : 𝒞.ConvexMeasureNs1308 (algebraMap ℚ L) A E) (a₀ : A) (schemes_curves_eq_lem_2522 : Bool) (Ps : Finset ℕ) (w : ℕ → CoreArithmeticInjNs2 L) (MatrixLinearNs1248 : ℕ → ℕ),
    Nat.card (L ≃ₐ[ℚ] L) ≤ δ → Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → 𝒞.D ≠ 0 →
    let v : ℚ[X] → L → L := fun a x => aeval x a / (𝒞.D : L)
    (∀ q ∈ Ps, Over (w q) q ∧ Bounded2 S.Θ (w q) q (MatrixLinearNs1248 q) ∧ (∀ i, Bounded2 (S.ρ i) (w q) q (MatrixLinearNs1248 q)) ∧
      (∀ a, ArtinGaloisNs3068 (w q) q (-MatrixLinearNs1248 q) (v 𝒞.be (S.Θ a)) ∧ ∀ j, ArtinGaloisNs3068 (w q) q (-MatrixLinearNs1248 q) (v (𝒞.y j) (S.Θ a))) ∧
      (∀ i σ, ArtinGaloisNs3068 (w q) q (-MatrixLinearNs1248 q) (v (𝒞.submoduleDef_176 i) (S.ρ i σ))) ∧
      (∀ j, ArtinGaloisNs3068 (w q) q 0 (v (𝒞.y j) (S.Θ a₀))) ∧ (∀ i, ArtinGaloisNs3068 (w q) q 0 (v (𝒞.submoduleDef_176 i) (S.ρ i (S.s i a₀)))) ∧
      (w q).valuation L ((q : L) ^ MatrixLinearNs1248 q) ≤ (w q).valuation L (v 𝒞.be (S.Θ a₀)) ∧
      (schemes_curves_eq_lem_2522 = false → δ < q ∧ ∀ i, ArtinGaloisNs1938 (w q) (S.ρ i (S.s i a₀)))) →
    ∃ θ e' e vp β, ConvexMeasurePermNs δ (cN * (1 + ∑ q ∈ Ps, (MatrixLinearNs1248 q + 1) * Real.log q)) θ e' e vp β ∧
      (S.artinGaloisDef_14 θ e' e vp β).GeneralPosition k₂ ∧ ∀ q ∈ Ps,
        (∀ T, (S.artinGaloisDef_14 θ e' e vp β).MatrixLinearNs364 T → T.ConvexMeasureSitesNs2 k₁ k₂ → ∀ t ∈ T.forms, ArtinGaloisNs3068 (w q) q 0 t) ∧
        matrix_linear_eventually_lem_124 (w q) q (v 𝒞.be (S.Θ a₀)) - 1 - artinGaloisDef_152 δ schemes_curves_eq_lem_2522 * (k₁ + 1) ≤ padicValRat q β

def IsGaloisCardNeZeroPred (δ k₁ k₂ c cN : ℕ) : Prop :=
  ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : ArtinGaloisNs950 ℚ η ζ)
    (S : 𝒞.ConvexMeasureNs1308 (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.submoduleDef_176 i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.submoduleDef_176 i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, ConvexMeasurePermNs δ (cN * (B + 1)) θ e' e vp β ∧ (S.artinGaloisDef_14 θ e' e vp β).GeneralPosition k₂ ∧
      (∀ T, (S.artinGaloisDef_14 θ e' e vp β).MatrixLinearNs364 T → T.ConvexMeasureSitesNs2 k₁ k₂ → ∀ t ∈ T.forms, ‖τ t‖ ≤ Real.exp (cN * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀)

open WittSubspaceNs482 in
theorem artin_galois_prop_lem_1464 (h_step_hyp_41950 : IsPrimePrimeEqPred) (h_step_hyp_9082 : GaloisCardDegStruct) (h_step_hyp_51614 : GaloisCardDegStruct2) (h_step_hyp_40702 : LogCardDegStruct) (δ k₁ : ℕ) {k₂ : ℕ}
    (hk₂ : 0 < k₂) : IsGaloisCardNeZeroPred2 δ k₁ k₂ (IsAbelianHeightsLePred38 δ k₁) := by
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ schemes_curves_eq_lem_2522 Ps w B hn hA hE hD v h
  have hδ : 0 < δ := (Fintype.card_pos_iff.2 ⟨a₀⟩).trans_le hA
  have hs : ∀ q ∈ Ps, q.Prime := fun q hq => (h q hq).1.1
  have hDL : algebraMap ℚ L 𝒞.D ≠ 0 := (_root_.map_ne_zero _).2 hD
  obtain ⟨C₀, hC, hC₁, hC₂⟩ : ∃ C₀ : ℕ, (C₀ = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨ C₀ = 0 ∧ schemes_curves_eq_lem_2522 = false) ∧
      C₀ ≤ (δ + 1) ^ 4 ∧ δ * C₀ ≤ artinGaloisDef_152 δ schemes_curves_eq_lem_2522 := by
    cases schemes_curves_eq_lem_2522
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨_, Or.inl rfl, by gcongr, by rw [artinGaloisDef_152, if_pos rfl]; gcongr⟩
  have ha : ∀ q ∈ Ps, δ ≤ artinGaloisDef_152 δ schemes_curves_eq_lem_2522 ∨ δ < q := fun q hq => by
    rcases Bool.eq_false_or_eq_true schemes_curves_eq_lem_2522 with hc | hc
    · exact Or.inl (by rw [artinGaloisDef_152, if_pos hc]; exact Nat.le_mul_of_pos_right _ (by positivity))
    · exact Or.inr ((h q hq).2.2.2.2.2.2.2.2 hc).1
  have hsep : ∀ i q, C₀ + 1 + Fintype.card (E i) ^ 2 * (2 * B q + 1) ≤ abelianHeightsDef_834 δ (B q) := fun i q => by
    have := hE i
    rw [abelianHeightsDef_834]
    gcongr
  choose θ h_eq_hyp_7786 h_log_height_hyp_22 _ h_step_hyp_23456 hθ using fun i => card_deg_sum_lt_lem h_step_hyp_9082 h_step_hyp_41950 h_step_hyp_40702 (S.abelianHeightsDef_694 i (S.s i a₀)) Ps w B
    (fun _ => C₀) fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i, hC.imp_right fun hc =>
      ⟨hc.1, hn.trans_lt ((h q hq).2.2.2.2.2.2.2.2 hc.2).1, ((h q hq).2.2.2.2.2.2.2.2 hc.2).2 i⟩⟩
  choose e' hed h_step_hyp_53952 he0 matrix_linear_eq_zero_lem_1192 using fun i => log_card_deg_ne_zero_lem h_step_hyp_51614 h_step_hyp_40702 (S.abelianHeightsDef_694 i (S.s i a₀)) Ps w B
    fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i⟩
  have psum := fun (e : ℚ[X]) q hq => sum_prop_of_card_lem_4 (h q hq).1 (fun a => aeval (S.Θ a) e)
    ((S.abelianHeightsDef_212 a₀).MatrixLinearExpansionNs (w q)) (a₀ := a₀) ⟨AlgEquiv.refl, fun _ => rfl, rfl⟩ (N := abelianHeightsDef_690 δ (B q)) hA
    (by rw [abelianHeightsDef_690]; omega) (ha q hq) hk₂
  obtain ⟨e, hd, hh, coeff_ne_zero_of_val_lem, he⟩ : ∃ e : ℚ[X], e.degree < δ ∧
      (∀ k, Height.logHeight₁ (e.coeff k) ≤ IsAbelianHeightsLePred38 δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q)) ∧
      ∑ a, aeval (S.Θ a) e ^ k₂ ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, ArtinGaloisNs3068 (w q) q 0 (aeval (S.Θ a) e) ∧
        ((S.abelianHeightsDef_212 a₀).MatrixLinearExpansionNs (w q) a → ArtinGaloisNs3068 (w q) q (abelianHeightsDef_690 δ (B q)) (aeval (S.Θ a) e - 1)) ∧
        (¬ (S.abelianHeightsDef_212 a₀).MatrixLinearExpansionNs (w q) a → ArtinGaloisNs3068 (w q) q (abelianHeightsDef_690 δ (B q)) (aeval (S.Θ a) e)) := by
    rcases Ps.eq_empty_or_nonempty with hP | ⟨q, hq⟩
    · refine ⟨1, by rw [degree_one]; exact_mod_cast hδ, fun k => ?_, ?_, by simp [hP]⟩
      · rw [coeff_one, hP]
        split_ifs <;> simp
      · simpa using (Fintype.card_pos_iff.2 ⟨a₀⟩).ne'
    · obtain ⟨e, hd, hh, he⟩ := log_card_deg_lt_lem h_step_hyp_51614 h_step_hyp_40702 (S.abelianHeightsDef_212 a₀) Ps w B (fun q => abelianHeightsDef_690 δ (B q))
        fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩
      exact ⟨e, hd.trans_le (by exact_mod_cast hA), log_height_coeff_prop_of_poly_lem k₁ hA (fun _ => le_rfl) hh,
        (psum e q hq (he q hq)).matrix_linear_ne_zero_lem_18 (h q hq).1, he⟩
  let m : ℕ → ℤ := fun q => ⌊matrix_linear_eventually_lem_124 (w q) q (v 𝒞.be (S.Θ a₀))⌋
  have hm : ∀ q ∈ Ps, ArtinGaloisNs3068 (w q) q (m q) (v 𝒞.be (S.Θ a₀)) ∧ -(B q : ℤ) ≤ m q ∧ m q ≤ B q := fun q hq => by
    have h1 : WittSubspaceNs778 (w q) q (B q) (v 𝒞.be (S.Θ a₀)) := by
      rw [WittSubspaceNs778, zpow_natCast, ← map_pow]
      exact (h q hq).2.2.2.2.2.2.2.1
    have h2 := val_le_lem_292 (h q hq).1 (h1.matrix_linear_ne_zero_lem_18 (h q hq).1)
    refine ⟨artin_galois_iff_lem_16.2 h2, abelian_heights_le_lem_456 (h q hq).1 (h1.matrix_linear_ne_zero_lem_18 (h q hq).1) ((h q hq).2.2.2.1 a₀).1, ?_⟩
    by_contra hlt
    exact (abelian_heights_lt_lem_48 (val_ne_zero_lem_44 (h q hq).1) (val_lt_of_prime_spectrum_ideal_norm_lem_2 (h q hq).1)
      (not_le.1 hlt)).not_ge (le_trans h1 h2)
  have hK : (artinGaloisDef_152 δ schemes_curves_eq_lem_2522 : ℤ) * (k₁ + 1) + 1 ≤ IsAbelianHeightsLePred38 δ k₁ := by exact_mod_cast witt_subspace_le_lem_76 δ k₁ schemes_curves_eq_lem_2522
  have ha0 : (0 : ℤ) ≤ artinGaloisDef_152 δ schemes_curves_eq_lem_2522 := Int.natCast_nonneg _
  have hak : (0 : ℤ) ≤ artinGaloisDef_152 δ schemes_curves_eq_lem_2522 * k₁ := by positivity
  have h_step_hyp_46810 : ∀ q, (B q : ℤ) ≤ IsAbelianHeightsLePred38 δ k₁ * B q := fun q =>
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by linarith)
  have hP0 := fun n => (_root_.map_ne_zero (algebraMap ℚ L)).2 (padic_val_prime_ne_zero_lem (fun q hq => (hs q hq).ne_zero) n)
  refine ⟨θ, e', e, finPlaceIdealCoprimeDef Ps fun _ => artinGaloisDef_152 δ schemes_curves_eq_lem_2522, finPlaceIdealCoprimeDef Ps fun q => m q - artinGaloisDef_152 δ schemes_curves_eq_lem_2522 * (k₁ + 1),
    ⟨?_, log_height_log_le_of_prime_abs_lem hs fun q _ => ?_, log_height_log_le_of_prime_abs_lem hs fun q hq => ?_⟩,
    ⟨hDL, hP0 _, hP0 _, h_step_hyp_23456, he0, coeff_ne_zero_of_val_lem⟩, fun q hq => ⟨fun T hF hT => ?_, ?_⟩⟩
  · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · exact ⟨(h_eq_hyp_7786 i).trans_le (by exact_mod_cast hE i), log_height_coeff_prop_of_poly_lem k₁ (hE i) (fun q => (hsep i q).trans (by
        have := Nat.le_mul_of_pos_left (abelianHeightsDef_834 δ (B q)) hδ
        rw [abelianHeightsDef_690]
        omega)) (h_log_height_hyp_22 i)⟩
    · exact ⟨(hed i).trans_le (by exact_mod_cast hE i), log_height_coeff_prop_of_poly_lem k₁ (hE i) (fun q => by
        rw [abelianHeightsDef_690]
        omega) (h_step_hyp_53952 i)⟩
    · exact ⟨hd, hh⟩
  · rw [abs_of_nonneg ha0]
    linarith [h_step_hyp_46810 q, Int.natCast_nonneg (B q)]
  · obtain ⟨-, h1, h2⟩ := hm q hq
    rw [abs_le]
    constructor <;> linarith [h_step_hyp_46810 q]
  · obtain ⟨hq', -, -, hb, h_eq_hyp_7932, hy₀, hz₀, -⟩ := h q hq
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := hF
    have div : ∀ {x y : L}, algebraMap ℚ L 𝒞.D * x = y → x = y / (𝒞.D : L) := fun hxy => by
      rw [← hxy, ← eq_ratCast (algebraMap ℚ L), mul_div_cancel_left₀ _ hDL]
    have h_step_hyp_20326 : ∀ i σ, T.mvpolyPolyDef_720 i σ = aeval (S.ρ i σ) (θ i) := fun i σ => (f₄ i σ).1
    have h_step_hyp_57448 : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => (f₄ i σ).2.1
    have complexAnalyticDef_58 : ∀ i σ, T.z i σ = v (𝒞.submoduleDef_176 i) (S.ρ i σ) := fun i σ => div (f₄ i σ).2.2
    have h_step_hyp_25758 : ∀ a, T.tensor_liouville_eq_lem a = aeval (S.Θ a) e := fun a => (f₅ a).1
    have h_step_hyp_44374 : ∀ a, T.be a = v 𝒞.be (S.Θ a) := fun a => div (f₅ a).2.1
    have mvpolyPolyMvpolyDef_202 : ∀ j a, T.y j a = v (𝒞.y j) (S.Θ a) := fun j a => div ((f₅ a).2.2 j)
    have witt_subspace_eq_of_mvpoly_poly_lem_484 : (w q).valuation L T.vp = (w q).valuation L (q : L) ^ (artinGaloisDef_152 δ schemes_curves_eq_lem_2522 : ℤ) :=
      f₂ ▸ val_eq_of_prime_lem_10 hs _ hq' hq
    have eβ : (w q).valuation L T.β = (w q).valuation L (q : L) ^ (m q - artinGaloisDef_152 δ schemes_curves_eq_lem_2522 * (k₁ + 1)) :=
      f₃ ▸ val_eq_of_prime_lem_10 hs _ hq' hq
    refine val_le_lem_138 T hq' hT (a := artinGaloisDef_152 δ schemes_curves_eq_lem_2522) (B := B q) (G := δ * abelianHeightsDef_834 δ (B q))
      (N := abelianHeightsDef_690 δ (B q)) (m := m q) ((S.abelianHeightsDef_212 a₀).MatrixLinearExpansionNs (w q)) (fun i => (S.abelianHeightsDef_694 i (S.s i a₀)).MatrixLinearExpansionNs (w q))
      (fun i a ha => by rw [f₁]; exact S.abelian_heights_prop_lem_538 ha i) (by rw [abelianHeightsDef_690]; omega) (hm q hq).2.2
      (fun i σ => h_step_hyp_20326 i σ ▸ (hθ i q hq).1 σ) (fun i σ => h_step_hyp_57448 i σ ▸ matrix_linear_eq_zero_lem_1192 i q hq σ)
      (fun i σ => complexAnalyticDef_58 i σ ▸ ⟨fun hn => witt_subspace_prop_lem_166 _ hn _ _ (hz₀ i), h_eq_hyp_7932 i σ⟩) (fun i σ => ⟨fun hn => ?_, ?_⟩)
      (fun a => h_step_hyp_25758 a ▸ ⟨(he q hq a).1, (he q hq a).2.2⟩)
      (fun j a => mvpolyPolyMvpolyDef_202 j a ▸ ⟨fun hn => witt_subspace_prop_lem_166 _ hn _ _ (hy₀ j), (hb a).2 j⟩)
      (fun a => h_step_hyp_44374 a ▸ ⟨fun hn => witt_subspace_prop_lem_166 _ hn _ _ (hm q hq).1, (hb a).1⟩) (artin_galois_iff_lem_16.2 witt_subspace_eq_of_mvpoly_poly_lem_484.le) ?_ ?_
    · refine prod_mem_of_card_lem_10 hq' _ σ (hE i) hC₂ fun j hj => ?_
      rw [h_step_hyp_20326, h_step_hyp_20326]
      exact witt_subspace_prop_lem_26 _ hn hj _ (hθ i q hq).2.2
    · refine prod_mem_of_card_lem_10 hq' _ σ (hE i) (Nat.mul_le_mul_left δ (hsep i q)) fun j hj => ?_
      rw [h_step_hyp_20326, h_step_hyp_20326]
      exact (not_le.1 (mt artin_galois_iff_lem_16.2 ((hθ i q hq).2.1 σ j hj.symm))).le
    · rw [WittSubspaceNs778, map_mul, map_pow, witt_subspace_eq_of_mvpoly_poly_lem_484, eβ, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (val_ne_zero_lem_44 hq')]
      exact val_le_lem_62 hq' (by push_cast; omega)
    · simp only [h_step_hyp_25758]
      exact psum e q hq (he q hq)
  · rw [padic_val_eq_of_prime_lem_18 hs _ hq]
    push_cast
    linarith [Int.sub_one_lt_floor (matrix_linear_eventually_lem_124 (w q) q (v 𝒞.be (S.Θ a₀)))]

variable {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] {𝒜 : WittSubspaceNs1056 γ (σ ⊕ ν) η ζ φ} {δ k k₁ k₂ M N : ℕ}
  {D' : MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ} {b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ ArtinGaloisStruct252 ν ζ φ δ)) ℤ}

theorem artin_galois_prop_of_card_lem_68 {sum_eq_lem_1098 cN : ℕ} (core_arithmetic_eq_lem_4516 : IsGaloisLogCardExistsPred 𝒜 δ k 𝒜.inf sum_eq_lem_1098) (h_le_hyp_2026 : IsGaloisCardNeZeroPred δ k₁ k₂ (Fintype.card η + Fintype.card ζ) cN)
    (h_step_hyp_21358 : IsArtinGaloisPropPred28 (mvpolyPolyDef_878 𝒜 δ none) k₁ k₂ D' N b) : IsMvpolyPolyPropPred100 𝒜 δ k N D' b (cN * (sum_eq_lem_1098 + 1)) := by
  intro J c t L _ _ _ ϑ τ h matrix_linear_exists_lem_288 hh hy hz
  obtain ⟨A, E, _, _, _, S, a₀, _, hΘ, hA, hE, -, -, -, hτ⟩ := core_arithmetic_eq_lem_4516 J c t L ϑ matrix_linear_exists_lem_288
  obtain ⟨h_step_hyp_36900, h_step_hyp_35584, h_step_hyp_24756⟩ := hτ τ
  have matrix_eq_zero_lem_168 : 1 ≤ J := matrix_linear_exists_lem_288.size.1
  have hD : (artinGaloisDef_318 𝒜 𝒜.inf c t).D ≠ 0 := matrix_linear_exists_lem_288.conjecture_proved_entry.2.1
  have hxi : ∀ i, S.ρ i (S.s i a₀) = 𝒜.convexMeasureDef_152 c t ϑ 𝒜.inf i := by
    intro i
    rw [← S.mvpolyPolyDef_720 i a₀, hΘ]
    exact artin_galois_eq_of_mvpoly_poly_lem_292 c t _ ϑ
  have zmodDef_48 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (x : L),
      aeval x (P.map (mvpolyPolyDef_454 c t)) / (((artinGaloisDef_318 𝒜 𝒜.inf c t).D : ℚ) : L) =
        zmodDef_250 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) x P / mvpolyPolyDef_454 c (WittSubspaceNs1056.IsConvexMeasureExistsPred2 t L) 𝒜.D := fun P x =>
    congrArg₂ (· / ·) (by rw [aeval_def]; exact artin_galois_eq_of_mvpoly_poly_lem_292 c t P x) (polynomial_rings_eq_of_mvpoly_poly_lem_208 c t 𝒜.D)
  have mvpolyPolyDef_1426 : ∀ j, ‖τ (aeval (S.Θ a₀) ((artinGaloisDef_318 𝒜 𝒜.inf c t).y j) / (((artinGaloisDef_318 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤
      Real.exp h := fun j => by
    rw [hΘ]; exact (congrArg (fun z => ‖τ z‖) (zmodDef_48 _ ϑ)).le.trans (hy j)
  have zmodZmodDef_140 : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) ((artinGaloisDef_318 𝒜 𝒜.inf c t).submoduleDef_176 i) /
      (((artinGaloisDef_318 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤ Real.exp h := fun i => by
    rw [hxi i]; exact (congrArg (fun z => ‖τ z‖) (zmodDef_48 _ _)).le.trans (hz i)
  have hbe : aeval (S.Θ a₀) (artinGaloisDef_318 𝒜 𝒜.inf c t).be / (((artinGaloisDef_318 𝒜 𝒜.inf c t).D : ℚ) : L) =
      𝒜.wittSubspaceDef_30 c t ϑ 𝒜.inf := by
    rw [hΘ]; exact zmodDef_48 _ ϑ
  obtain ⟨θ, e', e, vp, β, h_step_hyp_12804, h_step_hyp_20206, h_eq_hyp_862, hβ⟩ :=
    h_le_hyp_2026 L η ζ A E (artinGaloisDef_318 𝒜 𝒜.inf c t) S a₀ τ (sum_eq_lem_1098 * J) h hA hE le_rfl hD
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hh h_step_hyp_36900 h_step_hyp_35584 h_step_hyp_24756 mvpolyPolyDef_1426 zmodZmodDef_140
  have IsPolyCoeffNatDegLePred6 : ∀ p ∈ Set.range θ ∪ Set.range e' ∪ {e}, p.degree < δ := fun p hp => (h_step_hyp_12804.1 p hp).1
  have key : (cN : ℝ) * (sum_eq_lem_1098 * J + 1) ≤ ((cN * (sum_eq_lem_1098 + 1) : ℕ) : ℝ) * J := by
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg sum_eq_lem_1098 : (0 : ℝ) ≤ sum_eq_lem_1098)]
  have h_ne_zero_hyp_1696 : β ≠ 0 := fun h0 => h_step_hyp_20206.2.2.1 (by
    change algebraMap ℚ L β = 0
    rw [h0, map_zero])
  refine ⟨IsCoeffAbsPropPred θ e' e vp β, fun v => ?_, by simpa [IsCoeffAbsPropPred] using h_ne_zero_hyp_1696, ?_, fun t' tensorLiouvilleDef_128 h_eq_hyp_5580 => ?_⟩
  · rcases v with ⟨i, j, l⟩ | l | j
    · simp only [IsCoeffAbsPropPred]
      split_ifs
      · exact ((h_step_hyp_12804.1 (θ i) (by simp)).2 l).trans key
      · exact ((h_step_hyp_12804.1 (e' i) (by simp)).2 l).trans key
    · exact ((h_step_hyp_12804.1 e (by simp)).2 l).trans key
    · simp only [IsCoeffAbsPropPred]
      split_ifs
      · exact h_step_hyp_12804.2.1.trans key
      · exact h_step_hyp_12804.2.2.trans key
  · have : |(β : ℝ)| ≤ 2 * ‖τ (𝒜.wittSubspaceDef_30 c t ϑ 𝒜.inf)‖ := by rw [← hbe]; exact hβ
    simpa [IsCoeffAbsPropPred] using this
  · have h_le_hyp_8424 := polynomial_rings_eq_of_deg_lem_14 (L := L) 𝒜 δ c t θ e' e vp β
      (fun i => IsPolyCoeffNatDegLePred6 _ (by simp)) (fun i => IsPolyCoeffNatDegLePred6 _ (by simp)) (IsPolyCoeffNatDegLePred6 _ (by simp)) t' tensorLiouvilleDef_128 h_eq_hyp_5580
    obtain ⟨-, hCS⟩ := h_step_hyp_21358 L (mvpolyPolyDef_454 c fun l => (t' l : L))
    obtain ⟨h_step_hyp_3032, hunit⟩ := hCS A E (h_le_hyp_8424.prod_mem_of_submodule_lem_12 (S.artinGaloisDef_14 θ e' e vp β))
    have h_step_hyp_22186 : mvpolyPolyDef_454 c (fun l => (t' l : L)) D' ≠ 0 := h_step_hyp_3032 ((h_le_hyp_8424.prime_iff_lem_2 _ k₂).2 h_step_hyp_20206)
    refine ⟨fun h0 => h_step_hyp_22186 (by rw [← polynomial_rings_eq_of_mvpoly_poly_lem_208, h0, Rat.cast_zero]), fun a => ?_⟩
    obtain ⟨T, r, h_eq_hyp_5914, h_step_hyp_7150, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.2 h_step_hyp_22186)
    have h_mem_hyp_1330 : r a ∈ T.forms := hrange ▸ Set.mem_range_self a
    have hb := h_eq_hyp_862 T ((h_le_hyp_8424.polynomial_rings_iff_lem_112 _ T).1 h_eq_hyp_5914) h_step_hyp_7150 (r a) h_mem_hyp_1330
    have hra : ((mvpolyPolyDef_454 c t' (b a) / mvpolyPolyDef_454 c t' D' ^ N : ℚ) : L) = r a := by
      rw [Rat.cast_div, Rat.cast_pow, polynomial_rings_eq_of_mvpoly_poly_lem_208, polynomial_rings_eq_of_mvpoly_poly_lem_208, ← hr a]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ h_step_hyp_22186)
    have hnorm : ∀ x : ℚ, ‖τ (x : L)‖ = |(x : ℝ)| := fun x => by
      rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hra]
    refine hb.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg sum_eq_lem_1098 : (0 : ℝ) ≤ sum_eq_lem_1098)]

namespace Sized2

theorem artin_galois_eq_lem_4660 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (mvpolyPolyDef_454 c t) = mvpolyPolyDef_454 c (fun l => (t l : L)) := by
  rw [witt_subspace_eq_lem_3096]; congr 1

theorem artin_galois_eq_of_mvpoly_poly_lem_292 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (mvpolyPolyDef_454 c t)).eval₂ (algebraMap ℚ L) x = zmodDef_250 c (fun l => (t l : L)) x P := by
  rw [eval₂_map, artin_galois_eq_lem_4660]; rfl

theorem mvpoly_poly_eq_lem_1574 {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ ArtinGaloisStruct252 ν ζ φ δ → ℚ) (ht : t' ∘ core_arithmetic_eq_lem_15082 = t) :
    (mvpolyPolyDef_454 c fun l => (t' l : L)).comp
        (MvPolynomial.rename (R := ℤ) (Sum.map id (core_arithmetic_eq_lem_15082 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (mvpolyPolyDef_454 c t) := by
  subst ht
  rw [artin_galois_eq_lem_4660]
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [mvpolyPolyDef_454]
  · rcases i with g | l <;> simp [mvpolyPolyDef_454, core_arithmetic_eq_lem_15082]

theorem artin_galois_prop_lem_1788 (h_step_hyp_50042 : IsPadicValLogPrimeLePred) (h_step_hyp_28806 : PadicValStruct2) {g : φ} {coreArithmeticDef_1410 cN : ℕ} (hS : IsGaloisLogCardExistsPred 𝒜 δ k g coreArithmeticDef_1410)
    (hN : IsGaloisCardNeZeroPred2 δ k₁ k₂ cN) (h_step_hyp_21358 : IsArtinGaloisPropPred28 (mvpolyPolyDef_878 𝒜 δ (some g)) k₁ k₂ D' N b) :
    IsMvpolyPolyPropPred92 𝒜 δ k k₁ N g D' b (cN * (1 + coreArithmeticDef_1410 + k)) := by
  intro J c t L _ _ _ ϑ Ps w matrix_linear_exists_lem_288 h_sum_hyp_22 hPs
  obtain ⟨A, E, _, _, _, S, a₀, V, hΘ, hA, hE, hV0, h_mem_hyp_1362, hfin, -⟩ := hS J c t L ϑ matrix_linear_exists_lem_288
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → CoreArithmeticInjNs2 L, ∀ p : Nat.Primes, w' p = w p :=
    ⟨fun n => if h : n.Prime then w ⟨n, h⟩ else w ⟨2, Nat.prime_two⟩, fun p => dite_eq_left p.2⟩
  have hx : ∀ i, S.ρ i (S.s i a₀) = 𝒜.convexMeasureDef_152 c t ϑ g i := fun i => by
    rw [← S.mvpolyPolyDef_720 i a₀, hΘ]; exact artin_galois_eq_of_mvpoly_poly_lem_292 c t (𝒜.mvpolyPolyDef_720 g i) ϑ
  obtain ⟨θ, e', e, vp, β, h_step_hyp_57186, h_step_hyp_20206, hq⟩ := hN L η ζ A E (artinGaloisDef_318 𝒜 g c t) S a₀ (𝒜.schemes_curves_eq_lem_2522 g)
    (Ps.image fun p : Nat.Primes => (p : ℕ)) w' (fun q => padicValNat q V) matrix_linear_exists_lem_288.field.1 hA hE
    matrix_linear_exists_lem_288.conjecture_proved_entry.2.1 (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨h_step_hyp_27448, hyv, witt_subspace_prop_lem_538, h_step_hyp_41694⟩ := hPs p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfin (w p) p h_step_hyp_27448
      rw [hw' p]
      refine ⟨h_step_hyp_27448, h1, h2, h3, h4, fun j => ?_, fun i => ?_, h5, fun hc => ⟨(h_step_hyp_41694 hc).1, fun i => ?_⟩⟩
      · show (w p).valuation L (aeval (S.Θ a₀) ((𝒜.y g j).map (mvpolyPolyDef_454 c t)) / ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L)) ≤
          (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hΘ, witt_subspace_eq_of_mvpoly_poly_lem_334, zpow_zero, map_one]; exact hyv j
      · show (w p).valuation L (aeval (S.ρ i (S.s i a₀)) ((𝒜.submoduleDef_176 g i).map (mvpolyPolyDef_454 c t)) /
          ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L)) ≤ (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hx i, witt_subspace_eq_of_mvpoly_poly_lem_334, zpow_zero, map_one]; exact witt_subspace_prop_lem_538 i
      · rw [hx i]; exact (h_step_hyp_41694 hc).2 i)
  have hH : (cN : ℝ) * (1 + ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)),
      ((padicValNat q V : ℝ) + 1) * Real.log q) ≤ ((cN * (1 + coreArithmeticDef_1410 + k) : ℕ) : ℝ) * J := by
    have h_finrank_le_hyp_28 := h_step_hyp_50042 V (Ps.image fun p : Nat.Primes => (p : ℕ)) hV0 fun q hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact p.2
    have hsum : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q ≤ k * J := by
      rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ)) fun a _ b _ h => Subtype.ext h]; exact h_sum_hyp_22
    rw [← sub_nonneg]
    have matrix_eq_zero_lem_168 := matrix_linear_exists_lem_288.size.1
    have h_le_hyp_2026 : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
    have hsplit : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), ((padicValNat q V : ℝ) + 1) * Real.log q =
        ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), (padicValNat q V : ℝ) * Real.log q +
          ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (h_finrank_le_hyp_28.trans h_mem_hyp_1362) hsum) h_le_hyp_2026,
      mul_le_mul_of_nonneg_left matrix_eq_zero_lem_168 h_le_hyp_2026]
  refine ⟨coeffAbsDef_8 δ θ e' e vp β, fun v => ?_,
    fun h0 => h_step_hyp_20206.2.2.1 (by show algebraMap ℚ L β = 0; rw [show β = 0 from h0, map_zero]),
    fun p hp => ?_, fun t' ht hY => ?_⟩
  · rcases v with ⟨i, j, k⟩ | k | j
    · fin_cases j
      · exact ((h_step_hyp_57186.1 (θ i) (by simp)).2 k).trans hH
      · exact ((h_step_hyp_57186.1 (e' i) (by simp)).2 k).trans hH
    · exact ((h_step_hyp_57186.1 e (by simp)).2 k).trans hH
    · fin_cases j
      · exact h_step_hyp_57186.2.1.trans hH
      · exact h_step_hyp_57186.2.2.trans hH
  · have hbv : aeval (S.Θ a₀) ((𝒜.be g).map (mvpolyPolyDef_454 c t)) / ((mvpolyPolyDef_454 c t 𝒜.D : ℚ) : L) = 𝒜.wittSubspaceDef_30 c t ϑ g := by
      rw [hΘ]; exact witt_subspace_eq_of_mvpoly_poly_lem_334 c t (𝒜.be g) 𝒜.D ϑ
    have h_mem_hyp_1504 := (hq p (Finset.mem_image_of_mem _ hp)).2
    rw [hw' p] at h_mem_hyp_1504
    rw [← hbv]; exact h_mem_hyp_1504
  · have IsPolyCoeffNatDegLePred6 : ∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ := fun a ha => (h_step_hyp_57186.1 a ha).1
    have hSI : (mvpolyPolyDef_878 𝒜 δ (some g)).WittSubspaceStruct204 (mvpolyPolyDef_454 c fun l => (t' l : L))
        ((artinGaloisDef_318 𝒜 g c t).artinGaloisDef_14 θ e' e vp β) (algebraMap ℚ L) :=
      { D := RingHom.congr_fun (mvpoly_poly_eq_lem_1574 c t t' ht) 𝒜.D
        vp := (mvpoly_poly_eq_lem_626 c t' (some g) (.inr (.inr 0))).trans (by rw [hY]; rfl)
        β := (mvpoly_poly_eq_lem_626 c t' (some g) (.inr (.inr 1))).trans (by rw [hY]; rfl)
        W := mvpoly_poly_prop_lem_86 c t t' ht 𝒜.W
        be := mvpoly_poly_prop_lem_86 c t t' ht (𝒜.be g)
        e := sum_eq_of_coeff_deg_lem _ _ (fun k => MvPolynomial.X (Sum.inr (artinGaloisDef_450 (σ := σ) (some g) (.inr (.inl k)))))
          e (IsPolyCoeffNatDegLePred6 e (by simp)) fun k => (mvpoly_poly_eq_lem_626 c t' (some g) (.inr (.inl k))).trans (by rw [hY]; rfl)
        y := fun j => mvpoly_poly_prop_lem_86 c t t' ht (𝒜.y g j)
        mvpolyPolyDef_720 := fun i => mvpoly_poly_prop_lem_86 c t t' ht (𝒜.mvpolyPolyDef_720 g i)
        witt_subspace_eq_lem_2366 := fun i => mvpoly_poly_prop_lem_86 c t t' ht (𝒜.witt_subspace_eq_lem_2366 g i)
        submoduleDef_176 := fun i => mvpoly_poly_prop_lem_86 c t t' ht (𝒜.submoduleDef_176 g i)
        θ := fun i => sum_eq_of_coeff_deg_lem _ _
          (fun k => MvPolynomial.X (Sum.inr (artinGaloisDef_450 (σ := σ) (some g) (.inl (i, 0, k))))) (θ i) (IsPolyCoeffNatDegLePred6 _ (by simp))
          fun k => (mvpoly_poly_eq_lem_626 c t' (some g) (.inl (i, 0, k))).trans (by rw [hY]; rfl)
        e' := fun i => sum_eq_of_coeff_deg_lem _ _
          (fun k => MvPolynomial.X (Sum.inr (artinGaloisDef_450 (σ := σ) (some g) (.inl (i, 1, k))))) (e' i) (IsPolyCoeffNatDegLePred6 _ (by simp))
          fun k => (mvpoly_poly_eq_lem_626 c t' (some g) (.inl (i, 1, k))).trans (by rw [hY]; rfl) }
    obtain ⟨-, hC⟩ := h_step_hyp_21358 L (mvpolyPolyDef_454 c fun l => (t' l : L))
    obtain ⟨hgen, hunit⟩ := hC A E ((S.artinGaloisDef_14 θ e' e vp β).wittSubspaceDef_458 hSI)
    have h_eq_hyp_8262 := hgen (ArtinGaloisNs950.ConvexMeasureNs1308.witt_subspace_prop_lem_62 hSI _ h_step_hyp_20206)
    have hχ : ∀ P, mvpolyPolyDef_454 c (fun l => (t' l : L)) P = ((mvpolyPolyDef_454 c t' P : ℚ) : L) := fun P => by
      rw [← witt_subspace_eq_of_mvpoly_poly_lem_210, eq_ratCast]
    have h_step_hyp_608 : mvpolyPolyDef_454 c t' D' ≠ 0 := fun h => h_eq_hyp_8262 (by rw [hχ, h, Rat.cast_zero])
    obtain ⟨T, r, h_step_hyp_23190, h_step_hyp_2238, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.mpr h_eq_hyp_8262)
    refine ⟨h_step_hyp_608, fun p hp a => ?_⟩
    have h_step_hyp_26470 := (hq p (Finset.mem_image_of_mem _ hp)).1 T (ArtinGaloisNs950.ConvexMeasureNs1308.witt_subspace_prop_lem_504 hSI _ h_step_hyp_23190) h_step_hyp_2238 (r a)
      (by rw [← hrange]; exact Set.mem_range_self a)
    rw [hw' p] at h_step_hyp_26470
    have hra : r a = ((mvpolyPolyDef_454 c t' (b a) / mvpolyPolyDef_454 c t' D' ^ N : ℚ) : L) := by
      have h1 := hr a
      rw [hχ, hχ] at h1
      rw [Rat.cast_div, Rat.cast_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast h_step_hyp_608)), mul_comm]
      exact h1
    rw [hra] at h_step_hyp_26470
    by_cases hx0 : mvpolyPolyDef_454 c t' (b a) / mvpolyPolyDef_454 c t' D' ^ N = 0
    · simp [hx0]
    · exact (h_step_hyp_28806 L (w p) p 0 _ (hPs p hp).1 hx0).mp h_step_hyp_26470

def artinGaloisDef_1464 (e : ℕ → ℕ) (G : ℕ) : ℕ := IsAbelianHeightsLePred38 G G * (1 + e G + G)
def artinGaloisDef_1018 (e : ℕ → ℕ) (G : ℕ) : ℕ := IsArtinGaloisEqPred2068 G G G * (e G + 1)

theorem artin_galois_prop_lem_3024 (h_step_hyp_50042 : IsPadicValLogPrimeLePred) (h_step_hyp_28806 : PadicValStruct2) (h_step_hyp_41950 : IsPrimePrimeEqPred) (h_step_hyp_9082 : GaloisCardDegStruct) (h_step_hyp_51614 : GaloisCardDegStruct2)
    (h_step_hyp_40702 : LogCardDegStruct) {e : ℕ → ℕ} (hS : IsCardLePred106 e) : IsMvpolyPolyCardLePred (artinGaloisDef_1464 e) := by
  intro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N G g D' b hA hG hk₂ h_step_hyp_21358 J c t L _ _ _ ϑ Ps w matrix_linear_exists_lem_288 hsum hPs
  obtain ⟨Y, h₁, h₂⟩ := artin_galois_prop_lem_1788 h_step_hyp_50042 h_step_hyp_28806 (hS γ σ ν η ζ φ 𝒜 δ k G g hA (by omega))
    (artin_galois_prop_lem_1464 h_step_hyp_41950 h_step_hyp_9082 h_step_hyp_51614 h_step_hyp_40702 δ k₁ hk₂) h_step_hyp_21358 J c t L ϑ Ps w matrix_linear_exists_lem_288 hsum hPs
  refine ⟨Y, fun v => (h₁ v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (zero_le_one.trans matrix_linear_exists_lem_288.size.1)), h₂⟩
  unfold artinGaloisDef_1464 IsAbelianHeightsLePred38
  gcongr <;> omega

theorem artin_galois_eq_lem_8560 (h_step_hyp_11562 : ExpCardDegStruct) {e : ℕ → ℕ} (hS : IsCardLePred106 e) : IsMvpolyPolyCardLePred36 (artinGaloisDef_1018 e) := by
  intro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N G D' b hA hG hk₂ h_step_hyp_21358 J c t L _ _ _ ϑ τ h matrix_linear_exists_lem_288 hh hy hz
  obtain ⟨Y, h₁, h₂, h₃, h₄⟩ := artin_galois_prop_of_card_lem_68 (hS γ σ ν η ζ φ 𝒜 δ k G _ hA (by omega)) (artin_galois_prop_of_galois_card_lem h_step_hyp_11562 δ k₁ k₂ _ hk₂) h_step_hyp_21358
    J c t L ϑ τ h matrix_linear_exists_lem_288 hh hy hz
  have le : ((IsArtinGaloisEqPred2068 δ k₂ (Fintype.card η + Fintype.card ζ) * (e G + 1) : ℕ) : ℝ) ≤ artinGaloisDef_1018 e G := by
    refine Nat.cast_le.2 ?_
    unfold artinGaloisDef_1018 IsArtinGaloisEqPred2068
    gcongr <;> omega
  exact ⟨Y, fun v => (h₁ v).trans (mul_le_mul_of_nonneg_right le (zero_le_one.trans matrix_linear_exists_lem_288.size.1)), h₂, h₃, fun t' a a' =>
    ⟨(h₄ t' a a').1, fun i => ((h₄ t' a a').2 i).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right le (by positivity)))⟩⟩

end Sized2
end Arithmetic2.WittSubspaceWeightNs10.Loc
