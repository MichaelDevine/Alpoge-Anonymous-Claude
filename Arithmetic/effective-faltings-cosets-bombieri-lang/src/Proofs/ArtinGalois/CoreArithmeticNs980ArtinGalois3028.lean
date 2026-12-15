module
public import Proofs.CoreArithmetic.CoreArithmeticNs980CoreArithmetic200
public import Proofs.ArtinGalois.ArtinGaloisPointsNsPointsArtinGaloisEq
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart4

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs980
open NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.CoreArithmeticNs144 Arithmetic2.V.MatrixLinearNs1664 Arithmetic2.V.MatrixLinearNs768
  Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs.ArtinGaloisPointsNs
open Fintype (card)

namespace ArtinGaloisNs1638

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

theorem polynomial_rings_prop_lem_1960 {e e' : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : CoreArithmeticNs62 K F} (h : e ≤ e')
    (hz : IsWittSubspaceMemPred14 e' y z) : IsWittSubspaceMemPred14 e y z :=
  fun f hf => hz f (artin_galois_prop_lem_3028 h hf)

theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 1 y 0 :=
  ⟨X none, X_ne_zero _, CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _, by simp⟩

theorem polynomial_rings_prop_lem_778 {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize 2 y 1 := by
  refine ⟨X none + C (-1), fun h => ?_,
    CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1126 (CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 _) (CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (by norm_num)), by simp⟩
  have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
  simp at this

theorem matrix_linear_iff_of_inj_lem_10 {τ K L : Type} [CommRing K] [CommRing L] (ι : K →+* L) (hι : Function.Injective ι)
    {y : τ → K} {x : K} {g : ℕ} : AlgOfSize g (ι ∘ y) (ι x) ↔ AlgOfSize g y x := by
  have key : ∀ H : MvPolynomial (Option τ) ℤ,
      aeval (fun o : Option τ => o.elim (ι x) (ι ∘ y)) H = ι (aeval (fun o : Option τ => o.elim x y) H) := by
    intro H
    have h_eq_hyp_9734 : (fun o : Option τ => o.elim (ι x) (ι ∘ y)) = ι ∘ fun o : Option τ => o.elim x y := by
      funext o
      cases o <;> rfl
    rw [h_eq_hyp_9734, aeval_def, aeval_def, eval₂_comp_left,
      show ι.comp (algebraMap ℤ K) = algebraMap ℤ L from RingHom.ext_int _ _]
  constructor
  · rintro ⟨H, hH, hb, he⟩
    exact ⟨H, hH, hb, hι (by rw [← key, map_zero]; exact he)⟩
  · rintro ⟨H, hH, hb, he⟩
    exact ⟨H, hH, hb, by rw [key, he, map_zero]⟩

theorem artin_galois_prop_lem_1890 {K ι : Type} [Field K] [CharZero K] {g : ℕ} {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {a : K} (ha : AlgOfSize g y a) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, h_ne_zero_hyp_280, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have mvpoly_poly_coeff_eq_lem_106 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact h_ne_zero_hyp_280 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using mvpoly_poly_coeff_eq_lem_106))

theorem artin_galois_exists_lem_440 {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L] (w : ι → K)
    {x : L} (hx : x ∈ gen (algebraMap K L ∘ w)) : ∃ f ∈ gen w, algebraMap K L f = x := by
  have mvpoly_poly_coeff_eq_lem_106 : gen (algebraMap K L ∘ w) = (gen w).map (IsScalarTower.toAlgHom ℚ K L) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  rw [mvpoly_poly_coeff_eq_lem_106] at hx
  obtain ⟨f, hf, rfl⟩ := (IntermediateField.mem_map _).mp hx
  exact ⟨f, hf, rfl⟩

theorem artin_galois_mem_lem_24 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  calc z.val (a * b) = z.φ (⟨a, ha⟩ * ⟨b, hb⟩) := matrix_linear_eq_lem_10 z (⟨a, ha⟩ * ⟨b, hb⟩)
    _ = z.φ ⟨a, ha⟩ * z.φ ⟨b, hb⟩ := map_mul _ _ _
    _ = z.val a * z.val b := by rw [← matrix_linear_eq_lem_10, ← matrix_linear_eq_lem_10]

theorem artin_galois_ne_zero_lem_424 {K₁ F : Type} [Field K₁] [CharZero K₁] [Field F] {s : ℕ} (D : Fin s → Derivation ℚ K₁ K₁)
    (t : Fin s → K₁) (h_sum_hyp_218 : ∀ a i, D a (t i) = if a = i then 1 else 0) (ht : ∀ i, t i ≠ 0) (z : CoreArithmeticNs62 K₁ F)
    (hA : ∀ i, t i ∈ z.A ∧ (t i)⁻¹ ∈ z.A) : abelianHeightsDef_608 D t ≠ 0 ∧ z.val (abelianHeightsDef_608 D t) ≠ 0 := by
  have matrix_eq_zero_lem_168 : abelianHeightsDef_608 D t = ∏ i, (t i)⁻¹ := by
    unfold abelianHeightsDef_608
    have hM : (Matrix.of fun a i => D a (t i) / t i) = Matrix.diagonal fun i => (t i)⁻¹ := by
      ext a i
      by_cases h : a = i
      · subst h
        simp [h_sum_hyp_218]
      · simp [h_sum_hyp_218, h]
    rw [hM, Matrix.det_diagonal]
  have hP : ∏ i, (t i)⁻¹ ∈ z.A := prod_mem fun i _ => (hA i).2
  have hQ : ∏ i, t i ∈ z.A := prod_mem fun i _ => (hA i).1
  have h1 : (∏ i, (t i)⁻¹) * ∏ i, t i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (ht i)
  refine ⟨by rw [matrix_eq_zero_lem_168]; exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (ht i), fun h0 => ?_⟩
  have core_arithmetic_eq_lem_15176 := artin_galois_mem_lem_24 z hP hQ
  rw [h1, ← matrix_eq_zero_lem_168, h0, zero_mul, matrix_linear_eq_lem_10 z 1 |>.trans (map_one _) |> fun h => (show z.val 1 = 1 from h)] at core_arithmetic_eq_lem_15176
  exact one_ne_zero core_arithmetic_eq_lem_15176

end ArtinGaloisNs1638

open ArtinGaloisNs1638

theorem artin_galois_eq_lem_9868 : ArtinGaloisNs1638 := by
  classical
  intro h_le_hyp_8554 h_step_hyp_58062 h_step_hyp_21432 hBA hPR _ val_fld_4704 core_arithmetic_eq_lem_21894 G G' h_step_hyp_58680 hL hC hAB h_mem_hyp_3372
  have hG : CoreArithmeticNs3170 G := h_step_hyp_58680.1
  have matrix_eq_zero_lem_168 : CoreArithmeticNs1744 G^[4] := h_step_hyp_21432 G hG hL
  have h_step_hyp_24266 : CoreArithmeticNs2358 G^[12] G := hBA core_arithmetic_eq_lem_21894 G hG hL hC matrix_eq_zero_lem_168
  have hPl : IsCoreArithmeticNeZeroPred40 G^[12] G := hPR G hG hL hC h_mem_hyp_3372 (h_step_hyp_58062 val_fld_4704 G (h_le_hyp_8554 G hAB)) matrix_eq_zero_lem_168
  have hL' := hL
  unfold PolynomialRingsNs10.CoreArithmeticNs134 at hL'
  obtain ⟨h_mem_hyp_2498, -, -, -, -, -, -, h_step_hyp_43102, -⟩ := hL'
  intro X g K₁ _ _ _ 𝒯 hX hO
  have hinj : Function.Injective (algebraMap X.K K₁) := (algebraMap X.K K₁).injective
  have hcard := hX.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have h_le_hyp_13138 : g ≤ G g := hG.core_arithmetic_le_lem_262 1 g
  let E : ArtinGaloisNs758 := ⟨K₁, Fin X.m ⊕ Fin X.s, algebraMap X.K K₁ ∘ X.y,
    hX.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K K₁) hinj⟩
  let w : X.γ ⊕ Fin X.s → X.K := Sum.elim X.c X.T
  let c : X.γ ⊕ Fin X.s → K₁ := algebraMap X.K K₁ ∘ w
  have h_le_hyp_1490 : card E.τ ≤ g := by
    show card (Fin X.m ⊕ Fin X.s) ≤ g
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hs : X.s ≤ g := by omega
  have matrix_linear_le_lem_2438 : E.ConvexMeasureNs1988 g c := by
    refine ⟨h_le_hyp_1490, by simp only [Fintype.card_sum, Fintype.card_fin]; omega, ?_⟩
    rintro (j | i)
    · exact (matrix_linear_iff_of_inj_lem_10 _ hinj).2 (hX.size.1 j)
    · exact (matrix_linear_iff_of_inj_lem_10 _ hinj).2 (hX.size.2.2 i)
  have hD : ∀ a i, AlgOfSize g E.y (𝒯.D a (E.y i)) := by
    intro a i
    have h2 : 2 ≤ g := by have := a.2; omega
    rcases i with k | i
    · have hmem : X.c (X.j k) ∈ 𝒯.κ := by
        rw [hO.1, hX.base]
        exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
      have h0 : 𝒯.D a (E.y (Sum.inl k)) = 0 := 𝒯.vertical a _ hmem
      rw [h0]
      exact artin_galois_prop_lem_3028 (by omega) (matrix_linear_le_lem_1434 _)
    · have h1 : 𝒯.D a (E.y (Sum.inr i)) = if a = i then 1 else 0 := by
        have := 𝒯.dual a i
        rw [hO.2] at this
        exact this
      rw [h1]
      split_ifs
      · exact artin_galois_prop_lem_3028 h2 (polynomial_rings_prop_lem_778 _)
      · exact artin_galois_prop_lem_3028 (by omega) (matrix_linear_le_lem_1434 _)
  let τ₀ : Fin X.s → K₁ := fun i => algebraMap X.K K₁ (X.T i)
  have hT : ∀ i, AlgOfSize g E.y (τ₀ i) := fun i => (matrix_linear_iff_of_inj_lem_10 _ hinj).2 (hX.size.2.2 i)
  have h_step_hyp_15398 : ∀ a, τ₀ a ∈ gen c ∧ AlgOfSize (G g) E.y (τ₀ a) := fun a =>
    ⟨IntermediateField.subset_adjoin _ _ ⟨Sum.inr a, rfl⟩, artin_galois_prop_lem_3028 h_le_hyp_13138 (hT a)⟩
  have h_ne_zero_hyp_1532 : ∀ i, τ₀ i ≠ 0 := fun i h =>
    hX.indep.ne_zero (Sum.inr i) (hinj (by rw [map_zero]; exact h))
  have h_step_hyp_34202 : ∀ a i, 𝒯.D a (τ₀ i) = if a = i then 1 else 0 := fun a i => by
    have := 𝒯.dual a i
    rw [hO.2] at this
    exact this
  let E₀ : ArtinGaloisNs758 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  obtain ⟨hfin, h_step_hyp_39692⟩ := hC E₀ (G g) (h_le_hyp_1490.trans h_le_hyp_13138)
  let Φ : Finset X.K := hfin.toFinset.filter fun f => f ≠ 0 ∧ f ∈ gen w
  have h_iff_hyp_36 : ∀ f, f ∈ Φ ↔ AlgOfSize (G g) X.y f ∧ f ≠ 0 ∧ f ∈ gen w := by
    intro f
    simp only [Φ, Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  let pre : K₁ → X.K := Function.invFun (algebraMap X.K K₁)
  have hpre : ∀ y ∈ gen c, algebraMap X.K K₁ (pre y) = y ∧ pre y ∈ gen w := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := artin_galois_exists_lem_440 w hy
    have h := Function.invFun_eq (f := algebraMap X.K K₁) ⟨f, rfl⟩
    have h' : pre (algebraMap X.K K₁ f) = f := hinj h
    exact ⟨h, by rw [h']; exact hf⟩
  have hN : (G^[12] g).factorial ≤ G' g := h_step_hyp_58680.le (hG.core_arithmetic_le_lem_62 le_rfl) (by norm_num)
  have hG' : ∀ {i}, i ≤ 99 → G^[i] g ≤ G' g := fun hi => h_step_hyp_58680.le le_rfl hi
  refine ⟨Φ, (G^[12] g).factorial, Nat.factorial_pos _, hN, ⟨?_, fun f hf => ?_⟩, fun f hf => ((h_iff_hyp_36 f).1 hf).2.1, ?_⟩
  · calc Φ.card ≤ hfin.toFinset.card := Finset.card_filter_le _ _
      _ = {f | AlgOfSize (G g) E₀.y f}.ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
      _ ≤ G (G g) := h_step_hyp_39692
      _ ≤ G' g := hG' (i := 2) (by norm_num)
  · exact artin_galois_prop_lem_3028 (hG' (i := 1) (by norm_num)) ((h_iff_hyp_36 f).1 hf).1
  intro F _ _ z hz x hx
  have h_step_hyp_57256 : IsWittSubspaceMemPred14 (G^[12] g) E.y z := polynomial_rings_prop_lem_1960 (hG' (by norm_num)) hz
  have h_eq_hyp_1800 : IsAlgebraic (gen c) x := by
    have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ (gen c).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨k | i, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl (X.j k), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
    exact IsAlgebraic.tower_top_of_subalgebra_le hle (artin_galois_prop_lem_1890 E.indep hx)
  have hv₀ : z.val (abelianHeightsDef_608 𝒯.D τ₀) ≠ 0 :=
    (artin_galois_ne_zero_lem_424 𝒯.D τ₀ h_step_hyp_34202 h_ne_zero_hyp_1532 z fun i => ⟨hz _ (artin_galois_prop_lem_3028 (hG' (i := 0) (by norm_num)) (hT i)),
      hz _ (artin_galois_prop_lem_3028 (hG' (i := 1) (by norm_num)) (h_mem_hyp_2498 E g _ _ (hT i) (hT i)).2.2.2.1)⟩).2
  have h_step_hyp_14294 : ∀ v : AbsoluteValue F ℝ, ∃ γ : Φ → F,
      (∀ a, z.val (𝒯.D a x / x) = ∑ φ : Φ, γ φ * z.val (𝒯.D a (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) ∧
      ∀ φ : Φ, γ φ = 0 ∨ ((∃ n : ℕ, 0 < n ∧ n ≤ G^[12] g ∧ v (n : F) * v (γ φ) ≤ matrixLinearDef_886 v (G^[12] g)) ∧
        (IsNonarchimedean v → v ((G^[12] g).factorial : F) = 1 → v (z.val x) = 1 →
          v (z.val (algebraMap X.K K₁ φ)) ≠ 1 → v (γ φ) < 1)) := by
    intro v
    obtain ⟨τ, hτ, h_mem_hyp_3202, h_val_ne_zero_hyp_4, h_step_hyp_7160⟩ := h_step_hyp_24266 E g X.s _ c 𝒯.D τ₀ matrix_linear_le_lem_2438 hs hD h_step_hyp_15398 F z v h_step_hyp_57256 hv₀
    have hbound := fun b => hPl E g X.s _ c 𝒯.D τ b matrix_linear_le_lem_2438 hs hD hτ h_mem_hyp_3202 F z v h_step_hyp_57256 h_val_ne_zero_hyp_4 (h_step_hyp_7160 b) x h_eq_hyp_1800 hx
    have h_eq_hyp_6520 := matrix_det_inj_ne_zero_lem 𝒯.D τ h_mem_hyp_3202
    have hΦ : ∀ b, pre (τ b) ∈ Φ := fun b => by
      obtain ⟨h1, h2⟩ := hpre _ (hτ b).1
      refine (h_iff_hyp_36 _).2 ⟨(matrix_linear_iff_of_inj_lem_10 _ hinj).1 (by rw [h1]; exact (hτ b).2), fun h0 => ?_, h2⟩
      exact matrix_linear_ne_zero_lem_130 𝒯.D τ h_mem_hyp_3202 b (by rw [← h1, h0, map_zero])
    have h_step_hyp_57214 : ∀ a, E.ConvexMeasureNs1988 (G g) fun i => 𝒯.D a (E.y i) := fun a =>
      ⟨h_le_hyp_1490.trans h_le_hyp_13138, h_le_hyp_1490.trans h_le_hyp_13138, fun i => artin_galois_prop_lem_3028 h_le_hyp_13138 (hD a i)⟩
    have h_abs_hyp_36 : ∀ a b, coreArithmeticDef_200 𝒯.D τ b x ∈ z.A ∧ 𝒯.D a (τ b) / τ b ∈ z.A := by
      intro a b
      constructor
      · have hu : ∀ a', AlgOfSize (G g) E.y (Function.update τ b x a') := by
          intro a'
          by_cases h : a' = b
          · subst h
            rw [Function.update_self]
            exact artin_galois_prop_lem_3028 h_le_hyp_13138 hx
          · rw [Function.update_of_ne h]
            exact (hτ a').2
        have hD' : ∀ a i, AlgOfSize (G g) E.y (𝒯.D a (E.y i)) := fun a i => artin_galois_prop_lem_3028 h_le_hyp_13138 (hD a i)
        have h1 := (matrix_eq_zero_lem_168 E (G g) X.s 𝒯.D (Function.update τ b x) (h_le_hyp_1490.trans h_le_hyp_13138) (hs.trans h_le_hyp_13138) hD' hu).1
        have h2 := (matrix_eq_zero_lem_168 E (G g) X.s 𝒯.D τ (h_le_hyp_1490.trans h_le_hyp_13138) (hs.trans h_le_hyp_13138) hD' fun a => (hτ a).2).2
        have h3 := (h_mem_hyp_2498 E _ _ _ h1 h2).2.1
        refine hz _ (artin_galois_prop_lem_3028 ?_ (by rw [coreArithmeticDef_200, div_eq_mul_inv]; exact h3))
        exact hG' (i := 6) (by norm_num)
      · have h1 : AlgOfSize (G (G g)) E.y (𝒯.D a (τ b)) := h_step_hyp_43102 E (G g) (𝒯.D a) (τ b) (h_step_hyp_57214 a) (hτ b).2
        have h2 : AlgOfSize (G (G g)) E.y (τ b)⁻¹ := (h_mem_hyp_2498 E _ _ _ (hτ b).2 (hτ b).2).2.2.2.1
        have h3 := (h_mem_hyp_2498 E _ _ _ h1 h2).2.1
        refine hz _ (artin_galois_prop_lem_3028 ?_ (by rw [div_eq_mul_inv]; exact h3))
        exact hG' (i := 3) (by norm_num)
    let ψ : Fin X.s → Φ := fun b => ⟨pre (τ b), hΦ b⟩
    have h_step_hyp_35716 : ∀ b, algebraMap X.K K₁ (ψ b) = τ b := fun b => (hpre _ (hτ b).1).1
    have hψ : Function.Injective ψ := by
      intro b b' h
      apply h_eq_hyp_6520
      rw [← h_step_hyp_35716 b, ← h_step_hyp_35716 b', h]
    let IsCoreArithmeticLtPred24 : Fin X.s → F := fun b => z.val (coreArithmeticDef_200 𝒯.D τ b x)
    refine ⟨fun φ => ∑ b, if φ = ψ b then IsCoreArithmeticLtPred24 b else 0, fun a => ?_, fun φ => ?_⟩
    · rw [sum_eq_lem_1962 𝒯.D τ x h_mem_hyp_3202 a, sum_eq_lem_1676 z (fun b => abelianHeightsDef_608 𝒯.D (Function.update τ b x) / abelianHeightsDef_608 𝒯.D τ)
        (fun b => 𝒯.D a (τ b) / τ b) (fun b => (h_abs_hyp_36 a b).1) (fun b => (h_abs_hyp_36 a b).2)]
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true, IsCoreArithmeticLtPred24, h_step_hyp_35716 b]
      rfl
    · by_cases h : ∃ b, φ = ψ b
      · obtain ⟨b, rfl⟩ := h
        right
        have hγ : (∑ b', if ψ b = ψ b' then IsCoreArithmeticLtPred24 b' else 0) = IsCoreArithmeticLtPred24 b := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'
            rw [ite_eq_right_iff]
            intro h'
            exact absurd (hψ h').symm hb'
          · simp
        beta_reduce
        rw [hγ, h_step_hyp_35716 b]
        exact ⟨(hbound b).1, fun hw hN1 hx1 hτ1 => (hbound b).2 hw hN1 hx1 hτ1⟩
      · left
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [ite_eq_right_iff]
        intro h'
        exact absurd ⟨b, h'⟩ h
  refine ⟨fun v => ?_, fun v => ?_⟩
  ·
    obtain ⟨γ, hγ, hγ'⟩ := h_step_hyp_14294 v.1
    refine ⟨γ, hγ, fun φ => ?_⟩
    rcases hγ' φ with h0 | ⟨⟨n, core_arithmetic_le_lem_1142, -, hn⟩, -⟩
    · show v.1 (γ φ) ≤ _
      rw [h0, map_zero]
      positivity
    · show v.1 (γ φ) ≤ _
      have h_eq_hyp_8526 : v.1 (n : F) = n := by
        show v (n : F) = n
        rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast core_arithmetic_le_lem_1142
      have hM1 : (1 : ℝ) ≤ (G^[12] g : ℕ) := by
        have := hG.artin_galois_le_lem_3310 12 g
        exact_mod_cast (show 1 ≤ G^[12] g by omega)
      have polynomial_rings_eq_lem_5442 : matrixLinearDef_886 v.1 (G^[12] g) ≤ (G^[12] g : ℕ) := by
        unfold matrixLinearDef_886
        split_ifs
        · exact hM1
        · exact le_rfl
      have hfac : ((G^[12] g : ℕ) : ℝ) ≤ ((G^[12] g).factorial : ℕ) := by
        exact_mod_cast Nat.self_le_factorial _
      rw [h_eq_hyp_8526] at hn
      calc v.1 (γ φ) ≤ n * v.1 (γ φ) := le_mul_of_one_le_left (v.1.nonneg _) hn1
        _ ≤ _ := hn.trans (polynomial_rings_eq_lem_5442.trans hfac)
  ·
    have hw : IsNonarchimedean v.1 := fun a b => v.add_le a b
    obtain ⟨γ, hγ, hγ'⟩ := h_step_hyp_14294 v.1
    refine ⟨γ, hγ, fun φ => ?_⟩
    rcases hγ' φ with h0 | ⟨⟨n, core_arithmetic_le_lem_1142, hnle, hn⟩, hstrict⟩
    · refine ⟨?_, fun _ _ => Or.inr ?_⟩
      · show v.1 (_ * γ φ) ≤ 1
        rw [h0, mul_zero, map_zero]
        exact zero_le_one
      · show v.1 (γ φ) < 1
        rw [h0, map_zero]
        exact zero_lt_one
    · have polynomial_rings_eq_lem_5442 : matrixLinearDef_886 v.1 (G^[12] g) = 1 := by simp [matrixLinearDef_886, hw]
      obtain ⟨k, hk⟩ := Nat.dvd_factorial core_arithmetic_le_lem_1142 hnle
      have h_abs_le_hyp_192 : v.1 ((G^[12] g).factorial : F)    ≤ v.1 (n : F) := by
        rw [hk, Nat.cast_mul, map_mul]
        exact mul_le_of_le_one_right (v.1.nonneg       _) (hw.apply_natCast_le_one (by simp) (by simp))
      refine ⟨?_, fun hN1 hx1 => ?_⟩
      · show v.1 (_ * γ φ) ≤ 1
        rw [map_mul]
        calc v.1 _ * v.1 (γ φ) ≤ v.1 (n : F) * v.1     (γ φ) := mul_le_mul_of_nonneg_right h_abs_le_hyp_192 (v.1.nonneg _)
          _ ≤ 1 := polynomial_rings_eq_lem_5442 ▸ hn
      · by_cases hf : v (z.val (algebraMap X.K K₁      φ)) = 1
        · exact Or.inl hf
        · exact Or.inr (hstrict hw hN1 hx1 hf)

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs980
