module
public import Proofs.PolynomialRings.WittSubspaceNs66MatrixLinearNs598
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502.PolynomialRingsNs12
open MvPolynomial NumberField AbcStatement Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.MatrixLinearNs1664 (padicNormAbsPrimeDef)
open Fintype (card)

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}


variable {τ K : Type} [Field K] {w : τ → K}

theorem artin_galois_prop_lem_1126 {g g' : ℕ} {x : K} (h : g ≤ g') (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := hx
  exact ⟨a, b, CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h ha, CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, polynomial_rings_eq_lem_496, hab⟩

theorem mvpoly_poly_prod_eq_lem_16 (g : ℕ) : Bounded2 g (1 : MvPolynomial τ ℤ) := by
  have := CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 (σ := τ) (g := g) (m := 1) (by simp [Nat.one_le_two_pow])
  simpa using this

theorem witt_subspace_prop_of_mvpoly_poly_lem_352 {g : ℕ} {P : MvPolynomial τ ℤ} (hP : Bounded2 g P) : QuotOfSize g w (aeval w P) :=
  ⟨P, 1, hP, mvpoly_poly_prod_eq_lem_16 g, by simp, by simp⟩

theorem polynomial_rings_eq_lem_5874 (i : τ) : QuotOfSize 1 w (w i) := by
  simpa using witt_subspace_prop_of_mvpoly_poly_lem_352 (w := w) (CombinatoricsGraphNs518.mvpoly_poly_inj_le_lem_8 i)

theorem polynomial_rings_eq_lem_380 (g : ℕ) : QuotOfSize g w (0 : K) := by
  simpa using witt_subspace_prop_of_mvpoly_poly_lem_352 (w := w) (CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 (σ := τ) g)

theorem polynomial_rings_prop_lem_2034 {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) :
    QuotOfSize (g + g') w (x * y) := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := hx
  obtain ⟨a', b', ha', hb', h_ne_zero_hyp_44, hab'⟩ := hy
  refine ⟨a * a', b * b', CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 ha ha', CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 hb hb', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero polynomial_rings_eq_lem_496 h_ne_zero_hyp_44
  · rw [map_mul, map_mul, ← hab, ← hab']; ring

theorem polynomial_rings_prop_lem_1986 {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) :
    QuotOfSize (g + g' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := hx
  obtain ⟨a', b', ha', hb', h_ne_zero_hyp_44, hab'⟩ := hy
  have h1 := CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 ha hb'
  have h2 := CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 ha' hb
  rw [add_comm g' g] at h2
  refine ⟨a * b' + a' * b, b * b', CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1126 h1 h2,
    CombinatoricsGraphNs518.witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.le_succ _) (CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 hb hb'), ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero polynomial_rings_eq_lem_496 h_ne_zero_hyp_44
  · rw [map_mul, map_add, map_mul, map_mul, ← hab, ← hab']; ring

theorem polynomial_rings_eq_lem_7334 {g : ℕ} {x : K} (hx : QuotOfSize g w x) : QuotOfSize g w (-x) := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := hx
  exact ⟨-a, b, CombinatoricsGraphNs518.mvpoly_poly_tot_deg_eq_lem_20 ha, hb, polynomial_rings_eq_lem_496, by rw [map_neg, ← hab]; ring⟩

theorem polynomial_rings_prop_lem_558 {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) :
    QuotOfSize (g + g' + 1) w (x - y) := by
  simpa [sub_eq_add_neg] using polynomial_rings_prop_lem_1986 hx (polynomial_rings_eq_lem_7334 hy)

theorem polynomial_rings_prop_lem_1580 {g g' : ℕ} {x y : K} (hx : QuotOfSize g w x) (hy : QuotOfSize g' w y) (hy0 : y ≠ 0) :
    QuotOfSize (g + g') w (x / y) := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := hx
  obtain ⟨a', b', ha', hb', h_ne_zero_hyp_44, hab'⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero h_ne_zero_hyp_44 hy0
  refine ⟨a * b', b * a', CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 ha hb', CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 hb ha', ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero polynomial_rings_eq_lem_496 ha0
  · rw [map_mul, map_mul, ← hab, ← hab']; field_simp

theorem polynomial_rings_eq_lem_3424 {g : ℕ} {x : K} (hx : QuotOfSize g w x) (k : ℕ) : QuotOfSize (k * g) w (x ^ k) := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hab⟩ := hx
  refine ⟨a ^ k, b ^ k, CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_318 ha k, CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_318 hb k, ?_, ?_⟩
  · rw [map_pow]; exact pow_ne_zero _ polynomial_rings_eq_lem_496
  · rw [map_pow, map_pow, ← hab]; ring

theorem card_sum_prop_of_mvpoly_poly_lem_2 {ι : Type} {g : ℕ} (S : Finset ι) (f : ι → K) (hf : ∀ i ∈ S, QuotOfSize g w (f i)) :
    QuotOfSize (S.card * (g + 1)) w (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using polynomial_rings_eq_lem_380 (w := w) 0
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    refine artin_galois_prop_lem_1126 (le_of_eq (by ring)) (polynomial_rings_prop_lem_1986 (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_404 {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ)
    (hφ : w ∘ φ = Sum.elim c t) (Q : MvPolynomial (γ' ⊕ ι) ℤ) : Arithmetic2.V.abelianHeightsDef_36 c t Q = aeval w (rename φ Q) := by
  rw [aeval_rename, hφ]
  simp [Arithmetic2.V.abelianHeightsDef_36, aeval_def, algebraMap_int_eq]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1068 {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {Q : MvPolynomial (γ' ⊕ ι) ℤ} (hQ : Bounded2 m Q) : QuotOfSize m w (Arithmetic2.V.abelianHeightsDef_36 c t Q) := by
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_404 c t φ hφ]
  exact witt_subspace_prop_of_mvpoly_poly_lem_352 (CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_1020 hQ φ)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_372 {γ' ι : Type} (c : γ' → K) (t : ι → K) (φ : γ' ⊕ ι → τ) (hφ : w ∘ φ = Sum.elim c t)
    {m : ℕ} {ϑ : K} (val_fld_2606 : QuotOfSize m w ϑ) {P : Polynomial (MvPolynomial (γ' ⊕ ι) ℤ)} (hP : PolynomialRingsNs1488 m P) :
    QuotOfSize ((m + 1) ^ 3) w (Arithmetic2.V.mvpolyPolyDef_1352 c t ϑ P) := by
  unfold Arithmetic2.V.mvpolyPolyDef_1352
  rw [Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hP.1)]
  refine artin_galois_prop_lem_1126 ?_ (card_sum_prop_of_mvpoly_poly_lem_2 (g := m + m * m) _ _ fun i hi => ?_)
  · rw [Finset.card_range]
    have : m + m * m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    calc (m + 1) * (m + m * m + 1) ≤ (m + 1) * (m + 1) ^ 2 := Nat.mul_le_mul_left _ this
      _ = (m + 1) ^ 3 := by ring
  · have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact artin_galois_prop_lem_1126 (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi') _)
      (polynomial_rings_prop_lem_2034 (polynomial_rings_prop_of_mvpoly_poly_lem_1068 c t φ hφ (hP.2 i)) (polynomial_rings_eq_lem_3424 val_fld_2606 i))

theorem poly_deriv_prop_of_mvpoly_lem {ι : Type} {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)} (hP : PolynomialRingsNs1488 m P) :
    PolynomialRingsNs1488 (2 * m) (Polynomial.derivative P) := by
  refine ⟨(Polynomial.natDegree_derivative_le P).trans (by have := hP.1; omega), fun n => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hn : n + 1 ≤ m
  · have hC : ((n : MvPolynomial ι ℤ) + 1) = C ((n : ℤ) + 1) := by simp
    rw [hC, two_mul]
    refine CombinatoricsGraphNs518.polynomial_rings_prop_of_mvpoly_poly_lem_300 (hP.2 _) (CombinatoricsGraphNs518.mvpoly_poly_tot_deg_le_lem_60 ?_)
    have : n + 1 < 2 ^ m := lt_of_le_of_lt hn Nat.lt_two_pow_self
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), zero_mul]
    exact CombinatoricsGraphNs518.mvpoly_poly_le_lem_90 _

theorem poly_deriv_eq_of_mvpoly_lem_50 {ι : Type} (k : ι) (P : Polynomial (MvPolynomial ι ℤ)) (j : ℕ) :
    (P.sum fun n b => Polynomial.monomial n (pderiv k b)).coeff j = pderiv k (P.coeff j) := by
  rw [Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem poly_deriv_eq_of_mvpoly_lem_68 {ι : Type} (k : ι) {m : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (hP : PolynomialRingsNs1488 m P) : PolynomialRingsNs1488 (2 * m) (P.sum fun n b => Polynomial.monomial n (pderiv k b)) := by
  refine ⟨?_, fun j => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [poly_deriv_eq_of_mvpoly_lem_50, Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega), map_zero]
  · rw [poly_deriv_eq_of_mvpoly_lem_50]
    exact CombinatoricsGraphNs518.deriv_prop_of_mvpoly_poly_lem_30 (hP.2 j) k

omit [Fintype σ] [DecidableEq σ] in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_1124 (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → K) (t : Fin s → K) (ϑ : K) (z : γ ⊕ Fin s → K)
    (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t) {g₀ : ℕ} (hz : ∀ k, QuotOfSize 1 w (z k))
    (val_fld_2606 : QuotOfSize g₀ w ϑ) {f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hf : PolynomialRingsNs1488 g₀ f)
    (hW : PolynomialRingsNs1488 g₀ 𝒮.W) (h_prod_ne_zero_hyp_6 : Arithmetic2.V.mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative 𝒮.W) ≠ 0) :
    QuotOfSize (2 * ((card γ + s) * ((2 * g₀ + 1) ^ 3 + 2)) + 2 * (2 * g₀ + 1) ^ 3 + 1) w
      (𝒮.MatrixLinearNs108 c t ϑ z f) := by
  set H := (2 * g₀ + 1) ^ 3 with hH
  have h_step_hyp_13212 : QuotOfSize (2 * g₀) w ϑ := artin_galois_prop_lem_1126 (by omega) val_fld_2606
  have hd : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), PolynomialRingsNs1488 g₀ h →
      QuotOfSize ((card γ + s) * (H + 2)) w
        (∑ k, z k * Arithmetic2.V.mvpolyPolyDef_1352 c t ϑ (h.sum fun n b => Polynomial.monomial n (pderiv k b))) := by
    intro h hh
    have := card_sum_prop_of_mvpoly_poly_lem_2 (g := 1 + H) Finset.univ _ fun k _ =>
      polynomial_rings_prop_lem_2034 (hz k) (polynomial_rings_prop_of_mvpoly_poly_lem_372 c t φ hφ h_step_hyp_13212 (poly_deriv_eq_of_mvpoly_lem_68 k hh))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
    exact artin_galois_prop_lem_1126 (le_of_eq (by ring)) this
  have hE : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), PolynomialRingsNs1488 g₀ h →
      QuotOfSize H w (Arithmetic2.V.mvpolyPolyDef_1352 c t ϑ (Polynomial.derivative h)) := fun h hh =>
    polynomial_rings_prop_of_mvpoly_poly_lem_372 c t φ hφ h_step_hyp_13212 (poly_deriv_prop_of_mvpoly_lem hh)
  have key := polynomial_rings_prop_lem_558 (hd f hf) (polynomial_rings_prop_lem_1580 (polynomial_rings_prop_lem_2034 (hE f hf) (hd _ hW)) (hE _ hW) h_prod_ne_zero_hyp_6)
  exact artin_galois_prop_lem_1126 (le_of_eq (by ring)) key

omit [Fintype σ] [DecidableEq σ] in
theorem polynomial_rings_prop_lem_990 {τ : Type} (𝒮 : MatrixLinearNs598 γ s (σ ⊕ Fin r)) (c : γ → ℚ) (t : Fin s → ℚ) (ϑ : ℚ)
    (z : γ → ℚ) (l : σ ⊕ Fin r) (w : τ → ℚ) (g₀ : ℕ) (φ : γ ⊕ Fin s → τ) (hφ : w ∘ φ = Sum.elim c t)
    (ζ : γ → τ) (hζ : w ∘ ζ = z) (i : τ) (hW : PolynomialRingsNs1488 g₀ 𝒮.W) (hB : PolynomialRingsNs1488 g₀ 𝒮.B)
    (hA : PolynomialRingsNs1488 g₀ (𝒮.A l)) (val_fld_2606 : QuotOfSize g₀ w ϑ) (hreg : 𝒮.Regular2 c t ϑ) :
    QuotOfSize (100 * (card γ + s + 1) * (2 * g₀ + 2) ^ 3) w (w i * 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim z 0) l) := by
  have hz : ∀ k, QuotOfSize 1 w (Sum.elim z (0 : Fin s → ℚ) k) := by
    rintro (k | k)
    · simpa [← congrFun hζ k] using polynomial_rings_eq_lem_5874 (w := w) (ζ k)
    · exact polynomial_rings_eq_lem_380 1
  have h_step_hyp_46074 := hreg.2.2 l
  unfold MatrixLinearNs598.artinGaloisDef_50 at h_step_hyp_46074
  have h_ne_zero_hyp_1368 : Arithmetic2.V.mvpolyPolyDef_1352 c t ϑ (𝒮.A l) ≠ 0 := by
    intro h; rw [h, zero_div] at h_step_hyp_46074; exact h_step_hyp_46074 rfl
  have hB0 : Arithmetic2.V.mvpolyPolyDef_1352 c t ϑ 𝒮.B ≠ 0 := by
    intro h; rw [h, div_zero] at h_step_hyp_46074; exact h_step_hyp_46074 rfl
  have h_step_hyp_8266 := artin_galois_prop_lem_1126 (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (polynomial_rings_prop_of_mvpoly_poly_lem_372 c t φ hφ val_fld_2606 hA)
  have h_eq_hyp_3718 := artin_galois_prop_lem_1126 (Nat.pow_le_pow_left (by omega : g₀ + 1 ≤ 2 * g₀ + 1) 3)
    (polynomial_rings_prop_of_mvpoly_poly_lem_372 c t φ hφ val_fld_2606 hB)
  have hsA := polynomial_rings_prop_of_mvpoly_poly_lem_1124 𝒮 c t ϑ _ φ hφ hz val_fld_2606 hA hW hreg.2.1
  have hsB := polynomial_rings_prop_of_mvpoly_poly_lem_1124 𝒮 c t ϑ _ φ hφ hz val_fld_2606 hB hW hreg.2.1
  have key := polynomial_rings_prop_lem_2034 (polynomial_rings_eq_lem_5874 (w := w) i)
    (polynomial_rings_prop_lem_558 (polynomial_rings_prop_lem_1580 hsA h_step_hyp_8266 h_ne_zero_hyp_1368) (polynomial_rings_prop_lem_1580 hsB h_eq_hyp_3718 hB0))
  refine artin_galois_prop_lem_1126 ?_ key
  have h1 : (2 * g₀ + 1) ^ 3 ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 8 ≤ (2 * g₀ + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (2 * g₀ + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  nlinarith

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.AbelianHeightsNs502.PolynomialRingsNs12
