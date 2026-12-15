import Proofs.WittSubspace.WittSubspaceNs60LogLe1324

section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs60.WittSubspaceIntegersNs
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module

section Integers

theorem log_le_lem_1324 (a : ℤ) : 0 ≤ Arithmetic2.artinGaloisDef a := Real.log_nonneg (le_max_left _ _)

theorem log_abs_le_lem_66 (a b : ℤ) : Arithmetic2.artinGaloisDef (a * b) ≤ Arithmetic2.artinGaloisDef a + Arithmetic2.artinGaloisDef b := by
  unfold Arithmetic2.artinGaloisDef
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity))

theorem log_abs_eq_lem_20 {a : ℤ} (ha : a ≠ 0) : Arithmetic2.artinGaloisDef a = Real.log |(a : ℝ)| := by
  unfold Arithmetic2.artinGaloisDef
  rw [max_eq_right]
  have := Int.one_le_abs ha
  rw [← Int.cast_abs]
  exact_mod_cast this

theorem log_ne_zero_lem_20 {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : Arithmetic2.artinGaloisDef (a * b) = Arithmetic2.artinGaloisDef a + Arithmetic2.artinGaloisDef b := by
  rw [log_abs_eq_lem_20 ha, log_abs_eq_lem_20 hb, log_abs_eq_lem_20 (mul_ne_zero ha hb)]
  push_cast
  rw [abs_mul, Real.log_mul (by positivity) (by positivity)]

theorem abs_le_lem_2358 {a : ℤ} (ha : a ≠ 0) (m : ℕ) : Arithmetic2.artinGaloisDef (a ^ m) = m * Arithmetic2.artinGaloisDef a := by
  induction m with
  | zero => simp [Arithmetic2.artinGaloisDef]
  | succ m ih =>
    rw [pow_succ, log_ne_zero_lem_20 (pow_ne_zero _ ha) ha, ih]
    push_cast
    ring

end Integers

section h_step_hyp_30276
variable (witt_subspace_eq_of_mvpoly_poly_lem_350 : ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.InfPlaceFinrankLogStruct4) {F : Type} [Field F] [NumberField F]
include witt_subspace_eq_of_mvpoly_poly_lem_350

theorem polynomial_rings_le_lem_316 (x y : 𝓞 F) : WittSubspaceNs70.logHeightFinrankDef_2 (x * y) ≤ WittSubspaceNs70.logHeightFinrankDef_2 x + WittSubspaceNs70.logHeightFinrankDef_2 y := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x y).1

theorem witt_subspace_le_lem_850 (x y : 𝓞 F) : WittSubspaceNs70.logHeightFinrankDef_2 (x + y) ≤ max (WittSubspaceNs70.logHeightFinrankDef_2 x) (WittSubspaceNs70.logHeightFinrankDef_2 y) + 1 := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x y).2.1

theorem combinatorics_graph_eq_lem_1380 (x : 𝓞 F) : WittSubspaceNs70.logHeightFinrankDef_2 (-x) = WittSubspaceNs70.logHeightFinrankDef_2 x := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x x).2.2.1

theorem log_height_ne_zero_lem_4 (x : 𝓞 F) : 0 ≤ WittSubspaceNs70.logHeightFinrankDef_2 x := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x x).2.2.2.1

theorem finrank_le_lem_320 (x y : 𝓞 F) (hy : y ≠ 0) : WittSubspaceNs70.logHeightFinrankDef_2 x ≤ WittSubspaceNs70.logHeightFinrankDef_2 (x * y) + ((finrank ℚ F : ℝ) - 1) * WittSubspaceNs70.logHeightFinrankDef_2 y :=
  ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x y).2.2.2.2.1 hy

theorem finrank_le_lem_26 (x : 𝓞 F) : Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) ≤ finrank ℚ F * WittSubspaceNs70.logHeightFinrankDef_2 x := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x x).2.2.2.2.2.2.1

theorem log_abs_eq_lem_14 (x : 𝓞 F) (hx : x ≠ 0) :
    Arithmetic2.artinGaloisDef (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F)) :=
  ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x x).2.2.2.2.2.2.2.1 hx

theorem inf_place_exp_le_lem_8 (x : 𝓞 F) (L : ℝ) (hL : 0 ≤ L) : WittSubspaceNs70.logHeightFinrankDef_2 x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem combinatorics_graph_eq_lem_2140 (m : ℤ) : WittSubspaceNs70.logHeightFinrankDef_2 (m : 𝓞 F) = Arithmetic2.artinGaloisDef m := ((witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 0 0).2.2.2.2.2.2.2.2.2 m

theorem witt_subspace_eq_zero_lem_246 : WittSubspaceNs70.logHeightFinrankDef_2 (1 : 𝓞 F) = 0 := by
  have := combinatorics_graph_eq_lem_2140 witt_subspace_eq_of_mvpoly_poly_lem_350 (F := F) 1
  simp only [Int.cast_one] at this
  rw [this]; simp [Arithmetic2.artinGaloisDef]

theorem log_height_eq_zero_lem_14 : WittSubspaceNs70.logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  have := combinatorics_graph_eq_lem_2140 witt_subspace_eq_of_mvpoly_poly_lem_350 (F := F) 0
  simp only [Int.cast_zero] at this
  rw [this]; simp [Arithmetic2.artinGaloisDef]

theorem abs_le_lem_486 (x : 𝓞 F) (m : ℕ) : WittSubspaceNs70.logHeightFinrankDef_2 (x ^ m) ≤ m * WittSubspaceNs70.logHeightFinrankDef_2 x := by
  induction m with
  | zero => simp [witt_subspace_eq_zero_lem_246 witt_subspace_eq_of_mvpoly_poly_lem_350]
  | succ m ih =>
    rw [pow_succ]
    have := polynomial_rings_le_lem_316 witt_subspace_eq_of_mvpoly_poly_lem_350 (x ^ m) x
    push_cast
    linarith

theorem abs_sum_prod_le_lem_4 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) : WittSubspaceNs70.logHeightFinrankDef_2 (∏ i ∈ s, f i) ≤ ∑ i ∈ s, WittSubspaceNs70.logHeightFinrankDef_2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [witt_subspace_eq_zero_lem_246 witt_subspace_eq_of_mvpoly_poly_lem_350]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have := polynomial_rings_le_lem_316 witt_subspace_eq_of_mvpoly_poly_lem_350 (f a) (∏ i ∈ s, f i)
    linarith

theorem card_sum_le_lem_26 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i ∈ s, WittSubspaceNs70.logHeightFinrankDef_2 (f i) ≤ B) :
    WittSubspaceNs70.logHeightFinrankDef_2 (∑ i ∈ s, f i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_height_eq_zero_lem_14 witt_subspace_eq_of_mvpoly_poly_lem_350, hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := witt_subspace_le_lem_850 witt_subspace_eq_of_mvpoly_poly_lem_350 (f a) (∑ i ∈ s, f i)
    have h2 := h a (Finset.mem_insert_self a s)
    have h3 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h4 : max (WittSubspaceNs70.logHeightFinrankDef_2 (f a)) (WittSubspaceNs70.logHeightFinrankDef_2 (∑ i ∈ s, f i)) ≤ B + s.card :=
      max_le (by have : (0 : ℝ) ≤ s.card := by positivity
                 linarith) h3
    push_cast
    linarith

theorem det_card_le_of_matrix_lem_10 {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ (𝓞 F)) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ b i, WittSubspaceNs70.logHeightFinrankDef_2 (A b i) ≤ B) : WittSubspaceNs70.logHeightFinrankDef_2 A.det ≤ Fintype.card μ * B + (Fintype.card μ).factorial := by
  rw [Matrix.det_apply]
  have h_abs_hyp_36 : ∀ π : Equiv.Perm μ, WittSubspaceNs70.logHeightFinrankDef_2 (Equiv.Perm.sign π • ∏ i, A (π i) i) ≤ Fintype.card μ * B := by
    intro π
    have mvpoly_poly_tot_deg_le_lem_206 : WittSubspaceNs70.logHeightFinrankDef_2 (∏ i, A (π i) i) ≤ Fintype.card μ * B := by
      refine (abs_sum_prod_le_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _).trans ?_
      calc ∑ i, WittSubspaceNs70.logHeightFinrankDef_2 (A (π i) i) ≤ ∑ _i : μ, B := Finset.sum_le_sum fun i _ => h _ _
        _ = Fintype.card μ * B := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs
    · rw [hs, one_smul]; exact mvpoly_poly_tot_deg_le_lem_206
    · rw [hs, Units.neg_smul, one_smul, combinatorics_graph_eq_lem_1380 witt_subspace_eq_of_mvpoly_poly_lem_350]; exact mvpoly_poly_tot_deg_le_lem_206
  have := card_sum_le_lem_26 witt_subspace_eq_of_mvpoly_poly_lem_350 Finset.univ _ (Fintype.card μ * B) (by positivity) fun π _ => h_abs_hyp_36 π
  simpa [Fintype.card_perm] using this

theorem deg_le_lem_22 {σ : Type} [Fintype σ] (b : σ →₀ ℕ) (f : σ → 𝓞 F) (Y : ℝ) (hY : ∀ s, WittSubspaceNs70.logHeightFinrankDef_2 (f s) ≤ Y) :
    WittSubspaceNs70.logHeightFinrankDef_2 (eval f (monomial b 1)) ≤ b.degree * Y := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.degree_eq_sum]
  refine (abs_sum_prod_le_lem_4 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ => (abs_le_lem_486 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _).trans ?_
  exact mul_le_mul_of_nonneg_left (hY s) (by positivity)

theorem witt_subspace_eq_zero_of_deg_sum_lem {σ : Type} [Fintype σ] (κ : ℕ) (R : ℝ) (hR : 0 ≤ R) (y : σ → 𝓞 F)
    (h : ¬ ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60.IsMvpolyPolyCoeffExistsPred24 κ R y) [Fintype {b : σ →₀ ℕ // b.degree = κ}] (c : {b : σ →₀ ℕ // b.degree = κ} → 𝓞 F)
    (hc : ∀ i, WittSubspaceNs70.logHeightFinrankDef_2 (c i) ≤ R) (hsum : ∑ i, c i * eval y (monomial i.1 1) = 0) : c = 0 := by
  classical
  by_contra coeff_ne_zero_of_val_lem
  apply h
  refine ⟨∑ b, monomial b.1 (c b), ?_, ?_, ?_, ?_⟩
  · obtain ⟨b₀, hb₀⟩ := Function.ne_iff.mp coeff_ne_zero_of_val_lem
    intro H
    have := congrArg (fun P : MvPolynomial σ (𝓞 F) => P.coeff b₀.1) H
    rw [coeff_sum] at this
    simp only [coeff_monomial] at this
    rw [Finset.sum_eq_single b₀ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
      (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl] at this
    exact hb₀ (by simpa using this)
  · exact IsHomogeneous.sum _ _ _ fun b _ => isHomogeneous_monomial _ b.2
  · intro a
    rw [coeff_sum]
    simp only [coeff_monomial]
    by_cases ha : a.degree = κ
    · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => if_neg fun h' => hb (Subtype.ext h'))
        (fun h' => absurd (Finset.mem_univ _) h'), if_pos rfl]
      exact hc _
    · rw [Finset.sum_eq_zero fun b _ => if_neg fun (h' : b.1 = a) => ha (h' ▸ b.2), log_height_eq_zero_lem_14 witt_subspace_eq_of_mvpoly_poly_lem_350]
      exact hR
  · rw [map_sum]
    convert hsum using 2 with b
    simp [eval_monomial]

end h_step_hyp_30276

section h_step_hyp_13046
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β S : Type} [CommRing S] [Algebra K S]

theorem witt_subspace_eq_of_witt_mvpoly_lem_26 (hn : 0 < n) (den : MvPolynomial α (WittVector p K)) (x : ArtinGaloisNs1088 p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (ExplicitBounds.WittSubspaceNs940.coeffDef_18 p K n (β := β) den) = (ExplicitBounds.WittSubspaceNs940.wittMvpolyPolyDef_6 p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [ExplicitBounds.WittSubspaceNs940.coeffDef_18, map_pow]
  congr 1
  have key : ∀ W : WittVector p (ExplicitBounds.WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β)),
      ev K (fun _ : α ⊕ β => n) x (W.coeff 0) = WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (ExplicitBounds.WittSubspaceNs940.WittMvpolyPolyStruct12 K n (α ⊕ β)))) (fun a => threeSiteGhzOrWittVar p _ K (Sum.inl a)) den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp [WittVector.map_coeff, threeSiteGhzOrWittVar, ev, hn]
    exact aeval_X _ _

end h_step_hyp_13046

end Arithmetic2.V.WittSubspaceNs60.WittSubspaceIntegersNs
