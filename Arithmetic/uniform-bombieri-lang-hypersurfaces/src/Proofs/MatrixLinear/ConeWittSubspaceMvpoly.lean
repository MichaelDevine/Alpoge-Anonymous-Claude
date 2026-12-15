import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
import Proofs.PolynomialRings.ArtinGaloisNs2226PolynomialRingsEq
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisMem
import Proofs.ArtinGalois.ArtinGaloisNs2226ArtinGaloisIff
import Proofs.PolynomialRings.ConeCoreArithmeticNs2252

noncomputable section

namespace Arithmetic2.MilnorWood.Cone

open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966
open MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm PolynomialRingsNs966

namespace MatrixLinearNs2230

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

theorem mvpoly_poly_eq_lem_126 {σ : Type} (i : σ) : Bounded2 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 i

theorem coreArithmeticDef_2754 {σ : Type} {g : ℕ} (c : ℤ) (h : c.natAbs ≤ 2 ^ g) :
    Bounded2 g (MvPolynomial.C c : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 c h

theorem mvpoly_poly_eq_lem_2512 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (-P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.1 h

theorem witt_subspace_eq_lem_398 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P + Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem deriv_eq_lem_116 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem artin_galois_prop_lem_3028 {ι K : Type} [CommRing K] {y : ι → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  unfold AlgOfSize Exceptional at *
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

theorem artin_galois_prop_lem_1888 {n r : ℕ} (F : CoreArithmeticNs2252 n) {s s' : ℕ} {e : Fin r → F.K} (h : s ≤ s') (he : F.ConvexMeasureNs1988 s e) :
    F.ConvexMeasureNs1988 s' e := by
  unfold CoreArithmeticNs2252.ConvexMeasureNs1988 at *
  exact ⟨he.1.trans h, fun i => artin_galois_prop_lem_3028 h (he.2 i)⟩

theorem matrix_linear_prop_lem_1156 {K : Type} [Field K] [CharZero K] {n g g' : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : PolynomialRingsNs966.CoreArithmeticNs2844 g z) : PolynomialRingsNs966.CoreArithmeticNs2844 g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hg⟩ := hz
  exact ⟨hi, hn.trans h, s, hs.trans h, w, fun l => artin_galois_prop_lem_3028 h (hw l), hg⟩

theorem matrix_linear_prop_lem_900 {K : Type} [Field K] [CharZero K] {n s s' : ℕ} {τ : Fin n → K}
    {O : ValuationSubring K} (h : s ≤ s') (hO : ArtinGaloisNs30 s τ O) : ArtinGaloisNs30 s' τ O := by
  unfold ArtinGaloisNs30 at *
  obtain ⟨z, hz, hs, hu⟩ := hO
  exact ⟨z, hz, fun i => artin_galois_prop_lem_3028 h (hs i), hu⟩

theorem matrix_linear_prop_lem_1454 {n : ℕ} (F : CoreArithmeticNs2252 n) {s s' : ℕ} {b : F.K} {S : Set F.K} (h : s ≤ s')
    (hb : F.ArtinGaloisNs3030 s b S) : F.ArtinGaloisNs3030 s' b S := by
  unfold CoreArithmeticNs2252.ArtinGaloisNs3030 at *
  obtain ⟨O, l, hO, hl, hbl, hS⟩ := hb
  exact ⟨O, l, matrix_linear_prop_lem_900 h hO, artin_galois_prop_lem_3028 h hl, hbl, hS⟩

theorem val_ne_zero_lem_52 {n : ℕ} (F : CoreArithmeticNs2252 n) (O : ValuationSubring F.K) (i : Fin n) :
    ∃ u d : F.K, O.valuation u = 1 ∧ AlgOfSize 4 F.τ u ∧ d ≠ 0 ∧
      (∀ a, F.D a u = if a = i then d else 0) ∧
      ∀ B, 1 ≤ B → O.valuation (F.τ i) ≤ B → (O.valuation d)⁻¹ ≤ B ^ 2 := by
  have h_le_hyp_8702 : F.τ i ≠ 0 := F.basis.1.ne_zero i
  rcases lt_trichotomy (O.valuation (F.τ i)) 1 with h | h | h
  · refine ⟨1 + F.τ i, 1, Valuation.map_one_add_of_lt _ h, ?_, one_ne_zero, ?_, ?_⟩
    · refine ⟨(MvPolynomial.X none + -MvPolynomial.X (some i)) + MvPolynomial.C (-1), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0
        simp at this
      · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by norm_num)
          (witt_subspace_eq_lem_398 (witt_subspace_eq_lem_398 (mvpoly_poly_eq_lem_126 _) (mvpoly_poly_eq_lem_2512 (mvpoly_poly_eq_lem_126 _))) (coreArithmeticDef_2754 (-1) (by norm_num)))
      · simp
    · intro a
      rw [map_add, Derivation.map_one_eq_zero, F.dual a i, zero_add]
    · intro B hB _
      rw [map_one, inv_one]
      exact one_le_pow_of_one_le' hB 2
  · refine ⟨F.τ i, 1, h, ?_, one_ne_zero, fun a => F.dual a i, ?_⟩
    · refine ⟨MvPolynomial.X none + -MvPolynomial.X (some i), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun o : Option (Fin n) => o.elim (1 : ℤ) 0)) h0
        simp at this
      · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by norm_num) (witt_subspace_eq_lem_398 (mvpoly_poly_eq_lem_126 _) (mvpoly_poly_eq_lem_2512 (mvpoly_poly_eq_lem_126 _)))
      · simp
    · intro B hB _
      rw [map_one, inv_one]
      exact one_le_pow_of_one_le' hB 2
  · have core_arithmetic_eq_lem_15176 : O.valuation (F.τ i)⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    refine ⟨1 + (F.τ i)⁻¹, -((F.τ i)⁻¹ ^ 2), Valuation.map_one_add_of_lt _ core_arithmetic_eq_lem_15176, ?_,
      neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero h_le_hyp_8702)), ?_, ?_⟩
    · refine ⟨(MvPolynomial.X none * MvPolynomial.X (some i) + -MvPolynomial.X (some i)) +
        MvPolynomial.C (-1), ?_, ?_, ?_⟩
      · intro h0
        have := congrArg (MvPolynomial.eval (fun _ => (0 : ℤ))) h0
        simp at this
      · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by norm_num)
          (witt_subspace_eq_lem_398 (witt_subspace_eq_lem_398 (deriv_eq_lem_116 (mvpoly_poly_eq_lem_126 _) (mvpoly_poly_eq_lem_126 _)) (witt_subspace_prop_of_mvpoly_poly_lem_190 (by norm_num) (mvpoly_poly_eq_lem_2512 (mvpoly_poly_eq_lem_126 _))))
            (coreArithmeticDef_2754 (-1) (by norm_num)))
      · simp
        field_simp
        ring
    · intro a
      rw [map_add, Derivation.map_one_eq_zero, Derivation.leibniz_inv, F.dual a i, zero_add]
      split_ifs <;> simp
    · intro B _ hB
      rw [Valuation.map_neg, map_pow, map_inv₀, inv_pow, inv_inv]
      exact pow_le_pow_left' hB 2

theorem prod_eq_lem_428 {n : ℕ} (F : CoreArithmeticNs2252 n) (u d : Fin n → F.K)
    (hD : ∀ i a, F.D a (u i) = if a = i then d i else 0) :
    matrixLinearDef_1496 F.D u = ∏ i, d i / u i := by
  unfold matrixLinearDef_1496
  have : (Matrix.of fun a i => F.D a (u i) / u i) = Matrix.diagonal fun i => d i / u i := by
    ext a i
    rw [Matrix.of_apply, hD i a, Matrix.diagonal_apply]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [this, Matrix.det_diagonal]

theorem polynomial_rings_exists_lem_6 {n : ℕ} (F : CoreArithmeticNs2252 n) (O : ValuationSubring F.K) {s : ℕ} (hn : n ≤ s) (h4 : 4 ≤ s) :
    ∃ u : Fin n → F.K, F.ConvexMeasureNs1988 s u ∧ (∀ i, O.valuation (u i) = 1) ∧ matrixLinearDef_1496 F.D u ≠ 0 ∧
      F.CoreArithmeticNs524 O (2 * n) (matrixLinearDef_1496 F.D u)⁻¹ := by
  choose u d hu hs hd hD hB using val_ne_zero_lem_52 F O
  have hlv := prod_eq_lem_428 F u d hD
  have hu0 : ∀ i, u i ≠ 0 := fun i h0 => by
    have := hu i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  refine ⟨u, ⟨by simpa using hn, fun i => artin_galois_prop_lem_3028 h4 (hs i)⟩, hu, ?_, ?_⟩
  · rw [hlv]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => div_ne_zero (hd i) (hu0 i)
  · intro B hB1 hτ
    rw [hlv, map_inv₀, map_prod]
    simp only [map_div₀, hu, div_one]
    rw [← Finset.prod_inv_distrib]
    calc ∏ i, (O.valuation (d i))⁻¹ ≤ ∏ _i : Fin n, B ^ 2 :=
          Finset.prod_le_prod fun i _ => hB i B hB1 (hτ i)
      _ = B ^ (2 * n) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

theorem abelian_heights_le_lem_826 {K : Type} [Field K] {O : ValuationSubring K} {k : ℕ} {π a a' : K}
    (h_step_hyp_15080 : O.valuation π < 1) (hk : π ^ k * a ≠ 0) (ha' : a' ≠ 0)
    (hlt : O.valuation a < O.valuation a') :
    ∃ π' : K, O.valuation π' < 1 ∧ π' ^ (k + 1) * a' ≠ 0 ∧
      O.valuation (π ^ k * a) ≤ O.valuation (π' ^ (k + 1) * a') := by
  have ha : a ≠ 0 := right_ne_zero_of_mul hk
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = a / a' := ⟨_, rfl⟩
  have h_step_hyp_53030 : a = ρ * a' := by rw [hρ, div_mul_cancel₀ _ ha']
  have h_lt_hyp_894 : ρ ≠ 0 := by rw [hρ]; exact div_ne_zero ha ha'
  have h_le_hyp_10326 : O.valuation ρ < 1 := by
    by_contra hc
    rw [not_lt] at hc
    apply (not_le.mpr hlt)
    rw [h_step_hyp_53030, map_mul]
    calc O.valuation a' = 1 * O.valuation a' := (one_mul _).symm
      _ ≤ O.valuation ρ * O.valuation a' := mul_le_mul_left hc _
  rw [h_step_hyp_53030]
  rcases lt_or_ge (O.valuation ρ) (O.valuation π) with h | h
  · have hπ : π ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    refine ⟨π, h_step_hyp_15080, mul_ne_zero (pow_ne_zero _ hπ) ha', ?_⟩
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, pow_succ, mul_assoc]
    exact mul_le_mul_right (mul_le_mul_left h.le _) _
  · refine ⟨ρ, h_le_hyp_10326, mul_ne_zero (pow_ne_zero _ h_lt_hyp_894) ha', ?_⟩
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, pow_succ, mul_assoc]
    exact mul_le_mul_left (pow_le_pow_left' h k) _

theorem matrix_linear_prop_of_val_lem_6 {n : ℕ} (F : CoreArithmeticNs2252 n) {O : ValuationSubring F.K} {e : ℕ} {x x' : F.K}
    (hx : x ≠ 0) (hle : O.valuation x ≤ O.valuation x') (hP : F.CoreArithmeticNs524 O e x⁻¹) :
    F.CoreArithmeticNs524 O e x'⁻¹ := by
  intro B hB hτ
  refine le_trans ?_ (hP B hB hτ)
  rw [map_inv₀, map_inv₀]
  exact inv_anti₀ ((Valuation.pos_iff _).mpr hx) hle

end MatrixLinearNs2230

open MatrixLinearNs2230 in
theorem MatrixLinearNs2230 : IsPolynomialRingsEqPred470 := by
  intro G G' matrix_eq_zero_lem_168 hR s n L m r X t b O mvpoly_poly_submodule_exists_lem_6 ht h_le_hyp_1048 hms hb hO
  have hG := matrix_eq_zero_lem_168.1
  have hsG : ∀ k ≤ L + 1, G^[k + 1] s ≤ G' s := fun k hk =>
    (hG.core_arithmetic_le_lem_3712 (by have := hG.artin_galois_le_lem_3310 99 s; omega)).trans (by simpa using matrix_eq_zero_lem_168.2 s)
  have h4 : 4 ≤ G s := by
    refine le_trans ?_ (hG.2 s)
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hn : n ≤ G s := mvpoly_poly_submodule_exists_lem_6.2.1.trans (hG.core_arithmetic_le_lem_262 1 s)
  have key : ∀ k ≤ L, X.IsValExistsPred84 O L m b ∨ X.ArtinGaloisNs3030 (G' s) b {f | X.IsValExistsPred52 t m f} ∨
      ∃ u : Fin n → X.K, X.ConvexMeasureNs1988 (G^[k + 1] s) u ∧ (∀ i, O.valuation (u i) = 1) ∧
        ∃ π : X.K, O.valuation π < 1 ∧ π ^ k * matrixLinearDef_1496 X.D u ≠ 0 ∧
          X.CoreArithmeticNs524 O (2 * n) (π ^ k * matrixLinearDef_1496 X.D u)⁻¹ := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨u, hu, hu1, hu0, hP⟩ := polynomial_rings_exists_lem_6 X O hn h4
      refine Or.inr (Or.inr ⟨u, by simpa using hu, hu1, 0, by rw [map_zero]; exact zero_lt_one,
        by simpa using hu0, by simpa using hP⟩)
    | succ k ih =>
      rcases ih (by omega) with h | h | ⟨u, hu, hu1, π, h_step_hyp_15080, nat_deg_lt_fld_2, hP⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      have hsk : s ≤ G^[k + 1] s := hG.core_arithmetic_le_lem_262 (k + 1) s
      have hu0 : matrixLinearDef_1496 X.D u ≠ 0 := right_ne_zero_of_mul nat_deg_lt_fld_2
      rcases hR (G^[k + 1] s) n m r X t b O u (matrix_linear_prop_lem_1156 hsk mvpoly_poly_submodule_exists_lem_6) (artin_galois_prop_lem_1888 X hsk ht)
          (hms.trans hsk) (artin_galois_prop_lem_3028 hsk hb) hO hu hu1 hu0 with
        hle | ⟨u', hu', h_step_hyp_16400, hlt⟩ | hsep
      · exact Or.inl ⟨u, hu1, Or.inl hle⟩
      · have h_ne_zero_hyp_660 : matrixLinearDef_1496 X.D u' ≠ 0 := by
          intro h
          rw [h, map_zero] at hlt
          exact not_lt_zero hlt
        obtain ⟨π', h1, h2, h3⟩ := abelian_heights_le_lem_826 h_step_hyp_15080 nat_deg_lt_fld_2 h_ne_zero_hyp_660 hlt
        refine Or.inr (Or.inr ⟨u', ?_, h_step_hyp_16400, π', h1, h2, matrix_linear_prop_of_val_lem_6 X nat_deg_lt_fld_2 h3 hP⟩)
        rw [Function.iterate_succ_apply']
        exact hu'
      · refine Or.inr (Or.inl (matrix_linear_prop_lem_1454 X ?_ hsep))
        rw [← Function.iterate_succ_apply' G (k + 1) s]
        exact hsG (k + 1) (by omega)
  rcases key L le_rfl with h | h | ⟨u, -, hu1, π, h_step_hyp_15080, nat_deg_lt_fld_2, hP⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact Or.inl ⟨u, hu1, Or.inr ⟨π, h_step_hyp_15080, nat_deg_lt_fld_2, hP⟩⟩

end Arithmetic2.MilnorWood.Cone
