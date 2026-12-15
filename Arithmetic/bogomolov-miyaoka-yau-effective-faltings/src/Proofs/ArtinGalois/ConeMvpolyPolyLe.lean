import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.ArtinGalois.ConePlace

noncomputable section

namespace Arithmetic2.MilnorWood.Cone
open MvPolynomial NumberField Module Real Arithmetic2.V.EffectiveForm PolynomialRingsNs966

private lemma mvpoly_poly_le_lem_296 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma artin_galois_prop_lem_278 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, mvpoly_poly_le_lem_296 h hb, he⟩

private lemma artin_galois_prop_lem_1990 {n : ℕ} {X : CoreArithmeticNs2252 n} {g g' : ℕ} {u : Fin n → X.K} (h : g ≤ g') (hu : X.IsFrame g u) :
    X.IsFrame g' u :=
  ⟨fun l => artin_galois_prop_lem_278 h (hu.1 l), hu.2⟩

private lemma artin_galois_prop_lem_2540 {n : ℕ} {X : CoreArithmeticNs2252 n} {E : Type} [Field E] {z : ArtinGaloisDefsNs6 X.K E} {e e' : ℕ} (h : e ≤ e')
    (hz : X.ArtinGaloisNs1996 z e') : X.ArtinGaloisNs1996 z e :=
  fun f hf => hz f (artin_galois_prop_lem_278 h hf)

private lemma combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private lemma combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (combinatorics_graph_le_lem_1332 hG) h b

private lemma mvpoly_poly_fin_place_le_lem {E : Type} [Field E] [NumberField E] (v : FinitePlace E) (k : ℕ) :
    v (k : E) ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    exact (v.add_le _ _).trans (max_le ih (by simp))

private lemma artin_galois_eq_of_fin_place_lem_18 {E : Type} [Field E] [NumberField E] (v : FinitePlace E) {k N : ℕ}
    (h : k ≤ N) (hN : v (N.factorial : E) = 1) : v (k.factorial : E) = 1 := by
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial h
  rw [hq, Nat.cast_mul, map_mul] at hN
  have h1 := mvpoly_poly_fin_place_le_lem v k.factorial
  have h2 := mvpoly_poly_fin_place_le_lem v q
  have h0 : 0 ≤ v (k.factorial : E) := apply_nonneg v _
  have h_deriv_hyp_28 : 0 ≤ v (q : E) := apply_nonneg v _
  exact le_antisymm h1 (by nlinarith)

private lemma ArtinGaloisDefsNs6.artin_galois_mem_lem_24 {K F : Type} [Field K] [Field F] (z : ArtinGaloisDefsNs6 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  unfold ArtinGaloisDefsNs6.val
  simp only [hx, hy, z.A.mul_mem hx hy, ↓reduceDIte]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma artin_galois_prop_lem_98 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) {n : ℕ} (X : CoreArithmeticNs2252 n) {g : ℕ}
    (hn : n ≤ g) {u : Fin n → X.K} (hu : ∀ l, AlgOfSize g X.τ (u l)) :
    AlgOfSize (G^[4] g) X.τ (matrixLinearDef_1496 X.D u) := by
  obtain ⟨h_mem_hyp_2498, hR, -, -, -, -, -, hD, -⟩ := hS
  let B : ArtinGaloisNs758 := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hg := combinatorics_graph_le_lem_1332 hG
  have h_step_hyp_1538 : ∀ a i, AlgOfSize (G (G (G g))) X.τ (X.D a (u i) / u i) := by
    intro a i
    have sumDef_588 : B.ConvexMeasureNs1988 (G g) (fun l => X.D a (B.y l)) := by
      refine ⟨?_, ?_, fun l => ?_⟩
      · show Fintype.card (Fin n) ≤ G g
        simpa using hn.trans (hg g)
      · show Fintype.card (Fin n) ≤ G g
        simpa using hn.trans (hg g)
      · show AlgOfSize (G g) X.τ (X.D a (X.τ l))
        rw [X.dual a l]
        split_ifs
        · exact_mod_cast (h_mem_hyp_2498 B g (u i) (u i) (hu i) (hu i)).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
        · exact_mod_cast (h_mem_hyp_2498 B g (u i) (u i) (hu i) (hu i)).2.2.2.2.2 0 (by simp)
    have h1 : AlgOfSize (G (G g)) X.τ (X.D a (u i)) :=
      hD B (G g) (X.D a) (u i) sumDef_588 (artin_galois_prop_lem_278 (hg g) (hu i))
    have h2 : AlgOfSize (G g) X.τ (u i)⁻¹ := (h_mem_hyp_2498 B g (u i) (u i) (hu i) (hu i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (h_mem_hyp_2498 B (G (G g)) _ _ h1 (artin_galois_prop_lem_278 (hg (G g)) h2)).2.1
  have hcard : Fintype.card (Fin n) ≤ G (G (G g)) := by
    simpa using hn.trans ((hg g).trans ((hg (G g)).trans (hg (G (G g)))))
  exact (hR B (G (G (G g))) (Fin n)).2 (Matrix.of fun a i => X.D a (u i) / u i) hcard h_step_hyp_1538

theorem artin_galois_eq_lem_10066 : IsArtinGaloisEqPred624 := by
  intro hPL G G' hL hS hV hI hA h_mem_hyp_232 s n m X b F E _ _ _ _ z v hO hm hz core_arithmetic_eq_lem_15176 hb
  have hG := hL.1
  have core_arithmetic_le_of_exp_norm_lem : ∀ k ≤ 99, G^[k] s ≤ G' s := fun k hk => (combinatorics_graph_le_lem_1586 hG hk s).trans (hL.2 s)
  have hgen : ∀ k ≤ 99, X.ArtinGaloisNs1996 z (G^[k] s) := fun k hk => artin_galois_prop_lem_2540 (core_arithmetic_le_of_exp_norm_lem k hk) hz
  have hfac : ∀ k ≤ 99, v ((G^[k] s).factorial : E) = 1 :=
    fun k hk => artin_galois_eq_of_fin_place_lem_18 v (core_arithmetic_le_of_exp_norm_lem k hk) core_arithmetic_eq_lem_15176
  obtain ⟨u₁, c₁, hu₁, h_step_hyp_50286, h_mem_hyp_3830, hineq⟩ := h_mem_hyp_232 s n m X b F E z v hO.1 hm (hgen 1 (by norm_num))
    (hfac 1 (by norm_num)) hb
  rcases h_mem_hyp_3830 with ⟨rfl, hunit⟩ | h_eq_hyp_8302
  swap
  · exact ⟨u₁, c₁, artin_galois_prop_lem_1990 (core_arithmetic_le_of_exp_norm_lem 1 (by norm_num)) hu₁, Or.inr h_eq_hyp_8302, hineq⟩
  by_cases core_arithmetic_eq_lem_7230 : ∀ x, AlgOfSize (G s) X.τ x → v (z.val x) ≤ 1
  · exact ⟨u₁, 0, artin_galois_prop_lem_1990 (core_arithmetic_le_of_exp_norm_lem 1 (by norm_num)) hu₁,
      Or.inl ⟨rfl, hA s n X F E z v hO (hgen 1 (by norm_num)) core_arithmetic_eq_lem_7230⟩, hineq⟩
  push Not at core_arithmetic_eq_lem_7230
  obtain ⟨x, hx, hx1⟩ := core_arithmetic_eq_lem_7230
  have hs : s ≤ G s := combinatorics_graph_le_lem_1332 hG s
  have h_step_hyp_62108 : CoreArithmeticNs2844 (G s) X.τ := by
    obtain ⟨hn, -, r, w, ⟨hr, hw⟩, h_step_hyp_19838, -⟩ := hO
    exact ⟨X.basis.1, hn.trans hs, r, hr.trans hs, w, fun l => artin_galois_prop_lem_278 hs (hw l), h_step_hyp_19838⟩
  obtain ⟨u', c, hu', h_mem_hyp_3238, h_eq_hyp_5684, hvol, hvc⟩ :=
    hI (G s) n X E z v u₁ x h_step_hyp_62108 (hgen 2 (by norm_num)) (hfac 2 (by norm_num)) hu₁ hunit hx hx1
  have hn₂ : n ≤ G^[2] s := hO.1.trans (combinatorics_graph_le_lem_1586 hG (by norm_num : 0 ≤ 2) s)
  have h_step_hyp_45446 : AlgOfSize (G^[6] s) X.τ (matrixLinearDef_1496 X.D u') := by
    have := artin_galois_prop_lem_98 hG hS X hn₂ hu'.1
    rwa [← Function.iterate_add_apply] at this
  have h_le_hyp_14414 : n ≤ G^[6] s := hn₂.trans (combinatorics_graph_le_lem_1586 hG (by norm_num) s)
  have h_step_hyp_9272 : AlgOfSize (G^[6] s) X.τ c := artin_galois_prop_lem_278 (combinatorics_graph_le_lem_1586 hG (by norm_num : 2 ≤ 6) s) h_eq_hyp_5684
  obtain ⟨-, coeff_ne_zero_of_val_lem, h_mem_hyp_2968⟩ := hV (G^[6] s) n X E z h_le_hyp_14414 (hgen 7 (by norm_num))
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu₁.2 (by rw [hvol, zero_mul])
  have deriv_card_coeff_prop_lem : z.val c ≠ 0 := (coeff_ne_zero_of_val_lem c hc0 h_step_hyp_9272).1
  have hzw : z.val (matrixLinearDef_1496 X.D u') ≠ 0 := (coeff_ne_zero_of_val_lem _ hu'.2 h_step_hyp_45446).1
  have hmul : z.val (matrixLinearDef_1496 X.D u₁) = z.val c * z.val (matrixLinearDef_1496 X.D u') := by
    rw [hvol]
    exact z.artin_galois_mem_lem_24 (hgen 6 (by norm_num) c h_step_hyp_9272) (hgen 6 (by norm_num) _ h_step_hyp_45446)
  have polynomial_rings_eq_lem_148 : z.val c ∈ Subfield.closure (Set.range (z.val ∘ u₁)) :=
    (h_mem_hyp_2968 (Fin n) u₁ fun l => artin_galois_prop_lem_278 (combinatorics_graph_le_lem_1586 hG (by norm_num : 1 ≤ 6) s) (hu₁.1 l)).2
      (by simpa using h_le_hyp_14414) c h_mem_hyp_3238 h_step_hyp_9272
  have hcF : z.val c ∈ IntermediateField.adjoin F (Set.range (z.val ∘ u₁)) :=
    (Subfield.closure_le (t := (IntermediateField.adjoin F (Set.range (z.val ∘ u₁))).toSubfield)).2
      (IntermediateField.subset_adjoin F _) polynomial_rings_eq_lem_148
  obtain ⟨a, ha⟩ := h_step_hyp_50286 _ hcF
  have h_le_hyp_6098 : 0 ≤ Place.logNorm (.inr v : Place E) := ((hPL E).2.1 (.inr v) 1 1).2.2.1
  have h_step_hyp_29494 : Place.IsAbelianHeightsExistsPred190 (.inr v : Place E) (z.val ∘ u') ≤ Place.logNorm (.inr v : Place E) := by
    unfold Place.IsAbelianHeightsExistsPred190
    split_ifs
    · exact le_rfl
    · exact h_le_hyp_6098
  have hch₁ : Place.IsAbelianHeightsExistsPred190 (.inr v : Place E) (z.val ∘ u₁) = 0 := by
    unfold Place.IsAbelianHeightsExistsPred190
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact absurd (hunit i) hi
    · rfl
  refine ⟨u', log (v (z.val c)) + Place.IsAbelianHeightsExistsPred190 (.inr v : Place E) (z.val ∘ u'),
    artin_galois_prop_lem_1990 (core_arithmetic_le_of_exp_norm_lem 2 (by norm_num)) hu', Or.inr ⟨a, ?_, ha ▸ hvc, ?_⟩, ?_⟩
  · rintro rfl
    rw [map_zero, map_zero] at ha
    exact deriv_card_coeff_prop_lem ((map_eq_zero v).1 ha)
  · rw [← ha]
    linarith
  · have mvpoly_poly_supp_mem_lem_114 : X.artinGaloisDef_38 z (.inr v) u₁ =
        X.artinGaloisDef_38 z (.inr v) u' + (log (v (z.val c)) + Place.IsAbelianHeightsExistsPred190 (.inr v : Place E) (z.val ∘ u')) := by
      simp only [CoreArithmeticNs2252.artinGaloisDef_38, hch₁, Place.norm]
      rw [hmul, map_mul, Real.log_mul ((map_ne_zero v).2 deriv_card_coeff_prop_lem) ((map_ne_zero v).2 hzw)]
      ring
    rw [← mvpoly_poly_supp_mem_lem_114]
    simpa using hineq

end Arithmetic2.MilnorWood.Cone
