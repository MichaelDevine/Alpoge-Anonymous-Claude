module
public import Proofs.WittSubspace.PolynomialRingsNs264CoreArithmetic2072
public import Proofs.MatrixLinear.PolynomialRingsNs464ArtinGalois3028
public import Proofs.PolynomialRings.PolynomialRingsNs464ValuesPolynomialRingsEq
public import Proofs.WittSubspace.PolynomialRingsNs464HelpersWittSubspaceEq

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264
open AbcStatement NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs1664
  PolynomialRingsNs464

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : Bounded2 g p)
    (hg : g ≤ g') : Bounded2 g' p :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, he⟩

private theorem matrix_linear_eq_lem_226 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

private theorem mvpoly_poly_mem_lem_304 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {σ : Type} (ξ : σ → K)
    (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let h_mem_hyp_3112 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval h_mem_hyp_3112 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval h_mem_hyp_3112 p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval h_mem_hyp_3112 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ h_mem_hyp_3112) = fun i => z.val (ξ i) := funext fun i => (matrix_linear_eq_lem_226 z (hξ i)).symm
  rw [matrix_linear_eq_lem_226 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

private theorem witt_subspace_ne_zero_lem_210 {P : Pair} {t : ℕ} {u : Fin t → P.K}
    {I : Fin P.n → Fin t} (h : P.matrixDetDef_90 (u ∘ I) ≠ 0) (l : Fin P.n) : u (I l) ≠ 0 := by
  intro h0
  apply h
  unfold Pair.matrixDetDef_90
  refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
  simp [h0]

private theorem witt_subspace_eq_lem_3314 {ι : Type} [Finite ι] [Nonempty ι] (v : ι → ℝ) (b : ι)
    (hb : ∀ b', v b' ≤ v b) : ⨆ b', v b' = v b :=
  le_antisymm (ciSup_le hb) (le_ciSup (Finite.bddAbove_range v) b)

theorem witt_subspace_eq_lem_1654 : PolynomialRingsNs464 := by
  classical
  intro G G' hL hS hC h_mem_hyp_3372 g P T m k N f hf hD h_step_hyp_48964 h_step_hyp_39358
  obtain ⟨t, ht, u, hu, hF⟩ := h_step_hyp_39358
  have hG := hL.1
  have hP := h_step_hyp_48964.1
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  have log_height_finrank_log_le_lem_8 : Sized2 P T (G^[8] g) m k u f := matrix_linear_prop_lem_2482 hG hS hD h_step_hyp_48964 ht hu
  obtain ⟨j₀, prop_fld_236⟩ := P.proper
  have hn : P.n ≤ g := by
    have h1 := Fintype.card_le_of_injective T fun a b h => hind.injective (congrArg P.x h)
    simp only [Fintype.card_fin] at h1
    have h2 := hP.1
    have h3 := j₀.pos
    omega
  let e := (Fintype.equivFin {I : Fin P.n → Fin t // P.matrixDetDef_90 (u ∘ I) ≠ 0}).symm
  have hcard : Fintype.card {I : Fin P.n → Fin t // P.matrixDetDef_90 (u ∘ I) ≠ 0} ≤ t ^ P.n := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp
  obtain ⟨hnR, h_step_hyp_40434, h_le_hyp_724, h_le_hyp_8934, -⟩ := core_arithmetic_le_lem_3088 hL hn ht hcard
  have hτ : Fintype.card (wittSubspaceDef_270 P T hind).τ ≤ G (G^[8] g) := by
    change Fintype.card (Fin P.n) ≤ _
    have := log_height_finrank_log_le_lem_8.card
    rw [Fintype.card_fin]
    omega
  obtain ⟨hfin, h_step_hyp_39692⟩ := hC (wittSubspaceDef_270 P T hind) (G (G^[8] g)) hτ
  change {c : P.K | AlgOfSize (G (G^[8] g)) (P.x ∘ T) c}.Finite at hfin
  change {c : P.K | AlgOfSize (G (G^[8] g)) (P.x ∘ T) c}.ncard ≤ G (G (G^[8] g)) at h_step_hyp_39692
  refine ⟨_, (G (G^[8] g)).factorial, fun a => u ∘ (e a).1, hfin.toFinset, hnR, ⟨?_, ?_⟩,
    fun i => hfin.mem_toFinset.2 (artin_galois_prop_lem_3028 (log_height_finrank_log_le_lem_8.sec i).1 h_le_hyp_8934), Nat.factorial_pos _,
    fun a i => hu _, fun a => (e a).2, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact h_step_hyp_39692.trans h_step_hyp_40434
  · intro c hc
    exact artin_galois_prop_lem_3028 (hfin.mem_toFinset.1 hc) h_le_hyp_724
  intro F _ _ z h𝒢
  have hz : IsWittSubspaceMemPred14 (G (G^[8] g)) (P.x ∘ T) z := fun c hc => h𝒢 c (hfin.mem_toFinset.2 hc)
  have hxA : ∀ b, P.x b ∈ z.A := fun b => witt_subspace_mem_lem_362 z hG hz (log_height_finrank_log_le_lem_8.coord b).1
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    exact ⟨i, hi⟩
  have abs_sum_le_lem_246 := (witt_subspace_ne_zero_lem_44 z hG hz (log_height_finrank_log_le_lem_8.sec i₀).1 (log_height_finrank_log_le_lem_8.sec i₀).2 hi₀).2
  have hS : (G (G^[8] g)) ≤ (G (G^[8] g)).factorial := Nat.self_le_factorial _
  have hinf : ∀ w : InfinitePlace F, ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t),
      P.matrixDetDef_90 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      ∀ i, w (z.val (f i)) ≤ ((G (G^[8] g)).factorial : ℝ) *
        (w (z.val (P.x b)) ^ k * w (z.val (P.matrixDetDef_90 (u ∘ I))) ^ m) := by
    intro w
    obtain ⟨b, I, hI, hb, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := polynomial_rings_exists_lem_150 hG h_mem_hyp_3372 hind hF log_height_finrank_log_le_lem_8 z hz w.1
    refine ⟨b, I, hI, hb, fun i => ?_⟩
    obtain ⟨N', h_step_hyp_43518, -, hN'⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 i
    exact witt_subspace_le_of_inf_place_lem_50 w hS h_step_hyp_43518
      (mul_nonneg (pow_nonneg (w.1.nonneg _) _) (pow_nonneg (w.1.nonneg _) _)) hN'
  have hfp : ∀ w : FinitePlace F, ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t),
      P.matrixDetDef_90 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      (∀ i, w (((G (G^[8] g)).factorial : ℕ) : F) * w (z.val (f i)) ≤
        w (z.val (P.x b)) ^ k * w (z.val (P.matrixDetDef_90 (u ∘ I))) ^ m) ∧
      (w (((G (G^[8] g)).factorial : ℕ) : F) = 1 → ¬ WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P (fun b => z.val (P.x b)) w →
        ∀ l, w (z.val (u (I l))) = 1) := by
    intro w
    by_cases h :
      w (((G (G^[8] g)).factorial : ℕ) : F) = 1 ∧ ¬ WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P (fun b => z.val (P.x b)) w
    · obtain ⟨b, I, hI, hb, hU, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := witt_subspace_exists_of_fin_place_lem_14 hG h_mem_hyp_3372 hind hF log_height_finrank_log_le_lem_8 z hz w
        (fun N' h0 h1 => witt_subspace_eq_of_fin_place_lem_58 w h.1 h0 h1) h.2
      exact ⟨b, I, hI, hb, fun i => by rw [h.1, one_mul]; exact supp_coeff_le_of_mvpoly_poly_lem_80 i, fun _ _ => hU⟩
    · obtain ⟨b, I, hI, hb, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := polynomial_rings_exists_lem_150 hG h_mem_hyp_3372 hind hF log_height_finrank_log_le_lem_8 z hz w.1
      refine ⟨b, I, hI, hb, fun i => ?_, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      obtain ⟨N', h_step_hyp_43518, h_le_hyp_7014, hN'⟩ := supp_coeff_le_of_mvpoly_poly_lem_80 i
      exact witt_subspace_le_of_fin_place_lem_128 w h_step_hyp_43518 h_le_hyp_7014 (w.1.nonneg _) hN'
  choose idealDef_142 II hJI h_eq_hyp_5670 hI using hinf
  choose polynomial_rings_eq_lem_4016 artinGaloisDef_1412 h_mem_hyp_3164 hbF h_step_hyp_11026 h_ne_zero_hyp_1504 using hfp
  refine ⟨fun h => abs_sum_le_lem_246 (by simpa using congrFun h i₀),
    fun a => (witt_subspace_ne_zero_lem_44 z hG hz (log_height_finrank_log_le_lem_8.jac (e a).1 (e a).1).1 (log_height_finrank_log_le_lem_8.jac (e a).1 (e a).1).2.1
      (e a).2).2,
    fun a i => (witt_subspace_ne_zero_lem_44 z hG hz (log_height_finrank_log_le_lem_8.unit _).1 (log_height_finrank_log_le_lem_8.unit _).2
      (witt_subspace_ne_zero_lem_210 (e a).2 i)).2, ⟨j₀, ?_⟩,
    fun _ w => e.symm ⟨II w, hJI w⟩, fun _ w => e.symm ⟨artinGaloisDef_1412 w, h_mem_hyp_3164 w⟩, ⟨?_, ?_, ?_⟩⟩
  · have sumDef_264 := log_height_finrank_log_le_lem_8.form j₀ 0
    have h0 : aeval (fun i => P.x i / P.x 0) (P.g j₀) = aeval P.x (P.g j₀) := by simp [P.x_zero]
    rw [h0] at sumDef_264
    rw [← mvpoly_poly_mem_lem_304 z P.x hxA (P.g j₀)]
    exact (witt_subspace_ne_zero_lem_44 z hG hz sumDef_264.1 sumDef_264.2 prop_fld_236).2
  · intro w i
    have hsup : (⨆ b, w (z.val (P.x b))) = w (z.val (P.x (idealDef_142 w))) := witt_subspace_eq_lem_3314 _ _ (h_eq_hyp_5670 w)
    simp only [Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsup, mul_assoc]
    exact hI w i
  · intro w i
    have hsup : (⨆ b, w (z.val (P.x b))) = w (z.val (P.x (polynomial_rings_eq_lem_4016 w))) := witt_subspace_eq_lem_3314 _ _ (hbF w)
    simp only [Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsup]
    exact h_step_hyp_11026 w i
  · intro w hR hM l i
    simp only [Equiv.apply_symm_apply, Function.comp_apply]
    exact h_ne_zero_hyp_1504 w hR hM i

end Arithmetic2.PolynomialRingsNs264
