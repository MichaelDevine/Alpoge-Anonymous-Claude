module
public import Proofs.WittSubspace.PolynomialRingsNs52PolynomialRingsNs1084

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42
open Arithmetic2.V.WittSubspaceNs60
open Arithmetic2.WittSubspaceNs70 (logHeightFinrankDef_2 discrLogAbsDef_6)
open Fintype (card)

private theorem combinatorics_graph_le_lem_1434 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem polynomial_rings_le_lem_1630 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (combinatorics_graph_le_lem_1434 hG) m _

private theorem witt_subspace_le_lem_1242 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem artin_galois_le_lem_3310 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [witt_subspace_le_lem_1242 hG (G^[i] b)]

private theorem artin_galois_le_lem_1806 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x y : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[i] b) : x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  nlinarith [witt_subspace_le_lem_1242 hG (G^[i] b), Nat.mul_le_mul hx hy]

private theorem artin_galois_le_lem_438 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem discr_abs_le_lem_18 (F : Type) [Field F] [NumberField F] : 1 ≤ discrLogAbsDef_6 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  simpa [discrLogAbsDef_6] using Real.log_nonneg h

private theorem log_height_ne_zero_lem_4 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ logHeightFinrankDef_2 x :=
  Real.log_nonneg (le_max_left _ _)

private theorem witt_subspace_le_of_prime_lem_4 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ν : Type}
    {k k' : ℕ} (h : k ≤ k') :
    IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 (k : ℝ) ≤ IsSubmoduleAbsLePred p (fun _ : ν => n) K 1 (k' : ℝ) := fun _ hQ =>
  supp_iff_lem_50.2 fun b hb => (supp_iff_lem_50.1 hQ b hb).trans (Nat.cast_le.2 h)

private theorem artin_galois_le_of_prime_lem_20 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
    {k k' : ℕ} (r : ArtinGaloisNs1088 p κ (CoreArithmeticNs16 K fun _ : ι => n)) (h : k ≤ k') :
    submoduleAbsDef_20 p K n k r ≤ submoduleAbsDef_20 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (witt_subspace_le_of_prime_lem_4 h))

private theorem witt_subspace_prop_of_witt_mvpoly_lem_92 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β σ : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {e : σ → α} {u : α} {τ : α ⊕ β → ℝ} {γ : ℝ} {a a' κ E k k' : ℕ}
    (h : WittSubspaceNs468 p K n den num e u τ γ a a' κ E k) (hk : k ≤ k') :
    WittSubspaceNs468 p K n den num e u τ γ a a' κ E k' := by
  obtain ⟨𝒳, h1, h2, h3, H, h_ne_zero_hyp_280, h_log_height_le_hyp_16, hH⟩ := h
  refine ⟨𝒳, h1.trans (witt_subspace_le_of_prime_lem_4 hk), h2, fun Q hQ => ?_, H, h_ne_zero_hyp_280, h_log_height_le_hyp_16,
    SetLike.le_def.1 (mul_le_mul' (sup_le_sup_left (artin_galois_le_of_prime_lem_20 _ hk) _) (witt_subspace_le_of_prime_lem_4 hk)) hH⟩
  obtain ⟨B, hB, hB'⟩ := h3 Q hQ
  exact ⟨B, witt_subspace_le_of_prime_lem_4 hk hB,
    SetLike.le_def.1 (mul_le_mul' (artin_galois_le_of_prime_lem_20 _ hk) (witt_subspace_le_of_prime_lem_4 hk)) hB'⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_232 {γ α β F : Type} [Field F] [NumberField F]
    {den : MvPolynomial (γ ⊕ α) ℤ} {num : β → MvPolynomial (γ ⊕ α) ℤ} {k k' : ℕ} {ρ J : ℝ}
    {c : γ → 𝓞 F} {z : α ⊕ β → 𝓞 F} {τ : α ⊕ β → ℝ} {M : ℤ}
    (h : PolynomialRingsNs2298 den num k ρ J c z τ M) (hk : k ≤ k') (matrix_eq_zero_lem_168 : 0 ≤ J) :
    PolynomialRingsNs2298 den num k' ρ J c z τ M where
  discr := h.discr
  small := h.small
  size l := ⟨(h.size l).1, (h.size l).2.trans (Nat.cast_le.2 hk)⟩
  artin_galois_ne_zero_of_matrix_det_lem := h.artin_galois_ne_zero_of_matrix_det_lem
  rel := h.rel
  modulus := ⟨h.modulus.1, h.modulus.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) matrix_eq_zero_lem_168)⟩

theorem tot_deg_le_lem_214 : WittSubspaceNs168 := by
  intro G G' hGG' witt_mvpoly_poly_le_lem_6 bound core_arithmetic_prop_lem_2590 γ α β σ _ _ _ _ den num e u n k d κ g r hn hk hg hden hnum
    hr
  classical
  have hG := hGG'.1
  obtain ⟨t, ht, h_step_hyp_14332⟩ := witt_mvpoly_poly_le_lem_6 n g hn
  set a : ℕ := k * (d * k * t + 1) with ha
  obtain ⟨E, k', h_exp_eq_hyp_8, hk'⟩ := h_step_hyp_14332 k κ a
  set g₁ : ℕ := g + a + a + (E + k') with hg₁
  have h_le_hyp_9780 : g ≤ g₁ := by omega
  have hsize : n + max k k' + d + a + a + κ + E + card γ + card α + card β + card σ ≤ g₁ := by
    have : max k k' ≤ k + k' := max_le (by omega) (by omega)
    omega
  have hr0 : 0 < r := pos_of_mul_pos_right (one_pos.trans_le hr) (Nat.cast_nonneg g)
  have hr₁ : 1 ≤ (g₁ : ℝ) * r :=
    hr.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h_le_hyp_9780) hr0.le)
  obtain ⟨ρ, hρ, h_eq_hyp_1326⟩ := core_arithmetic_prop_lem_2590 γ α β σ den num e u n (max k k') d a a κ E g₁ r hn hsize
    (witt_subspace_prop_of_mvpoly_poly_lem_190 hden h_le_hyp_9780) (fun l => witt_subspace_prop_of_mvpoly_poly_lem_190 (hnum l) h_le_hyp_9780) hr₁
  have h_lt_hyp_894 : 0 < ρ := pos_of_mul_pos_right (one_pos.trans_le hρ) (Nat.cast_nonneg _)
  have hbound : G g₁ ≤ G' g := by
    have hgi : ∀ i, g ≤ G^[i] g := fun i => polynomial_rings_le_lem_1630 hG (Nat.zero_le i) g
    have up : ∀ {x} i, x ≤ g → x ≤ G^[i] g := fun i hx => hx.trans (hgi i)
    have lift : ∀ {x i} j, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun _ hx hij =>
      hx.trans (polynomial_rings_le_lem_1630 hG hij g)
    have polynomial_rings_eq_lem_2624 : t ≤ G^[2] g :=
      ht.trans (artin_galois_le_lem_438 hG (artin_galois_le_lem_3310 hG (up 0 (by omega)) (hgi 0)))
    have h_step_hyp_38414 : a ≤ G^[6] g :=
      artin_galois_le_lem_1806 hG (up 5 (by omega)) (artin_galois_le_lem_3310 hG (artin_galois_le_lem_1806 hG
        (artin_galois_le_lem_1806 hG (up 2 (by omega)) (up 2 (by omega))) (lift 3 polynomial_rings_eq_lem_2624 (by norm_num)))
        (up 4 (by omega)))
    have hs : n + g + k + κ + a ≤ G^[7] g :=
      (show n + g + k + κ + a ≤ (g + g) + a by omega).trans
        (artin_galois_le_lem_3310 hG (lift 6 (artin_galois_le_lem_3310 hG (hgi 0) (hgi 0)) (by norm_num)) h_step_hyp_38414)
    have h_step_hyp_41504 : g₁ ≤ G^[9] g :=
      artin_galois_le_lem_3310 hG (artin_galois_le_lem_3310 hG (lift 7 (artin_galois_le_lem_3310 hG (hgi 6) h_step_hyp_38414) le_rfl)
        (lift 7 h_step_hyp_38414 (by norm_num))) (h_exp_eq_hyp_8.trans (artin_galois_le_lem_438 hG hs))
    exact (artin_galois_le_lem_438 hG h_step_hyp_41504).trans ((polynomial_rings_le_lem_1630 hG (by norm_num) g).trans
      (hGG'.2 g))
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hbound) h_lt_hyp_894.le),
    fun F _ _ hd J γ' c z τ M hP hγ hnorm sumDef_588 => ?_⟩
  have matrix_eq_zero_lem_168 : 0 < J :=
    pos_of_mul_pos_right ((one_pos.trans_le (discr_abs_le_lem_18 F)).trans_le hP.discr) h_lt_hyp_894.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l =>
    ⟨(mul_nonneg_iff_of_pos_right matrix_eq_zero_lem_168).1 ((log_height_ne_zero_lem_4 _).trans (hP.size l).1), (hP.size l).2⟩
  refine h_eq_hyp_1326 F hd J ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (witt_subspace_prop_of_mvpoly_poly_lem_232 hP (le_max_left _ _) matrix_eq_zero_lem_168.le) (by positivity) ?_ ?_
  · have key : ((d : ℝ) * ((a : ℝ) * γ' + (k : ℝ) * (t : ℝ)) + 1) * J =
        (a : ℝ) * (((d : ℝ) * γ' + 1 / (k : ℝ)) * J) := by
      have core_arithmetic_exists_lem_758 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
      rw [ha]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ hp h_not_hyp_164 s h_le_hyp_9414
    exact witt_subspace_prop_of_witt_mvpoly_lem_92 (hk' p (MatrixLinearNs370.AlgClosureLoc6 p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) ((bound γ α den g hden).1 _ _)
      (fun l => (bound γ α (num l) g (hnum l)).1 _ _) h_le_hyp_9414 hτ
      (sumDef_588 p (lt_of_le_of_lt (le_max_left _ _) hp) h_not_hyp_164 s)) (le_max_right _ _)

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
