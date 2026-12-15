module
public import Proofs.WittSubspace.WittSubspaceNs344WittSubspaceNs12
public import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPoly

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceWeightNs10.Core Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 Arithmetic2.WittSubspaceNs70

namespace WittSubspaceNs474

theorem abs_le_lem_1952 {x a : ℤ} (ha : a ≠ 0) (h : x ∣ a) : artinGaloisDef x ≤ artinGaloisDef a := by
  have : |x| ≤ |a| := Int.le_of_dvd (abs_pos.2 ha) ((abs_dvd_abs x a).2 h)
  exact Real.log_le_log (by positivity) (max_le_max le_rfl (by exact_mod_cast this))

theorem log_height_le_lem_148 {a b : ℤ} (hb : b ≠ 0) {B : ℝ} (h₁ : artinGaloisDef a ≤ B) (h₂ : artinGaloisDef b ≤ B) :
    Height.logHeight₁ ((a : ℚ) / b) ≤ B := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using (log_le_lem_1324 b).trans h₂
  have key : ∀ x : ℤ, artinGaloisDef x ≤ B → Real.log (x.natAbs : ℝ) ≤ B := fun x hx => by
    rcases eq_or_ne x 0 with rfl | h0
    · simpa using (log_le_lem_1324 b).trans h₂
    · rw [Nat.cast_natAbs, Int.cast_abs]
      exact (Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 h0)) (le_max_right _ _)).trans hx
  have h3 := key _ ((abs_le_lem_1952 ha (Rat.num_dvd a hb)).trans h₁)
  have h4 := key _ ((abs_le_lem_1952 hb (Rat.den_dvd a b)).trans h₂)
  rw [Int.natAbs_natCast] at h4
  rw [← Rat.divInt_eq_div, Rat.logHeight₁_eq_log_max]
  rcases le_total (Rat.divInt a b).num.natAbs (Rat.divInt a b).den with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem abs_le_lem_678 (x : ℤ) (a : ℕ) : artinGaloisDef (x ^ a) ≤ a * artinGaloisDef x := by
  induction a with
  | zero => simp [artinGaloisDef]
  | succ a ih =>
    rw [pow_succ]
    push_cast
    linarith [log_abs_le_lem_66 (x ^ a) x]

theorem log_le_lem_416 {x : ℤ} (h : 0 < x) : artinGaloisDef x = Real.log x := by
  have : (1 : ℝ) ≤ x := by exact_mod_cast h
  rw [artinGaloisDef, abs_of_pos (by linarith), max_eq_right this]

theorem matrix_linear_eq_of_mvpoly_poly_lem_434 {ι : Type} (x : ι → ℤ) (F : MvPolynomial ι ℤ) :
    ((eval x F : ℤ) : ℚ) = aeval (fun l => (x l : ℚ)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

theorem witt_subspace_le_of_abs_lem_4 {σ : Type} {f : MvPolynomial σ ℤ} {e : ℕ} (h : PolynomialRingsPolyNs f e) :
    ∃ a : σ →₀ ℕ, f = monomial a 1 ∧ a.degree ≤ e := by
  obtain ⟨⟨a, rfl⟩, h⟩ := h
  rw [totalDegree_monomial a one_ne_zero] at h
  exact ⟨a, rfl, h⟩

variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ]

omit [DecidableEq φ] in
theorem card_eq_lem_194 (T : Finset φ) : PolynomialRingsPolyNs (prod_eq_lem_2 σ ν T) (2 * Fintype.card φ + 2) := by
  refine (((mvpoly_poly_eq_lem_1754 _).mul (card_prod_mem_of_mvpoly_poly_lem_10 _ fun f _ => mvpoly_poly_eq_lem_1754 _)).mul (card_prod_mem_of_mvpoly_poly_lem_10 _ fun f _ => mvpoly_poly_eq_lem_1754 _)).mono ?_
  have := Finset.card_le_univ T
  rw [Finset.card_univ, Fintype.card_option]
  omega

theorem witt_subspace_prop_of_mvpoly_poly_lem_36 (hS : MvpolyPolyInjStruct8) {k a k' Q : ℕ} {J : ℝ} {D : MvPolynomial (σ ⊕ ν) ℤ}
    {b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ} (bi : Option φ → ν) (matrix_eq_zero_lem_168 : 3 * Q ≤ J)
    (hk : k + (2 * Fintype.card φ + a + 5) ≤ k') (hD : ArtinGaloisNs60 k (3 * Q) J (hom k D))
    (hb : ∀ f w, ArtinGaloisNs60 k (3 * Q) J (hom k (b f w))) :
    ArtinGaloisNs60 k' Q J (mvpolyPolyAbsDef_82 k D bi) ∧ ∀ l, ArtinGaloisNs60 k' Q J (mvpolyPolyAbsDef_68 k a D b bi l) := by
  have two : ∀ {F : MvPolynomial (Option (σ ⊕ ν)) ℤ} {g g' : MvPolynomial (WittSubspaceNs64 σ ν φ) ℤ} {e e' : ℕ},
      ArtinGaloisNs60 k (3 * Q) J F → PolynomialRingsPolyNs g e → PolynomialRingsPolyNs g' e' → k + e ≤ k' → k + e' ≤ k' →
      ArtinGaloisNs60 k' Q J (rename .inl F * g) ∧ ArtinGaloisNs60 k' Q J (rename .inl F * (g - g')) := by
    intro F g g' e e' hF hg hg' he matrix_linear_eq_zero_lem_1192
    obtain ⟨x, rfl, hx⟩ := witt_subspace_le_of_abs_lem_4 hg
    obtain ⟨y, rfl, hy⟩ := witt_subspace_le_of_abs_lem_4 hg'
    exact hS _ _ _ k k' Q J F x y Sum.inl_injective matrix_eq_zero_lem_168 hF (by omega) (by omega)
  have one : ∀ {F : MvPolynomial (Option (σ ⊕ ν)) ℤ} {g : MvPolynomial (WittSubspaceNs64 σ ν φ) ℤ} {e : ℕ},
      ArtinGaloisNs60 k (3 * Q) J F → PolynomialRingsPolyNs g e → k + e ≤ k' → ArtinGaloisNs60 k' Q J (rename .inl F * g) :=
    fun hF hg he => (two hF hg hg he he).1
  have h_step_hyp_11600 : ∀ f, PolynomialRingsPolyNs (absDef bi σ f) 1 := fun f => mvpoly_poly_eq_lem_1754 _
  refine ⟨one hD ((h_step_hyp_11600 none).mul (card_eq_lem_194 _)) (by omega), ?_⟩
  rintro (⟨f, w⟩ | ⟨f, i⟩)
  · exact one (hb f w) (((mvpoly_poly_eq_lem_1754 _).mul (h_step_hyp_11600 none)).mul (card_eq_lem_194 _)) (by omega)
  · rw [mvpolyPolyAbsDef_68]
    split_ifs
    · exact one hD ((card_eq_lem_194 _).mul (((mvpoly_poly_eq_lem_1754 _).mul (h_step_hyp_11600 _)).mul ((mvpoly_poly_eq_lem_1754 _).pow a))) (by omega)
    · rw [mul_sub, mul_sub, mul_one]
      exact (two hD ((card_eq_lem_194 _).mul (h_step_hyp_11600 none)) ((card_eq_lem_194 _).mul ((h_step_hyp_11600 none).mul
        (((mvpoly_poly_eq_lem_1754 _).mul (mvpoly_poly_eq_lem_1754 _)).mul ((mvpoly_poly_eq_lem_1754 _).pow a)))) (by omega) (by omega)).2

theorem witt_subspace_prop_of_witt_mvpoly_lem_8 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
    {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)} {τ ψ : Type} {e : τ → α}
    {u : ψ → α} {k k' : ℕ} {P : MatrixLinearNs166 K n (α ⊕ β)} (h : WittSubspaceStruct4 p K n den num e u k P) (hk : k ≤ k') :
    WittSubspaceStruct4 p K n den num e u k' P := by
  have m : ∀ {ι : Type} {A : MatrixLinearNs166 K n ι}, A ∈ IsSubmoduleAbsLePred p _ K 1 k → A ∈ IsSubmoduleAbsLePred p _ K 1 k' := fun hA =>
    supp_iff_lem_50.2 fun a ha => (supp_iff_lem_50.1 hA a ha).trans (Nat.cast_le.2 hk)
  obtain ⟨Q, γ, A, j, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := h.top
  exact ⟨m h.deg, fun f => (h.loc f).imp fun R hR => ⟨m hR.1, hR.2⟩, Q, γ, A, j, h1.trans hk, h2, h3,
    h4.trans (Nat.cast_le.2 hk), m h5, core_arithmetic_eq_lem_23628⟩

theorem witt_subspace_le_lem_760 (n k k' h_card_hyp_20 h_card_le_hyp_142 h_step_hyp_11952 val_fld_1126 : ℕ) :
    (h_card_hyp_20 + h_card_le_hyp_142) * k + (n * k + 1) * (h_step_hyp_11952 * ((h_card_hyp_20 + h_card_le_hyp_142) * k * k + 2)) + 1 ≤ wittSubspaceDef_552 n k k' h_card_hyp_20 h_card_le_hyp_142 h_step_hyp_11952 val_fld_1126 ∧
    k' + 2 * k + 2 * val_fld_1126 + n * k + 5 ≤ wittSubspaceDef_552 n k k' h_card_hyp_20 h_card_le_hyp_142 h_step_hyp_11952 val_fld_1126 := by
  rw [wittSubspaceDef_552]
  generalize h_card_hyp_20 + h_card_le_hyp_142 = c
  generalize n * k = a
  obtain ⟨W, hW⟩ : ∃ W, W = (c + 2) ^ 2 * (k + 1) ^ 3 := ⟨_, rfl⟩
  have h0 : (c + 2) * (k + 1) ^ 2 ≤ W :=
    hW ▸ Nat.mul_le_mul (Nat.le_self_pow two_ne_zero _) (Nat.pow_le_pow_right (Nat.succ_pos k) (by norm_num))
  have h1 : c * k * k + 2 ≤ W := le_trans (by nlinarith [Nat.zero_le (c * k), Nat.zero_le (k * k)]) h0
  have h2 : c * k + 1 ≤ W := le_trans (by nlinarith [Nat.zero_le (c * k * k), Nat.zero_le (k * k)]) h0
  have h3 : (a + 1) * (h_step_hyp_11952 * (c * k * k + 2)) ≤ (a + 2) * ((h_step_hyp_11952 + 1) * W) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) h1)
  have h4 : W ≤ (a + 2) * ((h_step_hyp_11952 + 1) * W) :=
    (Nat.le_mul_of_pos_left W (Nat.succ_pos h_step_hyp_11952)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have e : 8 * (a + 2) * (h_step_hyp_11952 + 1) * (c + 2) ^ 2 * (k + 1) ^ 3 = 8 * ((a + 2) * ((h_step_hyp_11952 + 1) * W)) := by rw [hW]; ring
  rw [e]
  omega
end WittSubspaceNs474
open WittSubspaceNs474

theorem witt_subspace_eq_lem_3258 : IsCardLePred30 := by
  intro hH hS hC hP hR hV σ ν ζ φ _ _ _ _ _ n k k' h_le_hyp_2014 κ m h_step_hyp_34928 h_step_hyp_48642 _ hk hI hM h_abs_le_hyp_130 J t D b bi cls M matrix_eq_zero_lem_168 ht h_step_hyp_36044 artin_galois_le_lem_2234 hD matrix_linear_eq_lem_7622
    hint hinf h_eq_hyp_1620 M0 IsExpNormAbsExistsPred2 hpr
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := witt_subspace_le_lem_760 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ)
  replace n1 := (Nat.cast_le (α := ℝ)).2 (n1.trans h_abs_le_hyp_130)
  replace polynomial_rings_not_lem_24 := polynomial_rings_not_lem_24.trans h_abs_le_hyp_130
  have hc : Fintype.card σ + Fintype.card ν = Fintype.card (σ ⊕ ν) := Fintype.card_sum.symm
  rw [hc] at n1 matrix_eq_zero_lem_168
  have mvpolyPolyDef_950 : k * (Fintype.card (σ ⊕ ν) + 1) ≤ h_le_hyp_2014 * (Fintype.card (σ ⊕ ν) + Fintype.card ζ + Fintype.card φ + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have matrix_det_le_of_prod_lem : ∀ x : ℕ, x ≤ h_step_hyp_34928 + h_le_hyp_2014 * (Fintype.card (σ ⊕ ν) + Fintype.card ζ + Fintype.card φ + 2) + 3 * h_step_hyp_48642 + 1 →
    (x : ℝ) ≤ J := fun x hx => (Nat.cast_le.2 hx).trans matrix_eq_zero_lem_168
  have ConvexMeasureNs1344 : 1 ≤ J := by exact_mod_cast matrix_det_le_of_prod_lem 1 (by omega)
  have CoreArithmeticNs820 := matrix_det_le_of_prod_lem _ (show 3 * h_step_hyp_48642 ≤ _ by omega)
  have CoreArithmeticNs2978 := matrix_det_le_of_prod_lem _ (show k * (Fintype.card (σ ⊕ ν) + 1) ≤ _ by omega)
  have ConvexMeasureNs1902 : 0 < J := by linarith
  have linear_recurrence_eq_lem_476 : (0 : ℝ) < k := Nat.cast_pos.2 hk
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 3 * h_step_hyp_48642 + 2 * n * k ^ 2 + 1 := ⟨_, rfl⟩
  rw [← hQ] at h_step_hyp_36044 artin_galois_le_lem_2234 hinf
  have CoreArithmeticNs1878 : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have witt_subspace_prop_of_exp_tot_deg_lem : ∀ {F : MvPolynomial (σ ⊕ ν) ℤ} {Q' : ℕ}, ArtinGaloisNs60 k Q J F → Q' ≤ Q → ArtinGaloisNs60 k Q' J (hom k F) := by
    intro F Q' hF hQ'
    obtain ⟨h1, h2, -⟩ := (hH _ k).1 F hF.1
    refine ⟨h1, fun a => ?_⟩
    rcases h2 a with h | ⟨c, h⟩ <;> rw [h]
    · simpa [artinGaloisDef] using ConvexMeasureNs1902.le
    · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ') (log_le_lem_1324 _)).trans (hF.2 c)
  obtain ⟨N, x, MatrixLinearNs996, hx, idealNormIdealDiscrDef_2, lx, -⟩ := hC _ t (k * J) ht (by positivity)
  obtain ⟨x₀, h_step_hyp_4926, h_step_hyp_54520⟩ : ∃ x₀ : Option (σ ⊕ ν) → ℤ, x₀ none = N ∧ ∀ l, x₀ (some l) = x l :=
    ⟨fun o => o.elim N x, rfl, fun _ => rfl⟩
  generalize hcd : (Fintype.card (σ ⊕ ν) : ℝ) = c at idealNormIdealDiscrDef_2 lx
  have c0 : 0 ≤ c := hcd ▸ Nat.cast_nonneg _
  push_cast at n1 CoreArithmeticNs820 CoreArithmeticNs2978
  rw [hcd] at n1 CoreArithmeticNs2978
  have h_ne_zero_hyp_38 : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 MatrixLinearNs996.ne'
  have h_step_hyp_11420 : ∀ o, artinGaloisDef (x₀ o) ≤ c * (k * J) := by
    rintro (_ | l)
    exacts [h_step_hyp_4926 ▸ idealNormIdealDiscrDef_2, h_step_hyp_54520 l ▸ lx l]
  have val : ∀ {F : MvPolynomial (σ ⊕ ν) ℤ}, ArtinGaloisNs60 k Q J F →
      ((eval x₀ (hom k F) : ℤ) : ℚ) = (N : ℚ) ^ k * aeval t F ∧ artinGaloisDef (eval x₀ (hom k F)) ≤ (c * k * k + 2) * J := by
    intro F hF
    refine ⟨?_, ?_⟩
    · rw [matrix_linear_eq_of_mvpoly_poly_lem_434, ((hH _ k).1 F hF.1).2.2 ℚ _ t fun l => by rw [h_step_hyp_4926, h_step_hyp_54520, hx], h_step_hyp_4926]
    · have h1 := witt_subspace_prop_of_exp_tot_deg_lem (Q' := 1) hF (by omega)
      have := hV _ _ x₀ k J _ h1.1 ConvexMeasureNs1902.le (by positivity) (fun a => by simpa using h1.2 a) h_step_hyp_11420
      rw [Fintype.card_option, Nat.cast_succ, hcd] at this
      linarith
  have CoreArithmeticNs646 : eval x₀ (hom k D) ≠ 0 := fun h => by
    have := (val h_step_hyp_36044).1
    rw [h, Int.cast_zero] at this
    exact mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_38) hD this.symm
  have mvpoly_poly_exists_lem_126 : ∀ f w, aeval t (b f w) / aeval t D = ((eval x₀ (hom k (b f w)) : ℤ) : ℚ) / (eval x₀ (hom k D) : ℤ) :=
    fun f w => by rw [(val h_step_hyp_36044).1, (val (artin_galois_le_lem_2234 f w)).1, mul_div_mul_left _ _ (pow_ne_zero _ h_ne_zero_hyp_38)]
  choose d y d0 hy ld ly hd using fun f => hC ζ (fun w => aeval t (b f w) / aeval t D) ((c * k * k + 2) * J)
    (fun w => by rw [mvpoly_poly_exists_lem_126]; exact log_height_le_lem_148 CoreArithmeticNs646 (val (artin_galois_le_lem_2234 f w)).2 (val h_step_hyp_36044).2) (by positivity)
  have IsConvexMeasureExistsPred82 : ∀ f w, eval x₀ (hom k D) * y f w = eval x₀ (hom k (b f w)) * d f := fun f w => by
    have h0 : ((eval x₀ (hom k D) : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 CoreArithmeticNs646
    refine Int.cast_injective (α := ℚ) ?_
    rw [Int.cast_mul, Int.cast_mul, hy, mvpoly_poly_exists_lem_126]
    field_simp
  have coreArithmeticDef_2134 : ∀ f, x (.inr (bi f)) ≠ 0 := fun f h => by
    have := hx (.inr (bi f))
    rw [h, Int.cast_zero] at this
    exact mul_ne_zero h_ne_zero_hyp_38 (matrix_linear_eq_lem_7622 f) this.symm
  obtain ⟨u, A, B, lam, mu, hu, core_arithmetic_eq_of_prime_lem_4, wittSubspaceDef_534⟩ := hP φ cls (fun f => x (.inr (bi (some f))) * d none ^ (n * k))
    (fun f => d (some f) ^ (n * k)) (x (.inr (bi none))) (coreArithmeticDef_2134 none)
    (fun f => ⟨mul_ne_zero (coreArithmeticDef_2134 _) (pow_ne_zero _ (d0 _).ne'), pow_ne_zero _ (d0 _).ne'⟩)
    fun q h => hd _ q q.2 (hint q) ((Nat.prime_iff_prime_int.1 q.2).dvd_of_dvd_pow h)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Fintype.card ζ * (c * k * k + 2) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; positivity
  simp only [← mul_assoc (Fintype.card ζ : ℝ), ← hs] at ld ly
  rw [← hs] at n1
  have a0 : (0 : ℝ) ≤ n * k := by positivity
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := mul_le_mul_of_nonneg_right n1 ConvexMeasureNs1902.le
  have p1 : 0 ≤ c * (k * J) := by positivity
  have p2 : 0 ≤ s * J := by positivity
  have core_arithmetic_ne_zero_lem_70 : 0 ≤ n * k * (s * J) := by positivity
  have matrix_linear_le_lem_824 : ∀ f, artinGaloisDef (d f ^ (n * k)) ≤ n * k * (s * J) := fun f =>
    (abs_le_lem_678 _ _).trans (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (ld f) a0)
  have la : ∀ f, artinGaloisDef (x (.inr (bi (some f))) * d none ^ (n * k)) ≤ h_le_hyp_2014 * J := fun f => by
    linarith [log_abs_le_lem_66 (x (.inr (bi (some f)))) (d none ^ (n * k)), lx (.inr (bi (some f))), matrix_linear_le_lem_824 none]
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = artinGaloisDef (d none) / J + 1 / Q := ⟨_, rfl⟩
  have matrix_linear_eq_of_matrix_lem_1076 : t₀ * J = artinGaloisDef (d none) + J / Q := by rw [ht₀]; field_simp
  have t0 : 0 ≤ t₀ := by have := log_le_lem_1324 (d none); rw [ht₀]; positivity
  have h_le_hyp_11868 : J / Q ≤ J := div_le_self ConvexMeasureNs1902.le CoreArithmeticNs1878
  have h_le_hyp_13012 : 0 ≤ J / Q := by positivity
  have idealDef_134 : t₀ ≤ h_le_hyp_2014 := le_of_mul_le_mul_right (by linarith [ld none]) ConvexMeasureNs1902
  have h_step_hyp_42534 : ∀ w, artinGaloisDef (y none w) ≤ t₀ * J := fun w => by
    have h1 : Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J / Q :=
      (le_div_iff₀' (by linarith)).2 (hinf w)
    have h2 : (y none w : ℝ) = d none * ((aeval t (b none w) / aeval t D : ℚ) : ℝ) := by exact_mod_cast hy none w
    have h3 : artinGaloisDef (y none w) ≤ artinGaloisDef (d none) + Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) := by
      rw [artinGaloisDef, artinGaloisDef, ← Real.log_mul (by positivity) (by positivity), h2, abs_mul]
      exact Real.log_le_log (by positivity) (max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
        (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (by positivity)))
    linarith
  have km : ∀ {v : ℤ}, artinGaloisDef v ≤ h_le_hyp_2014 * J → artinGaloisDef v ≤ h_le_hyp_2014 * J ∧ (0 : ℝ) ≤ h_le_hyp_2014 ∧ (h_le_hyp_2014 : ℝ) ≤ h_le_hyp_2014 :=
    fun h => ⟨h, Nat.cast_nonneg _, le_rfl⟩
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, h_step_hyp_15942⟩ : ∃ z : WittSubspaceNs64 σ ν φ → ℤ, z ∘ .inl = x₀ ∧ (∀ f, z (.inr (.inl f)) = d f) ∧
      (∀ f, z (.inr (.inr (f, 0))) = u f) ∧ (∀ f, z (.inr (.inr (f, 1))) = B f) ∧ ∀ f, z (.inr (.inr (f, 2))) = lam f :=
    ⟨Sum.elim x₀ (Sum.elim d fun q => ![u q.1, B q.1, lam q.1] q.2), rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ => rfl⟩
  have z0 : ∀ o, z (.inl o) = x₀ o := congrFun matrix_linear_mem_lem_1776
  have em : ∀ T, eval z (prod_eq_lem_2 σ ν T) = N * (∏ f, d f) * ∏ f ∈ T, u f := fun T => by
    simp only [prod_eq_lem_2, map_mul, map_prod, eval_X, z0, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, h_step_hyp_4926]
  have en : ∀ f, eval z (absDef bi σ f) = x (.inr (bi f)) := fun f => by rw [absDef, eval_X, z0, h_step_hyp_54520]
  have coreArithmeticDef_430 : eval z (mvpolyPolyAbsDef_82 k D bi) = eval x₀ (hom k D) * (x (.inr (bi none)) * (N * (∏ f, d f) * ∏ f, u f)) := by
    rw [mvpolyPolyAbsDef_82, map_mul, map_mul, eval_rename, matrix_linear_mem_lem_1776, en, em]
  obtain ⟨h_step_hyp_29462, h_step_hyp_18896⟩ := witt_subspace_prop_of_mvpoly_poly_lem_36 hS (a := n * k) (k' := h_le_hyp_2014) bi CoreArithmeticNs820 (by omega) (witt_subspace_prop_of_exp_tot_deg_lem h_step_hyp_36044 (by omega))
    fun f w => witt_subspace_prop_of_exp_tot_deg_lem (artin_galois_le_lem_2234 f w) (by omega)
  obtain ⟨H, H0, MatrixLinearNs1188, CoreArithmeticNs1650, MatrixLinearNs2648⟩ := hM J (Sum.elim z (Sum.elim (fun q => y q.1 q.2) fun q => ![A q.1, mu q.1] q.2))
    (mvpolyPolyAbsDef_82 k D bi) (mvpolyPolyAbsDef_68 k (n * k) D b bi) (fun s => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0)))
    (Sum.elim (Sum.elim (fun _ => h_le_hyp_2014) (Sum.elim (fun f => f.elim t₀ fun _ => h_le_hyp_2014) fun _ => h_le_hyp_2014))
      (Sum.elim (fun q => q.1.elim t₀ fun _ => h_le_hyp_2014) fun _ => h_le_hyp_2014)) (t₀ * (n * k : ℕ)) M (matrix_det_le_of_prod_lem _ (by omega))
    (Sum.inl_injective.comp (Option.map_injective Sum.inl_injective))
    (by
      rintro ((o | (_ | f) | ⟨f, i⟩) | ⟨_ | f, w⟩ | ⟨f, i⟩)
      · exact km (v := z (.inl o)) (by rw [z0]; linarith [h_step_hyp_11420 o])
      · exact ⟨show artinGaloisDef (z (.inr (.inl none))) ≤ t₀ * J by rw [matrix_linear_ne_zero_lem_38]; linarith, t0, idealDef_134⟩
      · exact km (v := z (.inr (.inl (some f)))) (by rw [matrix_linear_ne_zero_lem_38]; linarith [ld (some f)])
      · obtain ⟨-, -, -, h1, -, h2, h3, -⟩ := hu f
        refine km (v := z (.inr (.inr (f, i)))) ?_
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        · exact matrix_linear_mem_lem_616 f ▸ h1.trans (la f)
        · rw [polynomialRingsDef_754]
          linarith [lx (.inr (bi none))]
        · exact h_step_hyp_15942 f ▸ h3.trans (la f)
      · exact ⟨h_step_hyp_42534 w, t0, idealDef_134⟩
      · exact km (v := y (some f) w) (by linarith [ly (some f) w])
      · obtain ⟨-, -, -, -, h1, -, -, h2⟩ := hu f
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · exact km (v := A f) (h1.trans (la f))
        · exact km (v := mu f) (by linarith [lx (.inr (bi none)), matrix_linear_le_lem_824 (some f)]))
    h_step_hyp_29462 h_step_hyp_18896
    (by
      rw [Sum.elim_comp_inl, coreArithmeticDef_430]
      exact mul_ne_zero CoreArithmeticNs646 (mul_ne_zero (coreArithmeticDef_2134 _) (mul_ne_zero (mul_ne_zero MatrixLinearNs996.ne'
        (Finset.prod_ne_zero_iff.2 fun f _ => (d0 f).ne')) (Finset.prod_ne_zero_iff.2 fun f _ => (hu f).1.ne'))))
    (by
      rw [Sum.elim_comp_inl, coreArithmeticDef_430]
      rintro (⟨f, w⟩ | ⟨f, i⟩)
      · rw [mvpolyPolyAbsDef_68, map_mul, map_mul, map_mul, eval_rename, matrix_linear_mem_lem_1776, en, em, eval_X, matrix_linear_ne_zero_lem_38]
        show _ * y f w = _
        linear_combination x (.inr (bi none)) * (N * (∏ f, d f) * ∏ f, u f) * IsConvexMeasureExistsPred82 f w
      · rw [mvpolyPolyAbsDef_68, map_mul, map_mul, eval_rename, matrix_linear_mem_lem_1776, em, ← Finset.mul_prod_erase _ u (Finset.mem_univ f)]
        obtain ⟨-, h1, h2, -⟩ := hu f
        obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
        · rw [if_pos rfl, map_mul, map_mul, map_pow, en, eval_X, eval_X, polynomialRingsDef_754, matrix_linear_ne_zero_lem_38]
          show _ * A f = _
          linear_combination eval x₀ (hom k D) * (N * (∏ f, d f) * ∏ f' ∈ Finset.univ.erase f, u f') * h1
        · rw [if_neg (by decide), map_mul, map_sub, map_one, map_mul, map_mul, map_pow, en, eval_X, eval_X, eval_X, h_step_hyp_15942,
            polynomialRingsDef_754, matrix_linear_ne_zero_lem_38]
          show _ * mu f = _
          linear_combination eval x₀ (hom k D) * (N * (∏ f, d f) * ∏ f' ∈ Finset.univ.erase f, u f') *
            x (.inr (bi none)) * h2)
    (fun f => show 0 < z _ from matrix_linear_mem_lem_616 f ▸ (hu f).1)
    (fun f f' h => show IsCoprime (z _) (z _) from matrix_linear_mem_lem_616 f ▸ matrix_linear_mem_lem_616 f' ▸ core_arithmetic_eq_of_prime_lem_4 h) (by positivity)
    (by
      have dq : (d none : ℚ) ≠ 0 := Int.cast_ne_zero.2 (d0 none).ne'
      have IsConvexMeasureLePred102 : (0 : ℝ) < d none := Int.cast_pos.2 (d0 none)
      have h1 := hR φ cls (fun f => t (.inr (bi (some f)))) ((d none : ℚ) ^ (n * k) / t (.inr (bi none)))
        (fun f => matrix_linear_eq_lem_7622 _) (div_ne_zero (pow_ne_zero _ dq) (matrix_linear_eq_lem_7622 _))
      have h2 : ∀ f, ((x (.inr (bi (some f))) * d none ^ (n * k) : ℤ) : ℚ) / (x (.inr (bi none)) : ℤ) =
          t (.inr (bi (some f))) * ((d none : ℚ) ^ (n * k) / t (.inr (bi none))) := fun f => by
        have := matrix_linear_eq_lem_7622 none
        rw [Int.cast_mul, Int.cast_pow, hx, hx]
        field_simp
      have h3 : Real.log |(((d none : ℚ) ^ (n * k) / t (.inr (bi none)) : ℚ) : ℝ)| =
          n * k * artinGaloisDef (d none) - Real.log |(t (.inr (bi none)) : ℝ)| := by
        rw [Real.log_abs, Real.log_abs, Rat.cast_div, Rat.cast_pow, Rat.cast_intCast,
          Real.log_div (pow_pos IsConvexMeasureLePred102 _).ne' (Rat.cast_ne_zero.2 (matrix_linear_eq_lem_7622 _)), Real.log_pow, log_le_lem_416 (d0 none), Nat.cast_mul]
      simp only [h2] at wittSubspaceDef_534
      rw [h1, h3] at wittSubspaceDef_534
      have h4 : (n : ℝ) * k / Q ≤ 1 / (2 * k) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith), hQ]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) h_step_hyp_48642]
      have h5 : 1 / (h_le_hyp_2014 : ℝ) ≤ 1 / (2 * k) :=
        one_div_le_one_div_of_le (by linarith) (by exact_mod_cast (show 2 * k ≤ h_le_hyp_2014 by omega))
      have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_right (add_le_add h4 h5) ConvexMeasureNs1902.le
      have h7 : (1 / (2 * (k : ℝ)) + 1 / (2 * k)) * J = J / k := by field_simp; ring
      have h_dvd_hyp_98 : (t₀ * (n * k : ℕ) + 1 / h_le_hyp_2014) * J = n * k * artinGaloisDef (d none) + ((n : ℝ) * k / Q + 1 / h_le_hyp_2014) * J := by
        rw [add_mul, mul_right_comm, matrix_linear_eq_of_matrix_lem_1076]
        push_cast
        ring
      simp only [Sum.elim_inl, matrix_linear_mem_lem_616]
      rw [← Finset.sum_div, le_div_iff₀ ConvexMeasureNs1902, h_dvd_hyp_98]
      linarith)
    M0 (IsExpNormAbsExistsPred2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) ConvexMeasureNs1902.le))
    (fun p _ hp h_not_hyp_164 => by
      obtain ⟨Q₀, R, q0, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := hpr p (by omega) h_not_hyp_164
      obtain ⟨P, h1, h2⟩ := hI p D b bi Q₀ R h_step_hyp_36044.1 (fun f w => (artin_galois_le_lem_2234 f w).1) q0 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
      exact ⟨P, h2 _ t₀ rfl fun _ => rfl, witt_subspace_prop_of_witt_mvpoly_lem_8 h1 (by omega)⟩)
  refine (hH σ κ).2 H _ _ m J ConvexMeasureNs1902.le H0 MatrixLinearNs1188 CoreArithmeticNs1650 ?_ (fun l => ?_) MatrixLinearNs2648
  · show z (.inl none) ≠ 0
    rw [z0, h_step_hyp_4926]
    exact MatrixLinearNs996.ne'
  · show (z (.inl (some (.inl l))) : ℚ) = z (.inl none) * _
    rw [z0, z0, h_step_hyp_4926, h_step_hyp_54520, hx]

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
