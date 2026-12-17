import Proofs.MvPolynomial.MvpolySubmodulePrime11
import Proofs.WittVector.WittMvpolyFinrankLt2
import Proofs.WittVector.WittDerivationMvpolyEq9
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLt2
import Proofs.WittVector.WittMvpolyRingHom50

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

section chain
variable {ι κ φ : Type} {n s k : ℕ}

theorem of_prime_lem_50 (p : ℕ) [Fact p.Prime] (r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) (j : ℕ) :
    null p (aux_sym_1256.aux_sym_7932 p) n k r τ γ U (j + 1) = null p (aux_sym_1256.aux_sym_7932 p) n k r τ γ U j ⊔ submodulePrimeIInfDef_2 p n k r τ γ U j :=
  rfl

theorem ne_zero_of_prime_lem_5 (p : ℕ) [Fact p.Prime] (r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) (w : aux_sym_3628 p ι (aux_sym_1256.aux_sym_7932 p)) :
    ∀ (j : ℕ) (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n), F ∈ null p (aux_sym_1256.aux_sym_7932 p) n k r τ γ U j →
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ submodulePrimeIInfDef_2 p n k r τ γ U i, ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, aux_sym_8036 => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (aux_sym_8036 (by rw [h0, map_zero])).elim
  | j + 1, F, hF, aux_sym_8036 => by
    rw [of_prime_lem_50] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases aux_sym_989 : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact aux_sym_8036 (by rw [map_add, h, aux_sym_989, add_zero])
      obtain ⟨i, hi, G, hG, h_step_41509⟩ := ne_zero_of_prime_lem_5 p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, h_step_41509⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, aux_sym_989⟩

theorem of_prime_lem_90 (p : ℕ) [Fact p.Prime] (y : aux_sym_6157 ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) :
    ev (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) y) (aux_sym_240 (κ := κ) (φ := φ) (s := s) p n F) =
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) F := by
  unfold aux_sym_240 ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := witt_eq_lem_2 (p := p) (S := aux_sym_1256.aux_sym_7932 p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact AuxNs5079.witt_coeff_iff_lem_4.1 ht v.1.2 v.2

private theorem aux_le_lem_7780 (hn : 0 < n) (l : aux_sym_6157 ι κ φ s) : aux_sym_2524 ι κ φ n s l ≤ n := by
  rcases l with m | c | aux_sym_9256 | aux_sym_9735 | u
  all_goals first | exact le_rfl | exact hn

end chain

section constants
private theorem aux_le_lem_2995 (k s j : ℕ) : 0 ≤ aux_sym_6769 k s j := by
  unfold aux_sym_6769 aux_sym_5202 aux_sym_2158
  split_ifs
  · exact le_rfl
  · positivity

theorem aux_le_lem_5475 (k : ℕ) : 0 ≤ aux_sym_2158 k := by
  unfold aux_sym_2158; positivity

theorem aux_le_lem_3134 {k s : ℕ} (hθ : 0 < auxDef_12410 k s) (j : ℕ) : auxDef_12410 k s ≤ auxDef_10970 k s j := by
  unfold auxDef_10970
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem aux_le_lem_645 (k s j : ℕ) : auxDef_12410 k s ≤ finsetSumDef_30 k s j := by
  unfold finsetSumDef_30
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => aux_le_lem_2995 k s i))
  unfold aux_sym_5202; positivity

theorem aux_le_lem_372 {k s i j : ℕ} (hij : i ≤ j) : aux_sym_8628 k s i ≤ aux_sym_8628 k s j := by
  unfold aux_sym_8628
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (aux_le_lem_2995 k s 1) (aux_le_lem_5475 k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * aux_sym_2158 k) := div_nonneg (sq_nonneg _) (by have := aux_le_lem_5475 k; positivity)
  linarith

private theorem aux_lt_lem_239 (k : ℕ) : (0 : ℝ) < aux_sym_5464 k := by
  unfold aux_sym_5464; positivity
end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem finset_lem_13 (hs : 0 < s) : aux_sym_6772 (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) = Finset.univ := by
  ext l
  simp only [aux_sym_6772, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | aux_sym_9256 | aux_sym_9735 | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := aux_sym_9735.1.isLt; simp only; omega)
  · trivial


theorem card_le_lem_430 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (aux_sym_384 (aux_sym_2524 ι κ φ n s)) ≤ (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : aux_sym_384 (aux_sym_2524 ι κ φ n s) ≃ Σ l, Fin (aux_sym_2524 ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, aux_sym_2524, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith

theorem finrank_lt_of_prime_lem {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p dep (aux_sym_1256.aux_sym_7932 p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep) ∈ aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N := by
    rw [aux_iff_lem_1151]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [aux_sym_377] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem mem_of_prime_finset_lem_6 {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type} [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : AuxStruct4 K dep} (hR : R ∈ submoduleDef_41 p dep K 1 (θ * N)) :
    R ∈ submoduleDef_45 p dep K (aux_sym_5845 T) (μ * N) ∧ R ∈ submoduleDef_45 p dep K 1 (μ * N) := by
  have h_step_55868 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [aux_sym_6919]
    intro a ha
    have h1 : aux_sym_377 p (aux_sym_5845 T) a ≤ aux_sym_377 p 1 a :=
      aux_lem_31732 (fun l => by unfold aux_sym_5845; split_ifs <;> simp) a
    linarith [(aux_iff_lem_1151.1 hR) a ha]
  · rw [aux_sym_6919]
    intro a ha
    linarith [(aux_iff_lem_1151.1 hR) a ha]
end count

section aux_lem_6149
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem mem_of_mvpoly_prime_lem_10 (p : ℕ) [Fact p.Prime] (hn : 0 < n) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (y' : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ φ s → ℤ)
    (hc : AuxNs1940 p n y' (aux_sym_5721 (s := s) (k := k) n z ρ u)) (i j : Fin s) (hij : i ≤ j) :
    ∀ l ∈ aux_sym_6772 κ i, y' (.inr (.inl i)) l ≡ y' (.inr (.inl j)) l [ZMOD (p : ℤ) ^ aux_sym_2524 ι κ φ n s l] := by
  intro l hl
  have key : aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inl i)) l = aux_sym_5721 (s := s) (k := k) n z ρ u (.inr (.inl j)) l := by
    rcases l with m | c | aux_sym_9256 | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [aux_sym_6772, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [aux_sym_5721, hl, le_trans hl hij]
    · rfl
  have h := (hc (.inr (.inl i)) l).trans (key ▸ (hc (.inr (.inl j)) l).symm)
  exact Int.ModEq.of_dvd (pow_dvd_pow _ (aux_le_lem_7780 hn l)) h

theorem aux_lem_2712 : mvpolyPrimeCardDef_12 := by
  intro h1 h_step_17385 h1f h2 h_step_256 h_step_42554 h_step_11541 ι κ φ _ _ _ n s k hι hκ hφ aux_sym_1930 hnk hsk z ρ u g τ γ x p _ N y' dp dq hρ hu hp hN
    aux_sym_4271 hcong aux_sym_4142 aux_sym_3898 h_step_21135 h_step_34073 F hF
  by_contra aux_sym_8036
  obtain ⟨i, hi, G, hG, h_step_41509⟩ := ne_zero_of_prime_lem_5 p _ τ γ _ _ s F hF aux_sym_8036
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  obtain ⟨h_step_31626, hθ, -, h_step_28005, -, h_step_24957, -⟩ := h_step_11541 k s hk hsk
  have h_step_7190 : 0 < N := lt_of_lt_of_le (aux_lt_lem_239 k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have h_step_52682 : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  have h_step_46337 := h_step_256 ι κ φ n s k hι hκ hφ aux_sym_1930 hnk hsk z ρ u g τ γ x p N y' h_step_34073 (fun c => (hρ c).1) hu hp hN aux_sym_4271
    hcong i' (fun _ => G) (fun _ => hG)
  have aux_sym_398 : ev (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ φ n s) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) (y' (.inr (.inl L))))
      (∏ _a : Fin (aux_sym_10237 k s (i' + 1) N), aux_sym_240 (κ := κ) (φ := φ) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [of_prime_lem_90 p (y' (.inr (.inl L))) z (fun m => hcong (.inr (.inl L)) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ h_step_41509
  have hE := h_step_17385 p (aux_sym_2524 ι κ φ n s) N y' (.inr (.inl L)) (auxDef_12410 k s) (aux_sym_1660 κ n x i')
    (∏ _a : Fin (aux_sym_10237 k s (i' + 1) N), aux_sym_240 (κ := κ) (φ := φ) (s := s) p n G) aux_sym_398 hθ
    (fun R hR => h_step_46337 R
      (mem_of_prime_finset_lem_6 p _ (aux_sym_6772 (ι := ι) (φ := φ) κ i') h_step_7190.le (aux_le_lem_3134 hθ _) hR).1
      (mem_of_prime_finset_lem_6 p _ (aux_sym_6772 (ι := ι) (φ := φ) κ i') h_step_7190.le (aux_le_lem_645 k s _) hR).2)
  have hL : (aux_sym_7815.atom (AuxNs4792.t (.inr (.inl L)) Finset.univ (auxDef_12410 k s)) :
      aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ φ s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k)))) = aux_sym_10233 κ n L := by
    simp only [aux_sym_10233, L, finset_lem_13 hs]
  rw [hL] at hE
  have h_step_13491 := h_step_42554 h1 h1f h2 h_step_11541 ι κ φ n s k hι hκ hφ aux_sym_1930 hnk hsk z ρ u x p N y' dp dq hρ hu hp hN aux_sym_4271 hcong
    aux_sym_4142 aux_sym_3898 h_step_21135 i'
  have h_step_4910 : aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n i') ≤ aux_sym_5434 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n L) := by
    have hsub : aux_sym_6772 (ι := ι) (φ := φ) κ i' ⊆ aux_sym_6772 (ι := ι) (φ := φ) κ L := by
      rw [show aux_sym_6772 (ι := ι) (φ := φ) κ L = Finset.univ from finset_lem_13 hs]; exact Finset.subset_univ _
    have h_step_3069 := h1f p (aux_sym_2524 ι κ φ n s) (y' (.inr (.inl i'))) (y' (.inr (.inl L))) (aux_sym_6772 (ι := ι) (φ := φ) κ i') (aux_sym_6772 (ι := ι) (φ := φ) κ L)
      (auxDef_12410 k s * N) (mem_of_mvpoly_prime_lem_10 p aux_sym_1930 z ρ u y' hcong i' L h_step_52682) hsub
    exact fun Q hQ => h_step_3069 hQ
  have aux_sym_9197 := h1 p (aux_sym_2524 ι κ φ n s) N y' (aux_sym_10233 κ n L) (aux_sym_10233 κ n i') (aux_sym_1660 κ n x i')
  have aux_sym_6647 := aux_sym_9197.2.2.2.2.1 h_step_4910
  have h_step_35581 := aux_sym_9197.2.2.2.2.2.1
  have hcard := card_le_lem_430 (ι := ι) (κ := κ) (φ := φ) hι hκ hφ hnk hsk
  have hb : (Fintype.card (aux_sym_384 (aux_sym_2524 ι κ φ n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans h_step_24957)).trans hN
  have hR := finrank_card_le_lem_3 (p := p) (dep := aux_sym_2524 ι κ φ n s) (K := aux_sym_1256.aux_sym_7932 p) hθ h_step_7190 hb
  have hD := finrank_lt_of_prime_lem p (aux_sym_2524 ι κ φ n s) h_step_7190
  have aux_sym_8976 : (auxDef_12410 k s / 2) ^ Fintype.card (aux_sym_384 (aux_sym_2524 ι κ φ n s)) ≤
      (Module.finrank (aux_sym_1256.aux_sym_7932 p) (submoduleDef_41 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) 1 (auxDef_12410 k s * N)) : ℝ) /
        Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p (aux_sym_2524 ι κ φ n s) (aux_sym_1256.aux_sym_7932 p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have h_step_37396 : auxDef_12410 k s / 2 ≤ 1 := by linarith [aux_le_lem_645 k s 0]
  have aux_sym_5406 : (auxDef_12410 k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) ≤ (auxDef_12410 k s / 2) ^ Fintype.card (aux_sym_384 (aux_sym_2524 ι κ φ n s)) :=
    pow_le_pow_of_le_one (by positivity) h_step_37396 hcard
  have h_step_16523 : aux_sym_8628 k s (i' : ℕ) / (aux_sym_5464 k : ℝ) ≤ aux_sym_8628 k s s / (aux_sym_5464 k : ℝ) :=
    div_le_div_of_nonneg_right (aux_le_lem_372 (by simp only [i']; omega)) (aux_lt_lem_239 k).le
  linarith
end aux_lem_6149

end aux_sym_5167.aux_sym_10514
