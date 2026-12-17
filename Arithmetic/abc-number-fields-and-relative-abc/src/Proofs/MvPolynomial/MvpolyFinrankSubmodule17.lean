import Proofs.MvPolynomial.MvpolySubmodulePrime23
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe
import Proofs.WittVector.WittMvpolyRingHom7

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

section chain
variable {ι κ φ : Type} {n s k : ℕ}

theorem of_prime_lem_50 (p : ℕ) [Fact p.Prime] (r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) (j : ℕ) :
    null p (aux_sym_1256.aux_sym_7932 p) n k r τ γ U (j + 1) =
        null p (aux_sym_1256.aux_sym_7932 p) n k r τ γ U j ⊔ submodulePrimeIInfDef_2 p n k r τ γ U j :=
  rfl

theorem ne_zero_of_prime_lem_5 (p : ℕ) [Fact p.Prime] (r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n))
    (τ : ι → ℝ)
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
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * aux_sym_2158 k) :=
      div_nonneg (sq_nonneg _) (by have := aux_le_lem_5475 k; positivity)
  linarith

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem finset_lem_13 (hs : 0 < s) : aux_sym_6772 (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) =
    Finset.univ := by
  ext l
  simp only [aux_sym_6772, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | aux_sym_9256 | aux_sym_9735 | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := aux_sym_9735.1.isLt; simp only; omega)
  · trivial

theorem card_le_lem_430 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (aux_sym_384 (aux_sym_2524 ι κ φ n s)) ≤
        (4 * k ^ 2 + 2 * k + 1) * k := by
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

theorem finrank_lt_of_prime_lem {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p dep (aux_sym_1256.aux_sym_7932 p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) dep) ∈ aux_sym_8139 p dep (aux_sym_1256.aux_sym_7932 p) N := by
    rw [aux_iff_lem_1151]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [aux_sym_377] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem mem_of_prime_finset_lem_6 {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : AuxStruct4 K dep}
    (hR : R ∈ submoduleDef_41 p dep K 1 (θ * N)) :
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

end aux_sym_5167.aux_sym_10514
