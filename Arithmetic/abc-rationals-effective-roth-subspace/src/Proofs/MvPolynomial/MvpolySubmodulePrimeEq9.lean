import Proofs.MvPolynomial.MvpolyPrimeLog10
import Proofs.WittVector.WittMvpolyFinrankLt
import Proofs.WittVector.WittMvpolyLinearMapEq
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe
import Proofs.WittVector.WittMvpolyRingHom7

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxNs6241
open aux_sym_5167 aux_sym_5167.aux_sym_10514
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

variable [AuxNs32]

section chain
variable {ι κ φ : Type} {n s k : ℕ}

private theorem of_prime_lem_50 (p : ℕ) [Fact p.Prime] (r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) (j : ℕ) :
    null p (aux_sym_1256.aux_sym_7932 p) n k r τ γ U (j + 1) = null p
        (aux_sym_1256.aux_sym_7932 p) n k r τ γ U j ⊔ aux_sym_319.submodulePrimeIInfDef p n k r τ γ U j :=
  rfl

theorem ne_zero_of_prime_lem_5 (p : ℕ) [Fact p.Prime] (r : aux_sym_3628 p κ (AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι =>
    n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) (w : aux_sym_3628 p ι (aux_sym_1256.aux_sym_7932 p)) :
    ∀ (j : ℕ) (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n), F ∈ null p (aux_sym_1256.aux_sym_7932 p) n k r τ γ U j →
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ aux_sym_319.submodulePrimeIInfDef p n k r τ γ U i, ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) w G ≠ 0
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

theorem of_prime_lem_90 (p : ℕ) [Fact p.Prime] (y : aux_sym_319.AuxNs6835 ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) :
    ev (aux_sym_1256.aux_sym_7932 p) (aux_sym_319.aux_sym_7386 ι κ φ n s) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) y)
        (aux_sym_319.algHomPrimeDef_14 (κ := κ) (φ := φ) (s :=
        s) p n F) =
      ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z) F := by
  unfold aux_sym_319.algHomPrimeDef_14 ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := witt_eq_lem_2 (p := p) (S := aux_sym_1256.aux_sym_7932 p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact AuxNs5079.witt_coeff_iff_lem_4.1 ht v.1.2 v.2

end chain

section constants
private theorem aux_le_lem_2995 (k s j : ℕ) : 0 ≤ aux_sym_319.auxDef_10795 k s j := by
  unfold aux_sym_319.auxDef_10795 aux_sym_319.auxDef_12514 aux_sym_319.auxDef_13324
  split_ifs
  · exact le_rfl
  · positivity

theorem aux_le_lem_3134 {k s : ℕ} (hθ : 0 < aux_sym_319.auxDef_348 k s) (j : ℕ) : aux_sym_319.auxDef_348 k s ≤
    aux_sym_319.auxDef_13431 k s j := by
  unfold aux_sym_319.auxDef_13431
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem aux_le_lem_645 (k s j : ℕ) : aux_sym_319.auxDef_348 k s ≤ aux_sym_319.finsetSumDef_42 k s j := by
  unfold aux_sym_319.finsetSumDef_42
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => aux_le_lem_2995 k s i))
  unfold aux_sym_319.auxDef_12514; positivity

end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem mem_of_prime_finset_lem_6 {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : AuxStruct4 K dep} (hR : R ∈ submoduleDef_41 p dep K 1
        (θ * N)) :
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

end aux_sym_4781.AuxNs6241
