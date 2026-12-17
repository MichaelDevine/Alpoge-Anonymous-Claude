import Proofs.Galois.GaloisIntermediateFieldNumberFieldLe16
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix24

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_6115
open Matrix NumberField Module L aux_sym_6929.AuxNs1318 B Filter Topology
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34 AuxNs57)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_2561 numberFieldFinrankLogDef_52 auxDef_5558)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_2639.R (aux_lem_15314 aux_sym_7599 aux_lem_13978 aux_lem_4604 aux_lem_7480 aux_mem_lem_556 aux_lem_15541 eq_of_matrix_lem_336 aux_eq_lem_12904 eq_of_matrix_lem_406)
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_6671.LT (aux_sym_5937 aux_sym_10566 complex_eq_lem_688)
open aux_sym_10278 (aux_sym_9701)
open scoped IntermediateField
variable {S : aux_sym_10109}
theorem le_of_prime_log_lem_4 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) (aux_sym_2275 : linearMapComplexDef_21) (aux_sym_5923 : primeNormDef_6) (log : auxDef_13449) (h_step_21356 : numberFieldFinrankDef_77) (aux_sym_5615 : auxDef_11148) (aux_sym_3843 : aux_sym_6929.auxDef_3310) (ty : finrankSubmoduleLinearMapDef_2) {D U₀}
    (gen : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_12718 D c) {r₀ : ℕ} [Fact r₀.Prime] (_ : r₀ ≤ aux_sym_6930) (r2 : 2 < r₀) (aux_sym_7269 : ∀ y ∈ D.X, y ∈ aux_sym_4713 U₀ → AuxNs2521.aux_sym_10453 D r₀ y)
    (aux_sym_3262 : ∃ c, ∃ c' ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.primeDef_32 S D r₀ c c') : ∃ c ≤ aux_sym_4729.A 9 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_2248 S D U₀ c r₀ := by
  obtain ⟨c, c', _, -, aux_sym_3262⟩ := aux_sym_3262
  obtain ⟨b, _, aux_sym_10007⟩ := gen
  obtain ⟨w⟩ := (aux_sym_3843 r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.aux_sym_3986.1).1
  obtain ⟨g1, ⟨N, n1, aux_sym_6544⟩, -⟩ := aux_sym_10007 y U t B g m
  have n0 := aux_sym_6544.1
  obtain ⟨r, k₁, _, aux_sym_6612, aux_sym_8942, aux_sym_3939, aux_sym_6987, h⟩ := aux_sym_3262 y k η _ t ((B + 1) * N) (aux_sym_7269 y i.1 hy) i o g1 (aux_lem_23574 (by positivity) (B + 1) (by simp) fun a =>
    (aux_sym_6544.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [aux_sym_7755], h⟩) fun j => (g.aux_sym_6069.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have aux_sym_5940 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have aux_sym_9577 : (0 : ℝ) ≤ B := B.cast_nonneg
  have aux_sym_9368 : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    aux_le_lem_5854 (le_of_eq_of_le (by push_cast; ring) (aux_sym_4811 (aux_sym_9368 p q) (aux_decl_233 (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (aux_le_lem_4120 (aux_sym_9368 p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (aux_le_lem_5854 (aux_decl_233 (a := B + 2) (by simp only [X]; linarith)) b))
        (aux_decl_233 (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := aux_sym_9368 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, aux_sym_1149 x0 aux_sym_6612 (by omega) (aux_sym_8942.trans h0) (log_le_lem_88 x0 _), inferInstance,
    aux_sym_3939.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (h_step_21356 k₁).2 q O σ p fun e => n ((aux_sym_6987 q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn aux_sym_7974 => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (aux_sym_5702 R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ aux_iff_lem_440.1 σ.2 a (l j)) (e ▸ hγ)
    ((aux_iff_lem_1104 (by omega) hγ).1 cn) (aux_sym_5923 D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (complex_iff_of_ring_hom_lem_5 w.κ).1 (aux_decl_305 aux_sym_2275 aux_sym_5615 g m ((aux_sym_7974.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.aux_sym_3986.1)
        ((complex_iff_of_ring_hom_lem_5 _).2 (aux_eq_zero_lem_1374 hA p)) ((complex_iff_of_ring_hom_lem_5 _).2 (aux_eq_zero_lem_1374 hA q)) (eq_of_ring_hom_complex_lem_74 w.κ (aux_sym_7755 t) ▸ (complex_iff_of_ring_hom_lem_5 _).2 p') (eq_of_ring_hom_complex_lem_74 w.κ (aux_sym_7755 t) ▸ (complex_iff_of_ring_hom_lem_5 _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨aux_lt_lem_149 v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (aux_sym_9368 p p.cast_nonneg)) (by omega))⟩
end aux_sym_6671.aux_sym_3065.aux_sym_6115
namespace aux_sym_6671.aux_sym_3065.aux_sym_6115
open Matrix NumberField Module L aux_sym_6929.AuxNs1318 B Filter Topology
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34 AuxNs57)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_2561 numberFieldFinrankLogDef_52 auxDef_5558)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_2639.R (aux_lem_15314 aux_sym_7599 aux_lem_13978 aux_lem_4604 aux_lem_7480 aux_mem_lem_556 aux_lem_15541 eq_of_matrix_lem_336 aux_eq_lem_12904 eq_of_matrix_lem_406)
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_6671.LT (aux_sym_5937 aux_sym_10566 complex_eq_lem_688)
open aux_sym_10278 (aux_sym_9701)
open scoped IntermediateField
theorem of_complex_lem_216 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {S : aux_sym_10109} (h_step_21356 : numberFieldFinrankDef_77) {D : AuxStruct54} (aux_sym_2417 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4548 S D c) {ζ : ℂ} (az : aux_sym_4729.aux_sym_1701 aux_sym_6930 ζ) : ∃ c ≤ aux_sym_4729.A 9 aux_sym_6930, ∀ {y k η}, (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η →
    ∃ (k₀ : AuxStruct297) (r : ℕ), k₀ ≤ k ⊔ ℚ⟮ζ⟯ ∧ ζ ∈ k₀ ∧ (S.C D).AuxStruct101 k₀ y ∧ (S.C D).AuxNs211 k₀ y (finrank ℚ k * η) ∧ 0 < r ∧ AuxNs4222 r (aux_sym_2949 k₀) ∧
      Real.log r ≤ (finrank ℚ k + η + 2) ^ c := by
  obtain ⟨c, _, h⟩ := aux_sym_2417
  obtain ⟨a, -, r, aux_sym_6612, u, aux_sym_8942⟩ := aux_sym_4729.AuxNs4961.finrank_log_le_lem_8 az h_step_21356
  have : aux_sym_6930 ≤ aux_sym_6930 := le_rfl
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  refine ⟨c + 2 * (aux_sym_6930 * (aux_sym_6930 * (aux_sym_6930 * (aux_sym_6930 + 1)) + aux_sym_6930)) + 1, by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675, fun {y k η} i o => ?_⟩
  obtain ⟨k₀, _, l, i', o', b⟩ := h y k η i o
  have d0 := Int.natAbs_pos.2 (discr_ne_zero k₀)
  exact ⟨k₀ ⊔ ℚ⟮ζ⟯, _, sup_le_sup_right l _, le_sup_right (a := k₀) (IntermediateField.mem_adjoin_simple_self ℚ ζ),
    aux_lem_15314 i' le_sup_left inferInstance, aux_sym_7599 o' le_sup_left le_rfl, mul_pos d0 aux_sym_6612, aux_lem_25874 (h_step_21356 k₀).2 u,
    aux_sym_1149 (aux_sym_9368 k o.1) d0 aux_sym_6612 (by rwa [Nat.cast_natAbs, Int.cast_abs]) (aux_sym_8942.trans (aux_sym_7853 (aux_sym_9368 k o.1) _))⟩
theorem finrank_log_le_lem {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {S : aux_sym_10109} (h_step_21356 : numberFieldFinrankDef_77) (mk : auxDef_1862) (aux_sym_3843 : aux_sym_6929.auxDef_3310) {D U₀ D' h_step_45381} (aux_sym_2417 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4548 S D c)
    (mf' : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4548 S D' c) (aux_sym_1194 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_5888 S D D' c) (aux_sym_8208 : ∃ N ≤ aux_sym_6930, ∃ ζ, aux_sym_4729.aux_sym_1701 aux_sym_6930 ζ ∧ ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4389 S D U₀ c N ζ)
    (h_step_17921 : ∃ N ≤ aux_sym_6930, ∃ ζ, aux_sym_4729.aux_sym_1701 aux_sym_6930 ζ ∧ ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4389 S D' h_step_45381 c N ζ) {a : ℕ} (_ : a ≤ aux_sym_4729.A 3 aux_sym_6930) {n₀ : ℕ} (_ : n₀ ≤ aux_sym_6930) (n0 : 0 < n₀) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ n₀ ∣ N₀ ∧ ∃ c ≤ aux_sym_4729.A 40 aux_sym_6930, ∀ y ∈ aux_sym_4713 U₀, ∀ y' ∈ aux_sym_4713 h_step_45381, ∀ k η (k₁ : AuxStruct297) (r₁ : ℕ), (S.C D).AuxStruct101 k y → (S.C D).AuxNs211 k y η →
    (S.C D').AuxStruct101 k y' → (S.C D').AuxNs211 k y' η → FiniteDimensional ℚ k₁ → AuxNs4222 r₁ (aux_sym_2949 k₁) →
    ∃ (k' : AuxStruct297) (R : AuxNs6127 (S.C D) k' y) (R' : AuxNs6127 (S.C D') k' y'), k₁ ≤ k' ∧ (S.C D).AuxStruct101 k' y ∧ ∀ (N r : ℕ) (Y : ℝ),
      ∀ τ ∈ K R N₀ ⊓ K R' N₀, 0 < N → 0 < r → r₁ ∣ r → finrank ℚ k + η + 2 ≤ Y → finrank ℚ ↥(k ⊔ k₁) ≤ Y ^ a → N ≤ Y →
      Real.log r ≤ Y ^ a → ∃ (p : ℕ) (v : AuxNs5604 p) (d d' : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, AuxNs2424.aux_sym_7783 v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.aux_sym_10149 N σ τ ∧
        R.aux_sym_8530 σ p d ∧ R'.aux_sym_8530 σ p d' ∧ (p + (d + d') : ℝ) ≤ Y ^ c := by
  obtain ⟨N₁, _, ζ, z₁, c₁, _, n1, az, h₁⟩ := aux_sym_8208
  obtain ⟨N₂, _, ζ', z₂, c₂, _, aux_sym_6544, h_step_4365, h₂⟩ := h_step_17921
  obtain ⟨b₁, _, g₁⟩ := of_complex_lem_216 aux_sym_8675 h_step_21356 aux_sym_2417 z₁
  obtain ⟨b₂, _, g₂⟩ := of_complex_lem_216 aux_sym_8675 h_step_21356 mf' z₂
  obtain ⟨c, _, h⟩ := aux_sym_1194
  obtain ⟨w⟩ := (aux_sym_3843 3).1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  have := IntermediateField.adjoin.finiteDimensional h_step_4365.isIntegral
  refine ⟨9 * n₀ * (N₁ * N₂), by positivity, (dvd_mul_left _ _).mul_right _, ?_⟩
  have := (IntermediateField.finrank_sup_le _ _).trans (aux_sym_4729.AuxNs4961.aux_sym_255 (j := 0) aux_sym_8675 (aux_sym_4729.AuxNs4961.finrank_log_le_lem_8 z₁ h_step_21356).2.1 (aux_sym_4729.AuxNs4961.finrank_log_le_lem_8 z₂ h_step_21356).2.1)
  constructor
  constructor
  swap
  intro y hy y' hy' k η k₁ r₁ i o i' o' f u
  obtain ⟨k₀, t, l, z, j, q, t0, aux_sym_10534, aux_sym_3823⟩ := g₁ i o
  obtain ⟨k₀', t', l', z', j', q', h_step_32677, h_step_54038, bt'⟩ := g₂ i' o'
  obtain ⟨_, _, _⟩ := And.intro i.2.1 (And.intro j.2.1 j'.2.1)
  have m : k₀ ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_left.trans le_sup_left
  have m' : k₀' ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_right.trans le_sup_left
  replace j := aux_lem_15314 j m inferInstance
  replace j' := aux_lem_15314 j' m' inferInstance
  replace q := aux_sym_7599 q m le_rfl
  replace q' := aux_sym_7599 q' m' le_rfl
  obtain ⟨R⟩ := mk _ _ _ _ j
  obtain ⟨R'⟩ := mk _ _ _ _ j'
  obtain ⟨r₂, aux_sym_6612, aux_sym_1028, n⟩ := h₁ y hy _ _ R j q (m z)
  obtain ⟨r₂', aux_sym_2837, br', n'⟩ := h₂ y' hy' _ _ R' j' q' (m' z')
  refine ⟨_, R, R', le_sup_right, j, fun N r Y τ g aux_sym_3759 r1 aux_sym_3308 x aux_sym_3939 bN aux_sym_8942 => ?_⟩
  obtain ⟨p, v, σ, cp, e, aux_sym_10535, aux_sym_5862, tp', cn, h_step_23346, bp⟩ := h y y' _ _ R R' w.κ (N * (9 * n₀ * (N₁ * N₂))) (t * t' * r * (r₂ * r₂')) τ j q j' q'
    (by positivity) (by positivity) (of_subgroup_lem_13 (aux_lem_25874 (aux_lem_25874 aux_sym_10534 h_step_54038) u) ((mul_dvd_mul_left _ aux_sym_3308).mul_right _))
    (aux_sym_8480 ((dvd_mul_right _ _).mul_right _) g.1) (aux_sym_8480 ((dvd_mul_right _ _).mul_right _) g.2)
  have G := aux_lem_2650 (aux_lem_2991 cn (dvd_mul_left _ _)) g.1
  have G' := aux_lem_2650 (aux_lem_2991 h_step_23346 (dvd_mul_left _ _)) g.2
  obtain ⟨d, aux_sym_2926, aux_sym_7974⟩ := n p v σ _ cp e (fun a => aux_sym_10535 ((a.mul_right _).mul_left _)) (aux_lem_2991 G ((dvd_mul_right _ _).mul_left _)) aux_sym_5862
  obtain ⟨d', aux_sym_6964, h_step_4980⟩ := n' p v σ _ cp e (fun a => aux_sym_10535 ((a.mul_left _).mul_left _)) (aux_lem_2991 G' ((dvd_mul_left _ _).mul_left _)) tp'
  refine ⟨p, v, d, d', σ, ⟨G, G'⟩, cp, e, fun a => aux_sym_10535 ((a.mul_left _).mul_right _), aux_lem_2991 cn (dvd_mul_right _ _), aux_sym_7974, h_step_4980, ?_⟩
  have aux_sym_5940 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have aux_sym_10151 := (aux_sym_9368 k aux_sym_5940).trans x
  have e1 := aux_sym_4811 aux_sym_10151 (le_trans (a := (finrank ℚ ↥(k₀ ⊔ k₀' ⊔ k₁) : ℝ)) (by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (sup_le (sup_le (l.trans (sup_le_sup le_sup_left le_sup_left))
      (l'.trans (sup_le_sup le_sup_left le_sup_right))) (le_sup_right.trans le_sup_left))).trans (IntermediateField.finrank_sup_le _ _))
    (aux_le_lem_4120 aux_sym_10151 aux_sym_3939 (aux_sym_7853 aux_sym_10151 (finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮ζ'⟯))))) (aux_le_lem_4120 aux_sym_10151 (aux_decl_233 (a := finrank ℚ k) (by linarith)) (aux_decl_233 (a := η) (by linarith)))
  have e2 := aux_sym_4811 aux_sym_10151 e1 (aux_decl_233 aux_sym_10151)
  have aux_sym_7858 := bp.trans (aux_le_lem_5854 (aux_sym_4811 aux_sym_10151 (aux_sym_4811 aux_sym_10151 (aux_sym_4811 aux_sym_10151 e1 ((Nat.cast_mul _ _).trans_le (aux_le_lem_4120 aux_sym_10151 (aux_decl_233 bN) (aux_sym_7853 aux_sym_10151 _)))) (aux_sym_1149 aux_sym_10151 (by positivity)
    (by positivity) (aux_sym_1149 aux_sym_10151 (by positivity) r1 (aux_sym_1149 aux_sym_10151 t0 h_step_32677 (aux_sym_3823.trans (aux_le_lem_5854 (aux_decl_233 x) _)) (bt'.trans (aux_le_lem_5854 (aux_decl_233 x) _))) aux_sym_8942)
      (aux_sym_1149 aux_sym_10151 aux_sym_6612 aux_sym_2837 (aux_sym_1028.trans (aux_le_lem_5854 e2 _)) (br'.trans (aux_le_lem_5854 e2 _))))) (aux_decl_233 aux_sym_10151)) c)
  exact aux_sym_4811 aux_sym_10151 aux_sym_7858 (aux_sym_4811 aux_sym_10151 (le_trans (by exact_mod_cast aux_sym_2926) (aux_le_lem_5854 aux_sym_7858 c₁)) (le_trans (by exact_mod_cast aux_sym_6964) (aux_le_lem_5854 aux_sym_7858 c₂)))
  exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
theorem aux_lem_18134 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {S : aux_sym_10109} (h_step_21356 : numberFieldFinrankDef_77) (mk : auxDef_1862) (aux_sym_3843 : aux_sym_6929.auxDef_3310) (aux_sym_5615 : auxDef_11148) (log : auxDef_13449) (aux_sym_10256 : F.aux_sym_3740) (ty : finrankSubmoduleLinearMapDef_2) {D U₀}
    (aux_sym_2417 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4548 S D c) (aux_sym_1194 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_5888 S D D c) (aux_sym_8208 : ∃ N ≤ aux_sym_6930, ∃ ζ, aux_sym_4729.aux_sym_1701 aux_sym_6930 ζ ∧ ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4389 S D U₀ c N ζ)
    (aux_sym_3763 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_2381 D c) : ∃ c ≤ aux_sym_4729.A 60 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_11189 S D U₀ c := by
  obtain ⟨N₀, -, -, c, _, h⟩ := finrank_log_le_lem aux_sym_8675 h_step_21356 mk aux_sym_3843 aux_sym_2417 aux_sym_2417 aux_sym_1194 aux_sym_8208 aux_sym_8208 (a := 1) (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675) (le_trans (by decide) aux_sym_8675) one_pos
  obtain ⟨b, _, aux_sym_3389, pj⟩ := aux_sym_3763
  constructor
  constructor
  swap
  intro y hy k η U i o e
  obtain ⟨k', R, R', -, -, f⟩ := h y hy y hy k η ⊥ 1 i o i o inferInstance fun q O σ _ _ _ _ => aux_iff_lem_440.2 fun a u => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 u
    exact map_ratCast σ q
  have aux_sym_5940 := o.1
  have x := aux_sym_9368 k aux_sym_5940
  rw [sup_bot_eq] at f
  obtain ⟨p, v, d, d₁, σ, -, -, -, -, -, aux_sym_7974, -, bp⟩ := f 1 1 _ 1 (one_mem _) one_pos one_pos dvd_rfl le_rfl (aux_decl_233 (by linarith))
    (by push_cast; linarith) (log_le_lem_88 x 1)
  have p0 : (0 : ℝ) ≤ p := p.cast_nonneg
  obtain ⟨p', v', d', d₂, σ', -, -, -, aux_sym_10535, -, h_step_4980, -, bp'⟩ := f 1 p (finrank ℚ k + η + 2 + p) 1 (one_mem _) one_pos v.hp.1.pos (one_dvd _)
    (by linarith) (aux_decl_233 (by linarith)) (by push_cast; linarith) (aux_decl_233 ((Real.log_le_self p0).trans (by linarith)))
  have t := (aux_sym_5615 D U y e.1).1
  obtain ⟨⟨N, aux_sym_9054⟩, dp, -⟩ := aux_sym_10256 D _ y t.1
  obtain ⟨P, hP⟩ := (dp N).1 aux_sym_9054
  have aux_sym_3759 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_9054.1.ne'
  have key : ∀ {p d : ℕ} (d' : ℕ) {σ} (l : ℕ) [Fact l.Prime], R.aux_sym_8530 σ p d → l ≠ p → aux_sym_8736 (aux_sym_10744 l) ‖((N : ℚ) : ℚ_[l])‖
      ((((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • aux_sym_3395 P).map (Rat.castHom _)) := fun {p d} d' σ l _ aux_sym_7974 a i j => by
    obtain ⟨w⟩ := (aux_sym_3843 l).1
    obtain ⟨A, hA⟩ := (log _ _ l _ ⟨_, D.mem⟩ (aux_sym_5702 R l σ)).1
    have := pj U y _ w.toVal d N P t (ty D U y e).1 ((aux_sym_7974.2 l w A a hA).2 U e) (aux_sym_7974.2 l w A a hA).1 hP i j
    rw [← map_natCast w.κ N, w.nm, Matrix.smul_apply, map_apply, ← map_natCast w.κ, ← map_intCast w.κ, smul_eq_mul, ← map_mul, w.nm] at this
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[l] (d' ^ 2))).trans
      (this.trans_eq (by simp)))
    rw [← norm_mul]
    change ‖(((b * d ^ 2 * d' ^ 2 : ℕ) * (P i j : ℚ) : ℚ) : ℚ_[l])‖ = _
    congr 1; push_cast; ring
  obtain ⟨A, hA⟩ := (aux_iff_lem_1783 (A := ((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • aux_sym_3395 P) N aux_sym_3759 fun _ => rfl).1 fun l => by
    by_cases a : l.1 = p
    · exact mul_right_comm b (d' ^ 2) _ ▸ key d l h_step_4980 fun a' => aux_sym_10535 (a' ▸ a ▸ dvd_rfl)
    · exact key d' l aux_sym_7974 a
  have := aux_sym_7974.1
  have := h_step_4980.1
  refine ⟨b * d ^ 2 * d' ^ 2, aux_lem_23574 (by positivity) (_ / N) (div_mul_cancel₀ _ aux_sym_3759) fun a => ⟨_, A *ᵥ a, ?_, hP.2 a⟩, ?_⟩
  · rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ aux_sym_3759, aux_sym_122.aux_eq_lem_11509, aux_sym_122.aux_eq_lem_11509, ← smul_mulVec, ← smul_mulVec, hA]; rfl
  have u : ∀ a b c : ℕ, (a : ℝ) ≤ a + (b + c) ∧ (b : ℝ) ≤ a + (b + c) := fun a b c => by
    exact_mod_cast (by omega : a ≤ a + (b + c) ∧ b ≤ a + (b + c))
  push_cast
  exact aux_le_lem_4120 x (aux_le_lem_4120 x (aux_sym_7853 x b) (aux_le_lem_5854 ((u ..).2.trans bp) 2)) (aux_le_lem_5854 (((u ..).2.trans bp').trans (aux_le_lem_5854 (aux_sym_4811 x (aux_decl_233 le_rfl) ((u ..).1.trans bp)) c)) 2)
  exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
theorem aux_le_lem_2431 {aux_sym_6930 : ℕ} (aux_sym_8675 : aux_sym_4729.aux_sym_6058 aux_sym_6930) {S : aux_sym_10109} (h_step_21356 : numberFieldFinrankDef_77) (mk : auxDef_1862) (aux_sym_3843 : aux_sym_6929.auxDef_3310) (aux_sym_10406 : aux_sym_10207 S) {D U₀ D' h_step_45381} (aux_sym_2417 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4548 S D c)
    (mf' : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4548 S D' c) (aux_sym_1194 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_5888 S D D' c) (aux_sym_8208 : ∃ N ≤ aux_sym_6930, ∃ ζ, aux_sym_4729.aux_sym_1701 aux_sym_6930 ζ ∧ ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4389 S D U₀ c N ζ)
    (h_step_17921 : ∃ N ≤ aux_sym_6930, ∃ ζ, aux_sym_4729.aux_sym_1701 aux_sym_6930 ζ ∧ ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_4389 S D' h_step_45381 c N ζ) {f n₀ : ℕ} (_ : n₀ ≤ aux_sym_6930)
    (aux_sym_8784 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_2248 S D U₀ c n₀) (aux_sym_6495 : ∃ c ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_543 S D f c) (out : aux_sym_4729.AuxNs4961.auxDef_12931 S D D' 1) : ∃ c ≤ aux_sym_4729.A 70 aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_1725 S D D' U₀ h_step_45381 f c := by
  obtain ⟨a, _, n0, aux_sym_3262⟩ := aux_sym_8784
  obtain ⟨N₀, aux_sym_3759, aux_sym_3308, c, _, h⟩ := finrank_log_le_lem aux_sym_8675 h_step_21356 mk aux_sym_3843 aux_sym_2417 mf' aux_sym_1194 aux_sym_8208 h_step_17921 (a := 1 * a + (1 + 1 + 1) + 1) (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675) ‹_› n0
  obtain ⟨_, st⟩ := aux_sym_10406 D
  obtain ⟨b, _, aux_sym_7769⟩ := aux_sym_6495
  obtain ⟨o, _, aux_sym_2141⟩ : ∃ o ≤ aux_sym_6930, aux_sym_4729.AuxNs4961.auxDef_12931 S D D' o := ⟨1, le_trans (by decide) aux_sym_8675, out⟩
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  have : g ≤ aux_sym_4729.A 46 aux_sym_6930 := hg.trans_le (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675)
  obtain ⟨e₀, _, de⟩ := aux_sym_4729.AuxNs4961.aux_decl_311 (i := 60) (E.aux_le_lem_2516 (aux_sym_4729.AuxNs4961.aux_sym_7269 (j := 51) aux_sym_8675) (c := (1 + (g + 1) + 1) * b) (by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675))
  constructor
  constructor
  swap
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ aux_sym_8248 lo F _ r aux_sym_5389 aux_sym_6612
  obtain ⟨r₁, k₁, r1, aux_sym_1028, f1, aux_sym_3939, u, pl⟩ := aux_sym_3262 y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, aux_sym_7974⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have aux_sym_5940 := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have aux_sym_9577 : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have aux_sym_1247 : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have aux_sym_10151 : 2 ≤ Y := by linarith
  have aux_sym_4865 : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, AuxNs2220 R U t e F N τ → ∃ (p : ℕ) (v : AuxNs5604 p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ auxDef_5209 (S.C D) y U t v E x w 𝔱 δ₀ ∧ aux_decl_960 D.L e (aux_sym_4369 e 𝔱) F ∧ R'.aux_sym_8530 σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := aux_decl_233 (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, aux_sym_10535, cn, n1, aux_sym_6544, bp⟩ := aux_sym_7974 N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos aux_sym_6612 cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast aux_sym_3939) (aux_le_lem_4120 Z (aux_sym_7853 Z a) (aux_decl_233 (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (aux_sym_1149 Z r1 (mul_pos aux_sym_6612 cl.1) (aux_sym_1028.trans (aux_le_lem_5854 X a))
          (aux_sym_1149 Z aux_sym_6612 cl.1 (aux_decl_233 (by linarith)) (aux_decl_233 ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, aux_sym_8905, aux_sym_2622⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) aux_sym_10535) (aux_sym_8480 aux_sym_3308 G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => aux_sym_10535 ((a.mul_right _).mul_left _), aux_sym_8905,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => aux_sym_10535 ((a.mul_left _).mul_left _)) cn aux_sym_8905, aux_sym_6544, le_trans (by linarith)
        (hg ▸ aux_sym_4811 Z bp (aux_sym_2622.trans (aux_le_lem_5854 (aux_sym_4811 Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, AuxNs2220 R U t e F N τ) Y aux_sym_10151 (st k' y R U t B j gp e F _ aux_sym_8248.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (aux_ne_zero_lem_1136 R aux_sym_3759).1 (aux_ne_zero_lem_1136 R' aux_sym_3759).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, aux_sym_8905, aux_sym_4002, -, bp⟩ := aux_sym_4865 N τ m cl
    obtain ⟨N', h_step_55972, bN⟩ := aux_sym_7769 k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ aux_sym_8248.fac.1 aux_sym_5389 ev aux_sym_8905 aux_sym_4002
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have aux_sym_2187 := Real.log_natCast_nonneg N
    have aux_sym_3490 := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have aux_sym_10256 : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have aux_sym_6523 := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, h_step_55972⟩, bN.trans (aux_le_lem_5854 (le_trans (by linarith) (aux_sym_4811 Z (aux_decl_233 le_rfl)
      (aux_sym_6523.trans (aux_le_lem_4120 Z (aux_sym_7853 Z g) (aux_decl_233 aux_sym_10256) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, aux_sym_10535, aux_sym_8905, aux_sym_4002, aux_sym_6544, bp⟩ := aux_sym_4865 N τ m cl
  have := i.2.1
  have := aux_sym_1319 k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((h_step_21356 k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (aux_le_lem_5854 (aux_sym_4811 aux_sym_10151 (aux_decl_233 le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, aux_sym_10535, ?_, aux_sym_2141 k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex aux_sym_8248 ev aux_sym_8905 aux_sym_4002 aux_sym_6544 m0
    fun l _ z => ?_⟩
  · push_cast
    exact aux_sym_4811 aux_sym_10151 ((le_add_of_nonneg_right (by positivity)).trans bp) (aux_le_lem_5854 ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact eq_of_prime_lem_37 (aux_decl_43 R a) (aux_decl_43 R' a') (lo _ γ γ' (aux_iff_lem_440.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
  exact by repeat' first | exact aux_sym_4729.AuxNs4961.aux_sym_151 ‹_› | exact aux_sym_4729.AuxNs4961.up ‹_› | exact aux_sym_4729.AuxNs4961.aux_sym_2745 aux_sym_8675 (by decide) | with_reducible first | apply aux_sym_4729.AuxNs4961.ad aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_255 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_9569 aux_sym_8675 | apply aux_sym_4729.AuxNs4961.aux_sym_3081 aux_sym_8675
end aux_sym_6671.aux_sym_3065.aux_sym_6115
