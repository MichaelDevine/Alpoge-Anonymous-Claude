module

public import Proofs.Measure.MeasureGaloisNumberFieldEq115
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Finset.ExpLogNnrealLe6
public import Proofs.Measure.MeasurableMeasureIntegrableMem4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs193
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs205

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}

theorem eq_of_prime_nnreal_lem_5 {p : ℕ} [Fact p.Prime] (hW : auxDef_5356) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ}
    {a b : ℕ → ℝ → ℝ≥0} (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hb : ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    aux_sym_9833.Cone.aux_decl_156 p n a b = integralNnrealFinsetDef n a b := by
  unfold aux_sym_9833.Cone.aux_decl_156 integralNnrealFinsetDef
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eq_of_nnreal_lem_394 hW hlo (ha m), eq_of_nnreal_lem_394 hW hlo (hb m)]
  unfold aux_sym_4249.AuxNs4096.integralPrimeNnrealDef
  refine integral_eq_of_prime_lem fun μ hμ => ?_
  have h := (ha m μ (by rintro h; simp [h] at hμ))
  exact ⟨h.1, lt_of_lt_of_le h.2 hlo⟩

open Classical in
theorem sum_eq_of_zmod_nnreal_lem (w₀ : aux_sym_9833.AuxNs1686) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ} {σ : Type} [Fintype σ]
    {A B : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AuxNs5949 n (A α)) (hB : ∀ α, AuxNs5949 n (B α))
    {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => E α o) :
    aux_sym_6129 (w₀.aux_decl_413 P n A E) (w₀.aux_decl_413 P n B E) = ∑ α, aux_sym_9833.Cone.aux_decl_156 (P : ℕ) n (A α) (B α) := by
  have h_step_14909 : ∀ C : σ → ℕ → ℝ → ℝ≥0, w₀.aux_decl_413 P n C E =
      (w₀.core P).aux_decl_62 (aux_sym_9833.Cone.aux_decl_413 (w₀.sys P hP) n C fun o α => E α o) := fun C => by
    unfold aux_sym_9833.AuxNs1686.aux_decl_413 aux_sym_9833.Cone.aux_decl_413
    simp only [aux_sym_9833.AuxNs1686.aux_decl_194, dif_pos hP]
    exact (aux_sym_4249.aux_sym_1256.AuxNs6342.eq_of_finset_lem_145 _ _ _ _).symm
  rw [h_step_14909 A, h_step_14909 B, ((w₀.core P).aux_eq_lem_14581 _ _).1]
  exact aux_sym_9833.Cone.sum_eq_lem_225 (w₀.sys P hP) hA hB hE

theorem dist_sum_le_of_alg_hom_lem {ν : Type} [Fintype ν] [DecidableEq ν] (aux_sym_7801 : AuxStruct286) (h_step_14040 : w.aux_sym_9065 ≤ aux_sym_7801.T) (hIn : w.AuxStruct101 aux_sym_7801.ω)
    {A A' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hA : ∀ i, AuxNs5949 aux_sym_7801.n (A i)) (hA' : ∀ i, AuxNs5949 aux_sym_7801.n (A' i))
    (hsA : ∀ i k μ, A i k μ ≠ 0 → 1 < μ ∧ μ < aux_sym_7801.lo) (h_step_50775 : ∀ i k μ, A' i k μ ≠ 0 → 1 < μ ∧ μ < aux_sym_7801.lo)
    {V : ν → aux_sym_1797 → 𝓞 L} {x x' : w.W.M.F} (hx : w.AuxNs6522 aux_sym_7801 A V x) (hx' : w.AuxNs6522 aux_sym_7801 A' V x')
    (aux_sym_1041 : ∀ P ∈ aux_sym_7801.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ aux_sym_7801.n), w.algHomZmodDef_5 P aux_sym_7801.n aux_sym_7801.τ E V) :
    0 ≤ ∑ i, integralNnrealFinsetDef aux_sym_7801.n (A i) (A i) ∧ 0 ≤ ∑ i, integralNnrealFinsetDef aux_sym_7801.n (A' i) (A' i) ∧
    |aux_sym_2804 x - √(∑ i, integralNnrealFinsetDef aux_sym_7801.n (A i) (A i))| ≤ aux_sym_7801.e ∧
    |aux_sym_2804 x' - √(∑ i, integralNnrealFinsetDef aux_sym_7801.n (A' i) (A' i))| ≤ aux_sym_7801.e ∧
    0 ≤ ∑ i, (integralNnrealFinsetDef aux_sym_7801.n (A i) (A i) + integralNnrealFinsetDef aux_sym_7801.n (A' i) (A' i) - 2 * integralNnrealFinsetDef aux_sym_7801.n (A i) (A' i)) ∧
    |dist x x' - √(∑ i, (integralNnrealFinsetDef aux_sym_7801.n (A i) (A i) + integralNnrealFinsetDef aux_sym_7801.n (A' i) (A' i) -
      2 * integralNnrealFinsetDef aux_sym_7801.n (A i) (A' i)))| ≤ 15 * aux_sym_7801.e := by
  classical
  set aux_sym_7888 := ∑ i, integralNnrealFinsetDef aux_sym_7801.n (A i) (A i) with h_step_35558
  set aux_sym_4453 := ∑ i, integralNnrealFinsetDef aux_sym_7801.n (A' i) (A' i) with hNB
  set aux_sym_6401 := ∑ i, (integralNnrealFinsetDef aux_sym_7801.n (A i) (A i) + integralNnrealFinsetDef aux_sym_7801.n (A' i) (A' i) -
      2 * integralNnrealFinsetDef aux_sym_7801.n (A i) (A' i)) with h_step_48966
  have he := aux_sym_7801.aux_sym_1729
  have aux_sym_3431 : ∀ P ∈ aux_sym_7801.ω.S, ∀ E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ aux_sym_7801.n), w.algHomZmodDef_5 P aux_sym_7801.n aux_sym_7801.τ E V →
      aux_sym_2804 (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A E) = √aux_sym_7888 ∧ aux_sym_2804 (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A' E) = √aux_sym_4453 ∧
      dist (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A E) (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A' E) = √aux_sym_6401 ∧ 0 ≤ aux_sym_7888 ∧ 0 ≤ aux_sym_4453 ∧ 0 ≤ aux_sym_6401 := by
    intro P hP E hE
    have h7 := aux_sym_7801.ω.aux_sym_9979 P hP
    have hlo : aux_sym_7801.lo ≤ (P : ℝ) := (aux_sym_7801.aux_sym_7862 P hP).1
    have g : ∀ (C C' : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, AuxNs5949 aux_sym_7801.n (C i)) → (∀ i, AuxNs5949 aux_sym_7801.n (C' i)) →
        (∀ i k μ, C i k μ ≠ 0 → 1 < μ ∧ μ < aux_sym_7801.lo) → (∀ i k μ, C' i k μ ≠ 0 → 1 < μ ∧ μ < aux_sym_7801.lo) →
        aux_sym_6129 (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n C E) (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n C' E) = ∑ i, integralNnrealFinsetDef aux_sym_7801.n (C i) (C' i) := by
      intro C C' hC hC' hsC h_step_30025
      rw [sum_eq_of_zmod_nnreal_lem w.aux_sym_345 h7 hC hC' (by convert hE.1)]
      exact Finset.sum_congr rfl fun i _ => eq_of_prime_nnreal_lem_5 w.aux_sym_545 hlo (hsC i) (h_step_30025 i)
    have g1 := g A A hA hA hsA hsA
    have g2 := g A' A' hA' hA' h_step_50775 h_step_50775
    have aux_sym_8244 := g A A' hA hA' hsA h_step_50775
    rw [aux_sym_2604, ← h_step_35558] at g1
    rw [aux_sym_2604, ← hNB] at g2
    have h_step_19160 : 0 ≤ aux_sym_7888 := g1 ▸ sq_nonneg _
    have h_step_33868 : 0 ≤ aux_sym_4453 := g2 ▸ sq_nonneg _
    have aux_sym_5488 : dist (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A E) (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A' E) ^ 2 = aux_sym_6401 := by
      have hip : aux_sym_6129 (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A E) (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A' E) =
          (aux_sym_2804 (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A E) ^ 2 + aux_sym_2804 (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A' E) ^ 2 -
            dist (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A E) (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A' E) ^ 2) / 2 := rfl
      rw [h_step_48966, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← h_step_35558, ← hNB, ← aux_sym_8244, ← g1, ← g2,
        hip]
      ring
    have h_step_49755 : 0 ≤ aux_sym_6401 := aux_sym_5488 ▸ sq_nonneg _
    refine ⟨?_, ?_, ?_, h_step_19160, h_step_33868, h_step_49755⟩
    · rw [← g1, Real.sqrt_sq (aux_sym_6881 _)]
    · rw [← g2, Real.sqrt_sq (aux_sym_6881 _)]
    · rw [← aux_sym_5488, Real.sqrt_sq dist_nonneg]
  obtain ⟨-, hAx, h_step_388⟩ := hx
  obtain ⟨-, h_step_2736, h_step_32402⟩ := hx'
  have hM2 := AuxNs26.AuxNs6603.aux_decl_400 aux_sym_7801.ω h_step_388 h_step_32402
  obtain ⟨P0, hP0, h_step_17208, h_step_4788⟩ := AuxNs26.AuxNs6603.exists aux_sym_7801.ω hM2 (by norm_num)
  obtain ⟨aux_sym_5432, h_step_4308⟩ := aux_sym_1041 P0 hP0
  obtain ⟨n1, aux_sym_6544, aux_sym_1186, h_step_19160, h_step_33868, h_step_49755⟩ := aux_sym_3431 P0 hP0 aux_sym_5432 h_step_4308
  have d1 : dist (w.aux_sym_27 P0 x) (w.aux_sym_345.aux_decl_413 P0 aux_sym_7801.n A aux_sym_5432) ≤ aux_sym_7801.e := h_step_17208 aux_sym_5432 h_step_4308
  have d2 : dist (w.aux_sym_27 P0 x') (w.aux_sym_345.aux_decl_413 P0 aux_sym_7801.n A' aux_sym_5432) ≤ aux_sym_7801.e := h_step_4788 aux_sym_5432 h_step_4308
  have hSp : P0 ∈ w.aux_sym_5458 := hIn hP0
  have r1 : aux_sym_2804 (w.aux_sym_27 P0 x) = aux_sym_2804 x := (w.aux_eq_lem_16468 hSp x).2
  have r2 : aux_sym_2804 (w.aux_sym_27 P0 x') = aux_sym_2804 x' := (w.aux_eq_lem_16468 hSp x').2
  refine ⟨h_step_19160, h_step_33868, ?_, ?_, h_step_49755, ?_⟩
  · rw [← r1, ← n1]
    exact (abs_dist_sub_le _ _ 0).trans d1
  · rw [← r2, ← aux_sym_6544]
    exact (abs_dist_sub_le _ _ 0).trans d2
  · rw [abs_le]
    constructor
    ·
      have h_step_23599 := w.dist_le_lem_156 P0 x x'
      have t : dist (w.aux_sym_345.aux_decl_413 P0 aux_sym_7801.n A aux_sym_5432) (w.aux_sym_345.aux_decl_413 P0 aux_sym_7801.n A' aux_sym_5432) ≤
          dist (w.aux_sym_27 P0 x) (w.aux_sym_345.aux_decl_413 P0 aux_sym_7801.n A aux_sym_5432) + dist (w.aux_sym_27 P0 x) (w.aux_sym_27 P0 x') +
            dist (w.aux_sym_27 P0 x') (w.aux_sym_345.aux_decl_413 P0 aux_sym_7801.n A' aux_sym_5432) := by
        have := dist_triangle4 (w.aux_sym_345.aux_decl_413 P0 aux_sym_7801.n A aux_sym_5432) (w.aux_sym_27 P0 x) (w.aux_sym_27 P0 x') (w.aux_sym_345.aux_decl_413 P0 aux_sym_7801.n A' aux_sym_5432)
        rw [dist_comm (w.aux_sym_345.aux_decl_413 P0 aux_sym_7801.n A aux_sym_5432) (w.aux_sym_27 P0 x)] at this
        exact this
      rw [aux_sym_1186] at t
      linarith
    ·
      have hM : aux_sym_7801.ω.AuxNs6603 (1 / 10 + 1 / 10) fun P => dist (w.aux_sym_27 P x) (w.aux_sym_27 P x') ≤ √aux_sym_6401 + 2 * aux_sym_7801.e := by
        refine AuxNs26.AuxNs6603.mono aux_sym_7801.ω hM2 le_rfl fun P hP hPQ => ?_
        obtain ⟨E, hE⟩ := aux_sym_1041 P hP
        obtain ⟨-, -, aux_sym_9946, -⟩ := aux_sym_3431 P hP E hE
        have e1 : dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A E) ≤ aux_sym_7801.e := hPQ.1 E hE
        have e2 : dist (w.aux_sym_27 P x') (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A' E) ≤ aux_sym_7801.e := hPQ.2 E hE
        have h_step_21217 : dist (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A' E) (w.aux_sym_27 P x') ≤ aux_sym_7801.e := (dist_comm _ _).trans_le e2
        calc dist (w.aux_sym_27 P x) (w.aux_sym_27 P x')
            ≤ dist (w.aux_sym_27 P x) (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A E) +
                dist (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A E) (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A' E) +
                dist (w.aux_sym_345.aux_decl_413 P aux_sym_7801.n A' E) (w.aux_sym_27 P x') := dist_triangle4 _ _ _ _
          _ ≤ aux_sym_7801.e + √aux_sym_6401 + aux_sym_7801.e := add_le_add (add_le_add e1 aux_sym_9946.le) h_step_21217
          _ = √aux_sym_6401 + 2 * aux_sym_7801.e := by ring
      have := w.dist_le_lem_295 aux_sym_7801 hAx h_step_2736 hIn h_step_14040 (by norm_num) hM
      linarith

theorem alg_hom_sum_eq_lem_2 (f : (L ≃ₐ[ℚ] L) → ℝ) : ∑ i : Unit × (L ≃ₐ[ℚ] L), f i.2 = ∑ τ, f τ := by
  rw [Fintype.sum_prod_type]
  simp

theorem alg_hom_card_eq_lem_4 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.finrank_card_eq_lem, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem card_ne_zero_lem_7 {m : ℕ} {a : aux_sym_4209 L} (aux_sym_514 : 2 ≤ c) (ha : AuxNs5212 w sc c B m a) :
    (∀ τ, AuxNs5949 m (a τ)) ∧ (∀ τ k μ, a τ k μ ≠ 0 → 1 < μ ∧ μ < sc.lo) ∧
      aux_sym_10827 m a a ≤ Fintype.card w.D * sc.T := by
  obtain ⟨-, hmn, g, ⟨⟨-, hW⟩, -⟩, -, h_step_23016⟩ := ha
  have hTY : sc.T ≤ sc.Y := aux_sym_9833.AuxNs3631.aux_le_lem_5068 hW (by omega)
  obtain ⟨hK1, hK, h_step_49283, hlo, -⟩ := hW
  have hT := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_45884 : (1 : ℝ) < g.β * sc.T := by nlinarith
  have hlt : g.β * sc.T < sc.lo := by
    have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
    exact h2.trans_le ((pow_le_pow_right₀ h_step_45884.le aux_sym_514).trans hlo)
  refine ⟨fun τ => (h_step_23016 τ).1, fun τ => aux_sym_9833.AuxNs3631.ne_zero_of_exp_nnreal_lem (h_step_23016 τ).2.1 h_step_10953 hK hlt, ?_⟩
  have h_step_27655 : (g.K : ℝ) * g.η ≤ Real.log sc.T := by
    rw [← Real.log_exp ((g.K : ℝ) * g.η)]
    exact Real.log_le_log (Real.exp_pos _) hK
  have h_step_8188 : 0 ≤ Real.log sc.Y := Real.log_nonneg (by linarith)
  have h_step_25893 : (m : ℝ) * ((g.K : ℝ) * g.η) ≤ sc.T := by
    calc (m : ℝ) * ((g.K : ℝ) * g.η) ≤ (m : ℝ) * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (h_step_27655.trans (Real.log_le_log (by linarith) hTY)) (Nat.cast_nonneg _)
      _ ≤ (sc.n : ℝ) * Real.log sc.Y := mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) h_step_8188
      _ ≤ sc.T := sc.log_fld_46
  unfold aux_sym_10827
  calc ∑ τ, integralNnrealFinsetDef m (a τ) (a τ) ≤ ∑ h_step_19962 : L ≃ₐ[ℚ] L, sc.T := Finset.sum_le_sum fun τ _ =>
        (aux_sym_9833.le_of_measurable_nnreal_lem_7 (h_step_23016 τ).2.1 (h_step_23016 τ).2.2 (h_step_23016 τ).1.1).trans h_step_25893
    _ = Fintype.card w.D * sc.T := by rw [Finset.sum_const, Finset.card_univ, alg_hom_card_eq_lem_4 w, nsmul_eq_mul]

theorem aux_decl_21 (R : AuxNs205 w sc c B) {m q : ℕ} [NeZero q] {a a' : aux_sym_4209 L} (hc : 1 ≤ c) (aux_sym_514 : 2 ≤ c)
    (ha : AuxNs5212 w sc c B m a) (ha' : AuxNs5212 w sc c B m a') (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    0 ≤ aux_sym_10827 m a a ∧ aux_sym_10827 m a a ≤ Fintype.card w.D * sc.T ∧ 0 ≤ aux_sym_10827 m a' a' ∧
      aux_sym_10827 m a' a' ≤ Fintype.card w.D * sc.T ∧
      |aux_sym_2804 (R.aux_sym_3555 a q X) - √(aux_sym_10827 m a a)| ≤ sc.e ∧ |aux_sym_2804 (R.aux_sym_3555 a' q X) - √(aux_sym_10827 m a' a')| ≤ sc.e ∧
      0 ≤ auxDef_1180 m a a' ∧ |dist (R.aux_sym_3555 a q X) (R.aux_sym_3555 a' q X) - √(auxDef_1180 m a a')| ≤ 15 * sc.e := by
  obtain ⟨h_step_14040, hIn, hn⟩ := MeasureGaloisNs173.aux_lem_53 ha
  obtain ⟨hst, aux_sym_2720, hg⟩ := card_ne_zero_lem_7 aux_sym_514 ha
  obtain ⟨hst', h_step_33386, hg'⟩ := card_ne_zero_lem_7 aux_sym_514 ha'
  have hx := MeasureGaloisNs173.alg_hom_lem_168 R ha hq hX
  have hx' := MeasureGaloisNs173.alg_hom_lem_168 R ha' hq hX
  have aux_sym_1041 : ∀ P ∈ (AuxStruct286.depth sc m).ω.S, ∃ E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ (AuxStruct286.depth sc m).n),
      w.algHomZmodDef_5 P (AuxStruct286.depth sc m).n (AuxStruct286.depth sc m).τ E (fun _ => w.algHomDef_175 1 X) := by
    intro P hP
    have h := MeasureGaloisNs173.zmod_lem_126 hc ha hq hX P hP
    rw [← hn] at h
    obtain ⟨E, aux_sym_4735, aux_sym_2947⟩ := h
    exact ⟨E, aux_sym_4735, fun α τ' => (aux_sym_2947 α τ').trans (show sc.τ / 4 ≤ sc.τ by linarith [sc.aux_sym_3445])⟩
  have hA : ∀ i : Unit × (L ≃ₐ[ℚ] L), AuxNs5949 (AuxStruct286.depth sc m).n (a i.2) := fun i => by rw [hn]; exact hst i.2
  have hA' : ∀ i : Unit × (L ≃ₐ[ℚ] L), AuxNs5949 (AuxStruct286.depth sc m).n (a' i.2) := fun i => by rw [hn]; exact hst' i.2
  obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106⟩ := dist_sum_le_of_alg_hom_lem (AuxStruct286.depth sc m) h_step_14040 hIn hA hA' (fun i => aux_sym_2720 i.2)
    (fun i => h_step_33386 i.2) hx hx' aux_sym_1041
  have eA : ∑ i : Unit × (L ≃ₐ[ℚ] L), integralNnrealFinsetDef (AuxStruct286.depth sc m).n (a i.2) (a i.2) = aux_sym_10827 m a a := by
    rw [hn, alg_hom_sum_eq_lem_2 (fun τ => integralNnrealFinsetDef m (a τ) (a τ))]; rfl
  have aux_sym_1064 : ∑ i : Unit × (L ≃ₐ[ℚ] L), integralNnrealFinsetDef (AuxStruct286.depth sc m).n (a' i.2) (a' i.2) = aux_sym_10827 m a' a' := by
    rw [hn, alg_hom_sum_eq_lem_2 (fun τ => integralNnrealFinsetDef m (a' τ) (a' τ))]; rfl
  have aux_sym_1682 : ∑ i : Unit × (L ≃ₐ[ℚ] L), (integralNnrealFinsetDef (AuxStruct286.depth sc m).n (a i.2) (a i.2) +
      integralNnrealFinsetDef (AuxStruct286.depth sc m).n (a' i.2) (a' i.2) - 2 * integralNnrealFinsetDef (AuxStruct286.depth sc m).n (a i.2) (a' i.2)) =
      auxDef_1180 m a a' := by
    rw [hn, alg_hom_sum_eq_lem_2 (fun τ => integralNnrealFinsetDef m (a τ) (a τ) + integralNnrealFinsetDef m (a' τ) (a' τ) -
      2 * integralNnrealFinsetDef m (a τ) (a' τ))]
    unfold auxDef_1180 aux_sym_10827
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  rw [eA] at h1 h3
  rw [aux_sym_1064] at h2 h4
  rw [aux_sym_1682] at h5 aux_sym_10106
  exact ⟨h1, hg, h2, hg', h3, h4, h5, aux_sym_10106⟩

theorem aux_le_lem_4446 {u N e T : ℝ} (hu : 0 ≤ u) (h : |u - √N| ≤ e) (hN : 0 ≤ N) (h_step_38920 : N ≤ T ^ 2 / 4) (he : 0 ≤ e)
    (he1 : e ≤ 1) (hT : 100 ≤ T) : |u ^ 2 - N| ≤ e * (T + 1) := by
  have hs : √N ≤ T / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    linarith
  have hs0 := Real.sqrt_nonneg N
  have hsq := Real.sq_sqrt hN
  rw [abs_le] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hfac : u ^ 2 - N = (u - √N) * (u + √N) := by linear_combination hsq
  rw [hfac]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2 (add_nonneg hu hs0)]

theorem card_le_lem_209 {m : ℕ} {a : aux_sym_4209 L} (ha : AuxNs5212 w sc c B m a) : 4 * (Fintype.card w.D : ℝ) ≤ sc.T := by
  obtain ⟨-, -, g, ⟨-, -, -, aux_sym_10160⟩, -, -⟩ := ha
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have hT := sc.aux_sym_5686
  rcases le_or_gt w.aux_sym_9065 25 with h | h
  · linarith
  · have h2 : w.aux_sym_9065 ^ 2 ≤ w.aux_sym_9065 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith

theorem aux_sym_10857 (R : AuxNs205 w sc c B) {m q : ℕ} [NeZero q] {a a' : aux_sym_4209 L} (hc : 1 ≤ c) (aux_sym_514 : 2 ≤ c)
    (ha : AuxNs5212 w sc c B m a) (ha' : AuxNs5212 w sc c B m a') (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    |aux_sym_2804 (R.aux_sym_3555 a q X) ^ 2 - aux_sym_10827 m a a| ≤ sc.e * (sc.T + 1) ∧
      |aux_sym_2804 (R.aux_sym_3555 a' q X) ^ 2 - aux_sym_10827 m a' a'| ≤ sc.e * (sc.T + 1) ∧
      |dist (R.aux_sym_3555 a q X) (R.aux_sym_3555 a' q X) ^ 2 - auxDef_1180 m a a'| ≤ 15 * sc.e * (2 * sc.T + 3) ∧
      dist (R.aux_sym_3555 a q X) (R.aux_sym_3555 a' q X) ≤ √(auxDef_1180 m a a') + 15 * sc.e ∧ aux_sym_10827 m a a ≤ Fintype.card w.D * sc.T := by
  obtain ⟨aux_sym_6713, aux_sym_7642, h_step_34184, h_step_17823, n1, aux_sym_6544, d0, d1⟩ := aux_decl_21 R hc aux_sym_514 ha ha' hq hX
  have h4 := card_le_lem_209 ha
  have hT := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / 100 := sc.aux_le_lem_4608
  have h_step_35558 : aux_sym_10827 m a a ≤ sc.T ^ 2 / 4 := by nlinarith
  have hNB : aux_sym_10827 m a' a' ≤ sc.T ^ 2 / 4 := by nlinarith
  have s1 := aux_le_lem_4446 (aux_sym_6881 _) n1 aux_sym_6713 h_step_35558 he.le (by linarith) hT
  have s2 := aux_le_lem_4446 (aux_sym_6881 _) aux_sym_6544 h_step_34184 hNB he.le (by linarith) hT
  have hsA : √(aux_sym_10827 m a a) ≤ sc.T / 2 := by rw [Real.sqrt_le_left (by linarith)]; linarith
  have hsB : √(aux_sym_10827 m a' a') ≤ sc.T / 2 := by rw [Real.sqrt_le_left (by linarith)]; linarith
  have h_step_35581 : dist (R.aux_sym_3555 a q X) (R.aux_sym_3555 a' q X) ≤ aux_sym_2804 (R.aux_sym_3555 a q X) + aux_sym_2804 (R.aux_sym_3555 a' q X) := by
    have := dist_triangle (R.aux_sym_3555 a q X) 0 (R.aux_sym_3555 a' q X)
    rw [dist_comm 0 (R.aux_sym_3555 a' q X)] at this
    exact this
  rw [abs_le] at n1 aux_sym_6544 d1
  have h_step_33768 : √(auxDef_1180 m a a') ≤ sc.T + 1 := by linarith
  have h_step_48966 : auxDef_1180 m a a' ≤ (2 * sc.T + 2) ^ 2 / 4 := by
    calc auxDef_1180 m a a' = √(auxDef_1180 m a a') ^ 2 := (Real.sq_sqrt d0).symm
      _ ≤ (sc.T + 1) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h_step_33768 2
      _ = (2 * sc.T + 2) ^ 2 / 4 := by ring
  have aux_sym_7098 := aux_le_lem_4446 dist_nonneg (abs_le.2 d1) d0 h_step_48966 (by linarith) (by linarith) (by linarith)
  refine ⟨s1, s2, ?_, by linarith, aux_sym_7642⟩
  calc |dist (R.aux_sym_3555 a q X) (R.aux_sym_3555 a' q X) ^ 2 - auxDef_1180 m a a'| ≤ 15 * sc.e * (2 * sc.T + 2 + 1) := aux_sym_7098
    _ = 15 * sc.e * (2 * sc.T + 3) := by ring

theorem aux_le_lem_1925 (R : AuxNs205 w sc c B) {m q : ℕ} [NeZero q] {a a' : aux_sym_4209 L} (hc : 1 ≤ c)
    (aux_sym_514 : 2 ≤ c) (ha : AuxNs5212 w sc c B m a) (ha' : AuxNs5212 w sc c B m a') (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q}
    (hX : AuxNs2909 X) : |aux_sym_6129 (R.aux_sym_3555 a q X) (R.aux_sym_3555 a' q X) - aux_sym_10827 m a a'| ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨s1, s2, aux_sym_7098, -, -⟩ := aux_sym_10857 R hc aux_sym_514 ha ha' hq hX
  have hT := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have hip : aux_sym_6129 (R.aux_sym_3555 a q X) (R.aux_sym_3555 a' q X) = (aux_sym_2804 (R.aux_sym_3555 a q X) ^ 2 + aux_sym_2804 (R.aux_sym_3555 a' q X) ^ 2 -
      dist (R.aux_sym_3555 a q X) (R.aux_sym_3555 a' q X) ^ 2) / 2 := rfl
  have hG : aux_sym_10827 m a a' = (aux_sym_10827 m a a + aux_sym_10827 m a' a' - auxDef_1180 m a a') / 2 := by unfold auxDef_1180; ring
  rw [hip, hG]
  rw [abs_le] at s1 s2 aux_sym_7098 ⊢
  have aux_sym_5010 : 16 * sc.T + 24 ≤ sc.T ^ 2 := by nlinarith
  have hk := mul_le_mul_of_nonneg_left aux_sym_5010 he.le
  constructor <;> nlinarith

theorem card_le_lem_167 (R : AuxNs205 w sc c B) {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} (hc : 1 ≤ c) (aux_sym_514 : 2 ≤ c)
    (ha : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q} (hX : AuxNs2909 X) :
    aux_sym_2804 (R.aux_sym_3555 a q X) ^ 2 ≤ 2 * Fintype.card w.D * sc.T := by
  obtain ⟨s1, -, -, -, aux_sym_7642⟩ := aux_sym_10857 R hc aux_sym_514 ha ha hq hX
  have hT := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have h_step_14050 : sc.e * sc.T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right sc.aux_sym_2272 (by linarith : (0 : ℝ) ≤ sc.T)
    rwa [div_mul_cancel₀ 1 (by linarith)] at this
  have he1 : sc.e ≤ 1 / 100 := sc.aux_le_lem_4608
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  rw [abs_le] at s1
  nlinarith

theorem dist_le_lem_383 (R : AuxNs205 w sc c B) {m q : ℕ} [NeZero q] {a a' : aux_sym_4209 L} (hc : 1 ≤ c) (aux_sym_514 : 2 ≤ c)
    (ha : AuxNs5212 w sc c B m a) (ha' : AuxNs5212 w sc c B m a') (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q}
    (hX : AuxNs2909 X) : dist (R.aux_sym_3555 a q X) (R.aux_sym_3555 a' q X) ^ 2 ≤ auxDef_1180 m a a' + sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, aux_sym_7098, -, -⟩ := aux_sym_10857 R hc aux_sym_514 ha ha' hq hX
  have hT := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have aux_sym_5010 : 30 * sc.T + 45 ≤ sc.T ^ 2 := by nlinarith
  have hk := mul_le_mul_of_nonneg_left aux_sym_5010 he.le
  rw [abs_le] at aux_sym_7098
  nlinarith

theorem dist_le_lem_312 (R : AuxNs205 w sc c B) {m q : ℕ} [NeZero q] {a a' : aux_sym_4209 L} (hc : 1 ≤ c) (aux_sym_514 : 2 ≤ c)
    (ha : AuxNs5212 w sc c B m a) (ha' : AuxNs5212 w sc c B m a') (hq : aux_sym_7570 w sc m q) {X : aux_sym_1797 → aux_sym_8728 w.D q}
    (hX : AuxNs2909 X) : dist (R.aux_sym_3555 a q X) (R.aux_sym_3555 a' q X) ≤ √(auxDef_1180 m a a') + sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, -, aux_sym_9858, -⟩ := aux_sym_10857 R hc aux_sym_514 ha ha' hq hX
  have hT := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have aux_sym_5010 : 15 ≤ sc.T ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_5010 he.le]

end aux_sym_10207.AuxNs205.MeasureGaloisNs193
