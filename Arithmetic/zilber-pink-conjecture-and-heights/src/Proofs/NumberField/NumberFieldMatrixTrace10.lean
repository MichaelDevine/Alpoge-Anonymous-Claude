import Proofs.NumberField.NumberFieldPadicMatrixMem
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_8460
open Matrix NumberField
open aux_sym_10278 (aux_sym_9701)
section
variable {n m : ℕ} {L : MatrixSumStruct n} {L₁ : MatrixSumStruct m}
end
theorem aux_lem_4790 [aux_sym_4729.T.Sc] (aux_sym_1194 : auxDef_3310) (aux_sym_9828 : aux_sym_6671.aux_sym_6929.T.auxDef_11408) (aux_sym_5325 : aux_sym_6671.aux_sym_6929.T.auxDef_9884) : aux_sym_6671.aux_sym_6929.T.traceRingHomComplexDef := fun c c₁ => by
  obtain ⟨C₀, h₀⟩ := aux_sym_9828 c₁
  obtain ⟨C₃, h₃⟩ := aux_sym_5325 c₁
  refine ⟨C₀, fun C C' hC => ?_⟩
  obtain ⟨C₂, h₂⟩ := h₀ C hC
  refine ⟨(C₂ + C₃ + 1) * 8, fun D D' i q s τ q₁ κ q₂ a a' ta h_step_11456 j hj l hl σ => ?_⟩
  obtain ⟨-, eK, aux_sym_2418, -, -, -, aux_sym_3262⟩ := κ.on l hl
  obtain ⟨k, hk, w⟩ := (ta.2.2 l).2 hl
  obtain ⟨k', hk', w'⟩ := (h_step_11456.2.2 l).2 hl
  rw [aux_sym_2418] at hk hk'
  rw [eK] at w w'
  generalize κ.d l hl = d at hk hk' w w' aux_sym_3262
  have S := (h₂ _ _ _ _ _ _ _ _ _ d k hk).1 k' hk' _ (mul_mem w (inv_mem w'))
  have S' := ((h₂ _ _ _ _ _ _ _ _ _ d k' hk').1 k hk _ (mul_mem w' (inv_mem w))).2.1
  have gp : ∀ k ∈ d.P C, k * κ.g.t l ∈ G κ.D₁.L ℚ_[l] := fun k m => (G _ _).mul_mem m.1.1.1.1.1 d.tt.1.1
  have hG := mul_mem ((G _ _).mul_mem (gp k hk) (mul_mem w (inv_mem w')).1.1) (inv_mem (gp k' hk'))
  obtain ⟨π, -, hπ, h_step_19738⟩ := h₃ _ _ _ (aux_sym_10744 l) _ d.ok.1 d.h' d.ty.2 (d.aux_sym_2926.1 _ (by simp)) (Set.Iic 0)
  clear h₀ h₂ h₃ gp eK aux_sym_2418
  have eg : ∀ (a a' : aux_sym_5566 κ.D₁.n) x x', x * (x⁻¹ * aux_sym_8265 l a * (x'⁻¹ * aux_sym_8265 l a')⁻¹) * x'⁻¹ = aux_sym_8265 l (a * a'⁻¹) := fun a a' x x' => by
    rw [map_mul, map_inv]; group
  simp only [eg] at S S' hG
  rw [show a' * a⁻¹ = (a * a'⁻¹)⁻¹ by group] at S'
  generalize a * a'⁻¹ = g at S S' hG ⊢
  obtain ⟨⟨S₁, S₂⟩, S₃, S₄⟩ := S
  have q0 := κ.b.aux_sym_10091.2.1
  have aux_sym_8639 : ((τ.v l).ν q₁)⁻¹ = l.1 ^ q₁.factorization l := by rw [aux_lem_13091, aux_sym_2804 l q0, inv_inv]
  have aux_sym_8407 : (1 : ℝ) ≤ l.1 ^ q₁.factorization l := one_le_pow₀ (aux_decl_269 l)
  have A1 : (1 : ℝ) ≤ l.1 ^ τ.a l := one_le_pow₀ (aux_decl_269 l)
  have nm := fun y hy s => mem_of_prime_complex_lem (τ.v l) (y := y) (s := s) d.ty.2 (pow_mul (l.1 : ℝ) _ C₃ ▸ hπ) h_step_19738 S₄ (by positivity) hy
  have aux_sym_7081 := fun {ι μ : Type} {q : ℕ} {A : Matrix ι μ ℂ} (a : AuxNs5577 q A) (e : q ∣ q₁) => aux_sym_8639 ▸ of_matrix_complex_lem_83 σ aux_sym_1194 (τ.v l).toVal a e q0
  have h_step_50153 := fun j => aux_sym_7081 (s.aux_sym_638.2.1.pr j).2.1 κ.num.1
  have aux_sym_6023 := aux_sym_7081 κ.b.rat.2.2.1 dvd_rfl
  have h_step_44089 := aux_sym_7081 κ.b.rat.2.2.2.1 dvd_rfl
  have aux_sym_3389 := sum_lem_36 aux_sym_8407 h_step_50153
  rw [← aux_sym_5776, ← matrix_eq_lem_144 σ, ← aux_sym_6299, sum_eq_lem_886 σ s.aux_sym_638.2.1] at aux_sym_3389
  have G₁ := of_matrix_lem_305 (τ.v l) S₁
  have G₂ := of_matrix_lem_305 (τ.v l) S₂
  have W : ∀ g : aux_sym_5566 κ.D₁.n, aux_sym_8265 l g ∈ G κ.D₁.L ℚ_[l] → ∀ r, 0 ≤ r → aux_sym_8736 (aux_sym_10744 l) r ((aux_sym_8265 l g).1 * (1 - d.e₁)) →
      κ.b.J'.map σ * d.e₁.map (τ.v l).κ = 0 → aux_sym_8736 (τ.v l).toVal (l.1 ^ q₁.factorization l * r) (κ.b.J'.map σ * aux_sym_9701 g.1) :=
    fun g m r aux_sym_6612 b e => by
      have := h_step_44089.mul (of_matrix_lem_305 (τ.v l) b) (by positivity) aux_sym_6612
      rwa [mul_sub, mul_one, ← show d.e₁ * (aux_sym_8265 l g).1 = (aux_sym_8265 l g).1 * d.e₁ from m.2.1 _ d.cut.1, aux_sym_6299, of_matrix_lem_197, aux_eq_lem_2129, Matrix.mul_sub, ← Matrix.mul_assoc, e, Matrix.zero_mul,
        sub_zero] at this
  have W₁ := W g hG _ (by positivity) S₃
  have W₂ := W g⁻¹ (map_inv (aux_sym_8265 l) g ▸ inv_mem hG) _ (by positivity) S'
  have jp := (of_complex_lem_236 κ.b s.aux_sym_5284.1.fa.2.2.1).map σ
  rw [← map_inv] at G₂
  simp only [aux_eq_lem_2129, pow_add, pow_mul', mul_comm (q₁.factorization l)] at G₁ G₂ W₁ W₂ nm
  simp only [map_mul, map_pow, trace_of_matrix_lem, of_matrix_lem_197, eq_of_matrix_lem_109, sum_eq_lem_886 σ s.aux_sym_638.2.1, inv_eq_iff_eq_inv.1 aux_sym_8639, pow_mul' _ 8 (τ.a l)]
  generalize (l.1 : ℝ) ^ q₁.factorization l = b at *
  generalize (l.1 : ℝ) ^ τ.a l = A at *
  have up : ∀ e ≤ C₂ + C₃ + 1, b ^ e ≤ b ^ (C₂ + C₃ + 1) := fun e => pow_le_pow_right₀ aux_sym_8407
  have u1 := (pow_one b).ge.trans (up 1 (by omega))
  have aux_sym_8753 := (pow_succ' b C₂).ge.trans (up _ (by omega))
  have aux_sym_10939 : A ^ 4 * b ^ C₂ ≤ A ^ 4 * b ^ (C₂ + C₃ + 1) := by gcongr; omega
  have u4 : b ^ C₃ * (b ^ C₂ / A) ≤ b ^ (C₂ + C₃ + 1) * A⁻¹ := by
    rw [div_eq_mul_inv, ← mul_assoc, ← pow_add]; exact mul_le_mul_of_nonneg_right (up _ (by omega)) (by positivity)
  rw [inv_pow, pow_mul]
  replace aux_sym_8407 := aux_sym_8407.trans u1
  generalize b ^ (C₂ + C₃ + 1) = B at *
  replace h_step_50153 := aux_lem_9735 (h_step_50153 j) u1
  replace aux_sym_6023 := aux_lem_9735 aux_sym_6023 u1
  replace h_step_44089 := aux_lem_9735 h_step_44089 u1
  replace aux_sym_3389 := aux_lem_9735 aux_sym_3389 u1
  have aux_sym_9577 : 0 < B := one_pos.trans_le aux_sym_8407
  have fin : ∀ {x y t : ℝ} {X : aux_sym_5046 D.n ℂ} {Y : Matrix (Fin D.n) (Fin κ.D₁.n) ℂ} {Y' : aux_sym_5046 κ.D₁.n ℂ}, aux_sym_8736 (τ.v l).toVal x X →
      aux_sym_8736 (τ.v l).toVal y (Y * Y') → 0 ≤ x → 0 ≤ y → x * y * B ≤ t * B ^ 8 →
      (τ.v l).ν (X * Y * Y' * κ.b.J.map σ).trace * (B ^ 8)⁻¹ ≤ t := fun a b p q w => by
    rw [mul_inv_le_iff₀ (by positivity), Matrix.mul_assoc _ _ (_ : aux_sym_5046 κ.D₁.n ℂ)]
    exact (aux_lem_8010 ((a.mul b p q).mul aux_sym_6023 (by positivity) aux_sym_9577.le) (by positivity)).trans w
  refine ⟨fin ((((h_step_50153.mul h_step_44089 aux_sym_9577.le aux_sym_9577.le).mul (aux_lem_9735 G₁ aux_sym_10939) (by positivity) (by positivity)).mul aux_sym_6023 (by positivity) aux_sym_9577.le).mul aux_sym_3389
    (by positivity) aux_sym_9577.le) (h_step_44089.mul (aux_lem_9735 G₂ aux_sym_10939) aux_sym_9577.le (by positivity)) (by positivity) (by positivity) (le_of_eq (by ring)),
    fun nb => ?_⟩
  obtain ⟨o₁, o₂, -⟩ := aux_sym_3262.off σ nb
  replace W₁ := aux_lem_9735 (W₁ o₁) aux_sym_8753
  replace W₂ := aux_lem_9735 (W₂ o₁) aux_sym_8753
  have X := h_step_50153.mul W₁ aux_sym_9577.le aux_sym_9577.le
  rw [← Matrix.mul_assoc] at X
  refine ⟨fin ((X.mul aux_sym_6023 (by positivity) aux_sym_9577.le).mul aux_sym_3389 (by positivity) aux_sym_9577.le) W₂ (by positivity) aux_sym_9577.le
    (le_of_eq_of_le (by ring) ((pow_le_pow_right₀ aux_sym_8407 (show 6 ≤ 8 by norm_num)).trans_eq (one_mul _).symm)), fun aux_sym_4870 => ?_⟩
  have aux_sym_6612 := (τ.pl l hl).2.2.2.1.le
  replace o₂ := o₂ fun z m => aux_sym_4870 z (le_sup_left (a := s.L) m)
  rw [eq_of_matrix_complex_lem_277 σ (s.aux_sym_638.2.1.pr j).2.2.1 fun z m => aux_sym_4870 z (le_sup_right (a := s.L) m)] at h_step_50153 ⊢
  refine fin (x := B * (B ^ 4 * max (τ.r l) A⁻¹)) (fun p k => ?_) W₂ (by positivity) aux_sym_9577.le
    (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_8407 (show 7 ≤ 8 by norm_num)) (by positivity)))
  have hw := τ.aux_sym_5862.w.1
  have := small aux_sym_8407 aux_sym_6612 (t := A⁻¹) (by positivity) (inv_le_one_of_one_le₀ A1) (o₂ ▸ jp.aux_eq_lem_959 _) (o₂ ▸ jp.aux_eq_lem_15149 _)
    ((τ.pl l hl).2.2.2.2.2.2.1 0) (fun y m b => (nm y m _ (by positivity) b).imp fun y' e => ⟨e.1, aux_sym_5843 e.2 (by gcongr)⟩) aux_sym_6023 h_step_44089 W₁ h_step_50153
    (fun y => aux_eq_zero_lem_1057 s.R' j hw hj) (y := fun p => (1 - ∑ j, s.R'.π j) p k) (aux_mem_lem_1498 le_rfl (aux_iff_lem_1556.2 (by
      rw [Int.cast_zero, zero_smul]
      exact (s.R'.aux_sym_7358 _ hw).1 _ (by have := sum_mem_lem_39 s.R' (Pi.single k 1); rwa [mulVec_single_one] at this)))) (fun p => aux_sym_3389 p k) p
  exact this
end aux_sym_6671.aux_sym_6929.aux_sym_8460
