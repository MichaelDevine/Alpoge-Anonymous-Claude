import Proofs.NumberField.NumberFieldPadicMatrixEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_8460
open Matrix NumberField
open aux_sym_10278 (aux_sym_9701)

section
variable {n m : ℕ} {L : MatrixSumStruct n} {L₁ : MatrixSumStruct m}
theorem mem_of_prime_complex_lem {l : ℕ} [Fact l.Prime] (v : aux_sym_360 l) {g π : aux_sym_5046 n ℚ_[l]} {h : aux_sym_3583 n ℚ_[l]} {c N : ℕ} {ρ s : ℝ} (z : aux_sym_9732 L c h)
    (hπ : aux_sym_8736 (aux_sym_10744 l) (l ^ N) π) (p : ∀ i, ∀ y ∈ wt L h i, (i ∈ Set.Iic 0 → π *ᵥ y = y) ∧ (i ∉ Set.Iic 0 → π *ᵥ y = 0))
    (a : ∀ y ∈ lo L h 0, AuxNs34 (aux_sym_10744 l) 1 y → ∃ y' ∈ lo L h 0, AuxNs34 (aux_sym_10744 l) ρ (g *ᵥ y - y')) (aux_sym_9724 : 0 ≤ ρ) {y : aux_sym_3583 n ℂ}
    (hy : y ∈ lo L (v.κ ∘ h) 0) (s0 : 0 ≤ s) (b : AuxNs34 v.toVal s y) :
    ∃ y' ∈ lo L (v.κ ∘ h) 0, AuxNs34 v.toVal (l ^ N * ρ * s) (g.map v.κ *ᵥ y - y') := by
  have aux_sym_7933 : (0 : ℝ) < l ^ N := pow_pos (Nat.cast_pos.2 (Fact.out : l.Prime).pos) N
  have u0 : (l : ℚ_[l]) ^ N ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have u : ‖(l : ℚ_[l]) ^ N‖ = ((l : ℝ) ^ N)⁻¹ := by rw [norm_pow, Padic.norm_p, inv_pow]
  have r : ∀ y, π *ᵥ y ∈ lo L h 0 := mem_of_submodule_lem_96 z ((lo L h 0).comap π.mulVecLin) fun i y e => by
    show π *ᵥ y ∈ lo L h 0
    by_cases w : i ∈ Set.Iic 0
    exacts [((p i y e).1 w).symm ▸ aux_mem_lem_1498 w e, ((p i y e).2 w).symm ▸ zero_mem _]
  have : ∀ k, ∃ y' ∈ lo L h 0, ∀ i, ‖(g * π) i k - y' i‖ ≤ l ^ N * ρ := fun k => by
    obtain ⟨y', e, w⟩ := a ((l : ℚ_[l]) ^ N • π *ᵥ Pi.single k 1) (Submodule.smul_mem _ _ (r _)) fun i => by
      show ‖(l : ℚ_[l]) ^ N * (π *ᵥ Pi.single k 1) i‖ ≤ 1
      rw [norm_mul, u, mulVec_single_one, inv_mul_le_iff₀ aux_sym_7933, mul_one]; exact hπ i k
    refine ⟨_, Submodule.smul_mem _ ((l : ℚ_[l]) ^ N)⁻¹ e, fun i => ?_⟩
    rw [← inv_mul_le_iff₀ aux_sym_7933, ← u, ← norm_mul]
    refine le_of_eq_of_le (congrArg norm ?_) (w i)
    rw [mulVec_smul, mulVec_mulVec, mulVec_single_one, mul_sub, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ u0]; rfl
  choose Y hY hb using this
  have f : (1 - π).map v.κ *ᵥ y = 0 := aux_lem_99 (LinearMap.ker ((1 - π).map v.κ).mulVecLin) (fun i w y e =>
    of_ring_hom_lem (A := ad L ℚ_[l] h - (i : ℚ_[l]) • 1) (C := 1 - π) (y := y) v.κ (fun x q => by
      rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at q
      rw [sub_mulVec, one_mulVec, (p i x (aux_iff_lem_1556.2 q)).1 w, sub_self]) (by
      rw [aux_sym_6299, aux_eq_lem_10227, sub_mulVec, aux_iff_lem_1556.1 e, sub_eq_zero, show ((i : ℚ_[l]) • (1 : aux_sym_5046 n ℚ_[l])).map v.κ = (i : ℂ) • 1 from
        Matrix.ext fun a b => by simp [one_apply, apply_ite v.κ], smul_mulVec, one_mulVec])) hy
  rw [aux_sym_6299, matrix_eq_lem_144, sub_mulVec, one_mulVec, sub_eq_zero] at f
  refine ⟨(of Y)ᵀ.map v.κ *ᵥ y, ?_, ?_⟩
  · rw [show (of Y)ᵀ.map v.κ *ᵥ y = ∑ k, y k • v.κ ∘ Y k from funext fun i => by simp [mulVec, dotProduct, mul_comm]]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (mem_of_ring_hom_lem_31 v.κ (hY k))
  · have := (of_matrix_lem_305 v (A := g * π - (of Y)ᵀ) fun i k => hb k i).aux_sym_317 b (by positivity) s0
    rwa [aux_sym_6299, of_matrix_lem_197, sub_mulVec, ← mulVec_mulVec, ← f] at this
theorem small {K : Type} [Field K] {v : Val K} {J : Matrix (Fin m) (Fin n) K} {J' : Matrix (Fin n) (Fin m) K} {g : aux_sym_5046 m K} {π : aux_sym_5046 n K}
    {h hw y : aux_sym_3583 n K} {h₁ : aux_sym_3583 m K} {B r t : ℝ} (aux_sym_10729 : 1 ≤ B) (aux_sym_6612 : 0 ≤ r) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (e : J * ad L K h = ad L₁ K h₁ * J) (e' : J' * ad L₁ K h₁ = ad L K h * J')
    (aux_sym_10648 : aux_sym_7087 v r (lo L hw 0) (lo L h 0) ∧ aux_sym_7087 v r (lo L h 0) (lo L hw 0))
    (a : ∀ y ∈ lo L₁ h₁ 0, AuxNs34 v (B * B) y → ∃ y' ∈ lo L₁ h₁ 0, AuxNs34 v (B * t * (B * B)) (g *ᵥ y - y'))
    (aux_sym_6023 : aux_sym_8736 v B J) (h_step_44089 : aux_sym_8736 v B J') (aux_sym_2422 : aux_sym_8736 v B (J' * g)) (h_step_50153 : aux_sym_8736 v B π) (k : ∀ y ∈ lo L hw 0, π *ᵥ y = 0)
    (hy : y ∈ lo L hw 0) (b : AuxNs34 v B y) : AuxNs34 v (B * (B ^ 4 * max r t)) ((π * J' * g * J) *ᵥ y) := by
  have aux_sym_9577 : 0 ≤ B := one_pos.le.trans aux_sym_10729
  have p : B ^ 3 ≤ B ^ 4 := pow_le_pow_right₀ aux_sym_10729 (by norm_num)
  obtain ⟨y₁, m₁, b₁, d₁⟩ := aux_sym_10648.1 y hy B aux_sym_9577 b
  have b₂ := aux_sym_6023.aux_sym_317 b₁ aux_sym_9577 aux_sym_9577
  obtain ⟨y₂, m₂, d₂⟩ := a _ (aux_lem_13674 e m₁) b₂
  have d₃ := aux_sym_5843 (h_step_44089.aux_sym_317 d₂ aux_sym_9577 (by positivity)) (show _ ≤ B ^ 4 * t from le_of_eq (by ring))
  obtain ⟨y₃, m₃, -, h_step_25487⟩ := aux_sym_10648.2 _ (aux_lem_13674 e' m₂) (B ^ 4) (by positivity) (by
    have := aux_lem_18774 (aux_sym_5843 (aux_sym_2422.aux_sym_317 b₂ aux_sym_9577 (by positivity)) (le_of_eq_of_le (by ring) p))
      (aux_sym_5843 d₃ (mul_le_of_le_one_right (by positivity) t1))
    rwa [mulVec_sub, ← mulVec_mulVec, sub_sub_cancel] at this)
  have := h_step_50153.aux_sym_317 (s := B ^ 4 * max r t) ((AuxNs34.add (aux_sym_5843 (aux_sym_2422.aux_sym_317 (aux_sym_6023.aux_sym_317 d₁ aux_sym_9577 (by positivity)) aux_sym_9577 (by positivity))
    (le_of_eq_of_le (by ring) (mul_le_mul p (le_max_left r t) aux_sym_6612 (by positivity))))
    (aux_sym_5843 d₃ (by gcongr; exact le_max_right r t))).add (aux_sym_5843 h_step_25487 (by rw [mul_comm]; gcongr; exact le_max_left r t))) aux_sym_9577 (by positivity)
  simp only [mulVec_sub, ← mulVec_mulVec, sub_add_sub_cancel, k y₃ m₃, sub_zero] at this ⊢
  exact this
end

theorem aux_sym_4345 (aux_sym_1194 : auxDef_3310) (aux_sym_9828 : auxDef_11408) (aux_sym_5325 : auxDef_9884) : traceRingHomComplexDef := fun c c₁ => by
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
