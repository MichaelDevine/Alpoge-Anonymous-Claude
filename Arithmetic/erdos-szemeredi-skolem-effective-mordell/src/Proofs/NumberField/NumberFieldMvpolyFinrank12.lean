module
public import Proofs.WittVector.WittIntermediateFieldNumberField
import Proofs.NumberField.NumberFieldMvpolyMatrixEq21

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField Height Module NumberFieldMvpolyNs30

private def auxDef_9329 (N r : ℕ) : ℕ := 2 * N + r + 1

private def auxDef_4485 (N p r : ℕ) : ℕ := p * (N * N + 2 * auxDef_9329 N r)

private def auxDef_10293 (N p r : ℕ) : ℕ := (1 + N) * auxDef_4485 N p r + N

private def auxDef_3973 (N p r : ℕ) : ℕ := N * (N + 1) ^ (2 * N) + N * (2 * N * auxDef_10293 N p r)

private def auxDef_13328 (N p r : ℕ) : ℕ := p * (N * auxDef_3973 N p r + 2 * auxDef_9329 N r)

private def auxDef_12330 (N p b r : ℕ) : ℕ :=
  b * (N * (auxDef_13328 N p r + auxDef_3973 N p r) + 2 * auxDef_9329 N r)

private def auxDef_2786 (N m p b r : ℕ) : ℕ :=
  m * (0 + 2 * auxDef_9329 N r) + auxDef_4485 N p r + auxDef_10293 N p r + auxDef_13328 N p r +
    auxDef_12330 N p b r

section Computability

variable {α : Type} [Primcodable α] {f g : α → ℕ}

private lemma computable_lem_248 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private lemma computable_lem_204 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private lemma computable_lem_183 (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

variable {N m p b r : α → ℕ}

private lemma computable_lem_828 (hN : Computable N) (hr : Computable r) :
    Computable fun a => auxDef_9329 (N a) (r a) := by
  unfold auxDef_9329
  exact computable_lem_248 (computable_lem_248 (computable_lem_204 (Computable.const 2) hN) hr)
    (Computable.const 1)

private lemma computable_lem_275 (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => auxDef_4485 (N a) (p a) (r a) := by
  unfold auxDef_4485
  exact computable_lem_204 hp (computable_lem_248 (computable_lem_204 hN hN)
    (computable_lem_204 (Computable.const 2) (computable_lem_828 hN hr)))

private lemma computable_lem_759 (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => auxDef_10293 (N a) (p a) (r a) := by
  unfold auxDef_10293
  exact computable_lem_248 (computable_lem_204 (computable_lem_248 (Computable.const 1) hN)
    (computable_lem_275 hN hp hr)) hN

private lemma computable_lem_749 (hN : Computable N) (hp : Computable p) (hr : Computable r) :
    Computable fun a => auxDef_3973 (N a) (p a) (r a) := by
  unfold auxDef_3973
  exact computable_lem_248 (computable_lem_204 hN (computable_lem_183
    (computable_lem_248 hN (Computable.const 1)) (computable_lem_204 (Computable.const 2) hN)))
    (computable_lem_204 hN (computable_lem_204 (computable_lem_204 (Computable.const 2) hN)
      (computable_lem_759 hN hp hr)))

private lemma computable_lem_498 (hN : Computable N) (hp : Computable p)
    (hr : Computable r) : Computable fun a => auxDef_13328 (N a) (p a) (r a) := by
  unfold auxDef_13328
  exact computable_lem_204 hp (computable_lem_248
    (computable_lem_204 hN (computable_lem_749 hN hp hr))
    (computable_lem_204 (Computable.const 2) (computable_lem_828 hN hr)))

private lemma computable_lem_547 (hN : Computable N) (hp : Computable p) (hb : Computable b)
    (hr : Computable r) : Computable fun a => auxDef_12330 (N a) (p a) (b a) (r a) := by
  unfold auxDef_12330
  exact computable_lem_204 hb (computable_lem_248 (computable_lem_204 hN (computable_lem_248
    (computable_lem_498 hN hp hr) (computable_lem_749 hN hp hr)))
    (computable_lem_204 (Computable.const 2) (computable_lem_828 hN hr)))

private lemma computable_lem_689 (hN : Computable N) (hm : Computable m)
    (hp : Computable p) (hb : Computable b) (hr : Computable r) :
    Computable fun a => auxDef_2786 (N a) (m a) (p a) (b a) (r a) := by
  unfold auxDef_2786
  exact computable_lem_248 (computable_lem_248 (computable_lem_248 (computable_lem_248
    (computable_lem_204 hm (computable_lem_248 (Computable.const 0)
      (computable_lem_204 (Computable.const 2) (computable_lem_828 hN hr))))
    (computable_lem_275 hN hp hr)) (computable_lem_759 hN hp hr))
    (computable_lem_498 hN hp hr)) (computable_lem_547 hN hp hb hr)

end Computability

private lemma number_field_finrank_le_lem_30 {c₀ aux_sym_3875 FP aux_sym_10213 FS aux_sym_4804 : ℕ → ℕ}
    (h_step_47247 : intermediateFieldNumberFieldFinrankDef_23 c₀ aux_sym_3875) (h_step_30817 : numberFieldFinrankLogDef_6 FP)
    (h_step_38422 : numberFieldFinrankLogDef_101 aux_sym_10213) (h_step_27770 : numberFieldRingHomAlgHomDef_10 FS)
    (h_step_1399 : intermediateFieldNumberFieldFinrankDef_8 aux_sym_4804) {𝒞 : Cone} {N g d K C₀ : ℕ} (a₀ : 𝒞.θ) (α : 𝒞.A)
    (hsize : 𝒞.AuxNs597 N) (hg : g ≤ N) (hd : d ≤ N) (hK : K ≤ N) (hC₀ : C₀ ≤ N)
    {E h_step_31972 aux_sym_995 aux_sym_7783 aux_sym_4159 aux_sym_8737 CA C : ℝ} (hE : E = 2 * N + aux_sym_4804 N + 1)
    (h_step_3159 : h_step_31972 = |(aux_sym_3875 N : ℝ)| * (0 + 2 * E)) (h_step_8071 : aux_sym_995 = |(FP N : ℝ)| * (N * N + 2 * E))
    (h_step_12434 : aux_sym_7783 = (1 + N) * aux_sym_995 + N)
    (h_step_29593 : aux_sym_4159 = ((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) + N * (2 * N * aux_sym_7783))
    (hCs : aux_sym_8737 = |(FP N : ℝ)| * (N * aux_sym_4159 + 2 * E))
    (hCA : CA = |(aux_sym_10213 N : ℝ)| * (N * (aux_sym_8737 + aux_sym_4159) + 2 * E)) (hC : h_step_31972 + aux_sym_995 + aux_sym_7783 + aux_sym_8737 + CA ≤ C) :
    ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
      (t : 𝒞.θ → L) (y : 𝒞.η → L') (D : aux_sym_10522 𝒞 L L') (n : ℤ) (S : Finset ℕ),
      𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y → D.intermediateFieldAevalSumDef g t y → D.ringHomComplexNormDef_10 C₀ t y →
      (∀ v, logHeight ![(1 : L'), D.aux_sym_296 t y v] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1)) →
      (∀ q ∈ S, q.Prime) → D.finsetDef_191 S n t y →
      ∑ q ∈ S, Real.log q ≤ C₀ * (numberFieldFinrankDef_40 t + 1) →
      ∃ aux_sym_6401 : aux_sym_10522 𝒞 L L', aux_sym_6401.intermediateFieldAevalSumDef g t y ∧ aux_sym_6401.finsetDef_449 S (c₀ N) t y ∧
        logHeight ![(1 : L'), aux_sym_6401.aux_sym_6362] / finrank ℚ L' ≤ C * (numberFieldFinrankDef_40 t + 1) ∧
        logHeight ![(1 : L), aux_sym_6401.aux_sym_5344] / finrank ℚ L ≤ C * (numberFieldFinrankDef_40 t + 1) ∧
        logHeight ![(1 : L), aux_sym_6401.s / D.s] / finrank ℚ L ≤ C * (numberFieldFinrankDef_40 t + 1) ∧
        (∀ v, logHeight ![(1 : L'), aux_sym_6401.aux_sym_296 t y v] / finrank ℚ L' ≤ C * (numberFieldFinrankDef_40 t + 1)) ∧
        logHeight ![(1 : L'), aux_sym_6401.G] / finrank ℚ L' ≤ C * (numberFieldFinrankDef_40 t + 1) ∧
        ∀ f, logHeight ![(1 : L'), aux_sym_6401.A f] / finrank ℚ L' ≤ C * (numberFieldFinrankDef_40 t + 1) := by
  have h_step_53199 := (h_step_47247 N d hd).2
  have hD := h_step_1399 𝒞 N d hsize hd
  have h_step_8232 := h_step_27770 𝒞 N hsize
  obtain ⟨-, -, -, -, -, -, h_step_26345, h_step_5579, h_step_16137, -, h_step_11970, -, h_step_31419, -, -⟩ := hsize
  have h_step_1672 := h_step_30817 N d 𝒞.θ hd h_step_26345
  have h_step_53481 := h_step_30817 N d 𝒞.Φ hd h_step_16137
  have hB := h_step_38422 N d g 𝒞.Φ hd hg h_step_16137
  have aux_sym_6804 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_step_12645 : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  have h_step_15698 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg C₀
  have h_step_25794 : (Fintype.card 𝒞.θ : ℝ) ≤ N := by exact_mod_cast h_step_26345
  have h_step_33633 : (Fintype.card 𝒞.Φ : ℝ) ≤ N := by exact_mod_cast h_step_16137
  have h_step_54789 : Fintype.card (𝒞.θ ⊕ 𝒞.η) ≤ 2 * N := by rw [Fintype.card_sum]; omega
  have h_step_51284 : (Fintype.card (𝒞.θ ⊕ 𝒞.η) : ℝ) ≤ 2 * N := by exact_mod_cast h_step_54789
  have h_step_4308 : 0 ≤ E := by rw [hE]; positivity
  have h_step_1249 : 0 ≤ h_step_31972 := by rw [h_step_3159]; exact mul_nonneg (abs_nonneg _) (by linarith)
  have h_step_23046 : 0 ≤ aux_sym_995 := by
    rw [h_step_8071]; exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg aux_sym_6804 aux_sym_6804) (by linarith))
  have h_step_14921 : 0 ≤ aux_sym_7783 := by rw [h_step_12434]; exact add_nonneg (mul_nonneg (by linarith) h_step_23046) aux_sym_6804
  have h_step_33916 : (0 : ℝ) ≤ ((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_45901 : 0 ≤ aux_sym_4159 := by
    rw [h_step_29593]; exact add_nonneg h_step_33916 (mul_nonneg aux_sym_6804 (mul_nonneg (by linarith) h_step_14921))
  have h_step_37019 : 0 ≤ aux_sym_8737 := by
    rw [hCs]; exact mul_nonneg (abs_nonneg _) (add_nonneg (mul_nonneg aux_sym_6804 h_step_45901) (by linarith))
  have h_step_52507 : 0 ≤ CA := by
    rw [hCA]
    exact mul_nonneg (abs_nonneg _)
      (add_nonneg (mul_nonneg aux_sym_6804 (add_nonneg h_step_37019 h_step_45901)) (by linarith))
  have h_step_8498 : (K : ℝ) + |(aux_sym_4804 N : ℝ)| ≤ E := by
    have hKN : (K : ℝ) ≤ N := by exact_mod_cast hK
    rw [abs_of_nonneg (Nat.cast_nonneg _), hE]
    linarith
  have h_step_20001 : (C₀ : ℝ) + 1 ≤ E := by
    rw [hE]
    linarith [(Nat.cast_nonneg (aux_sym_4804 N) : (0 : ℝ) ≤ aux_sym_4804 N)]
  intro L L' _ _ _ _ _ t y D n S h_step_52168 hvalid _ aux_sym_2202 hSp _ h_step_53826
  obtain ⟨aux_sym_8921, hgen, hrel, -, aux_sym_9449, ⟨f₀, hf₀⟩, hdisc⟩ := h_step_52168
  obtain ⟨-, -, hDs, -, -⟩ := hvalid
  have aux_sym_5952 : 0 ≤ numberFieldFinrankDef_40 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, numberFieldFinrankDef_40 t + 1 = Λ := ⟨_, rfl⟩
  rw [hΛ] at aux_sym_2202 h_step_53826 hdisc ⊢
  have h_step_25591 : 1 ≤ Λ := by linarith
  have h_step_24673 : 0 ≤ Λ := by linarith
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have hfin : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have he : 1 ≤ finrank L L' := Module.finrank_pos
  have h_step_13698 : finrank ℚ L ≤ d :=
    le_trans (by rw [← hfin]; exact Nat.le_mul_of_pos_right _ he) aux_sym_8921
  have h_step_40507 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_step_47040 : (0 : ℝ) < finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have h_step_8383 := log_le_of_number_field_lem_11 L
  have h_step_34230 := log_le_of_number_field_lem_11 L'
  have h_step_54773 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ E * Λ :=
    hdisc.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (aux_sym_4804 N : ℝ)]) h_step_24673)
  have h_step_39188 : ∑ q ∈ S, Real.log (q : ℝ) + 1 ≤ E * Λ := by
    have h2 := mul_le_mul_of_nonneg_right h_step_20001 h_step_24673
    nlinarith
  have h_step_10319 : Real.log |(discr L' : ℝ)| / finrank ℚ L' ≤ E * Λ := by
    have h := hD L L' aux_sym_8921 t y hgen hrel
    have hlt : logHeight t + finrank ℚ L = finrank ℚ L * Λ := by
      rw [← hΛ]
      unfold numberFieldFinrankDef_40
      field_simp
    have h_step_30417 : (finrank ℚ L' : ℝ) = finrank ℚ L * finrank L L' := by exact_mod_cast hfin.symm
    have aux_sym_7719 : (1 : ℝ) ≤ finrank L L' := by exact_mod_cast he
    have P : 0 ≤ finrank ℚ L * Λ := mul_nonneg h_step_40507.le h_step_24673
    have he0 : (0 : ℝ) ≤ finrank L L' := by linarith
    have A1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ h_step_40507).mp hdisc) he0
    have A2 := mul_le_mul_of_nonneg_right (le_abs_self (aux_sym_4804 N : ℝ)) P
    have aux_sym_8971 := le_mul_of_one_le_right (mul_nonneg (abs_nonneg (aux_sym_4804 N : ℝ)) P) aux_sym_7719
    have aux_sym_705 := mul_le_mul_of_nonneg_right h_step_8498 (mul_nonneg P he0)
    rw [hlt] at h
    rw [div_le_iff₀ h_step_47040, h_step_30417]
    linarith
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Nat.Primes, S' = S.subtype Nat.Prime := ⟨_, rfl⟩
  have h_step_21958 : ∑ q ∈ S', Real.log ((q : ℕ) : ℝ) = ∑ q ∈ S, Real.log (q : ℝ) := by
    subst hS'
    exact prime_log_mem_lem_3 S hSp
  have h_step_8629 : ∀ q (hq : q ∈ S), (⟨q, hSp q hq⟩ : Nat.Primes) ∈ S' := fun q hq => by
    subst hS'
    exact Finset.mem_subtype.mpr hq
  have h_step_1054 : 0 ≤ ∑ q ∈ S, Real.log (q : ℝ) + 1 :=
    add_nonneg (Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg q) zero_le_one
  obtain ⟨θ, h_step_23200, -, h_step_22798, h_step_10994⟩ := h_step_53199 L h_step_13698 S'
  obtain ⟨θ', h_step_45423, -, h_step_39604, h_step_30395⟩ := h_step_53199 L' aux_sym_8921 S'
  rw [h_step_21958] at h_step_10994 h_step_30395
  have hu : (fun a => D.s * t a) ≠ 0 := fun h => (mul_ne_zero hDs aux_sym_9449) (congr_fun h a₀)
  obtain ⟨l, h_step_17229, h_step_55144, h_step_35590, hlh⟩ := h_step_1672 L h_step_13698 (fun a => D.s * t a) hu S'
  rw [h_step_21958] at hlh
  have hsS : ∀ a, IsIntegral ℤ (l * D.s * t a) := fun a => by
    simpa only [mul_assoc] using h_step_55144 a
  set x := 𝒞.aux_sym_4097 (l * D.s) t y with hx
  have hWx : (fun f => aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hf₀
    have := congr_fun h f₀
    simp only [hx, alg_hom_aeval_lem_7, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left
      (pow_ne_zero _ ((map_ne_zero _).mpr (mul_ne_zero h_step_17229 hDs)))
  obtain ⟨σ, h_step_41279, h_step_55792, h_step_31985, h_step_47735⟩ := h_step_53481 L' aux_sym_8921 _ hWx S'
  rw [h_step_21958] at h_step_47735
  have hω : (fun f => σ * aeval x (𝒞.W f)) ≠ 0 := by
    intro h
    apply hWx
    funext f
    have := congr_fun h f
    simpa [h_step_41279] using this
  obtain ⟨A, h_step_37578, hAint, h_step_17840⟩ := hB L' aux_sym_8921 _ S' hω h_step_55792 h_step_31985
  rw [h_step_21958] at h_step_17840
  have h_step_34078 : logHeight ![(1 : L), l] / finrank ℚ L ≤ aux_sym_995 * Λ := by
    have hb : ∀ a, logHeight ![(1 : L), D.s * t a] / finrank ℚ L ≤ C₀ * Λ := fun a => by
      rw [← finrank_alg_hom_of_number_field_lem_3 (L' := L')]
      exact aux_sym_2202 (Sum.inl a)
    have hX := card_sum_le_lem_43 hb
    have h_step_39674 : (Fintype.card 𝒞.θ : ℝ) * (C₀ * Λ) ≤ N * N * Λ := by
      have h1 : (Fintype.card 𝒞.θ : ℝ) * C₀ ≤ N * N := mul_le_mul h_step_25794 h_step_12645 h_step_15698 aux_sym_6804
      have := mul_le_mul_of_nonneg_right h1 h_step_24673
      linarith
    have h := aux_le_lem_8904 h_step_40507 (Finset.sum_nonneg fun a _ => logHeight_nonneg _) h_step_8383
      h_step_1054 hlh (a := N * N) (hX.trans h_step_39674) h_step_54773 h_step_39188
    rw [h_step_8071]
    exact h
  have h_step_1789 : logHeight ![(1 : L'), algebraMap L L' l] / finrank ℚ L' ≤ aux_sym_995 * Λ := by
    rw [finrank_alg_hom_of_number_field_lem_3]
    exact h_step_34078
  have h_step_324 : ∀ v, logHeight ![(1 : L'), x v] / finrank ℚ L' ≤ aux_sym_7783 * Λ := fun v => by
    have e : x v = algebraMap L L' l ^ 𝒞.aux_sym_257 v * D.aux_sym_296 t y v := by
      rcases v with a | j <;>
        simp [hx, Cone.aux_sym_4097, aux_sym_10522.aux_sym_296, Cone.aux_sym_257, mul_pow, mul_assoc]
    have hw : (𝒞.aux_sym_257 v : ℝ) ≤ 1 + N := by
      rcases v with a | j
      · simp only [Cone.aux_sym_257, Sum.elim_inl, Nat.cast_one]
        linarith
      · simp only [Cone.aux_sym_257, Sum.elim_inr]
        have := (Nat.cast_le (α := ℝ)).mpr (h_step_11970 j)
        linarith
    have h1 := le_of_number_field_lem_75 (algebraMap L L' l ^ 𝒞.aux_sym_257 v) (D.aux_sym_296 t y v)
    rw [eq_of_number_field_lem_51] at h1
    have h2 := (div_le_iff₀ h_step_47040).mp (aux_sym_2202 v)
    have aux_sym_5369 := mul_le_mul_of_nonneg_left ((div_le_iff₀ h_step_47040).mp h_step_1789)
      (Nat.cast_nonneg (𝒞.aux_sym_257 v))
    have aux_sym_4354 := mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_nonneg h_step_23046 h_step_24673) h_step_47040.le)
    have aux_sym_10335 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_12645 h_step_24673) h_step_47040.le
    rw [e, div_le_iff₀ h_step_47040, h_step_12434]
    linarith
  have hW : ∀ f, logHeight ![(1 : L'), aeval x (𝒞.W f)] / finrank ℚ L' ≤ aux_sym_4159 * Λ := fun f => by
    have h := mvpoly_finrank_le_of_number_field_lem_3 (𝒞.W f) L' x
    have hBf := log_coeff_le_of_mvpoly_lem_7 (𝒞.W f) N (h_step_31419 f).1 (h_step_31419 f).2 h_step_54789
    have hs : (∑ v, logHeight ![(1 : L'), x v]) ≤
        Fintype.card (𝒞.θ ⊕ 𝒞.η) * (aux_sym_7783 * Λ) * finrank ℚ L' := by
      have := card_sum_le_lem_43 (d := (finrank ℚ L' : ℝ)) h_step_324
      rwa [div_le_iff₀ h_step_47040] at this
    have hs' := mul_le_mul_of_nonneg_right h_step_51284 (mul_nonneg (mul_nonneg h_step_14921 h_step_24673) h_step_47040.le)
    have h_step_9116 : ((𝒞.W f).totalDegree : ℝ) ≤ N := by exact_mod_cast (h_step_31419 f).1
    have aux_sym_10825 : ((𝒞.W f).totalDegree : ℝ) * (∑ v, logHeight ![(1 : L'), x v]) ≤
        N * (2 * N * (aux_sym_7783 * Λ * finrank ℚ L')) :=
      mul_le_mul h_step_9116 (by linarith) (Finset.sum_nonneg fun v _ => logHeight_nonneg _) aux_sym_6804
    have G2 : (finrank ℚ L' : ℝ) * Real.log (1 + ∑ d ∈ (𝒞.W f).support, |((𝒞.W f).coeff d : ℝ)|) ≤
        finrank ℚ L' * (((N * (N + 1) ^ (2 * N) : ℕ) : ℝ) * Λ) :=
      mul_le_mul_of_nonneg_left (hBf.trans (le_mul_of_one_le_right h_step_33916 h_step_25591)) h_step_47040.le
    rw [div_le_iff₀ h_step_47040, h_step_29593]
    linarith
  have h_step_23319 : logHeight ![(1 : L'), σ] / finrank ℚ L' ≤ aux_sym_8737 * Λ := by
    have hX := card_sum_le_lem_43 hW
    have h_step_41237 : (Fintype.card 𝒞.Φ : ℝ) * (aux_sym_4159 * Λ) ≤ N * aux_sym_4159 * Λ := by
      have := mul_le_mul_of_nonneg_right h_step_33633 (mul_nonneg h_step_45901 h_step_24673)
      linarith
    have h := aux_le_lem_8904 h_step_47040 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_step_34230
      h_step_1054 h_step_47735 (a := N * aux_sym_4159) (hX.trans h_step_41237) h_step_10319 h_step_39188
    rw [hCs]
    exact h
  have h_step_1926 : ∀ f, logHeight ![(1 : L'), σ * aeval x (𝒞.W f)] /
      finrank ℚ L' ≤ (aux_sym_8737 + aux_sym_4159) * Λ := fun f => by
    have h1 := le_of_number_field_lem_75 σ (aeval x (𝒞.W f))
    have h2 := h_step_23319
    have h3 := hW f
    rw [div_le_iff₀ h_step_47040] at h2 h3 ⊢
    linarith
  have h_step_109 : ∀ f, logHeight ![(1 : L'), A f] / finrank ℚ L' ≤ CA * Λ := fun f => by
    have hX := card_sum_le_lem_43 h_step_1926
    have h_step_41237 : (Fintype.card 𝒞.Φ : ℝ) * ((aux_sym_8737 + aux_sym_4159) * Λ) ≤ N * (aux_sym_8737 + aux_sym_4159) * Λ := by
      have := mul_le_mul_of_nonneg_right h_step_33633 (mul_nonneg (add_nonneg h_step_37019 h_step_45901) h_step_24673)
      linarith
    have h := aux_le_lem_8904 h_step_47040 (Finset.sum_nonneg fun f _ => logHeight_nonneg _) h_step_34230
      h_step_1054 (h_step_17840 f) (a := N * (aux_sym_8737 + aux_sym_4159)) (hX.trans h_step_41237) h_step_10319 h_step_39188
    rw [hCA]
    exact h
  have hle : ∀ {c : ℝ}, c ≤ h_step_31972 + aux_sym_995 + aux_sym_7783 + aux_sym_8737 + CA → c * Λ ≤ C * Λ :=
    fun hc => mul_le_mul_of_nonneg_right (hc.trans hC) h_step_24673
  refine ⟨⟨θ', θ, l * D.s, σ⁻¹, A⟩, ⟨h_step_45423, h_step_23200, mul_ne_zero h_step_17229 hDs, inv_ne_zero h_step_41279, ?_⟩,
    ⟨⟨θ, rfl, fun q hq => h_step_22798 _ (h_step_8629 q hq)⟩, ⟨θ', rfl, fun q hq => h_step_39604 _ (h_step_8629 q hq)⟩,
      fun q hq => ⟨?_, ?_, ?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ∑ f, A f * aeval x (𝒞.W f) ^ g = σ⁻¹ ^ g
    rw [inv_pow]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← h_step_37578, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by simp only [mul_pow]; ring
  · intro w hw
    refine ⟨fun a => aux_le_lem_4310 w ((hsS a).algebraMap), ?_⟩
    exact alg_hom_eq_of_number_field_prime_lem (hSp q hq) (fun a => l * D.s * t a) hsS
      (fun w hw => (h_step_35590 _ (h_step_8629 q hq) w hw).imp fun a ha => by simpa only [mul_assoc] using ha)
      w hw
  · intro j w _
    exact aux_le_lem_4310 w ((h_step_8232 L L' t y hrel).1 (l * D.s) hsS j)
  · intro f w hw
    exact hAint f _ (h_step_8629 q hq) w hw
  · intro w hw
    have h_step_11417 : ∀ f, (⟨θ', θ, l * D.s, σ⁻¹, A⟩ : aux_sym_10522 𝒞 L L').omega t y f =
        σ * aeval x (𝒞.W f) := fun f => by
      simp only [hx, aux_sym_10522.omega, aux_sym_10522.aux_sym_296, div_inv_eq_mul, mul_comm]
    simp only [h_step_11417]
    exact ⟨fun f => aux_le_lem_4310 w (h_step_55792 f), h_step_31985 _ (h_step_8629 q hq) w hw⟩
  · have h := aux_le_lem_8904 h_step_47040 le_rfl h_step_34230 h_step_1054 (X := 0) (C := aux_sym_3875 N) (a := 0)
      (show logHeight ![(1 : L'), (θ' : L')] ≤ (aux_sym_3875 N : ℝ) * (0 + Real.log |(discr L' : ℝ)| +
        finrank ℚ L' * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact h_step_30395)
      (by simp) h_step_10319 h_step_39188
    rw [← h_step_3159] at h
    exact h.trans (hle (by linarith))
  · have h := aux_le_lem_8904 h_step_40507 le_rfl h_step_8383 h_step_1054 (X := 0) (C := aux_sym_3875 N) (a := 0)
      (show logHeight ![(1 : L), (θ : L)] ≤ (aux_sym_3875 N : ℝ) * (0 + Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log (q : ℝ) + 1)) by rw [zero_add]; exact h_step_10994)
      (by simp) h_step_54773 h_step_39188
    rw [← h_step_3159] at h
    exact h.trans (hle (by linarith))
  · change logHeight ![(1 : L), l * D.s / D.s] / finrank ℚ L ≤ _
    rw [mul_div_cancel_right₀ _ hDs]
    exact h_step_34078.trans (hle (by linarith))
  · exact fun v => (h_step_324 v).trans (hle (by linarith))
  · change logHeight ![(1 : L'), σ⁻¹] / finrank ℚ L' ≤ _
    rw [eq_of_number_field_lem_52]
    exact h_step_23319.trans (hle (by linarith))
  · exact fun f => (h_step_109 f).trans (hle (by linarith))

theorem aux_lem_28012 : auxDef_10278 := by
  rintro ⟨c₀, aux_sym_3875, h_step_17664, h_step_52222, h_step_47247⟩ ⟨FP, h_step_2115, h_step_30817⟩ ⟨aux_sym_10213, h_step_48096, h_step_38422⟩ ⟨FS, -, h_step_27770⟩ ⟨aux_sym_4804, h_step_39946, h_step_1399⟩
  refine ⟨c₀, fun N => auxDef_2786 N (aux_sym_3875 N) (FP N) (aux_sym_10213 N) (aux_sym_4804 N), h_step_17664,
    computable_lem_689 Computable.id h_step_52222 h_step_2115 h_step_48096 h_step_39946, ?_⟩
  intro 𝒞 N g d K C₀ a₀ α hsize hg hd hK hC₀
  have h_step_10666 : |(FP N : ℝ)| = FP N := abs_of_nonneg (Nat.cast_nonneg _)
  have h_step_43326 : |(aux_sym_10213 N : ℝ)| = aux_sym_10213 N := abs_of_nonneg (Nat.cast_nonneg _)
  have aux_sym_2575 : |(aux_sym_3875 N : ℝ)| = aux_sym_3875 N := abs_of_nonneg (Nat.cast_nonneg _)
  refine ⟨(h_step_47247 N d hd).1, number_field_finrank_le_lem_30 h_step_47247 h_step_30817 h_step_38422 h_step_27770 h_step_1399 a₀ α hsize hg hd
    hK hC₀ (E := auxDef_9329 N (aux_sym_4804 N)) (aux_sym_995 := auxDef_4485 N (FP N) (aux_sym_4804 N))
    (aux_sym_7783 := auxDef_10293 N (FP N) (aux_sym_4804 N)) (aux_sym_4159 := auxDef_3973 N (FP N) (aux_sym_4804 N))
    (aux_sym_8737 := auxDef_13328 N (FP N) (aux_sym_4804 N)) (CA := auxDef_12330 N (FP N) (aux_sym_10213 N) (aux_sym_4804 N))
    (by unfold auxDef_9329; push_cast; ring) rfl
    (by rw [h_step_10666]; unfold auxDef_4485; push_cast; ring) (by unfold auxDef_10293; push_cast; ring)
    (by unfold auxDef_3973; push_cast; ring) (by rw [h_step_10666]; unfold auxDef_13328; push_cast; ring)
    (by rw [h_step_43326]; unfold auxDef_12330; push_cast; ring)
    (le_of_eq (by rw [aux_sym_2575]; unfold auxDef_2786; push_cast; ring))⟩

end aux_sym_5167.aux_sym_6953
