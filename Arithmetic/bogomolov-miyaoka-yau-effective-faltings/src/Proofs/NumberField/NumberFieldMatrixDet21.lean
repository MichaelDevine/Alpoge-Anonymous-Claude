import Proofs.LinearMap.LinearMapComplexOption2
import Proofs.Measure.MeasureMatrixDet12

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

open NumberField Height Module AuxNs2315

variable {g N M : ℕ}

theorem of_number_field_matrix_lem_2 (hP : matrixComplexDef_175) (hC : matrixComplexDef_169) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    {c : ℕ} (h : ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (Ω : Matrix (Fin g) (Fin g) ℂ)
      l χ u w (α β : ℂ),
      AuxNs628 Ω → AuxNs1392 χ → α ≠ 0 →
        aux_sym_104 N M (aux_decl_185 M l) χ (matrixComplexOptionDef_12 Ω) ∘ .inr ∘ .inl = α • (i ∘ u) →
      aux_sym_104 N M (aux_decl_185 M l) χ (matrixComplexOptionDef_12 Ω) ∘ .inr ∘ .inr = β • (i ∘ w) →
        logHeight u ≤ logHeight w + c * finrank ℚ L) :
    numberFieldDef_87 g N M c := by
  rintro L _ _ z l w ⟨μ, -, hw⟩
  obtain ⟨κ, h_step_15108, hy⟩ := z.aux_sym_8965
  obtain ⟨χ, m, n⟩ := aux_ne_zero_lem_614 hP hC hM h₄ z.aux_sym_5808
  have aux_sym_5344 (b) : matrixComplexDef_110 z.Ω (auxDef_9866 b) = κ * z.i (z.y b) := congrFun hy b
  have aux_sym_7230 (b) : matrixComplexOptionDef_12 z.Ω (auxDef_9866 b) none = κ * z.i (z.y b) :=
    (hP g _ z.aux_sym_5808 _).1.trans (aux_sym_5344 b)
  have ne (c) : z.y (χ c) ≠ 0 := fun o => n c (by rw [aux_sym_5344, o, map_zero, mul_zero])
  have aux_sym_1531 : aux_sym_2368 g ≠ 0 := by
    unfold aux_sym_2368
    positivity
  have k := h L z.i z.Ω l χ (z.y ^ ((g + 2) * aux_sym_2368 g + 1)) (fun x =>
    (w ^ aux_sym_2368 g) x.1 * z.y x.2)
    ((∏ c, matrixComplexDef_110 z.Ω (auxDef_9866 (χ c))) ^ 4 * κ ^ ((g + 2) * aux_sym_2368 g + 1))
      ((M ^ g * μ) ^ aux_sym_2368 g * κ) z.aux_sym_5808 m
    (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => n c)) (pow_ne_zero _ h_step_15108))
    (funext fun b => by simp [aux_sym_104, aux_sym_7230, aux_sym_5344, mul_pow, mul_assoc]) (funext fun ⟨I, b⟩ => by
      change (M ^ g * aux_decl_207 N z.Ω (aux_decl_185 M l) I) ^ aux_sym_2368 g * matrixComplexOptionDef_12 z.Ω
        (auxDef_9866 b) none = _
      simp only [hw, aux_sym_7230, Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, Pi.pow_apply,
        map_pow, mul_pow]
      ring)
  have aux_sym_3129 := logHeight_nonneg z.y
  have u : logHeight (fun x : _ × _ => (w ^ aux_sym_2368 g) x.1 * z.y x.2) ≤ aux_sym_2368 g * logHeight w +
    logHeight z.y := by
    rw [← logHeight_pow]
    rcases eq_or_ne (w ^ aux_sym_2368 g) 0 with o | o
    · rw [o]
      simpa [← Pi.zero_def] using aux_sym_3129
    · exact (logHeight_fun_mul_eq o (Function.ne_iff.2 ⟨_, ne (0, 0)⟩)).le
  have D1 : (1 : ℝ) ≤ aux_sym_2368 g := Nat.one_le_cast.2 aux_sym_1531.bot_lt
  rw [logHeight_pow] at k
  push_cast at k
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le D1)
  nlinarith [mul_le_mul_of_nonneg_right D1 (by positivity : (0 : ℝ) ≤ c * finrank ℚ L)]

theorem computable_lem_487 {α : Type} [Primcodable α] {g M R : α →
    ℕ} (hg : Computable g) (hM : Computable M)
    (hR : Computable R) : Computable fun x => auxDef_3319 (g x) (M x) (R x) := by
  unfold auxDef_3319 aux_decl_630 auxDef_14034 aux_sym_4085 auxDef_8194 aux_sym_2368
  fun_prop

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

open AuxNs2315

variable {g N M : ℕ} {a : auxDef_5114 (Fin g)} {χ : auxDef_246 (Fin g) 2 →
    auxDef_246 (Fin g) M} {γ : AuxNs4456 (Fin g)}

private theorem complex_of_option_lem (hP : matrixComplexDef_175) (hE : auxDef_10608) (hM : M ≠ 0) (h₂ : Even M)
    (ha : AuxNs56 M a 0) (j : Option (Fin g)) :
      AuxNs5558 {ξ | AuxNs628 (aux_decl_145 M ξ)} (2 * g + 2)
      fun ξ => j.elim 1 (fun _ => (M : ℂ)) * γ.auxDef_10582 (aux_decl_145 M ξ) a j := by
  obtain ⟨b, η, h₁, h₃⟩ := γ.aux_eq_lem_1766 hP hM h₂ ha
  refine ((hE g M b j).aux_lem_195 (isOfFinOrder_iff_pow_eq_one.2 ⟨4 * M, by
    omega, h₁⟩)).congr fun ξ hξ => ?_
  rw [h₃ _ hξ, mul_left_comm]

private theorem aux_lem_8093 (hM : M ≠ 0) {a' : auxDef_5114 (Fin g)} (ha : AuxNs56 M a 0)
    (ha' : AuxNs56 M a' 0) :
    IsOfFinOrder (complexExpDef_7 (auxDef_850 a' a)) := by
  obtain ⟨l, rfl⟩ := aux_iff_lem_286.1 ha
  obtain ⟨l', rfl⟩ := aux_iff_lem_286.1 ha'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [complexExpDef_7, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  refine ⟨l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1, ?_⟩
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [auxDef_850, aux_decl_185, aux_sym_1429, dotProduct, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul,
    mul_mul_mul_comm _ _ (M : ℝ)⁻¹, ← Finset.mul_sum]
  push_cast
  field_simp

theorem aux_lem_23808 (hP : matrixComplexDef_175) (hE : auxDef_10608) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (ha : AuxNs56 M a 0) (i : optionDef_55 g N M) :
      AuxNs5558 {ξ | AuxNs628 (aux_decl_145 M ξ)} (auxDef_14034 g)
      fun ξ => aux_sym_104 N M a χ (γ.auxDef_10582 (aux_decl_145 M ξ)) i := by
  have hn : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
    rw [Sym2.card, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  have hp : ∀ {n} (b : auxDef_246 (Fin g) n), n ∣ M → AuxNs56 M (auxDef_9866 b) 0 :=
    fun b hn => by
    simpa using (aux_lem_24609 0 b).aux_sym_339 hM hn
  have h₀ : ∀ b : auxDef_246 (Fin g) M,
    AuxNs5558 {ξ | AuxNs628 (aux_decl_145 M ξ)} (2 * g + 2) fun ξ =>
    γ.auxDef_10582 (aux_decl_145 M ξ) (auxDef_9866 b) none :=
    fun b => by simpa using complex_of_option_lem hP hE hM h₂ (hp b dvd_rfl) none
  obtain ⟨e, he⟩ : ∃ e, e = (g + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨n, hn'⟩ : ∃ n, n = Fintype.card (Sym2 (Fin g)) := ⟨_, rfl⟩
  have e₁ : (g + 1) * (2 * g + 2 + n) ≤ e := by
    rw [he, hn']
    nlinarith [Nat.mul_le_mul_left (g + 1) hn, Nat.zero_le (g ^ 2)]
  have e₂ : 2 * g + 2 + n ≤ e := le_trans (Nat.le_mul_of_pos_left _ g.succ_pos) e₁
  have e₃ : 1 ≤ 4 ^ g := Nat.one_le_pow _ _ (by norm_num)
  rcases i with b | b | ⟨I, b⟩
  · refine ((h₀ b).pow _).mono (Nat.mul_le_mul_left _ ?_)
    omega
  · refine (((AuxNs5558.aux_decl_100 fun c _ => h₀ (χ c)).pow 4).mul ((h₀ b).pow _)).mono ?_
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow,
      ← hn',
      auxDef_14034, auxDef_8194, aux_sym_2368, ← he, Nat.reduceMul]
    generalize 4 ^ g = k at e₃
    nlinarith [Nat.mul_le_mul_left k e₂, Nat.mul_le_mul_left (g * k) e₂, Nat.zero_le (g * k * e),
      Nat.zero_le (k * e),
      Nat.zero_le (((g + 3) * (4 * k) + 1) * (g + 1).factorial)]
  · have hd := AuxNs5558.det (F := fun ξ => of fun i j =>
      complexExpDef_7 (auxDef_850 (auxDef_9866 (I i)) a) *
      (j.elim 1 (fun _ => (M : ℂ)) * γ.auxDef_10582 (aux_decl_145 M ξ) (a + auxDef_9866 (I i)) j)) fun i
        j =>
        (complex_of_option_lem hP hE hM h₂ (((aux_lem_24609 a (I i)).aux_sym_339 hM hN).trans
          ha) j).aux_lem_195
          (aux_lem_8093 hM ha (hp _ hN))
    refine (((hd.pow (aux_sym_2368 g)).mul (h₀ b)).congr fun ξ _ => ?_).mono ?_
    · simp only [aux_sym_104, mul_left_comm (complexExpDef_7 _)]
      congr 2
      refine (det_mul_row (fun j : Option (Fin g) => j.elim 1 fun _ => (M : ℂ))
        (of fun i j => complexExpDef_7 (auxDef_850 (auxDef_9866 (I i)) a) * γ.auxDef_10582 (aux_decl_145 M ξ)
          (a + auxDef_9866 (I i)) j)).trans ?_
      simp [Fintype.prod_option]
    · simp only [Fintype.card_option, Fintype.card_fin, ← hn', auxDef_14034, auxDef_8194, ← he]
      generalize aux_sym_2368 g = k
      generalize (g + 1).factorial = q
      nlinarith [Nat.mul_le_mul_left k e₁, Nat.mul_le_mul_left k e₂, Nat.zero_le (g * k * e),
        Nat.zero_le (k * e),
        Nat.zero_le (g * k * q), Nat.zero_le (k * q), Nat.zero_le (k * g)]

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : auxDef_5114 (Fin g)}
  {χ : auxDef_246 (Fin g) 2 → auxDef_246 (Fin g) M} {γ : AuxNs4456 (Fin g)}

theorem aux_lem_4987 (b : auxDef_246 (Fin g) N) :
    AuxNs56 N (auxDef_9866 b) (0 : auxDef_5114 (Fin g)) := by
  simpa using aux_lem_24609 (0 : auxDef_5114 (Fin g)) b

theorem AuxNs4456.norm_eq_of_option_lem_2 (γ : AuxNs4456 (Fin g)) (a : auxDef_5114 (Fin g))
    (j : Option (Fin g)) :
    ‖γ.auxDef_10582 Ω a j‖ = ‖matrixComplexOptionDef_12 Ω (γ.map a) j‖ := by
  rw [AuxNs4456.auxDef_10582, norm_mul, γ.aux_sym_9126, one_mul]

theorem norm_of_option_lem_3 (I : Option (Fin g) → auxDef_246 (Fin g) N) (b : auxDef_246 (Fin g) M) :
    ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω) (.inr (.inr (I, b)))‖ =
      (M ^ g * ‖aux_decl_280 Ω fun i => γ.map (a + auxDef_9866 (I i))‖) ^ aux_sym_2368 g * ‖γ.auxDef_10582
        Ω (auxDef_9866 b) none‖ := by
  have e : (of fun i j => complexExpDef_7 (auxDef_850 (auxDef_9866 (I i)) a) * γ.auxDef_10582 Ω
    (a + auxDef_9866 (I i)) j) =
      of fun i j =>
        (complexExpDef_7 (auxDef_850 (auxDef_9866 (I i)) a) * γ.phase (a + auxDef_9866
          (I i))) * matrixComplexOptionDef_12 Ω (γ.map (a + auxDef_9866 (I i))) j := by
    ext i j
    simp only [of_apply, AuxNs4456.auxDef_10582, mul_assoc]
  have p : ‖∏ i, complexExpDef_7 (auxDef_850 (auxDef_9866 (I i)) a) * γ.phase
    (a + auxDef_9866 (I i))‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => by rw [norm_mul, norm_eq_lem_106, γ.aux_sym_9126, one_mul]
  simp only [aux_sym_104]
  rw [e, det_prod_eq_of_matrix_lem_4, norm_mul, norm_pow, norm_mul, norm_mul, p, one_mul, norm_pow,
    Complex.norm_natCast]

theorem AuxNs4456.norm_option_eq_lem (hP : matrixComplexDef_175) (γ : AuxNs4456 (Fin g)) (hN : N ≠ 0)
    (h_step_54887 : AuxNs628 Ω) (a : auxDef_5114 (Fin g))
    (I : Option (Fin g) → auxDef_246 (Fin g) N) : ∃ J : Option (Fin g) → auxDef_246 (Fin g) N,
      ‖aux_decl_280 Ω fun i => γ.map (a + auxDef_9866 (J i))‖ = ‖aux_decl_280 Ω fun i =>
        γ.map a + auxDef_9866 (I i)‖ := by
  choose J aux_sym_5952 using fun i => γ.aux_exists_lem_26 a hN (I i)
  exact ⟨J, norm_eq_of_option_lem_3 hP h_step_54887 aux_sym_5952⟩

theorem deriv_exists_of_complex_lem {κ : Type} {w : ℂ → ℂ} {f : κ → ℂ → ℂ} {c : ℂ} {b₀ : κ}
    (hd : ∀ b, HasDerivAt (fun t => w t * f b t) (c * (w 0 * f b 0)) 0) (hb : DifferentiableAt ℂ
      (f b₀) 0)
    (ne : w 0 * f b₀ 0 ≠ 0) : ∃ c', ∀ b, HasDerivAt (f b) (c' * f b 0) 0 := by
  have hw₀ := left_ne_zero_of_mul ne
  have hf₀ := right_ne_zero_of_mul ne
  have hw : DifferentiableAt ℂ w 0 := by
    refine ((hd b₀).differentiableAt.div hb hf₀).congr_of_eventuallyEq ?_
    filter_upwards [hb.continuousAt.eventually_ne hf₀] with t ht
    simp [ht]
  refine ⟨c - deriv w 0 / w 0, fun b => ?_⟩
  have key := ((hd b).div hw.hasDerivAt hw₀).congr_of_eventuallyEq (f₁ := f b) (by
    filter_upwards [hw.continuousAt.eventually_ne hw₀] with t ht
    simp [ht])
  convert key using 1
  field_simp

theorem AuxNs5445.aux_ne_zero_lem_1167 (hP : matrixComplexDef_175) (hA : matrixComplexDef_11) (hC : matrixComplexDef_169)
    (h : AuxNs5445 N R F)
    (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M) (h_step_54887 : AuxNs628 Ω) :
      aux_sym_104 N M a χ (γ.auxDef_10582 Ω) ∘ .inr ∘ .inr ≠ 0 := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨I, hI⟩ := h.option_ne_zero_lem_2 hP hA hN₀ h_step_54887 (γ.map a)
  obtain ⟨J, aux_sym_5952⟩ := γ.norm_option_eq_lem hP hN₀ h_step_54887 a I
  obtain ⟨q, hq, hq₀⟩ := hC g Ω h_step_54887 0
  obtain ⟨b, hb⟩ := γ.aux_exists_lem_447 hM h₂ (hq.aux_sym_339 hM h₂.two_dvd)
  obtain ⟨η, hη, -, hj⟩ := hb.complex_norm_eq_lem_44 hP
  intro e
  have e' : ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω) (.inr (.inr (J, b)))‖ = 0 :=
    norm_eq_zero.2 (congrFun e (J, b))
  rw [norm_of_option_lem_3, aux_sym_5952, γ.norm_eq_of_option_lem_2, hj Ω h_step_54887, norm_mul, hη, one_mul,
    (hP g Ω h_step_54887 q).1] at e'
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hM))
    (norm_ne_zero_iff.2 hI)))
    (norm_ne_zero_iff.2 hq₀) e'

theorem AuxNs5445.aux_le_lem_5584 (hP : matrixComplexDef_175) (hB : auxDef_6611) (h : AuxNs5445 N R F) (hR : R ≠ 0)
    (hM : M ≠ 0)
    (h₂ : Even M) (hN : N ∣ M) (hχ : AuxNs1392 χ) {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, ∀ Ω ∈ F, ∀ b,
      δ * ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω) ∘ .inr ∘ .inr‖ ≤ ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω)
        (.inr (.inl b))‖ → Ω.trace.im ≤ r := by
  have hN₀ : N ≠ 0 := ne_zero_of_dvd_ne_zero hM hN
  obtain ⟨c, C, s, t, hc, hst, hd⟩ := h.decay
  rw [Fintype.card_fin] at hst
  set B : ℝ := (10 * R) ^ (g + 1) with h_step_18648
  set A : ℝ := δ * ((M ^ g * c) ^ aux_sym_2368 g * (1 / 2)) with h_step_53407
  set K : ℝ := (C * B ^ (Fintype.card (auxDef_246 (Fin g) 2) - 1)) ^ 4 * B ^ ((g + 2) * aux_sym_2368 g +
    1) with h_step_23840
  have h_step_52482 : (0 : ℝ) < M := Nat.cast_pos.2 (Nat.pos_of_ne_zero hM)
  have h_step_51935 : 0 < A := by positivity
  have hu : 0 < 4 * t - aux_sym_2368 g * s := by
    simp only [aux_sym_2368, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  refine ⟨K / A / (4 * t - aux_sym_2368 g * s), fun Ω h_step_54887 b hb => ?_⟩
  have hS := h.aux_sym_5808 Ω h_step_54887
  obtain ⟨hW, q, hq, hT⟩ := hd Ω h_step_54887
  set T := Ω.trace.im
  have aux_sym_6739 : AuxNs734 (1 / R) Ω := fun x => by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ?_) (h.fld_801 Ω h_step_54887 x)
    · gcongr
      norm_num
    · exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have aux_sym_10077 : ∀ x, ‖γ.auxDef_10582 Ω x none‖ ≤ B := fun x => by
    rw [γ.norm_eq_of_option_lem_2]
    exact hB g R Ω hR aux_sym_6739 _ _
  have low : A * Real.exp (-(aux_sym_2368 g * s) * T) ≤ δ * ‖aux_sym_104 N M a χ
    (γ.auxDef_10582 Ω) ∘ .inr ∘ .inr‖ := by
    obtain ⟨I, hI⟩ := hW (γ.map a)
    obtain ⟨J, aux_sym_5952⟩ := γ.norm_option_eq_lem hP hN₀ hS a I
    obtain ⟨b₀, hb₀⟩ := h.norm_le_lem_155 hP hM h₂ hN h_step_54887 γ
    have e : A * Real.exp (-(aux_sym_2368 g * s) * T) =
        δ * ((M ^ g * (c * Real.exp (-s * T))) ^ aux_sym_2368 g * (1 / 2)) := by
      rw [show -(aux_sym_2368 g * s) * T = aux_sym_2368 g * (-s * T) by ring, Real.exp_nat_mul, h_step_53407]
      simp only [mul_pow]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (norm_le_pi_norm _ (J, b₀))) hδ.le
    change _ ≤ ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω) (.inr (.inr (J, b₀)))‖
    rw [norm_of_option_lem_3, aux_sym_5952]
    gcongr
  have up : ‖aux_sym_104 N M a χ (γ.auxDef_10582 Ω) (.inr (.inl b))‖ ≤ K * Real.exp (-(4 * t) * T) := by
    have hq' : AuxNs56 4 (γ.map.symm q) 0 := by
      rw [← γ.fld_2461, Equiv.apply_symm_apply]
      exact hq.trans (γ.map_zero.aux_sym_339 (by norm_num) (by norm_num)).symm
    obtain ⟨c₀, hc₀⟩ := hχ _ hq'
    rw [← γ.fld_2461, Equiv.apply_symm_apply] at hc₀
    have small : ‖γ.auxDef_10582 Ω (auxDef_9866 (χ c₀)) none‖ ≤ C * Real.exp (-t * T) := by
      rw [γ.norm_eq_of_option_lem_2, (hP g Ω hS _).1]
      exact hT _ hc₀
    have aux_sym_5108 : ∏ c ∈ Finset.univ.erase c₀,
      ‖γ.auxDef_10582 Ω (auxDef_9866 (χ c)) none‖ ≤ B ^ (Fintype.card
      (auxDef_246 (Fin g) 2) - 1) := by
      rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ c₀), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => aux_sym_10077 _
    have all : ‖∏ c, γ.auxDef_10582 Ω (auxDef_9866 (χ c)) none‖ ≤ C * Real.exp
      (-t * T) * B ^ (Fintype.card (auxDef_246 (Fin g) 2) - 1) := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ c₀)]
      exact mul_le_mul small aux_sym_5108 (Finset.prod_nonneg fun _ _ =>
        norm_nonneg _) ((norm_nonneg _).trans small)
    have e : K * Real.exp (-(4 * t) * T) = (C * Real.exp (-t * T) * B ^ (Fintype.card
      (auxDef_246 (Fin g) 2) - 1)) ^ 4 *
        B ^ ((g + 2) * aux_sym_2368 g + 1) := by
      rw [show -(4 * t) * T = (4 : ℕ) * (-t * T) by push_cast; ring, Real.exp_nat_mul, h_step_23840]
      simp only [mul_pow]
      ring
    rw [e]
    simp only [aux_sym_104]
    rw [norm_mul, norm_pow, norm_pow]
    have := aux_sym_10077 (auxDef_9866 b)
    gcongr
  have key : A * Real.exp ((4 * t - aux_sym_2368 g * s) * T) ≤ K := by
    have := mul_le_mul_of_nonneg_right (low.trans (hb.trans up)) (Real.exp_pos (4 * t * T)).le
    rw [mul_assoc A, mul_assoc K, ← Real.exp_add, ← Real.exp_add,
      show -(4 * t) * T + 4 * t * T = 0 by ring,
      Real.exp_zero, mul_one] at this
    rwa [show (4 * t - aux_sym_2368 g * s) * T = -(aux_sym_2368 g * s) * T + 4 * t * T by ring]
  rw [le_div_iff₀ hu, le_div_iff₀ h_step_51935]
  have := Real.add_one_le_exp ((4 * t - aux_sym_2368 g * s) * T)
  nlinarith

theorem AuxNs5445.eq_zero_of_complex_deriv_lem_16 (hP : matrixComplexDef_175) (h : AuxNs5445 N R F) (hM : M ≠ 0)
    (h₂ : Even M)
    (hN : N ∣ M) (h_step_54887 : Ω ∈ F) {Z : Matrix (Fin g) (Fin g) ℂ} (aux_sym_5944 : Z.IsSymm)
    (aux_sym_3679 : ∀ᶠ t : ℂ in nhds 0, AuxNs628 (Ω + t • Z))
    (diff : ∀ b : auxDef_246 (Fin g) M, DifferentiableAt ℂ (fun t : ℂ =>
      matrixComplexDef_110 (Ω + t • Z) (auxDef_9866 b)) 0)
    (ne : aux_sym_104 N M a χ (γ.auxDef_10582 Ω) ∘ .inr ∘ .inr ≠ 0) {c : ℂ}
    (hd : ∀ l, HasDerivAt (fun t : ℂ => aux_sym_104 N M a χ (γ.auxDef_10582 (Ω + t • Z)) (.inr (.inr l)))
      (c * aux_sym_104 N M a χ (γ.auxDef_10582 Ω) (.inr (.inr l))) 0) : Z = 0 := by
  obtain ⟨⟨I, b₀⟩, aux_sym_8036⟩ := Function.ne_iff.1 ne
  have hf : DifferentiableAt ℂ (fun t : ℂ =>
    γ.auxDef_10582 (Ω + t • Z) (auxDef_9866 b₀) none) 0 := by
    obtain ⟨b, η, -, hb⟩ := γ.aux_eq_lem_1766 hP hM h₂ (aux_lem_4987 b₀)
    refine ((diff b).const_mul η).congr_of_eventuallyEq ?_
    filter_upwards [aux_sym_3679] with t ht
    rw [hb _ ht, (hP g _ ht _).1]
  obtain ⟨c', hc'⟩ := deriv_exists_of_complex_lem (c := c) (b₀ := b₀)
    (f := fun (b : auxDef_246 (Fin g) M) (t : ℂ) =>
      γ.auxDef_10582 (Ω + t • Z) (auxDef_9866 b) none)
    (w := fun t : ℂ =>
      (M ^ g * (of fun i j => complexExpDef_7 (auxDef_850 (auxDef_9866 (I i)) a) * γ.auxDef_10582
        (Ω + t • Z) (a + auxDef_9866 (I i)) j).det) ^
      aux_sym_2368 g)
    (fun b => by simpa only [aux_sym_104, zero_smul, add_zero] using hd (I, b)) hf
    (by simpa only [aux_sym_104, zero_smul, add_zero, Function.comp, Pi.zero_apply] using aux_sym_8036)
  refine h.complex_fld_17 Ω h_step_54887 c' Z aux_sym_5944 fun b => ?_
  obtain ⟨b', hb'⟩ :=
    γ.aux_exists_lem_447 hM h₂ ((aux_lem_4987 b).aux_sym_339 hM hN)
  obtain ⟨η, hη, -, hj⟩ := hb'.complex_norm_eq_lem_44 hP
  have hu : γ.phase (auxDef_9866 b') * η ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, γ.aux_sym_9126, hη, one_mul]
    exact one_ne_zero
  have row : ∀ Ω', AuxNs628 Ω' →
    matrixComplexDef_110 Ω' (auxDef_9866 b) = (γ.phase (auxDef_9866 b') * η)⁻¹ * γ.auxDef_10582 Ω'
    (auxDef_9866 b') none := fun Ω' h' => by
    rw [AuxNs4456.auxDef_10582, hj _ h', (hP g _ h' _).1, ← mul_assoc (γ.phase _), inv_mul_cancel_left₀ hu]
  have key := ((hc' b').const_mul (γ.phase (auxDef_9866 b') * η)⁻¹).congr_of_eventuallyEq
    (f₁ := fun t : ℂ => matrixComplexDef_110 (Ω + t • Z) (auxDef_9866 b)) (by
      filter_upwards [aux_sym_3679] with t ht
      exact row _ ht)
  convert key using 1
  rw [row Ω (h.aux_sym_5808 Ω h_step_54887), zero_smul, add_zero]
  ring

end AuxNs4304

end

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix

open AuxNs2315 Filter Topology

variable {g N M R : ℕ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}

theorem AuxNs5445.aux_lem_32612 (hP : matrixComplexDef_175) (hA : matrixComplexDef_11) (hC : matrixComplexDef_169)
    (hB : auxDef_6611)
    (hE : auxDef_10608) (h : AuxNs5445 N R F) (hR : R ≠ 0) (hM : M ≠ 0) (h₄ : 4 ∣ N) (hN : N ∣ M) :
    numberFieldDef_87 g N M (auxDef_629 (auxDef_3319 g M R)) := by
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans (h₄.trans hN))
  refine of_number_field_matrix_lem_2 hP hC hM (h₄.trans hN) fun L _ _ i Ω l χ u w α β h_step_54887 hχ hα hu hw =>
    ?_
  have ha : AuxNs56 M (aux_decl_185 M l) 0 := aux_iff_lem_286.2 ⟨l, rfl⟩
  obtain ⟨S, _, δ, card, mod, all⟩ := aux_lem_1074 hP hM h₂ hN ha χ
  have red : ∀ Ω, AuxNs628 Ω → ∃ s ξ, aux_decl_145 M ξ ∈ F ∧ ∃ c : ℂ, c ≠ 0 ∧
      aux_sym_104 N M (aux_decl_185 M l) χ (matrixComplexOptionDef_12 Ω) = c • aux_sym_104 N M (aux_decl_185 M l) χ
        ((δ s).auxDef_10582 (aux_decl_145 M ξ)) := fun Ω h_step_54887 => by
    obtain ⟨Ω', hF, st⟩ := h.reduce Ω h_step_54887
    obtain ⟨γ, h₁, h₃⟩ := hA g Ω Ω' h_step_54887 st
    obtain ⟨s, hs⟩ := all γ h₁
    obtain ⟨ξ, rfl⟩ := eq_of_matrix_complex_lem_190 hM (h.aux_sym_5808 _ hF).1
    exact ⟨s, ξ, hF, hs _ (h.aux_sym_5808 _ hF) ▸ h₃.complex_ne_zero_lem_18 hP h_step_54887 (h.aux_sym_5808 _ hF)⟩
  have back : ∀ s Ω', AuxNs628 Ω' → ∃ Ω, AuxNs628 Ω ∧ ∃ c : ℂ, c ≠ 0 ∧
      aux_sym_104 N M (aux_decl_185 M l) χ ((δ s).auxDef_10582 Ω') = c • aux_sym_104 N M (aux_decl_185 M l) χ (matrixComplexOptionDef_12 Ω) :=
        fun s Ω' h' => by
    obtain ⟨Ω, h₁, h₃⟩ := (mod s).2 Ω' h'
    obtain ⟨c, hc, e⟩ := h₃.complex_ne_zero_lem_18 (N := N) (a := aux_decl_185 M l) (χ := χ) hP h₁ h'
    exact ⟨Ω, h₁, c⁻¹, inv_ne_zero hc, by rw [e, inv_smul_smul₀ hc]⟩
  let X : System (Sym2 (Fin g)) (optionDef_55 g N M) S (auxDef_3319 g M R) :=
    { domain := {ξ | AuxNs628 (aux_decl_145 M ξ)}
      reduced := {ξ | aux_decl_145 M ξ ∈ F}
      value := fun s ξ => aux_sym_104 N M (aux_decl_185 M l) χ ((δ s).auxDef_10582 (aux_decl_145 M ξ))
      pos := by unfold auxDef_3319; positivity
      aux_sym_5335 := by
        rw [Sym2.card, Fintype.card_fin]
        exact (Nat.choose_le_pow _ _).trans (Nat.le_add_left _ _)
      aux_sym_3852 := card.trans (by unfold auxDef_3319; omega)
      isOpen := complex_lem_76
      isPreconnected := complex_lem_195
      fld_1919 := fun ξ hξ => h.aux_sym_5808 _ hξ
      aux_sym_3319 := fun ξ hξ t ht => of_complex_lem_55 hξ ht
      aux_sym_1989 := fun s i => (aux_lem_23808 hP hE hM h₂ hN ha i).mono (by
        unfold auxDef_3319; omega)
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨Ω', h₃, h₅⟩ := (mod s').1 Ω h₁
        obtain ⟨d, hd, e'⟩ := h₅.complex_ne_zero_lem_18 (N := N) (a := aux_decl_185 M l) (χ := χ) hP h₁ h₃
        obtain ⟨aux_sym_444, rfl⟩ := eq_of_matrix_complex_lem_190 hM h₃.1
        exact ⟨aux_sym_444, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, c, hc, e⟩ := back s _ hξ
        obtain ⟨s', aux_sym_444, h₃, d, hd, e'⟩ := red Ω h₁
        exact ⟨s', aux_sym_444, h₃, c * d, mul_ne_zero hc hd, by rw [e, e', smul_smul]⟩
      lower := fun ξ hξ t ht => by
        have k := (h.fld_801 _ hξ).shift hR (B := auxDef_3319 g M R) (by
          unfold auxDef_3319; omega) ht
        refine ⟨k.aux_sym_178 (by positivity), fun s => (norm_le_lem_254 hB hM hR k).trans ?_⟩
        refine (le_mul_of_one_le_right (Nat.cast_nonneg _)
          (h.norm_le_lem_150 (a := aux_decl_185 M l) (χ := χ) (γ := δ s) hP hM h₂ hN hξ)).trans ?_
        rw [← mul_assoc, mul_comm (aux_sym_4085 g M R : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        exact_mod_cast show 2 ^ auxDef_8194 g * aux_sym_4085 g M R ≤ auxDef_3319 g M R by
          unfold auxDef_3319; omega }
  have hNM := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN
  have hb : M ^ (2 * g * (g + 2)) ≤ auxDef_3319 g M R := by unfold auxDef_3319; omega
  obtain ⟨s, ξ, hξ, e⟩ := red Ω h_step_54887
  refine aux_lem_2919 _ _ _ _ _ _ X (.inr ∘ .inr) (.inr ∘ .inl) (le_trans ?_ hb) (le_trans ?_ hb)
    (fun s ξ hξ c v hd => ?_) (fun b s ε hε => ?_) L i u w _ ⟨s, ξ, h.aux_sym_5808 _ hξ, e⟩ α β hα hu hw
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
    calc (N ^ g * N ^ g) ^ (g + 1) * (M ^ g * M ^ g) ≤
          (M ^ g * M ^ g) ^ (g + 1) * (M ^ g * M ^ g) := by
            gcongr
      _ = _ := by ring
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hM) (by nlinarith)
  · have line : DifferentiableAt ℂ (fun t : ℂ => ξ + t • v) 0 := by fun_prop
    have aux_sym_3679 : ∀ᶠ t : ℂ in 𝓝 0, AuxNs628 (aux_decl_145 M (ξ + t • v)) :=
      line.continuousAt.eventually (complex_lem_76.mem_nhds (by simpa using h.aux_sym_5808 _ hξ))
    refine aux_eq_zero_lem_1204 hM (h.eq_zero_of_complex_deriv_lem_16 (a := aux_decl_185 M l) (χ := χ)
      (γ := δ s) (c := c)
      hP hM h₂ hN hξ (of_complex_lem_542 v)
      (by simpa only [eq_of_complex_lem_1064] using aux_sym_3679) (fun b => ?_)
      (h.aux_ne_zero_lem_1167 hP hA hC hM h₂ hN (h.aux_sym_5808 _ hξ)) fun j => by
        simp only [← eq_of_complex_lem_1064]; exact hd j)
    have aux_sym_5420 := (hE g M b none).choose_spec.1.complex_lem_5 complex_lem_76 _ aux_sym_3679.self_of_nhds
    refine (aux_sym_5420.differentiableAt.comp 0 line).congr_of_eventuallyEq (aux_sym_3679.mono fun t ht => ?_)
    simp only [← eq_of_complex_lem_1064, Function.comp_apply, Option.elim, one_mul, (hP g _ ht _).1]
  · obtain ⟨r, hr⟩ := h.aux_le_lem_5584 (a := aux_decl_185 M l) (γ := δ s) hP hB hR hM h₂ hN hχ hε
    obtain ⟨K, k₁, k₂, k₃⟩ := h.compact r
    exact ⟨_, complex_compact_mem_of_matrix_lem hM k₁, fun ξ hξ => k₂ _ hξ,
      fun ξ hξ => h.aux_ne_zero_lem_1167 hP hA hC hM h₂ hN (k₂ _ hξ), fun ξ hξ k => k₃ _ hξ (hr _ hξ b k)⟩

theorem aux_lem_11325 : computableDef_57 := by
  obtain ⟨N, R, h₁, h₂, h⟩ := aux_decl_260
  refine ⟨N, fun g M => auxDef_629 (auxDef_3319 g M (R g)), h₁, computable_lem_870.comp
    (computable_lem_487 Computable.fst Computable.snd (h₂.comp Computable.fst)), fun g => ?_⟩
  obtain ⟨h₃, h₄, h₅, F, hF⟩ := h g
  exact ⟨h₃, h₄, hF.aux_lem_25421 aux_lem_27458 aux_lem_17252 h₃, fun M hM hN =>
    hF.aux_lem_32612 aux_lem_27458 aux_lem_17252 aux_lem_12432 aux_lem_14184 aux_lem_2177 h₅ hM
      ((show 4 ∣ 8 by norm_num).trans h₄) hN⟩

end AuxNs4304

end
