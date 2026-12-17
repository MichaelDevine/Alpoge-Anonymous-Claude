import Proofs.Polynomial.PolyMatrixDet8

namespace AuxNs4304.AuxNs237

section
open AuxNs2092.K Matrix Module Height

theorem aux_sym_1165 : ∀ (g h k M n : ℕ) (L : Type) [Field L] [NumberField L]
    (z : AuxNs4635 g M L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k + M ≤ n → k ≠ 0 → M ≠ 0 → finrank ℚ L ≤ n → aux_sym_4990 W →
      AuxNs3430 n W → AuxNs5164 z.Ω W k → logHeight z.y ≤ aux_sym_8016 n := by
  unfold aux_sym_8016
  rintro g h k M n L _ _ z W hn k₀ hM hL hW ⟨L', _, i', w, κ, e, -, hw⟩ s
  obtain ⟨r, hr, c, c₀, hc⟩ := s.complex_lem_56 k₀ hM z.aux_sym_5808 hW
  obtain ⟨μ, μ₀, hμ⟩ := z.aux_sym_8965
  have M₀ : 2 * M * k * k ≠ 0 := by positivity
  have two : 2 ∣ 2 * M * k * k := ⟨M * k * k, by ring⟩
  have ne : κ • (i' ∘ w) ≠ 0 := fun q => ne_zero_of_matrix_complex_lem_14 hW (M := 8) (by decide) (by decide) (funext fun b => by
    rw [sum_eq_lem_25 hW, e, q, Pi.zero_apply, mul_zero])
  have aux_sym_6518 := left_ne_zero_of_smul ne
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  have key := finrank_card_le_of_ring_hom_lem_2 (δ := aux_sym_6119 (Fin h) 2) (ε := aux_sym_6119 (Fin g) (2 * k)) z.i i' (y := z.y) (w := w)
    (fun q => ne (by ext; simp [q])) (θ := κ⁻¹ • aux_sym_1156 (2 * M * k * k) W)
    (smul_ne_zero (inv_ne_zero aux_sym_6518) (ne_zero_of_matrix_complex_lem_14 hW (even_iff_two_dvd.2 two) M₀)) (m := 2 ^ h) (n := r)
    (by positivity) (c := κ⁻¹ ^ r * (c * μ)) (by positivity) (fun b => by
      obtain ⟨u, s, t, hu, q⟩ := complex_sum_eq_lem_29 hW M₀ two b
      refine ⟨u, s, t, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, e, Function.comp_apply] at q ⊢
      rw [mul_pow, mul_left_comm, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by field_simp) fun b => by
      obtain ⟨u, s, hu, q⟩ := hc b
      refine ⟨u, s, hu, ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul, hμ, Function.comp_apply, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin] at q ⊢
      rw [mul_assoc, mul_assoc, q, Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => mul_left_comm ..
  have low : logHeight w / finrank ℚ L' ≤ n :=
    (div_le_self (logHeight_nonneg w) (Nat.one_le_cast.2 finrank_pos)).trans
      ((Real.log_le_self (mulHeight_pos w).le).trans hw)
  have card (a m b : ℕ) (ha : a ≤ n) (hm : m ≤ b) (hb : 0 < b) : Fintype.card (aux_sym_6119 (Fin a) m) ≤ b ^ n * b ^ n := by
    have := (Nat.pow_le_pow_left hm a).trans (Nat.pow_le_pow_right hb ha)
    simpa using Nat.mul_le_mul this this
  have := logHeight_nonneg w
  rw [div_le_iff₀' (Nat.cast_pos.2 finrank_pos)] at key
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul n, Nat.cast_add]
  refine key.trans ?_
  gcongr
  exacts [card _ _ _ (by omega) (by omega) (by omega), by omega, card _ _ _ (by omega) le_rfl two_pos]

theorem aux_sym_10552 : ∀ (g h k n : ℕ) (L : SchemeGaloisNs.AuxStruct297) [NumberField L]
    (z : AuxNs4635 g 8 L) (W : Matrix (Fin h) (Fin h) ℂ), g + h + k ≤ n → k ≠ 0 → finrank ℚ L ≤ n → aux_sym_4990 W →
    AuxNs3430 n W → AuxNs5164 z.Ω W k → AuxNs3430 (auxDef_1604 n) z.Ω := by
  have bound := aux_sym_1165
  unfold auxDef_1604
  generalize aux_sym_8016 = H at bound ⊢
  rintro g h k n L _ z W hn k₀ hL hW ⟨L', _, i', w, κ, e, d, hw⟩ s
  exact z.of_number_field_finrank_lem_5 (by decide) dvd_rfl (hL.trans le_add_self) ((bound g h k 8 (n + 8) L z W (by omega) k₀ (by decide)
    (hL.trans le_self_add) hW ⟨L', ‹_›, i', w, κ, e, d.trans le_self_add, hw.trans (Nat.cast_le.2 le_self_add)⟩
      s).trans (Nat.cast_le.2 le_self_add))

end

variable {β n S : ℕ}

open Matrix in
def AuxNs1695 (β n S : ℕ) : Prop := numberFieldFinrankRingHomDef β n fun {g} Λ => ∃ (Ω : Matrix (Fin (8 * g)) _ ℂ) (j : _),
  AuxNs6634 Λ Ω ∧ AuxNs3430 S Ω ∧ AuxNs5872 (matrixComplexDef_84 Ω) j ∧ AuxNs4926 j (-J _ ℤ) S

section
open Matrix NumberField Module AuxNs5712 AuxNs1944 aux_sym_4240 aux_sym_4240.aux_sym_7528 aux_sym_9917

theorem aux_sym_10555 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : auxDef_7746 M C) (level : ∀ g, auxDef_8533 g ∣ M g) {E : ℕ}
    (p : sumDef_214 M C β ≤ E) : AuxNs1695 β n (auxDef_5756 β n E) := by
  have s {f : ℕ → ℕ} {i k : ℕ} (o : i ≤ k) : f i ≤ ∑ i ∈ .range (k + 1), f i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range_succ_iff.2 o)
  have hm := fun g (o : g ≤ 32 * β) => s (f := M) o
  simp only [sumDef_214, auxDef_5756] at p ⊢
  generalize ∑ g ∈ .range (32 * β + 1), M g = m at hm p
  generalize hD : auxDef_743 (auxDef_5965 β + m) = D at p
  have q := fun g (o : g ≤ 32 * β) => ((s o).trans le_add_self).trans p
  have hc := fun g o d (o' : d ≤ D) => ((s o').trans le_add_self).trans (q g o)
  have he := fun g o => le_self_add.trans (q g o)
  have hE : D ≤ E := le_self_add.trans p
  have τ : auxDef_5311 D ≤ auxDef_5311 E := by
    have : D ^ D ≤ E ^ E := E.eq_zero_or_pos.elim (fun o => by rw [o, show D = 0 by omega])
      fun o => (Nat.pow_le_pow_left hE _).trans (Nat.pow_le_pow_right o hE)
    unfold auxDef_5311
    generalize D ^ D = u, E ^ E = v at this ⊢
    gcongr
  generalize y : auxDef_5311 E * _ = Y
  clear p
  intro K _ A σ U t u hb hA hK good x
  have g₁ : 8 * SchemeGaloisNs.dim A ≤ 32 * β := by omega
  have g₄ : 8 * SchemeGaloisNs.dim A * 4 ≤ 32 * β := by omega
  obtain ⟨Ω, factor, own, k⟩ := number_field_matrix_ne_zero_lem_6 β n K A σ U t u hb hA hK good x
  obtain ⟨j, aux_sym_5201, pr⟩ := exists_of_matrix_complex_lem_16 factor.1
  refine ⟨Ω, j, factor, ?_, aux_sym_5201, ?_⟩
  · obtain ⟨M₀, h_step_21241, θ⟩ := h (8 * SchemeGaloisNs.dim A)
    obtain ⟨L, _, z, rfl, deg, aux_sym_8326⟩ := own _ (auxDef_5965 β + m) M₀ h_step_21241
      (le_add_right (le_add_left (by omega))) (le_add_left (hm _ g₁))
    rw [hD] at deg aux_sym_8326
    have le : n ≤ auxDef_12525 β n := le_add_right le_add_self
    exact (z.of_number_field_finrank_lem_5 M₀ h_step_21241 (le_add_left (deg.trans hE)) (θ.aux_lem_1237 z (hc _ g₁ _ deg)
      (aux_sym_8326.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))).mono le_add_self
  obtain ⟨M₀, h_step_21241, θ⟩ := h (8 * SchemeGaloisNs.dim A * 4)
  obtain ⟨Λ, p, T, hT⟩ := k _ (number_field_matrix_iff_lem (b := auxDef_5965 β + m) M₀ h_step_21241 le_self_add
    (le_add_left (hm _ g₄)))
  refine (aux_decl_143 _ j _ _ (le_add_left (by rw [Fintype.card_sum, Fintype.card_fin]; omega)) pr
    (aux_sym_5201.aux_decl_196.of_number_field_finrank_lem_2 (H := 3 ^ (E * (1 + Y) + E)) M₀ h_step_21241 (level _) (le_add_right ?_)
      fun V ⟨hV, N, hN, aux_sym_5846⟩ => ?_)).mono le_self_add
  · rw [listSumDef_2, ← sumDef_48]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (he _ g₄))
  obtain ⟨L, _, z, rfl, deg, aux_sym_8326⟩ := p V ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hV fun z => by
      rw [aux_sym_5846, ← complex_iff_of_matrix_lem_3, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  rw [hD] at deg aux_sym_8326
  exact ⟨L, ‹_›, z, rfl, (le_add_left (deg.trans hE)).trans (Nat.lt_pow_self (by decide)).le,
    aux_le_lem_8027 (θ.aux_lem_1237 z (hc _ g₄ _ deg)
      (aux_sym_8326.trans (Nat.cast_le.2 (by rw [← y]; gcongr))))⟩

theorem AuxNs1695.aux_sym_4143 (s : AuxNs1695 β n S) (k : ℕ) :
    numberFieldFinrankRingHomDef β n fun Λ => ∀ Ω, AuxNs769 Λ Ω k.factorial → AuxNs3430 (auxDef_3945 β S k) Ω := by
  obtain ⟨f, q⟩ := And.intro aux_sym_3458 aux_sym_10552
  unfold auxDef_3945
  generalize auxDef_8602 = F, auxDef_1604 = Q at f q ⊢
  intro K _ A σ U t u hb hA hK good x Ω ⟨h_step_54887, N, hN, ker, exp⟩
  obtain ⟨W, j, factor, low, aux_sym_5201, span⟩ := s K A σ U t u hb hA hK good x
  have inside := f _ _ (S + 16 * β + k) _ W j Ω (by omega) factor aux_sym_5201 (span.mono (by omega))
    ⟨h_step_54887, N, hN, ker, fun v aux_sym_6589 => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S + 16 * β))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v aux_sym_6589) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := aux_lem_15662 K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := aux_lem_8347 (A := aux_sym_3836 A) (g := SchemeGaloisNs.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_54887 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := number_field_finrank_le_of_matrix_lem_2 (n := β + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.aux_decl_215 k₀ r)
    (by omega) k₀ le_add_self fun _ => B.aux_sym_4565 k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end

section
open Matrix SchemeGaloisNs
open private AuxNs186.aux_decl_978 AuxNs6634.aux_decl_978 AuxNs5040.exists_of_matrix_complex_lem from Proofs.Matrix.MatrixDetTraceEq2

theorem AuxNs1695.aux_exists_lem_239 (s : AuxNs1695 β n S) {t : ℕ} (ht : S + 16 * β ≤ t) : numberFieldFinrankRingHomDef_20 β n fun F =>
    AuxNs1000 F.complex (auxDef_3089 t).factorial ∧
      ∃ E, AuxNs1974 F.complex E (auxDef_3089 t).factorial := by
  unfold auxDef_3089
  intro K _ A e g F hb hd hK good
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, aux_sym_5201, span⟩ := s K A _ _ _ _ hb hd hK good F.exp_fld_19
  obtain ⟨j', aux_sym_745, pr⟩ := exists_of_matrix_complex_lem_16 fac.1
  obtain rfl : j = j' := aux_sym_5201.aux_lem_114 (aux_sym_5201.1.trans aux_sym_745.1.symm)
  have card : Fintype.card (Fin (8 * SchemeGaloisNs.dim A) ⊕ Fin (8 * SchemeGaloisNs.dim A)) ≤ t := by
    rw [Fintype.card_sum, Fintype.card_fin]
    omega
  replace span : AuxNs4926 j (-J _ ℤ) t := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (by omega)))) h.2⟩
  exact ⟨(AuxNs6634.aux_decl_978 fac F.fld_501 F.kernel aux_sym_5201 (AuxNs186.aux_decl_978 pr card span)).aux_sym_339
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (AuxNs5040.exists_of_matrix_complex_lem
      (fac.of_matrix_complex_lem_43 aux_sym_5201 (Nat.factorial_ne_zero _) (aux_decl_115 _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.fld_501 F.kernel).imp
      fun E h => h.aux_sym_339 (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem AuxNs1695.aux_sym_7840 (s : AuxNs1695 β n S) : numberFieldFinrankRingHomDef_20 β n fun F => ∀ χ, AuxNs947 χ →
    ∃ P, AuxNs1974 F.complex P (auxDef_9525 β S).factorial ∧ ∀ s, AuxNs3118 (F.law s) (χ s) P P := by
  intro K _ A e g F hb hg hK good χ hχ
  obtain ⟨hd, E, hE⟩ := s.aux_exists_lem_239 le_rfl K A e g F hb hg hK good
  unfold auxDef_9525
  generalize auxDef_3089 _ = H at hd hE ⊢
  have hdvd : H.factorial ∣ (H + 2 * β).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact matrix_card_le_lem_4 _ _ F.complex F.law χ E _ (by simp; omega) (hd.aux_sym_339 hdvd) (hE.aux_sym_339 hdvd)
    (aux_lem_27006 K A e g F χ hχ E _ hE) fun s a ha => (aux_lem_28313 K A A e g F F a ha).1 s

end

open AuxNs5712 AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module aux_sym_4240 aux_sym_4240.aux_sym_7528 NumberField Height

theorem AuxNs1695.aux_sym_6539 (s : AuxNs1695 β n S) (t : ℕ) : numberFieldFinrankRingHomDef_20 β n fun {_ _ _ g} F =>
    ∀ k M (X : aux_sym_280 g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.AuxNs151 X → ∃ c ω : ℂ, c ≠ 0 ∧
      X.AuxNs55 M (auxDef_5032 β n S t) ω ∧ ∀ b, X.AuxNs5471 M (auxDef_5032 β n S t) (c • X.aux_decl_183 b) ∧
        ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (c * X.aux_decl_183 b x) = c * X.aux_decl_183 b x := by
  obtain ⟨h, q⟩ := And.intro (s.aux_sym_4143 t) aux_sym_1165
  simp only [auxDef_5032]
  generalize auxDef_3945 β S t = H, aux_sym_8016 = Q at h q ⊢
  generalize hD : (((16 * t) ^ 2) ^ (2 * β)).factorial * β + (16 * t) ^ 2 = D
  generalize b : D + _ + _ + (H + _) = B
  clear s
  intro K _ A e g F hb hg hK good k M X M₀ aux_sym_5046 d c
  obtain ⟨L', _, aux_sym_10888, h_step_7047, fix⟩ := F.aux_eq_zero_lem_2061 c (N := (16 * M) ^ 2) (D := D) (by positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans aux_sym_5046
  have h_step_21241 : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have aux_sym_745 (m : AuxNs257 (SchemeGaloisNs.dim A) → ℤ) :
      aux_sym_5201 X.Ω (aux_sym_5846 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, AuxNs2092.K.aux_sym_5201]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : AuxNs257 (SchemeGaloisNs.dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (aux_sym_745 (Sum.elim l.1 l.2))⟩
  have exp (m : AuxNs257 (SchemeGaloisNs.dim A) → ℤ) : k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← aux_sym_745, ← map, ← map_nsmul, X.exponent]
  have low := h K A _ _ _ _ hb hg hK good F.exp_fld_19 X.Ω ⟨X.aux_sym_5808, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨_, out, size⟩ := aux_lem_15662 K n
  obtain ⟨e', ε, _, _, Y, ρ, aux_sym_8675, eq', -, r⟩ := aux_lem_8347 (A := aux_sym_3836 A) (g := SchemeGaloisNs.dim A) (u := F.exp) rfl
    ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩ X.aux_sym_5808 hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, aux_sym_8326⟩ := number_field_finrank_le_of_matrix_lem_2 (n := β + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left aux_sym_5046) h_step_21241 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (aux_sym_8675.aux_decl_215 X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => aux_sym_8675.aux_sym_4565 X.ne_zero r
  replace aux_sym_8326 := le_of_log_lem_11 hK size aux_sym_8326
  replace eq := eq.trans eq'
  have aux_sym_5355 := eq' ▸ Y.aux_sym_5355
  generalize 3 ^ (auxDef_5311 D * _) = x₁, 3 ^ (auxDef_5311 _ * _) = x₂, auxDef_743 _ = x₃ at b deg aux_sym_8326 h_step_7047
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.aux_sym_5808 (eq ▸ low.mono (by omega)) (of_matrix_complex_lem_60 _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := complex_le_of_number_field_finrank_lem z.i hL (aux_sym_8326.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ := complex_le_of_number_field_finrank_lem (B := B) (e.comp (algebraMap L' aux_sym_4014)) (aux_sym_10888.trans (by omega))
    (h_step_7047.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := complex_le_lem_18 o₁ o₂
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (ne_zero_of_matrix_complex_lem_14 X.aux_sym_5808 (even_iff_two_dvd.2 (.trans (by decide) h_step_21241)) M₀)
  have val := fun a x => X.le_of_number_field_lem_109 M₀ d z eq b₀ a (x := x)
  refine ⟨(aux_sym_1156 M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀, ⟨(l₁.add ((aux_lem_14188 s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩, fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.aux_lem_7124 M₀ d aux_sym_5355 n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end AuxNs4304.AuxNs237
