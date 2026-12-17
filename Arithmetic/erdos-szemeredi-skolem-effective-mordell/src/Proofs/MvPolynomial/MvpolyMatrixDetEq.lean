import Proofs.General.AuxLemmas385
import Proofs.MvPolynomial.MvpolySubringComplexDefs
import Proofs.Matrix.MatrixDetSubringMem
import Proofs.General.AuxModule43

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 aux_sym_5167.aux_sym_6953.AuxNs6654 AuxNs2315

open private card_le_lem_189 norm_eq_lem_23 norm_eq_of_matrix_complex_lem_3 norm_eq_lem_81 deriv_of_complex_lem_8 from Proofs.Polynomial.PolyMatrixDet4

variable {g M : ℕ}

private theorem eq_of_subring_complex_lem_2 (hL : aux_sym_5756 g ≤ M) (h₄ : 4 ∣ M) {O : Subring ℂ}
    (hO : ∀ z : ℂ, z ^ (4 * M ^ 2) = 1 → z ∈ O) (f : Option (Fin g) → aux_sym_6119 (Fin g) M) {P₀ : matrixComplexDef_67 g} (h₀ : aux_sym_4990 P₀.1) :
    ∃ (S : Type) (_ : Fintype S) (X : AuxNs4684 (Sym2 (Fin g) ⊕ Fin g) (aux_sym_6119 (Fin g) M) (aux_sym_6119 (Fin g) M) (aux_sym_6119 (Fin g) 2) S
      8 (4 * (g + 1))), X.AuxNs302 (aux_decl_772 g M) ∧ X.Over O ∧ ∃ s : S, ∀ P : matrixComplexDef_67 g, aux_sym_4990 P.1 → ∃ ξ ∈ X.domain,
        X.base s ξ = matrixComplexDef_138 M P.1 ∧ X.fibre s ξ = aux_sym_3667 M P.1 P.2 ∧
          X.form s ξ = (M ^ (8 * (g + 1)) : ℕ) * detComplexOptionDef M f P ^ 4 := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  obtain ⟨fin, card⟩ := card_le_lem_189 (g := g) hM AuxNs3304.AuxNs90
  let := Fintype.ofFinite {s : AuxNs3304 g M // s.AuxNs90}
  obtain ⟨χ, hχ, ne⟩ := aux_ne_zero_lem_614 aux_lem_27458 aux_lem_12432 hM h₄ h₀
  obtain ⟨o, o₁, o₂⟩ := AuxNs3304.aux_lem_9833 (g := g) (M := M)
  obtain ⟨aux_sym_7579, hR⟩ := aux_ne_zero_lem_501 g
  have hC := norm_le_lem_316 g hM (mul_ne_zero two_ne_zero aux_sym_7579)
  generalize hn : M ^ (8 * (g + 1)) = n
  let W (s : AuxNs3304 g M) (P : matrixComplexDef_67 g) : ℂ :=
    (of fun i t : Option (Fin g) => s.aux_sym_6674 P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (aux_sym_6119 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : M ^ (2 * g) ≤ M ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ s : AuxNs3304 g M, AuxNs5558 {ξ | aux_sym_4990 (complexDef_338 M ξ).1} (aux_decl_772 g M) fun ξ =>
      auxDef_10911 (finsuppDef_9 g M) ξ ^ (4 * (g + 1)) * (n * W s (complexDef_338 M ξ) ^ 4) := fun s => by
    have k := s.det_finset_lem hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin, hn] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (M ^ 2 + M + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) ≤ _ by
      unfold aux_decl_772; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : AuxNs3304 g M) ξ, AuxNs4463 M (2 * auxDef_10090 g) (complexDef_338 M ξ) →
      (∀ r t, ‖s.aux_sym_6674 (complexDef_338 M ξ) r t‖ ≤ aux_decl_772 g M) ∧
        ‖n * W s (complexDef_338 M ξ) ^ 4‖ ≤ aux_decl_772 g M := fun s ξ hξ => by
    have k := fun r t => (norm_eq_lem_23 hM s _ r t).trans_le (hC _ (AuxNs4463.aux_sym_178 (mul_ne_zero two_ne_zero aux_sym_7579) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * auxDef_10090 g)) * 4 ^ g) ^ (g + 1)) ^ 4 ≤ aux_decl_772 g M := by
      rw [← hn]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * auxDef_10090 g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _ (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _ (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : AuxNs3304 g M} {P Q Z}, s.aux_sym_9908 P Q → t.aux_sym_9908 P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.aux_sym_6674 Q (.inl a) (.inl (.inl false))) = c • (fun a => t.aux_sym_6674 Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.aux_sym_6674 Q (.inr b) (.inl (.inl true))) = d • (fun b => t.aux_sym_6674 Z (.inr b) (.inl (.inl true))) ∧
      n * W s Q ^ 4 = c ^ 8 * d ^ (4 * (g + 1)) * (n * W t Z ^ 4) := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_, ?_⟩
    · have e : c * _ = c' * _ := (h₁.aux_sym_42 (.inl a) false).symm.trans (h₃.aux_sym_42 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.aux_sym_42 (.inr b) true).symm.trans (h₃.aux_sym_42 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← h₃.aux_sym_124 f, h₁.aux_sym_124 f,
        mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : AuxNs4684 (Sym2 (Fin g) ⊕ Fin g) (aux_sym_6119 (Fin g) M) (aux_sym_6119 (Fin g) M) (aux_sym_6119 (Fin g) 2)
      {s : AuxNs3304 g M // s.AuxNs90} 8 (4 * (g + 1)) :=
    { domain := {ξ | aux_sym_4990 (complexDef_338 M ξ).1}
      reduced := {ξ | AuxNs5380 M (complexDef_338 M ξ)}
      base := fun s ξ a => s.1.aux_sym_6674 (complexDef_338 M ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.aux_sym_6674 (complexDef_338 M ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ => n * W s.1 (complexDef_338 M ξ) ^ 4
      denominator := finsuppDef_9 g M
      aux_sym_554 := χ
      isOpen := complex_lem_139
      isPreconnected := complex_lem_44
      fld_1919 := fun ξ hξ => (AuxNs5380.reduced hξ).aux_sym_5808
      aux_sym_3319 := fun ξ hξ t ht => of_complex_lem_820 hξ ht
      fld_326 := fun s a => ⟨_, by simpa using s.1.aux_lem_1776 hM (.inl a) false⟩
      fld_516 := fun s b => ⟨_, by simpa using s.1.aux_lem_1776 hM (.inr b) true⟩
      aux_sym_4736 := fun s => ⟨_, ex s.1⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨Q, k₁, k₃⟩ := s'.2.1 P h₁
        obtain ⟨aux_sym_444, rfl⟩ := aux_eq_lem_8370 hM k₁.1
        exact ⟨aux_sym_444, k₁, both h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨P, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨t, Q, k₁, k₂, k₃⟩ := aux_lem_27341 hM h₂ h₁
        obtain ⟨aux_sym_444, rfl⟩ := aux_eq_lem_8370 hM k₂.reduced.symm
        exact ⟨⟨t, k₁⟩, aux_sym_444, k₂, both h₃ k₃⟩
      upper := ⟨M ^ 2 * (4 * g + 8) * auxDef_10090 g, aux_decl_772 g M,
        {ξ | AuxNs4463 M (2 * auxDef_10090 g) (complexDef_338 M ξ)}, fun ξ hξ => (hR M hM _ hξ).aux_decl_394 aux_sym_7579,
        fun ξ hξ => AuxNs4463.aux_sym_178 (mul_ne_zero two_ne_zero aux_sym_7579) hξ, fun ξ hξ B hB t ht => (hR M hM _ hξ).shift aux_sym_7579 hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (AuxNs5380.reduced hξ).norm_le_lem_257 hL
        obtain ⟨b, hb⟩ := AuxNs5380.norm_le_lem_257 hξ hL
        obtain ⟨a, rfl⟩ := s.1.fld_289 a
        obtain ⟨b, rfl⟩ := s.1.fld_493 b
        exact ⟨⟨a, ha.trans_eq (norm_eq_lem_81 hM _ (AuxNs5380.reduced hξ).aux_sym_5808 a).symm⟩, b,
          hb.trans_eq (norm_eq_lem_23 hM s.1 (complexDef_338 M ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun δ hδ => by
        obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
        have t0 : 0 < t := by rw [ht]; positivity
        obtain ⟨K, k₁, k₂, k₃⟩ := compact_le_lem_7 (g := g) hM
          (12 ^ (2 * (g + 1).factorial * g) / δ / t)
        refine ⟨_, compact_mem_lem hM k₁, fun ξ hξ => k₂ _ hξ, fun s ξ hξ h => k₃ _ hξ ?_⟩
        obtain ⟨c, hc⟩ := s.1.aux_sym_6206 χ hχ (aux_decl_185 4 (1, 0)) ⟨_, sub_zero _⟩
        have e := (h c).trans ((norm_eq_lem_81 hM _ (AuxNs5380.reduced hξ).aux_sym_5808 _).trans_le
          ((AuxNs5380.reduced hξ).norm_exp_le_lem_12 hc))
        rw [← ht, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ hδ] at e
        rw [le_div_iff₀' t0]
        linarith [Real.add_one_le_exp (t * matrixComplexSumDef_3 (complexDef_338 M ξ).1)]
      aux_sym_6719 := by
        obtain ⟨ξ, rfl⟩ := aux_eq_lem_8370 hM h₀.1
        refine ⟨⟨o, o₁⟩, ξ, h₀, fun c => ?_⟩
        rw [o₂, ← norm_ne_zero_iff]
        exact (norm_eq_of_matrix_complex_lem_3 hM h₀ _).trans_ne (norm_ne_zero_iff.2 (ne c))
      complex_fld_3 := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * M ^ 2 ≠ 0 := by positivity
        simp only [eq_of_complex_lem_1097] at hc hd
        refine aux_eq_zero_lem_117 hM ((AuxNs5380.reduced hξ).eq_zero_of_complex_deriv_lem_8 hL
          (of_complex_lem_392 v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.fld_289 b
          exact deriv_of_complex_lem_8 h4 (s.1.aux_sym_757 (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.fld_493 b
          exact deriv_of_complex_lem_8 h4 (s.1.aux_sym_757 (.inr a)) (hd a) }
  have two : (g + 2) ^ 2 + 2 * g ≤ aux_decl_772 g M := le_trans (by nlinarith [Nat.zero_le (M ^ 2 + M)])
    (show 4 * ((g + 2) * (M ^ 2 + M + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold aux_decl_772; omega)
  have sized : X.AuxNs302 (aux_decl_772 g M) :=
    { card := ⟨by omega, by unfold aux_decl_772; omega, by unfold aux_decl_772; omega, by
        rw [← Nat.card_eq_fintype_card, aux_decl_772]; omega⟩
      degree := le_trans (b := g * M ^ 2) (by simp [X, finsuppDef_9, Finsupp.degree_eq_sum])
        (by unfold aux_decl_772; omega)
      base := fun s a => by simpa using (s.1.aux_lem_1776 hM (.inl a) false).mono (B := aux_decl_772 g M) (by omega)
      fibre := fun s b => by simpa using (s.1.aux_lem_1776 hM (.inr b) true).mono (B := aux_decl_772 g M) (by omega)
      form := fun s => ex s.1
      upper := fun ξ hξ B hB t ht => by
        have k := (hR M hM _ hξ).shift aux_sym_7579 (le_trans (by unfold aux_decl_772; omega) hB) ht
        exact ⟨AuxNs4463.aux_sym_178 (mul_ne_zero two_ne_zero aux_sym_7579) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  have inside : X.Over O :=
    { base := fun s a => by simpa using s.1.aux_sym_1144 hO (.inl a) false
      fibre := fun s b => by simpa using s.1.aux_sym_1144 hO (.inr b) true
      form := fun s => by
        have k := s.1.det_lem_55 hO (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
        simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
          hn] at k
        exact k }
  refine ⟨_, _, X, sized, inside, ⟨o, o₁⟩, fun P hP => ?_⟩
  obtain ⟨ξ, rfl⟩ := aux_eq_lem_8370 hM hP.1
  refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

private theorem complex_deriv_of_matrix_lem_37 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (b : aux_sym_6119 (Fin g) M) :
    Differentiable ℂ fun z => aux_sym_3667 M Ω z b := by
  obtain ⟨f, f₁, f₂⟩ := h.aux_sym_5811.aux_sym_79 h (aux_sym_283 b)
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  have e : (fun z => aux_sym_3667 M Ω z b) = fun z => complexDef_561 b * f z := by
    funext z
    obtain ⟨a, rfl⟩ := P.surjective z
    have e := congrFun (aux_eq_lem_3299 (P := (Ω, aux_sym_5201 Ω a)) h b) (.inl (.inl true))
    simp only [complexDerivDef_40, complexDef_294, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, matrixComplexSumDef_10,
      aux_sym_5662, one_mul] at e
    have e' := (sum_lem_80 h.1 (aux_sym_283 b) a).symm.trans (f₂ a)
    rw [ofReal_one, one_mul] at e'
    rw [hP, e, mul_left_cancel₀ (ne_zero_of_complex_lem_37 _) e']
  rw [e]
  exact f₁.const_mul _

private theorem complex_of_matrix_option_lem {τ : Matrix (Fin g) (Fin g) ℂ} (h : AuxNs1421 τ) (z : Fin g → ℂ)
    (f : Option (Fin g) → aux_sym_10374 g M) :
    detComplexOptionDef M f (τ, z) = matrixDetComplexDef_71 M τ z f / (2 * Real.pi * Complex.I) ^ g := by
  have e := det_mul_row (fun t : Option (Fin g) => t.elim (1 : ℂ) fun _ => (2 * Real.pi * Complex.I)⁻¹)
    (of fun s t : Option (Fin g) => t.elim (aux_sym_3667 M τ z (f s)) fun j =>
      fderiv ℂ (fun w => aux_sym_3667 M τ w (f s)) z (Pi.single j 1))
  rw [Fintype.prod_option] at e
  simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [div_eq_inv_mul, ← inv_pow, matrixDetComplexDef_71, ← e, detComplexOptionDef]
  congr 1
  ext s t
  cases t with
  | none => simp [complexDerivDef_40, complexDef_294]
  | some j =>
    have d := ((complex_deriv_of_matrix_lem_37 h (f s)) z).hasFDerivAt.hasLineDerivAt (Pi.single j 1)
    simp only [HasLineDerivAt, ← Pi.single_smul, smul_eq_mul, mul_one] at d
    simp only [of_apply, Option.elim_some, complexDerivDef_40, complexDef_294, Sum.elim_inr, d.deriv, div_eq_inv_mul]

theorem aux_lem_13147 :
    auxDef_3245 auxDef_7943 auxDef_13800 := by
  intro g
  refine ⟨by unfold auxDef_7943 aux_sym_5756; positivity, fun M hM hd => ⟨Nat.factorial_pos _, fun f => ?_⟩⟩
  have le : 4 * aux_sym_5756 g ≤ M := Nat.le_of_dvd hM hd
  have h4 : 4 * M ^ 2 ≠ 0 := by positivity
  have hζ := Complex.isPrimitiveRoot_exp _ h4
  generalize exp (2 * Real.pi * I / (4 * M ^ 2 : ℕ)) = ζ at hζ
  have key : AuxNs6044 (auxDef_423 g M) (aux_decl_865 (aux_decl_556 g M) * (4 * M ^ 2) * 4 ^ g * 4)
      {d : matrixComplexDef_67 g × ℂˣ × ℂˣ | AuxNs1421 d.1.1}
      (fun d => Sum.elim (fun c => (d.2.1 : ℂ) * matrixComplexDef_138 M d.1.1 c)
        fun c => (d.2.2 : ℂ) * aux_sym_3667 M d.1.1 d.1.2 c)
      fun d => d.2.1 ^ 2 * d.2.2 ^ (g + 1) * detComplexOptionDef M f d.1 := by
    rcases Set.eq_empty_or_nonempty {P : matrixComplexDef_67 g | AuxNs1421 P.1} with e | ⟨P₀, h₀⟩
    · refine ⟨1, 1, one_ne_zero, Nat.succ_le_of_lt ?_, by simp, by simp,
        fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
      unfold auxDef_423 aux_decl_676
      positivity
    have := NeZero.mk h4
    obtain ⟨S, _, X, hA, hO, s, hX⟩ := eq_of_subring_complex_lem_2 (by omega) ((dvd_mul_right _ _).trans hd)
      (O := (Algebra.adjoin ℤ {ζ}).toSubring) (fun z hz => by
        obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
        exact pow_mem (Algebra.self_mem_adjoin_singleton ℤ ζ) i) f h₀
    refine AuxNs6044.aux_lem_6671 (pow_ne_zero _ hM.ne') four_ne_zero ((X.aux_decl_544 hA h4 hζ.pow_eq_one hO (by omega)
      (by omega) (e := 4 ^ g) (by positivity) ?_ s).transfer MvPolynomial.X fun ⟨P, c, d⟩ hP => ?_)
    · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow, Nat.reduceMul]
      omega
    · obtain ⟨ξ, hξ, e₁, e₂, e₃⟩ := hX P hP
      refine ⟨(ξ, c, d), hξ, ?_, fun r => by simp only [e₁, e₂, MvPolynomial.aeval_X]⟩
      simp only [e₃]
      ring
  obtain ⟨q, h₁, h₂, h₃⟩ := key.aux_lem_5575
  refine ⟨q, h₁, h₂, fun τ z s t hτ => ?_⟩
  rw [← complex_of_matrix_option_lem hτ]
  exact h₃ ((τ, z), s, t) hτ

end AuxNs4304
