import Proofs.MvPolynomial.MvpolyComplexNormNeZero
import Proofs.Matrix.MatrixComplexFinsetEq3
import Proofs.Matrix.MatrixDetComplexEq16
import Proofs.Matrix.MatrixComplexCompactEq
import Proofs.Matrix.MatrixComplexDerivEq6
import Proofs.Matrix.MatrixDetComplex5
import Proofs.Matrix.MatrixTraceComplex

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 AuxNs2315

variable {g M : ℕ}

private theorem aux_lem_17529 (hM : M ≠ 0) : Finite (AuxNs3304 g M) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  refine Finite.of_injective (β := (aux_sym_6119 (Fin g) M → aux_sym_6119 (Fin g) M) × (aux_sym_6119 (Fin g) M → aux_sym_6119 (Fin g) M) ×
    (auxDef_1138 g M → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ))) (fun s => (s.left, s.right,
      fun b => ⟨s.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.aux_sym_757 b)⟩)) fun s t e => ?_
  exact AuxNs3304.ext (congrArg (·.1) e) (congrArg (·.2.1) e)
    (funext fun b => congrArg Subtype.val (congrFun (congrArg (·.2.2) e) b))

private theorem norm_eq_lem_23 (hM : M ≠ 0) (s : AuxNs3304 g M) (P : matrixComplexDef_67 g) (r : auxDef_1138 g M)
    (t : auxDef_6132 g) : ‖s.aux_sym_6674 P r t‖ = ‖complexDerivDef_40 M P (r.map s.left s.right) t‖ := by
  rw [AuxNs3304.aux_sym_6674, Pi.smul_apply, norm_smul, norm_eq_one_of_pow_eq_one (s.aux_sym_757 r) (by positivity),
    one_mul]

private theorem norm_eq_of_matrix_complex_lem_3 (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (b : aux_sym_6119 (Fin g) M) :
    ‖matrixComplexDef_138 M Ω b‖ = ‖aux_sym_4578 Ω (aux_sym_283 b)‖ := by
  rw [aux_eq_lem_6215 h.1, norm_mul, norm_eq_one_of_pow_eq_one (aux_eq_lem_14490 b) (by positivity),
    one_mul]

private theorem norm_eq_lem_81 (hM : M ≠ 0) (s : AuxNs3304 g M) {P : matrixComplexDef_67 g} (h : aux_sym_4990 P.1)
    (a : aux_sym_6119 (Fin g) M) : ‖s.aux_sym_6674 P (.inl a) (.inl (.inl false))‖ = ‖aux_sym_4578 P.1 (aux_sym_283 (s.left a))‖ :=
  (norm_eq_lem_23 hM s P (.inl a) (.inl (.inl false))).trans (norm_eq_of_matrix_complex_lem_3 hM h (s.left a))

private theorem deriv_of_complex_lem_8 {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem det_of_finset_card_lem (hL : aux_sym_5756 g ≤ M) (h₄ : 4 ∣ M) {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → auxDef_1138 g M) (u : ι → auxDef_6132 g) {k m : ℕ} (hk : k ≠ 0) (hm : m ≠ 0)
    (hf : (Finset.univ.filter fun i => (f i).isRight).card = m)
    (law : ∀ (s : AuxNs3304 g M) c d P Q, s.AuxNs5854 c d P Q →
      (of fun i j => complexDerivDef_40 M P (f i) (u j)).det ^ 4 =
        c ^ (4 * k) * d ^ (4 * m) * (of fun i j => s.aux_sym_6674 Q (f i) (u j)).det ^ 4) :
    complexDef_309 M k m fun P => (of fun i j => complexDerivDef_40 M P (f i) (u j)).det := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄)
  have := aux_lem_17529 (g := g) hM
  have := Fintype.ofFinite {s : AuxNs3304 g M // s.AuxNs90}
  rcases Set.eq_empty_or_nonempty {P : matrixComplexDef_67 g | AuxNs1421 P.1} with e | ⟨P₀, h₀⟩
  · exact ⟨1, Polynomial.monic_one, fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
  obtain ⟨χ, hχ, ne⟩ := aux_ne_zero_lem_614 aux_lem_27458 aux_lem_12432 hM h₄ h₀
  obtain ⟨o, o₁, o₂⟩ := AuxNs3304.aux_lem_9833 (g := g) (M := M)
  obtain ⟨R, aux_sym_7579, hR⟩ := aux_ne_zero_lem_472 g
  have hC := norm_le_lem_316 g hM (mul_ne_zero two_ne_zero aux_sym_7579)
  generalize ((3 ^ ((g + 4) * (2 * R)) * 4 ^ g : ℕ) : ℝ) = C at hC
  obtain ⟨n, hn⟩ : ∃ n, n = M ^ (8 * Fintype.card ι) := ⟨_, rfl⟩
  have both : ∀ {s t : AuxNs3304 g M} {P Q Z}, s.aux_sym_9908 P Q → t.aux_sym_9908 P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.aux_sym_6674 Q (.inl a) (.inl (.inl false))) = c • (fun a => t.aux_sym_6674 Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.aux_sym_6674 Q (.inr b) (.inl (.inl true))) = d • (fun b => t.aux_sym_6674 Z (.inr b) (.inl (.inl true))) ∧
      n * (of fun i j => s.aux_sym_6674 Q (f i) (u j)).det ^ 4 =
        c ^ (4 * k) * d ^ (4 * m) * (n * (of fun i j => t.aux_sym_6674 Z (f i) (u j)).det ^ 4) := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_, ?_⟩
    · have e : c * _ = c' * _ := (h₁.aux_sym_42 (.inl a) false).symm.trans (h₃.aux_sym_42 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.aux_sym_42 (.inr b) true).symm.trans (h₃.aux_sym_42 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← law _ _ _ _ _ h₃, law _ _ _ _ _ h₁,
        mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : AuxNs4684 (Sym2 (Fin g) ⊕ Fin g) (aux_sym_6119 (Fin g) M) (aux_sym_6119 (Fin g) M) (aux_sym_6119 (Fin g) 2)
      {s : AuxNs3304 g M // s.AuxNs90} (4 * k) (4 * m) :=
    { domain := {ξ | aux_sym_4990 (complexDef_338 M ξ).1}
      reduced := {ξ | AuxNs5380 M (complexDef_338 M ξ)}
      base := fun s ξ a => s.1.aux_sym_6674 (complexDef_338 M ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.aux_sym_6674 (complexDef_338 M ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ => n * (of fun i j => s.1.aux_sym_6674 (complexDef_338 M ξ) (f i) (u j)).det ^ 4
      denominator := finsuppDef_9 g M
      aux_sym_554 := χ
      isOpen := complex_lem_139
      isPreconnected := complex_lem_44
      fld_1919 := fun ξ hξ => (AuxNs5380.reduced hξ).aux_sym_5808
      aux_sym_3319 := fun ξ hξ t ht => of_complex_lem_820 hξ ht
      fld_326 := fun s a => ⟨_, by simpa using s.1.aux_lem_1776 hM (.inl a) false⟩
      fld_516 := fun s b => ⟨_, by simpa using s.1.aux_lem_1776 hM (.inr b) true⟩
      aux_sym_4736 := fun s => ⟨_, hf ▸ hn ▸ s.1.det_finset_lem hM f u⟩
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
      upper := by
        refine ⟨M ^ 2 * (4 * g + 8) * R, max C (n * ((Fintype.card ι).factorial • C ^ Fintype.card ι) ^ 4),
          {ξ | AuxNs4463 M (2 * R) (complexDef_338 M ξ)}, fun ξ hξ => (hR M hM _ hξ).aux_decl_394 aux_sym_7579,
          fun ξ hξ => AuxNs4463.aux_sym_178 (mul_ne_zero two_ne_zero aux_sym_7579) hξ,
          fun ξ hξ B hB t ht => (hR M hM _ hξ).shift aux_sym_7579 hB ht, fun s ξ hξ => ?_⟩
        have k : ∀ r t, ‖s.1.aux_sym_6674 (complexDef_338 M ξ) r t‖ ≤ C := fun r t =>
          (norm_eq_lem_23 hM _ _ r t).trans_le (hC _ (AuxNs4463.aux_sym_178 (mul_ne_zero two_ne_zero aux_sym_7579) hξ) hξ _ _)
        refine ⟨fun a => le_max_of_le_left (k _ _), fun b => le_max_of_le_left (k _ _), le_max_of_le_right ?_⟩
        rw [norm_mul, norm_pow, Complex.norm_natCast]
        gcongr
        exact det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _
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
  refine AuxNs1399.aux_lem_6671 (n := n) (hn ▸ pow_ne_zero _ hM) four_ne_zero
    ((X.aux_lem_3652 (by omega) (by omega) ⟨o, o₁⟩).transfer MvPolynomial.X fun ⟨P, c, d⟩ hP => ?_)
  obtain ⟨ξ, rfl⟩ := aux_eq_lem_8370 (P := P) hM hP.1
  refine ⟨(ξ, c, d), hP, ?_, fun r => ?_⟩
  · simp only [X, o₂]
    ring
  · rw [MvPolynomial.aeval_X]
    cases r <;> simp only [X, o₂] <;> rfl

end AuxNs4304
