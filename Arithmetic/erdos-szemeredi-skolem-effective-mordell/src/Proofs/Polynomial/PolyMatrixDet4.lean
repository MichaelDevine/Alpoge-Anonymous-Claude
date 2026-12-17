import Proofs.Calculus.ComplexDerivCompactDefs2
import Proofs.Matrix.MatrixComplexNorm15
import Proofs.Matrix.MatrixComplexFinsetEq3
import Proofs.Matrix.MatrixDetComplexEq16
import Proofs.Matrix.MatrixComplexCompactEq
import Proofs.Matrix.MatrixComplexDerivEq6
import Proofs.Matrix.MatrixDetComplex5

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 AuxNs2315

def aux_decl_772 (g N : ℕ) : ℕ := (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) + N ^ (2 * g * (g + 1)) + g * N ^ 2 +
  4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) + N ^ 2 * (4 * g + 8) * auxDef_10090 g +
  N ^ (8 * (g + 1)) * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * auxDef_10090 g)) * 4 ^ g) ^ (g + 1)) ^ 4

variable {g N : ℕ}

private theorem card_le_lem_189 (hN : N ≠ 0) (p : AuxNs3304 g N → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (N ^ (2 * g) * (4 * N ^ 2)) ^ (2 * N ^ (2 * g)) := by
  have h : 0 < 4 * N ^ 2 := by positivity
  let f : {s // p s} → auxDef_1138 g N → aux_sym_6119 (Fin g) N × Polynomial.nthRootsFinset (4 * N ^ 2) (1 : ℂ) := fun s b =>
    (b.elim s.1.left s.1.right, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.aux_sym_757 b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| AuxNs3304.ext
    (funext fun b => congrArg Prod.fst (congrFun e (.inl b))) (funext fun b => congrArg Prod.fst (congrFun e (.inr b)))
    (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (aux_sym_6119 (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, Nat.card_sum, e, Nat.card_eq_finsetCard, ← two_mul]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem norm_eq_lem_23 (hM : N ≠ 0) (s : AuxNs3304 g N) (P : matrixComplexDef_67 g) (r : auxDef_1138 g N)
    (t : auxDef_6132 g) : ‖s.aux_sym_6674 P r t‖ = ‖complexDerivDef_40 N P (r.map s.left s.right) t‖ := by
  rw [AuxNs3304.aux_sym_6674, Pi.smul_apply, norm_smul, norm_eq_one_of_pow_eq_one (s.aux_sym_757 r) (by positivity),
    one_mul]

private theorem norm_eq_of_matrix_complex_lem_3 (hM : N ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω) (b : aux_sym_6119 (Fin g) N) :
    ‖matrixComplexDef_138 N Ω b‖ = ‖aux_sym_4578 Ω (aux_sym_283 b)‖ := by
  rw [aux_eq_lem_6215 h.1, norm_mul, norm_eq_one_of_pow_eq_one (aux_eq_lem_14490 b) (by positivity),
    one_mul]

private theorem norm_eq_lem_81 (hM : N ≠ 0) (s : AuxNs3304 g N) {P : matrixComplexDef_67 g} (h : aux_sym_4990 P.1)
    (a : aux_sym_6119 (Fin g) N) : ‖s.aux_sym_6674 P (.inl a) (.inl (.inl false))‖ = ‖aux_sym_4578 P.1 (aux_sym_283 (s.left a))‖ :=
  (norm_eq_lem_23 hM s P (.inl a) (.inl (.inl false))).trans (norm_eq_of_matrix_complex_lem_3 hM h (s.left a))

private theorem deriv_of_complex_lem_8 {F : ℂ → ℂ} {η c x : ℂ} {n : ℕ} (hn : n ≠ 0) (hη : η ^ n = 1)
    (h : HasDerivAt (fun t => η * F t) (c * (η * x)) 0) : HasDerivAt F (c * x) 0 := by
  have h0 : η ≠ 0 := fun e => by simp [e, hn] at hη
  simpa only [mul_left_comm c, inv_mul_cancel_left₀ h0] using h.const_mul η⁻¹

theorem complex_option_lt_lem (hN : 2 * aux_sym_5756 g ≤ N) (h₂ : Even N) : ∃ (S : Type) (_ : Fintype S)
    (X : AuxNs886 (Sym2 (Fin g) ⊕ Fin g) (aux_sym_6119 (Fin g) N) (aux_sym_6119 (Fin g) N) (Option (Fin g) → aux_sym_6119 (Fin g) N) S 8
      (4 * (g + 1))) (r t : ℝ), X.AuxNs302 (aux_decl_772 g N) ∧ 4 ^ g * r < t ∧
      (∀ χ, AuxNs1392 χ → X.auxDef_2499 χ t) ∧ X.AuxNs6177 r ∧
      ∃ (s : S) (n : ℂ), ∀ P : matrixComplexDef_67 g, aux_sym_4990 P.1 → ∃ ξ ∈ X.domain, X.base s ξ = matrixComplexDef_138 N P.1 ∧
        X.fibre s ξ = aux_sym_3667 N P.1 P.2 ∧ X.form s ξ = fun f => n * detComplexOptionDef N f P ^ 4 := by
  have hL : aux_sym_5756 g ≤ N := by omega
  have hM : N ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hL).ne'
  obtain ⟨fin, card⟩ := card_le_lem_189 (g := g) hM AuxNs3304.AuxNs90
  let := Fintype.ofFinite {s : AuxNs3304 g N // s.AuxNs90}
  obtain ⟨o, o₁, o₂⟩ := AuxNs3304.aux_lem_9833 (g := g) (M := N)
  obtain ⟨aux_sym_7579, hR⟩ := aux_ne_zero_lem_501 g
  have hC := norm_le_lem_316 g hM (mul_ne_zero two_ne_zero aux_sym_7579)
  obtain ⟨n, hn⟩ : ∃ n, n = N ^ (8 * Fintype.card (Option (Fin g))) := ⟨_, rfl⟩
  let W (s : AuxNs3304 g N) (P : matrixComplexDef_67 g) (f : Option (Fin g) → aux_sym_6119 (Fin g) N) : ℂ :=
    (of fun i t : Option (Fin g) => s.aux_sym_6674 P (.inr (f i)) (.inl (t.elim (.inl true) .inr))).det
  have c₁ : Fintype.card (Sym2 (Fin g) ⊕ Fin g) ≤ (g + 2) ^ 2 := by
    have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    rw [Fintype.card_sum, Fintype.card_fin]
    nlinarith
  have c₂ : Fintype.card (aux_sym_6119 (Fin g) N) = N ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : N ^ (2 * g) ≤ N ^ (2 * g * (g + 1)) := Nat.pow_le_pow_right hM.bot_lt (by nlinarith)
  have ex : ∀ (s : AuxNs3304 g N) f, AuxNs5558 {ξ | aux_sym_4990 (complexDef_338 N ξ).1} (aux_decl_772 g N) fun ξ =>
      auxDef_10911 (finsuppDef_9 g N) ξ ^ (4 * (g + 1)) * (n * W s (complexDef_338 N ξ) f ^ 4) := fun s f => by
    have k := s.det_finset_lem hM (fun i => .inr (f i)) fun t => .inl (t.elim (.inl true) .inr)
    rw [← hn] at k
    simp only [Sum.isRight_inr, Finset.filter_true, Finset.card_univ, Fintype.card_option, Fintype.card_fin] at k
    refine k.mono (le_trans ?_ (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2) + (g + 1).factorial) ≤ _ by
      unfold aux_decl_772; omega))
    nlinarith [Nat.mul_le_mul_left (g + 1) c₁]
  have up : ∀ (s : AuxNs3304 g N) ξ, AuxNs4463 N (2 * auxDef_10090 g) (complexDef_338 N ξ) →
      (∀ r t, ‖s.aux_sym_6674 (complexDef_338 N ξ) r t‖ ≤ aux_decl_772 g N) ∧
        ∀ f, ‖n * W s (complexDef_338 N ξ) f ^ 4‖ ≤ aux_decl_772 g N := fun s ξ hξ => by
    have k := fun r t => (norm_eq_lem_23 hM s _ r t).trans_le (hC _ (AuxNs4463.aux_sym_178 (mul_ne_zero two_ne_zero aux_sym_7579) hξ) hξ _ _)
    have le : n * ((g + 1).factorial * (3 ^ ((g + 4) * (2 * auxDef_10090 g)) * 4 ^ g) ^ (g + 1)) ^ 4 ≤ aux_decl_772 g N := by
      rw [hn, Fintype.card_option, Fintype.card_fin]
      exact Nat.le_add_left _ _
    generalize 3 ^ ((g + 4) * (2 * auxDef_10090 g)) * 4 ^ g = C at k le
    refine ⟨fun r t => (k r t).trans (Nat.cast_le.2 (le_trans ?_ le)), fun f => le_trans ?_ (Nat.cast_le.2 le)⟩
    · exact (((Nat.le_self_pow g.succ_ne_zero C).trans (Nat.le_mul_of_pos_left _ (g + 1).factorial_pos)).trans
        (Nat.le_self_pow four_ne_zero _)).trans (Nat.le_mul_of_pos_left _ (hn ▸ pow_pos hM.bot_lt _))
    · rw [norm_mul, norm_pow, Complex.norm_natCast]
      push_cast
      gcongr
      exact (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => k _ _).trans_eq (by simp)
  have both : ∀ {s t : AuxNs3304 g N} {P Q Z}, s.aux_sym_9908 P Q → t.aux_sym_9908 P Z → ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧
      (fun a => s.aux_sym_6674 Q (.inl a) (.inl (.inl false))) = c • (fun a => t.aux_sym_6674 Z (.inl a) (.inl (.inl false))) ∧
      (fun b => s.aux_sym_6674 Q (.inr b) (.inl (.inl true))) = d • (fun b => t.aux_sym_6674 Z (.inr b) (.inl (.inl true))) ∧
      (fun f => n * W s Q f ^ 4) = (c ^ 8 * d ^ (4 * (g + 1))) • fun f => n * W t Z f ^ 4 := by
    rintro s t P Q Z ⟨c, d, hc, hd, h₁⟩ ⟨c', d', hc', hd', h₃⟩
    refine ⟨c' / c, d' / d, div_ne_zero hc' hc, div_ne_zero hd' hd, funext fun a => ?_, funext fun b => ?_,
      funext fun f => ?_⟩
    · have e : c * _ = c' * _ := (h₁.aux_sym_42 (.inl a) false).symm.trans (h₃.aux_sym_42 (.inl a) false)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hc]
    · have e : d * _ = d' * _ := (h₁.aux_sym_42 (.inr b) true).symm.trans (h₃.aux_sym_42 (.inr b) true)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ hd]
    · rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div,
        ← h₃.aux_sym_124 f, h₁.aux_sym_124 f, mul_div_cancel_left₀ _ (mul_ne_zero (pow_ne_zero _ hc) (pow_ne_zero _ hd))]
  let X : AuxNs886 (Sym2 (Fin g) ⊕ Fin g) (aux_sym_6119 (Fin g) N) (aux_sym_6119 (Fin g) N) (Option (Fin g) → aux_sym_6119 (Fin g) N)
      {s : AuxNs3304 g N // s.AuxNs90} 8 (4 * (g + 1)) :=
    { domain := {ξ | aux_sym_4990 (complexDef_338 N ξ).1}
      reduced := {ξ | AuxNs5380 N (complexDef_338 N ξ)}
      base := fun s ξ a => s.1.aux_sym_6674 (complexDef_338 N ξ) (.inl a) (.inl (.inl false))
      fibre := fun s ξ b => s.1.aux_sym_6674 (complexDef_338 N ξ) (.inr b) (.inl (.inl true))
      form := fun s ξ f => n * W s.1 (complexDef_338 N ξ) f ^ 4
      denominator := finsuppDef_9 g N
      size := fun ξ => matrixComplexSumDef_3 (complexDef_338 N ξ).1
      isOpen := complex_lem_139
      isPreconnected := complex_lem_44
      fld_1919 := fun ξ hξ => (AuxNs5380.reduced hξ).aux_sym_5808
      aux_sym_3319 := fun ξ hξ t ht => of_complex_lem_820 hξ ht
      fld_326 := fun s a => ⟨_, by simpa using s.1.aux_lem_1776 hM (.inl a) false⟩
      fld_516 := fun s b => ⟨_, by simpa using s.1.aux_lem_1776 hM (.inr b) true⟩
      aux_sym_4736 := fun s f => ⟨_, ex s.1 f⟩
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
      upper := ⟨N ^ 2 * (4 * g + 8) * auxDef_10090 g, aux_decl_772 g N,
        {ξ | AuxNs4463 N (2 * auxDef_10090 g) (complexDef_338 N ξ)}, fun ξ hξ => (hR N hM _ hξ).aux_decl_394 aux_sym_7579,
        fun ξ hξ => AuxNs4463.aux_sym_178 (mul_ne_zero two_ne_zero aux_sym_7579) hξ, fun ξ hξ B hB t ht => (hR N hM _ hξ).shift aux_sym_7579 hB ht,
        fun s ξ hξ => ⟨fun _ => (up s.1 ξ hξ).1 _ _, fun _ => (up s.1 ξ hξ).1 _ _, (up s.1 ξ hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨a, ha⟩ := (AuxNs5380.reduced hξ).norm_le_lem_257 hL
        obtain ⟨b, hb⟩ := AuxNs5380.norm_le_lem_257 hξ hL
        obtain ⟨a, rfl⟩ := s.1.fld_289 a
        obtain ⟨b, rfl⟩ := s.1.fld_493 b
        exact ⟨⟨a, ha.trans_eq (norm_eq_lem_81 hM _ (AuxNs5380.reduced hξ).aux_sym_5808 a).symm⟩, b,
          hb.trans_eq (norm_eq_lem_23 hM s.1 (complexDef_338 N ξ) (.inr b) (.inl (.inl true))).symm⟩
      compact := fun t => by
        obtain ⟨K, k₁, k₂, k₃⟩ := compact_le_lem_7 (g := g) hM t
        exact ⟨_, compact_mem_lem hM k₁, fun ξ hξ => k₂ _ hξ, fun ξ hξ h => k₃ _ hξ h⟩
      complex_fld_3 := fun s ξ hξ c d v hc hd => by
        have h4 : 4 * N ^ 2 ≠ 0 := by positivity
        simp only [eq_of_complex_lem_1097] at hc hd
        refine aux_eq_zero_lem_117 hM ((AuxNs5380.reduced hξ).eq_zero_of_complex_deriv_lem_8 hL
          (of_complex_lem_392 v) (c := c) (d := d) (fun b => ?_) fun b => ?_)
        · obtain ⟨a, rfl⟩ := s.1.fld_289 b
          exact deriv_of_complex_lem_8 h4 (s.1.aux_sym_757 (.inl a)) (hc a)
        · obtain ⟨a, rfl⟩ := s.1.fld_493 b
          exact deriv_of_complex_lem_8 h4 (s.1.aux_sym_757 (.inr a)) (hd a) }
  obtain ⟨r, c, hc, hr, low⟩ := norm_exp_le_lem_29 hN
  have two : (g + 2) ^ 2 + 2 * g ≤ aux_decl_772 g N := le_trans (by nlinarith [Nat.zero_le (N ^ 2 + N)])
    (show 4 * ((g + 2) * (N ^ 2 + N + 2 + 2 * g + (g + 2) ^ 2)) ≤ _ by unfold aux_decl_772; omega)
  have sized : X.AuxNs302 (aux_decl_772 g N) :=
    { card := ⟨by omega, by unfold aux_decl_772; omega, by unfold aux_decl_772; omega, by
        rw [Fintype.card_fun, c₂, Fintype.card_option, Fintype.card_fin, ← pow_mul, aux_decl_772]; omega, by
        rw [← Nat.card_eq_fintype_card, aux_decl_772]; omega⟩
      degree := le_trans (b := g * N ^ 2) (by simp [X, finsuppDef_9, Finsupp.degree_eq_sum])
        (by unfold aux_decl_772; omega)
      base := fun s a => by simpa using (s.1.aux_lem_1776 hM (.inl a) false).mono (B := aux_decl_772 g N) (by omega)
      fibre := fun s b => by simpa using (s.1.aux_lem_1776 hM (.inr b) true).mono (B := aux_decl_772 g N) (by omega)
      form := fun s f => ex s.1 f
      upper := fun ξ hξ B hB t ht => by
        have k := (hR N hM _ hξ).shift aux_sym_7579 (le_trans (by unfold aux_decl_772; omega) hB) ht
        exact ⟨AuxNs4463.aux_sym_178 (mul_ne_zero two_ne_zero aux_sym_7579) k, fun s =>
          ⟨fun _ => (up s.1 _ k).1 _ _, fun _ => (up s.1 _ k).1 _ _, (up s.1 _ k).2⟩⟩ }
  refine ⟨_, _, X, r, _, sized, hr, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun s ξ hξ => ?_⟩,
    ⟨c, hc, fun s ξ hξ => ?_⟩, ⟨o, o₁⟩, n, fun P hP => ?_⟩
  · obtain ⟨a, ha⟩ := s.1.aux_sym_6206 χ hχ (aux_decl_185 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (norm_eq_lem_81 hM _ (AuxNs5380.reduced hξ).aux_sym_5808 _).trans_le ((AuxNs5380.reduced hξ).norm_exp_le_lem_12 ha)⟩
  · obtain ⟨f, hf⟩ := low _ (AuxNs5380.reduced hξ)
    obtain ⟨f, rfl⟩ := s.1.fld_493.comp_left f
    refine ⟨f, hf.trans ?_⟩
    have e : W s.1 (complexDef_338 N ξ) f =
        (∏ i, s.1.phase (.inr (f i))) * detComplexOptionDef N (s.1.right ∘ f) (complexDef_338 N ξ) := det_mul_column _ _
    change _ ≤ ‖n * W s.1 (complexDef_338 N ξ) f ^ 4‖
    rw [e, norm_mul, norm_pow, norm_mul, norm_prod, Complex.norm_natCast,
      Finset.prod_eq_one fun i _ => norm_eq_one_of_pow_eq_one (s.1.aux_sym_757 _) (by positivity), one_mul]
    exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (hn ▸ Nat.pos_of_ne_zero (pow_ne_zero _ hM)))
  · obtain ⟨ξ, rfl⟩ := aux_eq_lem_8370 hM hP.1
    refine ⟨ξ, hP, ?_, ?_, ?_⟩ <;> simp only [X, W, o₂] <;> rfl

end AuxNs4304
