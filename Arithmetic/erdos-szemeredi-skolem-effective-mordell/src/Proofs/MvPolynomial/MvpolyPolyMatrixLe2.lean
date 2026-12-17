import Proofs.MvPolynomial.MvpolyRingHomComplex
import Proofs.Polynomial.PolyMatrixComplex2

namespace AuxNs4304

open AuxNs2092.K aux_sym_5167.aux_sym_6953 MvPolynomial AuxNs2315

variable {g M : ℕ}

private theorem card_le_lem_189 (hM : M ≠ 0) (p : AuxNs312 g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → aux_sym_6119 (Fin g) M → aux_sym_6119 (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.aux_sym_757 b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| AuxNs312.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (aux_sym_6119 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem norm_eq_lem_24 (hM : M ≠ 0) (s : AuxNs312 g M) (b : aux_sym_6119 (Fin g) M) :
    ‖s.phase b * complexDef_561 (s.map b)‖ = 1 := by
  rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (s.aux_sym_757 b) (by positivity),
    Complex.norm_eq_one_of_pow_eq_one (aux_eq_lem_14490 _) (by positivity), one_mul]

private theorem norm_eq_lem_132 (hM : M ≠ 0) (s : AuxNs312 g M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : aux_sym_4990 Ω)
    (b : aux_sym_6119 (Fin g) M) : ‖s.null Ω b‖ = ‖aux_sym_4578 Ω (aux_sym_283 (s.map b))‖ := by
  rw [AuxNs312.null, aux_eq_lem_6215 h.1, ← mul_assoc, norm_mul, norm_eq_lem_24 hM, one_mul]

private theorem norm_le_of_matrix_complex_lem_7 (hM : M ≠ 0) (hL : aux_sym_5756 g ≤ M) (s : AuxNs312 g M)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (h : AuxNs143 Ω) : 1 / 2 ≤ ‖s.null Ω‖ := by
  obtain ⟨b, hb⟩ := h.norm_le_lem_257 hL
  obtain ⟨a, rfl⟩ := s.surjective b
  exact (hb.trans_eq (norm_eq_lem_132 hM _ h.aux_sym_5808 a).symm).trans (norm_le_pi_norm _ a)

private theorem aux_lem_17 {s t : AuxNs312 g M} {Ω W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.aux_sym_9908 Ω W)
    (ht : t.aux_sym_9908 Ω Z) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z := by
  obtain ⟨c, hc, h₁, -⟩ := hs
  obtain ⟨d, hd, k₁, -⟩ := ht
  exact ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, by rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]⟩

theorem complex_eq_lem_648 (hL : aux_sym_5756 g ≤ M) (h₄ : 4 ∣ M) : ∃ (S : Type) (_ : Fintype S)
    (X : System (Sym2 (Fin g)) (aux_sym_10374 g M) S (auxDef_1604 g M)) (o : S), X.domain = {ξ | aux_sym_4990 (aux_decl_145 M ξ)} ∧
      X.domain.Nonempty ∧ X.aux_decl_194 = complexDef_553 g M ∧ X.auxDef_5007 id ∧ (∀ χ, AuxNs1392 χ → X.auxDef_210 χ) ∧
      (∀ ξ, X.value o ξ = matrixComplexDef_138 M (aux_decl_145 M ξ)) ∧
      ∀ s i, ∃ (c : ℂ) (j : aux_sym_10374 g M), ∀ ξ, X.value o ξ i = c * X.value s ξ j := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hL).ne'
  have h₂ : Even M := even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)
  obtain ⟨fin, card⟩ := card_le_lem_189 (g := g) hM AuxNs312.AuxNs90
  let := Fintype.ofFinite {s : AuxNs312 g M // s.AuxNs90}
  have aux_sym_7579 : 4 * (g + 1).factorial ≠ 0 := by positivity
  let X : System (Sym2 (Fin g)) (aux_sym_10374 g M) {s : AuxNs312 g M // s.AuxNs90} (auxDef_1604 g M) :=
    { domain := {ξ | aux_sym_4990 (aux_decl_145 M ξ)}
      reduced := {ξ | AuxNs143 (aux_decl_145 M ξ)}
      value := fun s ξ => s.1.null (aux_decl_145 M ξ)
      pos := by unfold auxDef_1604; positivity
      aux_sym_5335 := by
        refine (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (le_add_left ?_)
        rw [Fintype.card_prod, Fintype.card_fin]
        nlinarith
      aux_sym_3852 := by
        rw [← Nat.card_eq_fintype_card, auxDef_1604]
        omega
      isOpen := complex_lem_76
      isPreconnected := complex_lem_195
      fld_1919 := fun ξ hξ => AuxNs143.aux_sym_5808 hξ
      aux_sym_3319 := fun ξ hξ t ht => of_complex_lem_55 hξ ht
      aux_sym_1989 := fun s b => by
        refine ((((aux_lem_2177 g M (s.1.map b) none).aux_lem_195 (isOfFinOrder_iff_pow_eq_one.2
          ⟨_, by positivity, aux_eq_lem_14490 (s.1.map b)⟩)).aux_lem_195 (isOfFinOrder_iff_pow_eq_one.2
            ⟨_, by positivity, s.1.aux_sym_757 b⟩)).congr fun ξ hξ => ?_).mono (le_add_left (by nlinarith))
        rw [AuxNs312.null, aux_eq_lem_6215 hξ.1, aux_eq_lem_12187 hξ.1, Option.elim_none, one_mul]
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨aux_sym_444, rfl⟩ := eq_of_matrix_complex_lem_190 hM k₁.1
        exact ⟨aux_sym_444, k₁, aux_lem_17 h₃ k₃⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := aux_lem_15611 h₁
        obtain ⟨t, k₃, k₄⟩ := aux_exists_lem_242 hM h₂ h₁ k₂
        obtain ⟨aux_sym_444, rfl⟩ := eq_of_matrix_complex_lem_190 hM k₁.symm
        exact ⟨⟨t, k₃⟩, aux_sym_444, k₁, aux_lem_17 h₃ k₄⟩
      lower := fun ξ hξ t ht => by
        have im := ((matrix_complex_lem_24 g).fld_801 _ hξ).shift (by simpa using aux_sym_7579) (B := auxDef_1604 g M)
          (by rw [auxDef_1604]; omega) ht
        have k := AuxNs734.aux_sym_178 (by positivity) im
        refine ⟨k, fun s => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_⟩
        rw [norm_eq_lem_132 hM _ k, ← aux_eq_lem_4925 k.1]
        have e : ((2 * 12 ^ (4 * (g + 1).factorial * g) : ℕ) : ℝ) ≤ auxDef_1604 g M :=
          Nat.cast_le.2 (by rw [auxDef_1604]; omega)
        push_cast at e
        refine (norm_le_of_option_lem_2 aux_sym_7579 im _ _).trans (le_trans ?_
          (mul_le_mul_of_nonneg_left (norm_le_of_matrix_complex_lem_7 hM hL s.1 hξ) (Nat.cast_nonneg _)))
        linarith }
  obtain ⟨o, o₁, o₂⟩ := AuxNs312.aux_lem_9833 (g := g) (M := M)
  refine ⟨_, inferInstance, X, ⟨o, o₁⟩, rfl, ?_, Set.ext fun p => ⟨?_, ?_⟩, fun s ξ hξ u v hd => ?_,
    fun χ hχ s δ hδ => ?_, fun ξ => (o₂ _).1, fun s i => ?_⟩
  · have h : aux_sym_4990 (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := ⟨Matrix.isSymm_one.smul _, by
      convert Matrix.PosDef.one (n := Fin g) (R := ℝ) using 1
      ext i j
      by_cases e : i = j <;> simp [Matrix.one_apply, e]⟩
    obtain ⟨ξ, hξ⟩ := eq_of_matrix_complex_lem_190 hM h.1
    exact ⟨ξ, show aux_sym_4990 (aux_decl_145 M ξ) from hξ.symm ▸ h⟩
  · rintro ⟨s, ξ, hξ, c, hc, rfl⟩
    obtain ⟨Ω, h₁, d, hd, h₃, -⟩ := s.2.2 _ hξ
    exact ⟨Ω, h₁, c * d⁻¹, mul_ne_zero hc (inv_ne_zero hd), by rw [mul_smul, h₃, inv_smul_smul₀ hd]⟩
  · rintro ⟨Ω, h, c, hc, rfl⟩
    obtain ⟨ξ, rfl⟩ := eq_of_matrix_complex_lem_190 hM h.1
    exact ⟨⟨o, o₁⟩, ξ, h, c, hc, congrArg (c • ·) (o₂ _).1.symm⟩
  · refine aux_eq_zero_lem_1204 hM (AuxNs143.eq_zero_of_complex_deriv_lem_16 hξ hL (of_complex_lem_542 v) (c := u) fun b => ?_)
    obtain ⟨a, rfl⟩ := s.1.surjective b
    have p0 : s.1.phase a * complexDef_561 (s.1.map a) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_eq_lem_24 hM]
      exact one_ne_zero
    have k := (hd a).const_mul (s.1.phase a * complexDef_561 (s.1.map a))⁻¹
    simp only [X, id, AuxNs312.null, aux_eq_lem_6215 (of_complex_lem_542 _), ← mul_assoc (s.1.phase a),
      mul_left_comm u, inv_mul_cancel_left₀ p0] at k
    simpa only [eq_of_complex_lem_1064] using k
  · obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 12 ^ (2 * (g + 1).factorial * g) := ⟨_, rfl⟩
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.pi / (32 * (g + 1).factorial) := ⟨_, rfl⟩
    have ρ₀ : 0 < ρ := by rw [hρ]; positivity
    refine ⟨_, complex_compact_mem_of_matrix_lem hM (compact_le_lem_4 g (C / (δ * (1 / 2)) / ρ)), fun ξ hξ => hξ.1.aux_sym_5808,
      fun ξ hξ => norm_pos_iff.1 (one_half_pos.trans_le (norm_le_of_matrix_complex_lem_7 hM hL s.1 hξ.1)), fun ξ hξ h => ⟨hξ, ?_⟩⟩
    obtain ⟨a, ha⟩ := s.1.aux_sym_6206 χ hχ (aux_decl_185 4 (1, 0)) ⟨_, sub_zero _⟩
    have e := ((mul_le_mul_of_nonneg_left (norm_le_of_matrix_complex_lem_7 hM hL s.1 hξ) hδ.le).trans (h a)).trans
      ((norm_eq_lem_132 hM _ (AuxNs143.aux_sym_5808 hξ) _).trans_le (AuxNs143.norm_exp_le_lem_12 hξ ha))
    rw [← hC, ← hρ, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀' (Real.exp_pos _), ← le_div_iff₀ (by positivity)] at e
    rw [le_div_iff₀' ρ₀]
    linarith [Real.add_one_le_exp (ρ * matrixComplexSumDef_3 (aux_decl_145 M ξ))]
  · obtain ⟨j, rfl⟩ := s.1.surjective i
    refine ⟨(s.1.phase j)⁻¹, j, fun ξ => (congrFun (o₂ _).1 _).trans (inv_mul_cancel_left₀ (fun e => ?_) _).symm⟩
    simpa [e] using norm_eq_lem_24 hM s.1 j

end AuxNs4304
