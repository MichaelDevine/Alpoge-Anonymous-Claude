import Proofs.Calculus.ComplexDerivCompact
import Proofs.Matrix.MatrixDetLinearMapEq14
import Proofs.Matrix.MatrixDetComplexEq30
import Proofs.Matrix.MatrixDetComplexExists
import Proofs.Convex.ConvexMatrixLinearMapEq2
import Proofs.Matrix.MatrixTraceComplex

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 AuxNs2315

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem aux_lem_17529 (hM : M ≠ 0) : Finite (AuxNs312 g M) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  refine Finite.of_injective (β := (aux_sym_6119 (Fin g) M → aux_sym_6119 (Fin g) M) ×
    (aux_sym_6119 (Fin g) M → Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ)))
    (fun s => (s.map, fun b => ⟨s.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.aux_sym_757 b)⟩)) fun s t e => ?_
  exact AuxNs312.ext (congrArg Prod.fst e) (funext fun b => congrArg Subtype.val (congrFun (congrArg Prod.snd e) b))

private theorem norm_eq_lem_24 (hM : M ≠ 0) (s : AuxNs312 g M) (b c : aux_sym_6119 (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖complexDef_561 c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.aux_sym_757 b) (by positivity), norm_eq_one_of_pow_eq_one (aux_eq_lem_14490 c) (by positivity)⟩

private theorem norm_eq_lem_132 (hM : M ≠ 0) (s : AuxNs312 g M) (h : aux_sym_4990 Ω) (b : aux_sym_6119 (Fin g) M) :
    ‖s.null Ω b‖ = ‖aux_sym_4578 Ω (aux_sym_283 (s.map b))‖ := by
  rw [AuxNs312.null, aux_eq_lem_6215 h.1, norm_mul, norm_mul, (norm_eq_lem_24 hM s b b).1,
    (norm_eq_lem_24 hM s b _).2, one_mul, one_mul]

private theorem aux_lem_9447 (hM : M ≠ 0) (s : AuxNs312 g M) (h : aux_sym_4990 Ω) (f : Frame g M) :
    ‖s.aux_sym_198 Ω f‖ = ‖matrixDetComplexDef_22 Ω fun i => aux_sym_283 (s.map (f i))‖ ^ 4 := by
  rw [AuxNs312.aux_sym_198, aux_eq_lem_4962 h, norm_pow, norm_mul, norm_mul, norm_prod, norm_prod,
    Finset.prod_eq_one fun i _ => (norm_eq_lem_24 hM s (f i) (f i)).1,
    Finset.prod_eq_one fun i _ => (norm_eq_lem_24 hM s (f i) _).2, one_mul, one_mul]
  rfl

private theorem aux_lem_17 {s t : AuxNs312 g M} {W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.aux_sym_9908 Ω W)
    (ht : t.aux_sym_9908 Ω Z) (n : ℂ) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z ∧
      n • s.aux_sym_198 W = c ^ (4 * auxDef_4242 g) • n • t.aux_sym_198 Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := hs
  obtain ⟨d, hd, k₁, k₂⟩ := ht
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · rw [smul_comm, mul_pow, mul_smul, ← k₂, h₂, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hc)]

theorem aux_ne_zero_lem_92 (g : ℕ) {r : ℝ} (hr : 0 < r) : ∃ N : ℕ, ∀ M, N ≤ M → Even M →
    ∃ (S : Type) (_ : Fintype S) (X : AuxNs1350 (Sym2 (Fin g)) (aux_sym_6119 (Fin g) M) (Frame g M) S (4 * auxDef_4242 g)),
      (∀ χ, AuxNs1392 χ → X.auxDef_2499 χ (Real.pi / (32 * (g + 1).factorial))) ∧ X.AuxNs6177 (fun f _ z => z f) r ∧
      ∃ (s : S) (n : ℕ), n ≠ 0 ∧ ∀ Ω, aux_sym_4990 Ω → ∃ ξ ∈ X.domain, X.null s ξ = matrixComplexDef_138 M Ω ∧
        X.form s ξ = fun f => n * auxDef_8630 M Ω f ^ 4 := by
  obtain ⟨N, hN⟩ := matrix_complex_le_lem_28 g (r := r / 4) (by positivity)
  refine ⟨N + aux_sym_5756 g + 1, fun M hNM h₂ => ?_⟩
  have hM : M ≠ 0 := by omega
  have hL : aux_sym_5756 g ≤ M := by omega
  have := aux_lem_17529 (g := g) hM
  obtain ⟨c, hc, low⟩ := hN M (by omega)
  obtain ⟨n, hn⟩ : ∃ n, n = M ^ (8 * Fintype.card (Option (auxDef_8359 g))) := ⟨_, rfl⟩
  have n0 : n ≠ 0 := hn ▸ pow_ne_zero _ hM
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (g + 1).factorial := ⟨_, rfl⟩
  have aux_sym_7579 : R ≠ 0 := by rw [hR]; positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs143 Ω → AuxNs734 (2 / R) Ω := hR ▸ (matrix_complex_lem_24 g).fld_801
  let X : AuxNs1350 (Sym2 (Fin g)) (aux_sym_6119 (Fin g) M) (Frame g M) {s : AuxNs312 g M // s.AuxNs90}
      (4 * auxDef_4242 g) :=
    { domain := {ξ | aux_sym_4990 (aux_decl_145 M ξ)}
      reduced := {ξ | AuxNs143 (aux_decl_145 M ξ)}
      null := fun s ξ => s.1.null (aux_decl_145 M ξ)
      form := fun s ξ => (n : ℂ) • s.1.aux_sym_198 (aux_decl_145 M ξ)
      size := fun ξ => matrixComplexSumDef_3 (aux_decl_145 M ξ)
      isOpen := complex_lem_76
      isPreconnected := complex_lem_195
      fld_1919 := fun ξ hξ => AuxNs143.aux_sym_5808 hξ
      aux_sym_3319 := fun ξ hξ t ht => of_complex_lem_55 hξ ht
      aux_sym_9383 := fun s b => s.1.aux_sym_9383 hM b
      aux_sym_4736 := fun s f => by
        simpa only [hn, Nat.cast_pow, Pi.smul_apply, smul_eq_mul] using s.1.aux_sym_4736 hM f
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨aux_sym_444, rfl⟩ := eq_of_matrix_complex_lem_190 hM k₁.1
        exact ⟨aux_sym_444, k₁, aux_lem_17 h₃ k₃ n⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := aux_lem_15611 h₁
        obtain ⟨t, k₃, k₄⟩ := aux_exists_lem_242 hM h₂ h₁ k₂
        obtain ⟨aux_sym_444, rfl⟩ := eq_of_matrix_complex_lem_190 hM k₁.symm
        exact ⟨⟨t, k₃⟩, aux_sym_444, k₁, aux_lem_17 h₃ k₄ n⟩
      upper := by
        refine ⟨M ^ 2 * (2 * g + 2) * R, max (12 ^ (R * g)) (n * ((Fintype.card (Option (auxDef_8359 g))).factorial •
          (12 ^ (R * g)) ^ Fintype.card (Option (auxDef_8359 g))) ^ 4), {ξ | AuxNs734 (1 / R) (aux_decl_145 M ξ)},
          fun ξ hξ x => le_trans ?_ (im _ hξ x), fun ξ hξ => AuxNs734.aux_sym_178 (by positivity) hξ,
          fun ξ hξ B hB t ht => (im _ hξ).shift aux_sym_7579 hB ht, fun s ξ hξ => ?_⟩
        · exact mul_le_mul_of_nonneg_right (by gcongr; norm_num) (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
        have k : aux_sym_4990 (aux_decl_145 M ξ) := AuxNs734.aux_sym_178 (by positivity) hξ
        refine ⟨fun b => le_max_of_le_left ?_, fun f => le_max_of_le_right ?_⟩
        · rw [norm_eq_lem_132 hM _ k, ← aux_eq_lem_4925 k.1]
          exact norm_le_of_option_lem_2 aux_sym_7579 hξ _ _
        · rw [Pi.smul_apply, norm_smul, aux_lem_9447 hM _ k, Complex.norm_natCast]
          gcongr
          exact det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => norm_le_of_option_lem_2 aux_sym_7579 hξ _ _
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := AuxNs143.norm_le_lem_257 hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjective b
        exact ⟨a, hb.trans_eq (norm_eq_lem_132 hM _ (AuxNs143.aux_sym_5808 hξ) a).symm⟩
      compact := fun t => ⟨_, complex_compact_mem_of_matrix_lem hM (compact_le_lem_4 g t), fun ξ hξ => hξ.1.aux_sym_5808,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      complex_fld_3 := fun s ξ hξ u v hd => by
        refine aux_eq_zero_lem_1204 hM (AuxNs143.eq_zero_of_complex_deriv_lem_16 hξ hL (of_complex_lem_542 v) (c := u) fun b => ?_)
        obtain ⟨a, rfl⟩ := s.1.surjective b
        have p := norm_eq_lem_24 hM s.1 a (s.1.map a)
        have p0 : s.1.phase a * complexDef_561 (s.1.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (s.1.phase a * complexDef_561 (s.1.map a))⁻¹
        simp only [AuxNs312.null, aux_eq_lem_6215 (of_complex_lem_542 _), ← mul_assoc (s.1.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [eq_of_complex_lem_1064] using k }
  obtain ⟨s, s₁, s₂⟩ := AuxNs312.aux_lem_9833 (g := g) (M := M)
  refine ⟨_, Fintype.ofFinite _, X, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    ⟨c ^ 4, by positivity, fun t ξ hξ => ?_⟩,
    ⟨s, s₁⟩, n, n0, fun Ω h_step_54887 => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.aux_sym_6206 χ hχ (aux_decl_185 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (norm_eq_lem_132 hM _ (AuxNs143.aux_sym_5808 hξ) _).trans_le (AuxNs143.norm_exp_le_lem_12 hξ ha)⟩
  · obtain ⟨f, hf⟩ := low _ hξ
    obtain ⟨f, rfl⟩ := t.1.surjective.comp_left f
    refine ⟨f, ?_⟩
    change _ ≤ ‖(n : ℂ) • t.1.aux_sym_198 (aux_decl_145 M ξ) f‖
    rw [norm_smul, aux_lem_9447 hM _ (AuxNs143.aux_sym_5808 hξ), Complex.norm_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 n0.bot_lt))
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hf 4)
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  · obtain ⟨ξ, rfl⟩ := eq_of_matrix_complex_lem_190 hM h_step_54887.1
    exact ⟨ξ, h_step_54887, (s₂ _).1, congrArg ((n : ℂ) • ·) (s₂ _).2⟩

end AuxNs4304
