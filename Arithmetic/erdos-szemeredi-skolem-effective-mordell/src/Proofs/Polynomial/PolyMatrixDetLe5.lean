import Proofs.Matrix.MatrixDetComplexLe8
import Proofs.Polynomial.PolyMatrixComplex2

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 AuxNs2315

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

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

private theorem of_option_lem_14 (b : aux_sym_6119 (Fin g) M) (t : Option (auxDef_8359 g)) :
    AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} (M ^ 2 + 2 + 2 * g) fun ξ =>
      M ^ 2 * matrixComplexOptionDef_13 (aux_decl_145 M ξ) (aux_sym_283 b) t := by
  have key := sum_of_complex_lem_14 (A := M ^ 2 + 2) b (p := fun v => t.elim (M ^ 2) fun q => v q.1.1 * v q.1.2)
    (w := fun l => M ^ 2 * t.elim 1 fun q => aux_sym_4232 (aux_sym_283 b) l q.1.1 * aux_sym_4232 (aux_sym_283 b) l q.1.2) (fun v n h => ?_)
    (fun v l h => ?_) fun Ω h => ?_
  · exact key.congr fun ξ _ => by simp only [sum_of_option_lem_2, mul_assoc, tsum_mul_left]
  · cases t with
    | none =>
      rw [Option.elim_none, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    | some q =>
      rw [Option.elim_some, Int.natAbs_mul]
      refine (Nat.mul_le_mul (h _) (h _)).trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)))
      nlinarith
  · cases t with
    | none => simp
    | some q =>
      simp only [Option.elim_some, Int.cast_mul, ← h]
      ring
  · simp only [mul_assoc]
    refine Summable.mul_left _ ?_
    cases t with
    | none => simpa using (norm_prod_of_list_lem h.2 (aux_sym_283 b) []).of_norm
    | some q => simpa using (norm_prod_of_list_lem h.2 (aux_sym_283 b) [q.1.1, q.1.2]).of_norm

private theorem aux_lem_15623 (hM : M ≠ 0) (b : aux_sym_6119 (Fin g) M) : IsOfFinOrder (complexDef_561 b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, aux_eq_lem_14490 b⟩

private theorem aux_lem_30039 (hM : M ≠ 0) (s : AuxNs312 g M) (b : aux_sym_6119 (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.aux_sym_757 b⟩

private theorem card_eq_lem_162 (g : ℕ) : Fintype.card (Option (auxDef_8359 g)) = aux_decl_564 g := by
  rw [Fintype.card_option, card_eq_lem_173, aux_decl_564]

private theorem aux_sym_5335 (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
  rw [Sym2.card, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

private theorem aux_sym_9383 (hM : M ≠ 0) (s : AuxNs312 g M) (b : aux_sym_6119 (Fin g) M) :
    AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} (aux_sym_7746 g M) fun ξ => s.null (aux_decl_145 M ξ) b := by
  refine ((((aux_lem_2177 g M (s.map b) none).aux_lem_195 (aux_lem_15623 hM (s.map b))).aux_lem_195
    (aux_lem_30039 hM s b)).congr fun ξ hξ => ?_).mono (le_trans ?_
      (show (aux_decl_564 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) ≤ _ by unfold aux_sym_7746; omega))
  · rw [AuxNs312.null, aux_eq_lem_6215 hξ.1, aux_eq_lem_12187 hξ.1, Option.elim_none, one_mul]
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem aux_sym_4736 (hM : M ≠ 0) (s : AuxNs312 g M) (f : Frame g M) :
    AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} (aux_sym_7746 g M) fun ξ =>
      (M ^ (8 * aux_decl_564 g) : ℕ) * s.aux_sym_198 (aux_decl_145 M ξ) f := by
  have aux_sym_6395 := AuxNs5558.det (F := fun ξ => of fun i j => M ^ 2 * matrixComplexOptionDef_13 (aux_decl_145 M ξ) (aux_sym_283 (s.map (f i))) j)
    fun i j => of_option_lem_14 (s.map (f i)) j
  have h1 : IsOfFinOrder (∏ i, s.phase (f i)) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => aux_lem_30039 hM s _
  have h2 : IsOfFinOrder (∏ i, complexDef_561 (s.map (f i))) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => aux_lem_15623 hM _
  refine ((((aux_sym_6395.aux_lem_195 h2).aux_lem_195 h1).pow 4).congr fun ξ hξ => ?_).mono (le_trans ?_
    (show 4 * ((aux_decl_564 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) + (aux_decl_564 g).factorial) ≤ _ by
      unfold aux_sym_7746; omega))
  · have e : (of fun i j => (M : ℂ) ^ 2 * matrixComplexOptionDef_13 (aux_decl_145 M ξ) (aux_sym_283 (s.map (f i))) j) =
        (M : ℂ) ^ 2 • of fun i j => matrixComplexOptionDef_13 (aux_decl_145 M ξ) (aux_sym_283 (s.map (f i))) j := rfl
    rw [e, det_smul, AuxNs312.aux_sym_198, aux_eq_lem_4962 hξ, matrixDetComplexDef_22, card_eq_lem_162]
    simp only [Function.comp]
    push_cast
    ring
  · rw [card_eq_lem_162]
    nlinarith [aux_sym_5335 g, Nat.mul_le_mul_left (aux_decl_564 g) (aux_sym_5335 g), Nat.zero_le (M ^ 2)]

private theorem complex_norm_le_lem_159 (hM : M ≠ 0) (s : AuxNs312 g M) {ξ : Sym2 (Fin g) → ℂ}
    (h : AuxNs734 (1 / (4 * (g + 1).factorial : ℕ)) (aux_decl_145 M ξ)) :
    (∀ b, ‖s.null (aux_decl_145 M ξ) b‖ ≤ aux_sym_7746 g M) ∧
      ∀ f, ‖(((M ^ (8 * aux_decl_564 g) : ℕ) : ℂ) • s.aux_sym_198 (aux_decl_145 M ξ)) f‖ ≤ aux_sym_7746 g M := by
  have aux_sym_7579 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have k := h.aux_sym_178 (by positivity)
  generalize aux_decl_145 M ξ = Ω at h k ⊢
  have aux_sym_2926 : ∀ a t, ‖matrixComplexOptionDef_13 Ω a t‖ ≤ (12 ^ (4 * (g + 1).factorial * g) : ℕ) := fun a t =>
    (norm_le_of_option_lem_2 aux_sym_7579 h a t).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])
  have le : M ^ (8 * aux_decl_564 g) * ((aux_decl_564 g).factorial *
      (12 ^ (4 * (g + 1).factorial * g)) ^ aux_decl_564 g) ^ 4 ≤ aux_sym_7746 g M := by
    unfold aux_sym_7746
    omega
  have aux_sym_6612 : aux_decl_564 g ≠ 0 := Nat.succ_ne_zero _
  generalize 12 ^ (4 * (g + 1).factorial * g) = C at aux_sym_2926 le
  generalize aux_sym_7746 g M = A at le ⊢
  refine ⟨fun b => ?_, fun f => le_trans ?_ (Nat.cast_le.2 le)⟩
  · rw [norm_eq_lem_132 hM _ k, ← aux_eq_lem_4925 k.1]
    exact (aux_sym_2926 _ _).trans (Nat.cast_le.2 (le_trans ((((Nat.le_self_pow aux_sym_6612 C).trans
      (Nat.le_mul_of_pos_left _ (aux_decl_564 g).factorial_pos)).trans (Nat.le_self_pow four_ne_zero _)).trans
        (Nat.le_mul_of_pos_left _ (pow_pos hM.bot_lt _))) le))
  · rw [Pi.smul_apply, norm_smul, aux_lem_9447 hM _ k, Complex.norm_natCast]
    have d : ‖matrixDetComplexDef_22 Ω fun i => aux_sym_283 (s.map (f i))‖ ≤ ((aux_decl_564 g).factorial * C ^ aux_decl_564 g : ℕ) :=
      (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => aux_sym_2926 _ _).trans_eq (by
        rw [card_eq_lem_162, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow])
    rw [Nat.cast_mul, Nat.cast_pow _ 4]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d 4) (Nat.cast_nonneg _)

theorem complex_eq_lem_371 (hL : auxDef_12458 g ≤ M) (h₂ : Even M) : ∃ (S : Type) (_ : Fintype S)
    (X : AuxNs886 (Sym2 (Fin g)) (aux_sym_6119 (Fin g) M) Unit (Frame g M) S (4 * auxDef_4242 g) 0),
      X.AuxNs302 (aux_sym_7746 g M) ∧ (∀ χ, AuxNs1392 χ → X.auxDef_2499 χ (Real.pi / (32 * (g + 1).factorial))) ∧
      X.AuxNs6177 (16 * Real.pi * aux_decl_564 g * g ^ 2 / M ^ 2) ∧ ∃ (s : S) (n : ℂ), ∀ Ω, aux_sym_4990 Ω → ∃ ξ ∈ X.domain,
        X.base s ξ = matrixComplexDef_138 M Ω ∧ X.fibre s ξ = 1 ∧ X.form s ξ = fun f => n * auxDef_8630 M Ω f ^ 4 := by
  have low := fun Ω => norm_exp_le_of_matrix_lem_15 hL (Ω := Ω)
  replace hL : aux_sym_5756 g ≤ M := le_trans (Nat.le_add_right _ _) hL
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold aux_sym_5756; positivity) hL).ne'
  obtain ⟨fin, card⟩ := card_le_lem_189 (g := g) hM AuxNs312.AuxNs90
  let := Fintype.ofFinite {s : AuxNs312 g M // s.AuxNs90}
  have aux_sym_7579 : 4 * (g + 1).factorial ≠ 0 := by positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, AuxNs143 Ω → AuxNs734 (2 / (4 * (g + 1).factorial : ℕ)) Ω :=
    (matrix_complex_lem_24 g).fld_801
  have two : (g + 1) ^ 2 ≤ aux_sym_7746 g M :=
    le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      (show (aux_decl_564 g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) ≤ _ by unfold aux_sym_7746; omega)
  have one : (1 : ℝ) ≤ aux_sym_7746 g M := Nat.one_le_cast.2 (le_trans (Nat.one_le_pow _ _ g.succ_pos) two)
  have unit : ∀ B, AuxNs5558 {ξ | aux_sym_4990 (aux_decl_145 M ξ)} B fun ξ => auxDef_10911 (0 : Sym2 (Fin g) →₀ ℕ) ξ * 1 := fun B =>
    ((AuxNs5558.const IsOfFinOrder.one).congr fun ξ _ => by simp [auxDef_10911]).mono B.zero_le
  let X : AuxNs886 (Sym2 (Fin g)) (aux_sym_6119 (Fin g) M) Unit (Frame g M) {s : AuxNs312 g M // s.AuxNs90}
      (4 * auxDef_4242 g) 0 :=
    { domain := {ξ | aux_sym_4990 (aux_decl_145 M ξ)}
      reduced := {ξ | AuxNs143 (aux_decl_145 M ξ)}
      base := fun s ξ => s.1.null (aux_decl_145 M ξ)
      fibre := fun _ _ => 1
      form := fun s ξ => ((M ^ (8 * aux_decl_564 g) : ℕ) : ℂ) • s.1.aux_sym_198 (aux_decl_145 M ξ)
      denominator := 0
      size := fun ξ => matrixComplexSumDef_3 (aux_decl_145 M ξ)
      isOpen := complex_lem_76
      isPreconnected := complex_lem_195
      fld_1919 := fun ξ hξ => AuxNs143.aux_sym_5808 hξ
      aux_sym_3319 := fun ξ hξ t ht => of_complex_lem_55 hξ ht
      fld_326 := fun s b => ⟨_, aux_sym_9383 hM s.1 b⟩
      fld_516 := fun _ _ => ⟨0, unit 0⟩
      aux_sym_4736 := fun s f => ⟨_, (aux_sym_4736 hM s.1 f).congr fun _ _ => (one_mul _).symm⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨aux_sym_444, rfl⟩ := eq_of_matrix_complex_lem_190 hM k₁.1
        obtain ⟨c, hc, e₁, e₂⟩ := aux_lem_17 h₃ k₃ (M ^ (8 * aux_decl_564 g) : ℕ)
        exact ⟨aux_sym_444, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := aux_lem_15611 h₁
        obtain ⟨t, k₃, k₄⟩ := aux_exists_lem_242 hM h₂ h₁ k₂
        obtain ⟨aux_sym_444, rfl⟩ := eq_of_matrix_complex_lem_190 hM k₁.symm
        obtain ⟨c, hc, e₁, e₂⟩ := aux_lem_17 h₃ k₄ (M ^ (8 * aux_decl_564 g) : ℕ)
        exact ⟨⟨t, k₃⟩, aux_sym_444, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      upper := ⟨M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial), aux_sym_7746 g M,
        {ξ | AuxNs734 (1 / (4 * (g + 1).factorial : ℕ)) (aux_decl_145 M ξ)},
        fun ξ hξ x => le_trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) (im _ hξ x),
        fun ξ hξ => AuxNs734.aux_sym_178 (by positivity) hξ, fun ξ hξ B hB t ht => (im _ hξ).shift aux_sym_7579 hB ht,
        fun s ξ hξ => ⟨(complex_norm_le_lem_159 hM s.1 hξ).1, fun _ => norm_one.trans_le one,
          (complex_norm_le_lem_159 hM s.1 hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := AuxNs143.norm_le_lem_257 hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjective b
        exact ⟨⟨a, hb.trans_eq (norm_eq_lem_132 hM _ (AuxNs143.aux_sym_5808 hξ) a).symm⟩, (), by norm_num⟩
      compact := fun t => ⟨_, complex_compact_mem_of_matrix_lem hM (compact_le_lem_4 g t), fun ξ hξ => hξ.1.aux_sym_5808,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      complex_fld_3 := fun s ξ hξ u _ v hd _ => by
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
  have c₂ : Fintype.card (aux_sym_6119 (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : M ^ (2 * g) ≤ M ^ (2 * g * aux_decl_564 g) :=
    Nat.pow_le_pow_right hM.bot_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have sized : X.AuxNs302 (aux_sym_7746 g M) :=
    { card := ⟨(aux_sym_5335 g).trans two, by unfold aux_sym_7746; omega, Nat.one_le_cast.1 one, by
        rw [Fintype.card_fun, card_eq_lem_162, show Fintype.card (aux_sym_10374 g M) = _ from c₂, ← pow_mul, aux_sym_7746]
        omega, by rw [← Nat.card_eq_fintype_card, aux_sym_7746]; omega⟩
      degree := by simp [X]
      base := fun s a => aux_sym_9383 hM s.1 a
      fibre := fun _ _ => unit _
      form := fun s f => (aux_sym_4736 hM s.1 f).congr fun _ _ => (one_mul _).symm
      upper := fun ξ hξ B hB t ht => by
        have k := (im _ hξ).shift aux_sym_7579 (le_trans (by unfold aux_sym_7746; omega) hB) ht
        exact ⟨AuxNs734.aux_sym_178 (by positivity) k, fun s => ⟨(complex_norm_le_lem_159 hM s.1 k).1,
          fun _ => norm_one.trans_le one, (complex_norm_le_lem_159 hM s.1 k).2⟩⟩ }
  obtain ⟨s, s₁, s₂⟩ := AuxNs312.aux_lem_9833 (g := g) (M := M)
  refine ⟨_, _, X, sized, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    ⟨(1 / 2 * (1 / M ^ 2) ^ aux_decl_564 g) ^ 4, by positivity, fun t ξ hξ => ?_⟩,
    ⟨s, s₁⟩, (M ^ (8 * aux_decl_564 g) : ℕ), fun Ω h_step_54887 => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.aux_sym_6206 χ hχ (aux_decl_185 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (norm_eq_lem_132 hM _ (AuxNs143.aux_sym_5808 hξ) _).trans_le (AuxNs143.norm_exp_le_lem_12 hξ ha)⟩
  · obtain ⟨f, hf⟩ := low _ hξ
    obtain ⟨f, rfl⟩ := t.1.surjective.comp_left f
    refine ⟨f, ?_⟩
    change _ * Real.exp (-(_ * matrixComplexSumDef_3 (aux_decl_145 M ξ))) ≤ ‖((M ^ (8 * aux_decl_564 g) : ℕ) : ℂ) • t.1.aux_sym_198 (aux_decl_145 M ξ) f‖
    rw [norm_smul, aux_lem_9447 hM _ (AuxNs143.aux_sym_5808 hξ), Complex.norm_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (pow_pos hM.bot_lt _)))
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hf 4)
    rw [mul_pow _ (Real.exp _), ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  · obtain ⟨ξ, rfl⟩ := eq_of_matrix_complex_lem_190 hM h_step_54887.1
    exact ⟨ξ, h_step_54887, (s₂ _).1, rfl, congrArg (((M ^ (8 * aux_decl_564 g) : ℕ) : ℂ) • ·) (s₂ _).2⟩

end AuxNs4304
