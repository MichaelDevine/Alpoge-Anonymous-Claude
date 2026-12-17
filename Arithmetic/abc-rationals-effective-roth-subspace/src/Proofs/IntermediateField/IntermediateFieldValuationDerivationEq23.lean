module
public import Proofs.IntermediateField.IntermediateFieldValuationDerivationEq19
public import Proofs.IntermediateField.IntermediateFieldValuationPolyEqZero
public import Proofs.IntermediateField.IntermediateFieldValuationFinrank7

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace aux_sym_6463.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]
set_option linter.unusedSectionVars false

theorem derivation_eq_lem_39 {t : F} (ht : Transcendental k t) [Algebra.IsSeparable k⟮t⟯ F] :
    ∃ d : Derivation k F F, d t = 1 := by
  obtain ⟨_, _, _, _, _, _, e⟩ := poly_alg_hom_eq_lem_6 ht ‹_›
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := RatFunc k) (nonZeroDivisors (Polynomial k))
  have := Algebra.FormallyEtale.of_isSeparable (RatFunc k) F
  have := Algebra.FormallyEtale.comp (Polynomial k) (RatFunc k) F
  refine ⟨((Algebra.linearMap (Polynomial k) F ∘ₗ
    (KaehlerDifferential.polynomialEquiv k).toLinearMap).liftBaseChange F ∘ₗ
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (Polynomial k) F).symm.toLinearMap).compDer
    (KaehlerDifferential.D k F), ?_⟩
  rw [← (e Polynomial.X).trans (Polynomial.aeval_X t)]
  simp [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem aux_sym_10098 (d : Derivation k F F) (P : aux_sym_360 k F) {f : F} (hf : P.1 f ≤ 1) :
    P.1 (d f) ≤ P.1 (d P.u) := by
  obtain ⟨s, hs⟩ := poly_finset_le_lem_5 (aux_lem_5289 P P.exp_ne_zero_lem_2.2.1) (aux_lem_27349 P P.exp_ne_zero_lem_2.2.1)
  obtain ⟨s1, s2⟩ := hs P (aux_lt_lem_1171 P).le
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ, ∀ f, P.1 f ≤ 1 → P.1 (d f) ≤ WithZero.exp γ := by
    obtain ⟨γ, hγ⟩ := ((s.finite_toSet.insert P.u).image fun g => WithZero.log (P.1 (d g))).bddAbove
    exact ⟨γ, fun f hf => le_of_derivation_poly_lem d P (aux_lt_lem_1171 P).le s1
      (WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert _ _, rfl⟩))
      (fun g hg => WithZero.le_exp_of_log_le (hγ ⟨_, Set.mem_insert_of_mem _ hg, rfl⟩)) hf (s2 f hf)⟩
  have key : ∀ (n : ℕ) f, P.1 f ≤ 1 → P.1 (d f) ≤ max (WithZero.exp (γ - n)) (P.1 (d P.u)) := by
    intro n
    induction n with
    | zero => exact fun f hf => le_max_of_le_left (by simpa using hγ f hf)
    | succ n ih =>
      intro f hf
      obtain ⟨a, g, h1, rfl⟩ := alg_hom_le_lem_32 P hf
      simp only [map_add, d.map_algebraMap, zero_add, d.leibniz, smul_eq_mul]
      refine P.1.map_add_le ?_ (le_max_of_le_right ((map_mul _ _ _).trans_le
        (mul_le_of_le_one_left' h1)))
      rw [map_mul]
      rcases le_max_iff.1 (ih g h1) with c | c
      · refine le_max_of_le_left ((mul_le_mul' P.exp_ne_zero_lem_2.1.le c).trans_eq ?_)
        rw [← WithZero.exp_add]
        congr 1
        push_cast
        ring
      · exact le_max_of_le_right ((mul_le_of_le_one_left' (aux_lt_lem_1171 P).le).trans c)
  by_contra c
  have d0 : P.1 (d f) ≠ 0 := fun z => c (z.trans_le zero_le)
  have := (le_max_iff.1 (key (γ - WithZero.log (P.1 (d f)) + 1).toNat f hf)).resolve_right c
  rw [← WithZero.log_le_iff_le_exp d0] at this
  omega

theorem aux_ne_zero_lem_606 (P : aux_sym_360 k F) {u : F} (hu : P.aux_sym_61 u = 1) : u ≠ 0 ∧ P.1 u = P.1 P.u := by
  have : u ≠ 0 := by
    rintro rfl
    simp [aux_sym_360.aux_sym_61] at hu
  exact ⟨this, by rw [P.aux_eq_lem_12141 this, hu, P.exp_ne_zero_lem_2.1]⟩

theorem eq_of_derivation_lem_737 {d : Derivation k F F} (hd : d ≠ 0) (P : aux_sym_360 k F) [CharZero k] {w : F}
    (hw : P.1 w = 1) {n : ℕ} : P.1 (d (w * P.u ^ (n + 1))) = P.1 P.u ^ n * P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (eq_zero_of_derivation_lem_18 (aux_lem_27349 P P.exp_ne_zero_lem_2.2.1) d e)
  have e : d (w * P.u ^ (n + 1)) = P.u ^ n *
      (algebraMap k F (n + 1) * w * d P.u + P.u * d w) := by
    rw [d.leibniz, d.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_add, map_natCast, map_one]
    push_cast
    ring
  have c : P.1 (algebraMap k F (n + 1) * w * d P.u) = P.1 (d P.u) := by
    rw [map_mul, map_mul, P.2.2 _ (Nat.cast_add_one_ne_zero n), hw, one_mul, one_mul]
  rw [e, map_mul, map_pow, P.1.map_add_eq_of_lt_left, c]
  rw [c, map_mul]
  exact (mul_le_mul_right (aux_sym_10098 d P hw.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (aux_lt_lem_1171 P))

theorem ne_zero_of_derivation_lem_38 {d : Derivation k F F} (hd : d ≠ 0) (P : aux_sym_360 k F) {u : F} (hu : P.aux_sym_61 u = 1) :
    d u ≠ 0 ∧ P.1 (d u) = P.1 (d P.u) := by
  have h2 : d P.u ≠ 0 := fun e => hd (eq_zero_of_derivation_lem_18 (aux_lem_27349 P P.exp_ne_zero_lem_2.2.1) d e)
  have h1 : P.1 (u / P.u) = 1 := by
    rw [map_div₀, (aux_ne_zero_lem_606 P hu).2, div_self ((P.1.ne_zero_iff).2 (aux_ne_zero_lem_946 P))]
  refine ⟨fun e => hd (eq_zero_of_derivation_lem_18 (aux_lem_27349 P hu) d e), ?_⟩
  rw [← div_mul_cancel₀ u (aux_ne_zero_lem_946 P), d.leibniz, smul_eq_mul, smul_eq_mul,
    P.1.map_add_eq_of_lt_left, map_mul, h1, one_mul]
  rw [map_mul, map_mul, h1, one_mul]
  exact (mul_le_mul_right (aux_sym_10098 d P h1.le) _).trans_lt
    (mul_lt_of_lt_one_left ((P.1.pos_iff).2 h2) (aux_lt_lem_1171 P))

theorem aux_ne_zero_lem_975 [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {f : F}
    (hf : Transcendental k f) : d f ≠ 0 := fun e => by
  have := aux_lem_9664 hf
  have : CharZero k⟮f⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact hd (eq_zero_of_derivation_lem_18 inferInstance d e)

theorem exists_of_derivation_lem_6 {d : Derivation k F F} (hd : d ≠ 0) : ∃ W, AuxNs5102 d W := by
  obtain ⟨t, t₁, t₂⟩ := aux_lem_1681 (k := k) (F := F)
  obtain ⟨s, hs⟩ := poly_finset_le_lem_5 t₁ t₂
  have t0 : d t ≠ 0 := fun e => hd (eq_zero_of_derivation_lem_18 t₂ d e)
  have fin : ∀ f : F, {P : aux_sym_360 k F | ¬ P.1 f ≤ 1}.Finite := fun f => by
    rcases eq_or_ne f 0 with rfl | aux_sym_1305
    · simp
    exact (aux_lem_573 aux_sym_1305).subset fun P hP e => hP e.le
  refine ⟨Finsupp.ofSupportFinite (fun P => -P.aux_sym_61 (d P.u)) ((((fin t).union
    (s.finite_toSet.biUnion fun g _ => fin (d g))).union (aux_lem_573 t0)).subset fun P hP => ?_),
    fun P => rfl⟩
  by_contra c
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not] at c
  obtain ⟨s1, s2⟩ := hs P c.1.1
  exact hP (show -P.aux_sym_61 (d P.u) = 0 by
    rw [aux_sym_360.aux_sym_61, (le_of_derivation_poly_lem d P c.1.1 s1 c.2.le c.1.2 (aux_lt_lem_1171 P).le (s2 _ (aux_lt_lem_1171 P).le)).antisymm
      (c.2.ge.trans (aux_sym_10098 d P c.1.1)), WithZero.log_one, neg_neg])

theorem aux_lem_7055 {W D : aux_sym_4569 k F} (h : AuxNs171 (W + D)) (hD : D ∈ submoduleDef_46 k F) : AuxNs171 W := fun E => by
  rw [h E, add_sub_right_comm, aux_eq_lem_2015 hD]

theorem AuxNs5102.aux_decl_273 [CharZero k] {d : Derivation k F F} (hd : d ≠ 0) {W : aux_sym_4569 k F}
    (h : AuxNs5102 d W) : AuxNs171 W := by
  classical
  obtain ⟨t, ht, -⟩ := aux_lem_1681 (k := k) (F := F)
  have t0 := aux_ne_zero_lem_975 hd ht
  have : aux_sym_6047 k (RatFunc k) := ⟨RatFunc.X, RatFunc.transcendental_X, by
    rw [RatFunc.adjoin_X]
    exact Module.Finite.of_surjective (Algebra.linearMap _ _) fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  let φ : RatFunc k →ₐ[k] F := (k⟮t⟯.val).comp (RatFunc.algEquivOfTranscendental t ht)
  have h_step_23516 : φ RatFunc.X = t := by simp [φ]
  obtain ⟨h_step_36316, W₀, h₀⟩ := linear_map_lem_14 (k := k) (F := RatFunc k)
  obtain ⟨e, e₁, e₂⟩ := alg_hom_option_eq_lem_2 (RatFunc.adjoin_X (K := k))
  have aux_sym_6713 := aux_eq_zero_lem_772 (RatFunc.adjoin_X (K := k))
  have dg : (W₀ + 2 • aux_sym_283 (e none)).degree = 0 := by simp [h₀.aux_decl_273.aux_sym_377.1, aux_sym_6713]
  obtain ⟨f, aux_sym_1305, hf⟩ := aux_iff_lem_650.1 (aux_mem_lem_1604 dg (by
    have := aux_sym_2536 (W₀ + 2 • aux_sym_283 (e none))
    rw [dg, aux_sym_6713] at this
    omega))
  have key : ∀ (Q : aux_sym_360 k F) (π : RatFunc k), ((aux_sym_328.aux_sym_378 φ).aux_sym_81 Q).aux_sym_61 π = 1 →
      Q.aux_sym_61 (d (φ π)) = (aux_sym_328.aux_sym_378 φ).e Q - 1 - W Q := fun Q π hπ => by
    have o : Q.aux_sym_61 (φ π) = (aux_sym_328.aux_sym_378 φ).e Q := ((aux_sym_328.aux_sym_378 φ).aux_eq_lem_12350 Q π).trans (by rw [hπ, mul_one])
    obtain ⟨n, hn⟩ := Int.eq_succ_of_zero_lt ((aux_sym_328.aux_sym_378 φ).aux_sym_1729 Q)
    have p0 : φ π ≠ 0 := (_root_.map_ne_zero φ).2 (aux_ne_zero_lem_606 _ hπ).1
    have u0 := pow_ne_zero (n + 1) (aux_ne_zero_lem_946 Q)
    have := eq_of_derivation_lem_737 hd Q (w := φ π / Q.u ^ (n + 1)) (n := n) (by
      rw [map_div₀, Q.aux_eq_lem_12141 p0, o, hn, map_pow, Q.exp_ne_zero_lem_2.1, ← WithZero.exp_nsmul,
        div_eq_one_iff_eq WithZero.exp_ne_zero]
      simp)
    rw [div_mul_cancel₀ _ u0, ← map_pow, ← map_mul] at this
    rw [aux_sym_360.aux_sym_61, this, ← aux_sym_360.aux_sym_61, Q.aux_lem_136 (pow_ne_zero _ (aux_ne_zero_lem_946 Q)) (ne_zero_of_derivation_lem_38 hd Q Q.exp_ne_zero_lem_2.2.1).1,
      ← zpow_natCast, Q.aux_eq_lem_11419, Q.exp_ne_zero_lem_2.2.1, h Q, hn]
    ring
  obtain ⟨ω, hω⟩ := exists_of_linear_map_lem (aux_sym_328.aux_sym_378 φ) h₀ (W := W + (aux_sym_3308 k (d t) + aux_sym_3308 k (φ f))) fun Q => by
    have a := congrArg (· ((aux_sym_328.aux_sym_378 φ).aux_sym_81 Q)) hf
    have b : Q.aux_sym_61 (φ f) = _ := (aux_sym_328.aux_sym_378 φ).aux_eq_lem_12350 Q f
    simp only [aux_eq_lem_1001, Finsupp.add_apply] at a ⊢
    rw [b, a]
    obtain ⟨o, ho⟩ := e.surjective ((aux_sym_328.aux_sym_378 φ).aux_sym_81 Q)
    cases o with
    | none =>
      have aux_sym_2679 : t ≠ 0 := fun z => t0 (by simp [z])
      have c := key Q RatFunc.X⁻¹ (by rw [← ho, ← zpow_neg_one, aux_sym_360.aux_eq_lem_11419, e₁]; rfl)
      have c' : Q.aux_sym_61 t = -(aux_sym_328.aux_sym_378 φ).e Q := 
        h_step_23516 ▸ ((aux_sym_328.aux_sym_378 φ).aux_eq_lem_12350 Q RatFunc.X).trans (by rw [← ho, e₁, mul_neg_one])
      rw [map_inv₀, h_step_23516, d.leibniz_inv, smul_eq_mul, neg_mul, aux_sym_360.aux_sym_61, Valuation.map_neg, ← aux_sym_360.aux_sym_61,
        Q.aux_lem_136 (pow_ne_zero _ (inv_ne_zero aux_sym_2679)) t0, inv_pow, ← zpow_natCast, ← zpow_neg,
        Q.aux_eq_lem_11419, c'] at c
      simp only [← ho, Finsupp.smul_apply, Finsupp.single_eq_same]
      push_cast at c ⊢
      simp only [nsmul_eq_mul]
      push_cast
      linarith
    | some x =>
      have c := key Q (RatFunc.X - algebraMap k _ x) (by
        rw [← ho, ← aux_eq_lem_1001, e₂]
        simp)
      rw [map_sub, h_step_23516, φ.commutes, map_sub, d.map_algebraMap, sub_zero] at c
      simp only [← ho, Finsupp.smul_apply]
      rw [Finsupp.single_eq_of_ne (by simp)]
      simp only [smul_zero, add_zero]
      linarith
  exact aux_lem_7055 hω.aux_decl_273 (add_mem (aux_iff_lem_650.2 ⟨_, t0, rfl⟩)
    (aux_iff_lem_650.2 ⟨_, (_root_.map_ne_zero φ).2 aux_sym_1305, rfl⟩))

end aux_sym_6463.V

end
