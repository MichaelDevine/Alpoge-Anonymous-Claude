import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixComputableExists
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticIffPart3
import Proofs.ArtinGalois.CoreArithmeticNs2522NormIff38

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Module NumberField IntermediateField SchemesCurvesGaloisNs4 ArtinGaloisNs790.ArtinGaloisNs2322 LinearRecurrenceNs142.LinearRecurrenceNatNs8
open private MatrixLinearNs54.core_arithmetic_prop_of_card_lem_40 MatrixLinearNs2824.core_arithmetic_prop_of_card_lem_40 CoreArithmeticNs2958.core_arithmetic_exists_of_matrix_lem from Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart9

def IsFinrankComputableExistsPred : Prop := ∀ [Primcodable AlgebraicNumbers], IsComputableEqPred28 →
  ∃ R : ℕ × (AlgebraicNumbers × AlgebraicNumbers) × ℕ → List ArtinGaloisStruct642, Computable R ∧ ∀ (E b : ℕ) (α : AlgebraicNumbers) [NumberField ℚ⟮α⟯] (δ : 𝓞 ℚ⟮α⟯),
    (∀ x ∈ R (E, (α, (δ : ℚ⟮α⟯)), b), ∃ A : SchemesCurvesNs602 ℚ⟮α⟯, AbsStruct18 b (δ : ℚ⟮α⟯) A ∧ CoreArithmeticNs3336 x A) ∧
      ∀ M C, IsWittSubspaceNeZeroPred26 M C → (∀ g, polynomialRingsDef_776 g ∣ M g) → artinGaloisDef_1416 M C b ≤ E → finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 →
        ∀ A : SchemesCurvesNs602 ℚ⟮α⟯, AbsStruct18 b (δ : ℚ⟮α⟯) A → ∃ x ∈ R (E, (α, (δ : ℚ⟮α⟯)), b), CoreArithmeticNs3336 x A

theorem artin_galois_exists_of_matrix_lem_6 {κ : Type} [Fintype κ] [DecidableEq κ] (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) :
    ∃ t, CoreArithmeticNs2872 j E t := by
  obtain ⟨s, hs⟩ : (matrixMatrixDef_220 j).toAddSubgroup.toIntSubmodule.FG := IsNoetherian.noetherian _
  refine ⟨s.sup fun T => (matrixMatrixDef_10 E T).toNat, fun T hT => ⟨1, one_ne_zero, ?_⟩⟩
  rw [one_smul]
  refine AddSubgroup.closure_mono (h := s) (fun S hS => ?_) ?_
  · exact ⟨hs.le (Submodule.subset_span hS), (Int.self_le_toNat _).trans
      (Nat.cast_le.2 (Finset.le_sup (f := fun T => (matrixMatrixDef_10 E T).toNat) hS))⟩
  · rw [← Submodule.span_int_eq_addSubgroupClosure, hs]
    exact hT

theorem artin_galois_prop_of_discr_finrank_lem {K : AlgClosureLoc10} [NumberField K] (A : SchemesCurvesNs602 K) : IsArtinGaloisExistsPred398 A := fun e g F => by
  obtain rfl := F.dim_eq
  obtain ⟨n, good⟩ := (core_arithmetic_eq_lem_4054 K A).1
  obtain ⟨Ω, fac, -⟩ := abelian_heights_exists_of_discr_finrank_lem_2 (finrank ℚ K + dim A) (n + finrank ℚ K + (discr K).natAbs) K A _ _ _ _
    le_self_add le_add_self ⟨by omega, le_add_self⟩ (fun w E l => good w E (by omega)) F.val_fld_6328
  obtain ⟨j, convex_measure_exists_lem_240, pr⟩ := matrix_linear_exists_of_matrix_lem_58 fac.1
  obtain ⟨t, span⟩ := artin_galois_exists_of_matrix_lem_6 j (-J _ ℤ)
  replace span := span.mono (le_self_add (b := Fintype.card (Fin (8 * dim A) ⊕ Fin (8 * dim A))))
  obtain ⟨H, -, f⟩ := MatrixCardStruct
  obtain ⟨I, -, i⟩ := matrix_linear_eq_lem_11576 MatrixCardStruct10
  obtain ⟨χ, hχ⟩ := (matrix_linear_eq_lem_10028 K).1
  obtain ⟨d, d₀, dual⟩ : ∃ d, 0 < d ∧ CoreArithmeticNs522 F.complex d := ⟨_, Nat.factorial_pos _,
    MatrixLinearNs2824.core_arithmetic_prop_of_card_lem_40 fac F.val_fld_1082 F.kernel convex_measure_exists_lem_240 (MatrixLinearNs54.core_arithmetic_prop_of_card_lem_40 pr le_add_self span)⟩
  obtain ⟨k, k₀, E, hE⟩ : ∃ k, 0 < k ∧ ∃ E, MatrixLinearNs780 F.complex E k := ⟨_, by positivity,
    CoreArithmeticNs2958.core_arithmetic_exists_of_matrix_lem (fac.matrix_linear_prop_of_matrix_lem_76 convex_measure_exists_lem_240 (Nat.factorial_ne_zero _)
      (f _ j _ _ le_add_self pr span)) (Nat.factorial_ne_zero _) F.val_fld_1082 F.kernel⟩
  obtain ⟨E', h_exp_le_hyp_114, inv⟩ := i _ _ F.complex F.law χ E (d + k + Fintype.card (ConvexMeasureNs60 (dim A))) le_add_self
    (dual.polynomial_rings_eq_lem_88 (Nat.dvd_factorial d₀ (by omega))) (hE.polynomial_rings_eq_lem_88 (Nat.dvd_factorial k₀ (by omega)))
    (matrix_linear_eq_lem_11408 K A e _ F χ hχ E _ hE) fun s a ha => (core_arithmetic_eq_lem_21912 K A A e _ F F a ha).1 s
  exact ⟨_, F.core_arithmetic_prop_lem_2340 hχ h_exp_le_hyp_114 (Nat.factorial_ne_zero _) inv⟩

theorem CoreArithmeticNs1858.artin_galois_dvd_of_discr_finrank_lem {β : ℕ → ℕ} (hβ : ∀ n, β n ≤ n) (s : CoreArithmeticNs1858 β) :
    ∃ H : ℕ × ℕ → ℕ, Computable H ∧
    ∀ (K : AlgClosureLoc10) [NumberField K] n N (A : SchemesCurvesNs602 K), 2 ≤ n → n ≤ N → finrank ℚ K ≤ min (β N) n → (discr K).natAbs ≤ n →
      IsArtinGaloisLePred30 (β N) n A → ∃ k m, ∃ c : ArtinGaloisNs2698 (dim A) k m,
        9 ∣ k ∧ c.CoreArithmeticModelNs K n ∧ c.ConvexMeasurePermNs (H (n, N)) ∧ c.ArtinGaloisNs138 A := by
  obtain ⟨k, hk, complex_analytic_ne_zero_lem_6, covers⟩ := (core_arithmetic_eq_lem_19332 matrix_linear_eq_lem_10028 (core_arithmetic_prop_lem_3086 hβ core_arithmetic_eq_lem_21912 matrix_linear_eq_lem_11408
    (core_arithmetic_eq_lem_4504 hβ s) (matrix_linear_eq_lem_11576 MatrixCardStruct10))).core_arithmetic_prop_of_computable_lem 6
  obtain ⟨B, hB, abelian_heights_eq_zero_lem_152⟩ := core_arithmetic_eq_lem_20386 hβ (core_arithmetic_prop_lem_2268 hβ matrix_le_lem_88 finrank_matrix_ne_zero_lem s)
  obtain ⟨r, hr, e₁⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ N, wittSubspaceDef_174 N (16 * (k N).factorial) = r N :=
    ⟨_, by unfold wittSubspaceDef_174; fun_prop, fun _ => rfl⟩
  obtain ⟨l, hl, e₂⟩ : ∃ l : ℕ → ℕ, Computable l ∧ ∀ N, abelianHeightsDef_582 N (k N).factorial = l N :=
    ⟨_, by simp only [abelianHeightsDef_582, e₁]; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, e₃⟩ : ∃ b : ℕ → ℕ, Computable b ∧ ∀ N, B N (l N) = b N := ⟨_, hB.comp .id hl, fun _ => rfl⟩
  obtain ⟨t, ht, e₄⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ N, abelianHeightsDef_662 (b N) (b N) = t N :=
    ⟨_, by unfold abelianHeightsDef_662; fun_prop, fun _ => rfl⟩
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ × ℕ → ℕ, Computable D ∧ ∀ x : ℕ × ℕ, IsAbelianHeightsNeZeroPred42 x.2 x.1 (k x.2).factorial (b x.2) +
      x.1 * b x.2 * (2 * abelianHeightsDef_582 x.2 (k x.2).factorial ^ 2) + b x.2 = D x := by
    refine ⟨_, ?_, fun _ => rfl⟩
    simp only [IsAbelianHeightsNeZeroPred42, e₁, e₂, e₄]
    unfold abelianHeightsDef_662
    fun_prop
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ × ℕ → ℕ, Computable H ∧ ∀ x, 3 ^ (D x * D x) = H x := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun x => (H x * H x) ^ H x * 2 ^ H x * H x ^ H x + H x + ((k x.2).factorial + D x + D x), by fun_prop,
    fun K _ n N A hn le hd matrix_linear_eq_lem_10600 ⟨d₂, good⟩ => ?_⟩
  obtain ⟨d₁, d₃⟩ := le_min_iff.1 hd
  have hK := And.intro (d₃.trans le) (matrix_linear_eq_lem_10600.trans le)
  have prop_fld_1442 := fun w E (o : N < CoreArithmeticNs40.p E) => good w E (le.trans_lt o)
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AlgebraicNumbers →+* ℂ := (IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((matrix_linear_eq_lem_10028 K).2 A e).1
  obtain ⟨X, cover⟩ := covers N K A e _ F d₁ d₂ hK prop_fld_1442
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := abelian_heights_eq_zero_lem_152 N (abelianHeightsDef_582 N (k N).factorial) K A e _ F d₁ d₂ hK prop_fld_1442 _
    (abelianHeightsDef_582 (dim A) (k N).factorial) X (by unfold abelianHeightsDef_582 wittSubspaceDef_174; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (abelian_heights_le_lem_1034 (by omega) (d₂.trans (hβ N)))))
    ((dvd_mul_right _ _).mul_right _) cover
  rw [e₂, e₃] at h low
  obtain ⟨m, C, p, q, u, -⟩ := CoreArithmeticNs2522.core_arithmetic_prop_of_discr_finrank_lem matrix_linear_eq_lem_10028 core_arithmetic_eq_lem_21912 core_arithmetic_eq_lem_18782 submodule_sum_ne_zero_lem cover
    (d₂.trans (hβ N)) hn d₃ ((artin_galois_eq_lem_8414 K n).2 fun p _ lt q => lt.not_ge ((Nat.le_of_dvd
      (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans matrix_linear_eq_lem_10600)) ⟨le_rfl, good⟩ c₀ h low (eq (n, N))
        (eq' (n, N))
  exact ⟨_, m, C, .trans (by decide) (Nat.factorial_dvd_factorial (complex_analytic_ne_zero_lem_6 N)), p, q, u⟩

theorem computable_sum_mem_lem_16 {α : Type} [Primcodable α] {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Computable n)
    (hf : Computable₂ f) : Computable fun a => ∑ i ∈ Finset.range (n a), f a i :=
  (computable_eq_lem_1308 (map (computable_eq_lem_14 hn) hf)).of_eq fun a => by
    induction n a <;> simp [List.range_succ, Finset.sum_range_succ, *]

theorem computable_prop_lem_94 {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hM : Computable M) (hC : Computable₂ C) :
    Computable (artinGaloisDef_1416 M C) := by
  have p : Computable coreArithmeticDef_1242 := by
    unfold coreArithmeticDef_1242
    fun_prop
  have n : Computable fun b : ℕ => 32 * b + 1 := by fun_prop
  have d : Computable ArtinGaloisNs2628.IsFinrankNeZeroPred := by
    unfold ArtinGaloisNs2628.IsFinrankNeZeroPred
    fun_prop
  have D := d.comp (add p (computable_sum_mem_lem_16 n (hM.comp .snd).to₂))
  have q : Computable fun x : ℕ × ℕ => M x.2 ^ x.2 := pow (hM.comp .snd) .snd
  exact add D (computable_sum_mem_lem_16 n (add (mul (mul q q) (mul q q))
    (computable_sum_mem_lem_16 (add (D.comp .fst) (.const 1)) (hC.comp (snd .fst) .snd).to₂)).to₂)

theorem artin_galois_eq_lem_3452 : IsFinrankComputableExistsPred := by
  intro _ field
  obtain ⟨β, hβ, s, abs_le_lem_2164⟩ := matrix_linear_eq_lem_11928
  obtain ⟨H, hH, complete⟩ := s.artin_galois_dvd_of_discr_finrank_lem hβ
  obtain ⟨R, hR, search⟩ := artin_galois_eq_lem_6634 (fun f => core_arithmetic_eq_lem_12988 f) field
  obtain ⟨N, hN, level⟩ := schemes_curves_exists_of_scheme_lem_6 field
  have π : Computable fun x : (ℕ × (AlgebraicNumbers × AlgebraicNumbers) × ℕ) × ℕ => x.1.2 := snd .fst
  refine ⟨_, ArtinGaloisNs50.computable_eq_lem_644 (computable_eq_lem_14 (add (snd .snd) (.const 1))) (hR.comp (((computable_eq_lem_10 π).pair (hN.comp π)).pair
    (Computable.snd.pair (hH.comp ((hN.comp π).pair (add (hN.comp π) (computable_eq_lem_10 .fst))))))), fun E b α _ x => ?_⟩
  obtain ⟨h₂, h₃, matrix_linear_eq_lem_10600, matrix_linear_mem_of_mvpoly_poly_lem_134⟩ := level α (x : ℚ⟮α⟯) b
  have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgebraicNumbers) = 2 * ((x : ℚ⟮α⟯) : AlgebraicNumbers) := rfl
  have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : AlgebraicNumbers) = 3 * ((x : ℚ⟮α⟯) : AlgebraicNumbers) := rfl
  refine ⟨fun y hy => ?_, fun M C θ d p deg o A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, m, c, nine, valid, test, test', polynomialRingsDef_824⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, h_step_hyp_35862, -⟩ := valid.core_arithmetic_exists_of_discr_finrank_lem
    rw [← two] at test
    rw [← three] at test'
    exact ⟨A, ⟨dim.trans_le (Nat.lt_succ_iff.1 (List.mem_range.1 hg)), (norm_iff_lem_38 x).2
      ⟨(valid.core_arithmetic_iff_lem_972 h_step_hyp_35862 x).1 test,
        (valid.norm_iff_lem_74 nine (fun B _ _ => artin_galois_prop_of_discr_finrank_lem B) h_step_hyp_35862 x).1 test'⟩⟩, polynomialRingsDef_824 A h_step_hyp_35862⟩
  · have hb := abs_le_lem_2164 M C θ d b _ (le_add_right h₃) (le_add_left p)
    obtain ⟨p, q⟩ := (norm_iff_lem_38 x).1 good.2
    obtain ⟨k, m, c, nine, valid, small, h_step_hyp_35862⟩ := complete _ _ _ A h₂ le_self_add
      (le_min (deg.trans hb) (deg.trans h₃)) matrix_linear_eq_lem_10600 ⟨good.1.trans hb, fun w E l => p w E
        (le_antisymm (combinatorics_graph_le_of_fin_place_lem_2 (E.e.comp (algebraMap ℚ⟮α⟯ AlgebraicNumbers)) (2 * x)) (two ▸ matrix_linear_mem_of_mvpoly_poly_lem_134 _ E.e (by simpa using o) l))⟩
    have test := (valid.core_arithmetic_iff_lem_972 h_step_hyp_35862 x).2 p
    have test' := (valid.norm_iff_lem_74 nine (fun B _ _ => artin_galois_prop_of_discr_finrank_lem B) h_step_hyp_35862 x).2 q
    rw [two] at test
    rw [three] at test'
    obtain ⟨y, hy, polynomialRingsDef_824⟩ := (search α _ _ _ _).2 k m c nine valid test test' small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, polynomialRingsDef_824 A h_step_hyp_35862⟩

end CoreArithmeticNs2522
