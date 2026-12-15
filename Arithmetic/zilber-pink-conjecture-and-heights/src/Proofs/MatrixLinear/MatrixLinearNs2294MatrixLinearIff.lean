import Proofs.MatrixLinear.MatrixLinearNs2294MatrixLinearNs1644
import Proofs.ArtinGalois.AArtinGaloisExists
import Proofs.ArtinGalois.AArtinGaloisIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
open Matrix PureShimura.L PureShimura.MatrixLinearNs1452 PureShimura.LT.A Module Submodule
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {L : MatrixMatrixSumStruct n} {Z Z' Z'' : MatrixLinearNs1520 n} {W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)}
theorem matrix_linear_iff_lem_372 (h : ∀ a ∈ Z, mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a) ∈ W) : core_arithmetic_le_lem Z ≤ W := span_le.2 (by
  rintro _ ⟨a, m, rfl⟩
  exact (congrArg (· ∈ W) (funext fun i => Complex.ofReal_ratCast (a i))).mp (h a m))
theorem matrix_linear_iff_lem_140 {a : IsPolynomialRingsEqPred490 n ℚ} : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a) ∈ core_arithmetic_le_lem Z ↔ a ∈ Z := artin_galois_iff_lem_40.trans matrix_linear_iff_lem_854
theorem matrix_linear_mem_lem_410 (a b : IsPolynomialRingsEqPred490 n ℚ) : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (ad L ℚ a *ᵥ b)) = B L (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a)) (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 b)) := by rw [← matrix_linear_eq_lem_6016, inj_eq_lem_266]
theorem matrix_linear_mem_lem_2810 (h : ∀ a ∈ Z, ∀ b ∈ Z', ad L ℚ a *ᵥ b ∈ Z'') : ∀ a ∈ core_arithmetic_le_lem Z, ∀ b ∈ core_arithmetic_le_lem Z', B L a b ∈ core_arithmetic_le_lem Z'' := fun _ m =>
  submodule_iff_lem_90.1 (matrix_linear_iff_lem_372 (W := mvpoly_poly_eq_lem_4 L (core_arithmetic_le_lem Z') (core_arithmetic_le_lem Z'')) (fun a u => submodule_iff_lem_90.2 fun _ v => matrix_linear_iff_lem_372 (W := (core_arithmetic_le_lem Z'').comap (B L _))
    (fun b w => show B L _ _ ∈ _ from matrix_linear_mem_lem_410 (L := L) a b ▸ matrix_linear_iff_lem_140.2 (h a u b w)) v) m)
theorem finrank_eq_lem_294 : finrank ℂ (core_arithmetic_le_lem Z) = finrank ℚ Z := by
  have b := finBasis ℚ Z
  have i : LinearIndependent ℂ fun k => algebraMap ℚ ℂ ∘ (b k).1 :=
    linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' Z.subtype Z.ker_subtype)
  rw [show core_arithmetic_le_lem Z = span ℂ (Set.range fun k => algebraMap ℚ ℂ ∘ (b k).1) from le_antisymm (span_le.2 ?_)
    (span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, (b k).2, rfl⟩)), finrank_span_eq_card i, Fintype.card_fin]
  rintro _ ⟨a, m, rfl⟩
  exact (b.span_eq.ge.trans ((span_le (p := ((span ℂ (Set.range fun k => algebraMap ℚ ℂ ∘ (b k).1)).restrictScalars ℚ).comap
    ((Algebra.linearMap ℚ ℂ).compLeft _ ∘ₗ Z.subtype))).2 (by rintro _ ⟨k, rfl⟩; exact subset_span ⟨k, rfl⟩))) (mem_top (x := ⟨a, m⟩))
section
variable {H : ArtinGaloisNs1828 n l} {s op m ν h} (r : MatrixLinearNs2754 H s op m ν h)
variable (s op h) in
def lin_indep_exists_lem : s ⊕ s ⊕ s → IsPolynomialRingsEqPred490 n ℂ := Sum.elim (h ·) (Sum.elim (artin_galois_le_lem_2990 ·) (artin_galois_le_lem_2990 <| op ·))
theorem exp_le_lem_414 (k : ∀ i, lin_indep_exists_lem s op h i ∈ W) : span ℂ (Set.range (lin_indep_exists_lem s op h)) ≤ W := span_le.2 (Set.range_subset_iff.2 k)
theorem matrix_linear_mem_lem_2396 {x y} (e : x = y) (m : y ∈ W) : x ∈ W := e ▸ m
theorem matrix_linear_ne_zero_lem_556 (σ : LinearRecurrenceNs94) (a : Fin n) : S σ (artin_galois_le_lem_2990 a) = artin_galois_le_lem_2990 a :=
  funext fun i => (Pi.apply_single (fun _ => σ) (fun _ => map_zero σ) _ _ _).trans (by rw [map_one])
theorem lin_indep_eq_zero_lem {a o} (e : H.wt a ≠ 0) : polynomial_rings_exists_lem_10 H o (artin_galois_le_lem_2990 a) = 0 := by
  rw [mvpoly_poly_iff_lem_172, deriv_coeff_nat_deg_eq_lem_10]
  exact Int.cast_eq_zero.2 (by_contra fun z => e (add_eq_right.1 (H.matrixLinearDef_1292 _ _ _ z).symm))
include r
theorem MatrixLinearNs2754.propIndicator : LinearIndependent ℂ (lin_indep_exists_lem s op h) := by
  have c := fun o : s => r.artin_galois_exists_lem_268 o (r.IsMvpolyPolyCoeffNeZeroPred o o.2)
  have d : ∀ o o' : s, op o ≠ o' := fun o o' e => by
    have := e ▸ (c o).core_arithmetic_eq_lem_9840
    by_cases f : o'.1 = o
    · rw [f, (c o).two] at this; omega
    · rw [r.sum_eq_lem_42 o'.2 o.2 f] at this; omega
  refine .of_pairwise_dual_eq_zero_one _ (Sum.elim ((2 : ℂ)⁻¹ • polynomial_rings_exists_lem_10 H ·) (Sum.elim (fun o => .proj o.1) fun o => .proj (op o))) ?_ ?_
  · rintro (o | o | o) (o' | o' | o') e
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (((r.co _).2 _).trans (Int.cast_eq_zero.2 (r.sum_eq_lem_42 o.2 o'.2 fun f => e (by rw [Subtype.ext f]))))
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (lin_indep_eq_zero_lem (r.IsMvpolyPolyCoeffNeZeroPred _ o'.2))
    · exact mul_eq_zero_of_right (2 : ℂ)⁻¹ (lin_indep_eq_zero_lem (c o').matrix_linear_ne_zero_lem_6)
    · exact (r.co _).1 _ (r.IsMvpolyPolyCoeffNeZeroPred _ o.2)
    · exact Pi.single_eq_of_ne (fun f => e (by rw [Subtype.ext f])) _
    · exact Pi.single_eq_of_ne (d o' o).symm _
    · exact (r.co _).1 _ (c o).matrix_linear_ne_zero_lem_6
    · exact Pi.single_eq_of_ne (d o o') _
    · exact Pi.single_eq_of_ne (fun f => e (by
        rw [Subtype.ext (H.one _ _ (add_right_cancel ((f ▸ (c o).matrix_linear_eq_lem_3368).trans (c o').matrix_linear_eq_lem_3368.symm)) (r.IsMvpolyPolyCoeffNeZeroPred _ o.2))])) _
  · rintro (o | o | o)
    · exact (congrArg ((2 : ℂ)⁻¹ * ·) ((r.co _).2 _)).trans (by rw [(c o).two]; norm_num)
    all_goals exact Pi.single_eq_same _ _
theorem MatrixLinearNs2754.matrix_linear_prop_lem_2132 {x} (u : x ∈ IsMatrixLinearExistsPred476 H) : ∀ y ∈ span ℂ (Set.range (lin_indep_exists_lem s op h)), B H.L x y ∈ span ℂ (Set.range (lin_indep_exists_lem s op h)) :=
  fun _ v => mem_comap.1 (exp_le_lem_414 (by
    rintro (o | o | o)
    · exact mem_comap.2 (matrix_linear_mem_lem_2396 (matrix_linear_eq_zero_lem_94 r.σ u (r.co _).1) (zero_mem _))
    · exact mem_comap.2 (matrix_linear_mem_lem_2396 (matrix_eq_lem_1394 u _) (smul_mem _ _ (subset_span ⟨.inr (.inl o), rfl⟩)))
    · exact mem_comap.2 (matrix_linear_mem_lem_2396 (matrix_eq_lem_1394 u _) (smul_mem _ _ (subset_span ⟨.inr (.inr o), rfl⟩)))) v)
theorem MatrixLinearNs2754.core_arithmetic_prop_lem_12 : Lie.Sub H.L (span ℂ (Set.range (lin_indep_exists_lem s op h))) := fun _ u => submodule_iff_lem_90.1 (exp_le_lem_414 (by
  have k : ∀ (o : s) (a : Fin n), a = o ∨ a = op o → artin_galois_le_lem_2990 a ∈ span ℂ (Set.range (lin_indep_exists_lem s op h)) →
      artin_galois_le_lem_2990 a ∈ mvpoly_poly_eq_lem_4 H.L (span ℂ (Set.range (lin_indep_exists_lem s op h))) (span ℂ (Set.range (lin_indep_exists_lem s op h))) := fun o a e v =>
    submodule_iff_lem_90.2 fun _ w => mem_comap.1 (exp_le_lem_414 (by
      have g := smul_mem _ ((m o : ℂ) / 2) (subset_span (R := ℂ) (s := Set.range (lin_indep_exists_lem s op h)) ⟨.inl o, rfl⟩)
      have z : ∀ {y}, y = 0 → y ∈ span ℂ (Set.range (lin_indep_exists_lem s op h)) := fun y => y ▸ zero_mem _
      rintro (o' | o' | o')
      · exact (congrArg (· ∈ _) (det_sum_eq_of_matrix_lem _ _)).mpr (neg_mem (r.matrix_linear_prop_lem_2132 (r.co _).1 _ v))
      all_goals
        by_cases f : o.1 = o'
        swap
        · first | exact z (r.linear_recurrence_eq_lem_320 o.2 o'.2 f e).2.1 | exact z (r.linear_recurrence_eq_lem_320 o.2 o'.2 f e).2.2
        obtain rfl := Subtype.ext f
        rcases e with rfl | rfl <;> first
          | exact z (deriv_mem_lem_10 _)
          | exact (congrArg (· ∈ _) (r.coreArithmeticDef_570 o.2)).mpr g
          | exact (congrArg (· ∈ _) ((det_sum_eq_of_matrix_lem _ _).trans (congrArg (-·) (r.coreArithmeticDef_570 o.2)))).mpr (neg_mem g)) w)
  rintro (o | o | o)
  exacts [submodule_iff_lem_90.2 (r.matrix_linear_prop_lem_2132 (r.co _).1), k o _ (.inl rfl) (subset_span ⟨.inr (.inl o), rfl⟩),
    k o _ (.inr rfl) (subset_span ⟨.inr (.inr o), rfl⟩)]) u)
theorem MatrixLinearNs2754.artinGaloisDef_56 : finrank ℂ (span ℂ (Set.range (lin_indep_exists_lem s op h))) = 3 * finrank ℂ ↥(span ℂ (Set.range (lin_indep_exists_lem s op h)) ⊓ IsMatrixLinearExistsPred476 H) := by
  obtain ⟨π, p1, p0⟩ : ∃ π : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℂ] IsPolynomialRingsEqPred490 n ℂ, (∀ x ∈ IsMatrixLinearExistsPred476 H, π x = x) ∧ ∀ a, H.wt a ≠ 0 → π (artin_galois_le_lem_2990 a) = 0 :=
    ⟨(diagonal fun i => if H.wt i = 0 then (1 : ℂ) else 0).mulVecLin, fun x u => funext fun i => by
      rw [mulVecLin_apply, mulVec_diagonal]
      split_ifs with e
      exacts [one_mul _, (zero_mul _).trans (u i e).symm], fun a e => by
      rw [mulVecLin_apply, diagonal_mulVec_single, if_neg e, zero_mul, Pi.single_zero]⟩
  rw [show span ℂ (Set.range (lin_indep_exists_lem s op h)) ⊓ IsMatrixLinearExistsPred476 H = span ℂ (Set.range (lin_indep_exists_lem s op h ∘ .inl)) from le_antisymm
    (fun x u => (congrArg (· ∈ _) (p1 x (mem_inf.1 u).2)).mp (mem_comap.1 (exp_le_lem_414 ?_ (mem_inf.1 u).1))) (span_le.2 (by
      rintro _ ⟨o, rfl⟩; exact ⟨subset_span ⟨_, rfl⟩, (r.co _).1⟩)), finrank_span_eq_card r.propIndicator,
    finrank_span_eq_card (r.propIndicator.comp _ Sum.inl_injective), Fintype.card_sum, Fintype.card_sum]
  · omega
  rintro (o | o | o)
  · exact mem_comap.2 (matrix_linear_mem_lem_2396 (p1 _ (r.co _).1) (subset_span ⟨o, rfl⟩))
  · exact mem_comap.2 (matrix_linear_mem_lem_2396 (p0 _ (r.IsMvpolyPolyCoeffNeZeroPred _ o.2)) (zero_mem _))
  · exact mem_comap.2 (matrix_linear_mem_lem_2396 (p0 _ (r.artin_galois_exists_lem_268 _ (r.IsMvpolyPolyCoeffNeZeroPred _ o.2)).matrix_linear_ne_zero_lem_6) (zero_mem _))
end
theorem matrix_linear_eq_lem_2978 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) : IsSubmoduleAbsIffPred16 := fun D 𝔱 l H P s op m ν h h_eq_hyp_7248 M r w core_arithmetic_le_lem_4224 IsNormAbsLtPred => by
  have u := (isUnit_iff_isUnit_det _).1 M.un
  have pi : ∀ x, P *ᵥ P⁻¹ *ᵥ x = x := fun x => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  have inj : Function.Injective P.mulVecLin := mulVec_injective_iff_isUnit.2 M.un
  have matrix_linear_le_of_matrix_lem_2 : ∀ x y, B D.L (P *ᵥ x) (P *ᵥ y) = P *ᵥ B H.L x y := fun x y => by rw [artin_galois_eq_lem_5694, artin_galois_eq_lem_5694, mulVec_mulVec, mulVec_mulVec, M.hm]
  have sg : ∀ (σ : LinearRecurrenceNs94) a, (P⁻¹ * P.map σ) a h_eq_hyp_7248 ≠ 0 → S σ (P *ᵥ artin_galois_le_lem_2990 h_eq_hyp_7248) = (P⁻¹ * P.map σ) a h_eq_hyp_7248 • P *ᵥ artin_galois_le_lem_2990 a := fun σ a e => by
    rw [← mulVec_smul, ← (M.sj σ).suppSumDef e ((M.sj σ).matrix_linear_ne_zero_lem_306 e w), ← mulVec_mulVec, pi, artin_galois_eq_of_matrix_lem_80, matrix_linear_ne_zero_lem_556]
  obtain ⟨V, hV⟩ : ∃ V, V = (span ℂ (Set.range (lin_indep_exists_lem s op h))).map P.mulVecLin := ⟨_, rfl⟩
  have sub : Lie.Sub D.L V := by
    rw [hV]
    rintro _ ⟨x, a, rfl⟩ _ ⟨y, b, rfl⟩
    exact ⟨_, r.core_arithmetic_prop_lem_12 x a y b, (matrix_linear_le_of_matrix_lem_2 x y).symm⟩
  have matrix_linear_prop_lem_2132 : ∀ x ∈ core_arithmetic_le_lem 𝔱, ∀ y ∈ V, B D.L x y ∈ V := fun x a => by
    rw [hV, ← pi x]
    rintro _ ⟨y, b, rfl⟩
    exact ⟨_, r.matrix_linear_prop_lem_2132 ((M.matrix_linear_le_lem_378 _).1 ((pi x).symm ▸ a)) y b, (matrix_linear_le_of_matrix_lem_2 _ y).symm⟩
  have v0 : P *ᵥ artin_galois_le_lem_2990 h_eq_hyp_7248 ≠ 0 := fun z => core_arithmetic_le_lem_4224 (by rw [z, map_zero])
  have mem : ∀ σ, S σ (P *ᵥ artin_galois_le_lem_2990 h_eq_hyp_7248) ∈ V := fun σ => by
    obtain ⟨a, e⟩ : ∃ a, (P⁻¹ * P.map σ) a h_eq_hyp_7248 ≠ 0 := by
      by_contra! z
      refine artin_galois_exists_lem_728 (σ := σ) v0 ?_
      rw [artin_galois_eq_of_matrix_lem_80, matrix_linear_ne_zero_lem_556, ← pi (_ *ᵥ _), mulVec_mulVec _ P⁻¹, mulVec_single_one, show (P⁻¹ * P.map σ).col h_eq_hyp_7248 = 0 from funext z, mulVec_zero]
    rw [sg σ a e, hV]
    obtain ⟨o, k, rfl | rfl⟩ := (IsNormAbsLtPred a).2 ⟨σ, e⟩
    exacts [smul_mem _ _ ⟨_, subset_span ⟨.inr (.inl ⟨_, k⟩), rfl⟩, rfl⟩, smul_mem _ _ ⟨_, subset_span ⟨.inr (.inr ⟨_, k⟩), rfl⟩, rfl⟩]
  have min : ∀ W, Lie.Sub D.L W → (∀ σ, S σ (P *ᵥ artin_galois_le_lem_2990 h_eq_hyp_7248) ∈ W) → V ≤ W := fun W a b => by
    have k : ∀ o ∈ s, ∀ c, c = o ∨ c = op o → P *ᵥ artin_galois_le_lem_2990 c ∈ W := fun o i c e =>
      let ⟨σ, f⟩ := (IsNormAbsLtPred c).1 ⟨o, i, e⟩; (W.smul_mem_iff f).1 (sg σ c f ▸ b σ)
    rw [hV, map_le_iff_le_comap, span_le]
    rintro _ ⟨o | o | o, rfl⟩
    · refine (W.smul_mem_iff (r.matrix_abs_lt_lem_2 o.2)).1 ((congrArg (· ∈ W) ?_).mp (a _ (k _ o.2 _ (.inl rfl)) _ (k _ o.2 _ (.inr rfl))))
      exact (matrix_linear_le_of_matrix_lem_2 _ _).trans (by rw [r.coreArithmeticDef_570 o.2, mulVec_smul]; rfl)
    exacts [k _ o.2 _ (.inl rfl), k _ o.2 _ (.inr rfl)]
  obtain ⟨T, hT⟩ := artin_galois_exists_lem_598 a2 fun σ => min (V.comap (S σ)) (artin_galois_mem_lem_276 sub σ) fun ρ => mem (ρ.trans σ)
  have sumDef_200 : mvpoly_poly_eq_lem_10 D.y₀ ∈ core_arithmetic_le_lem 𝔱 := artin_galois_iff_lem_40.2 M.matrix_linear_mem_of_mvpoly_poly_lem_134.1.2.2
  have le : ∀ Z, D.Sub Z → P *ᵥ artin_galois_le_lem_2990 h_eq_hyp_7248 ∈ core_arithmetic_le_lem Z → T ≤ Z := fun Z a b x c =>
    matrix_linear_iff_lem_140.1 (min _ (matrix_linear_mem_lem_2810 a) (fun σ => submodule_matrix_mem_lem_18 σ _ b) (hT ▸ matrix_linear_iff_lem_140.2 c))
  have im : ∀ Z (W : Submodule ℂ _), P *ᵥ artin_galois_le_lem_2990 h_eq_hyp_7248 ∈ core_arithmetic_le_lem Z → (∀ x ∈ Z, mvpoly_poly_eq_lem_10 (ad D.L ℝ D.y₀ *ᵥ matrix_linear_prop_of_prime_lem_26 x) ∈ W) → P *ᵥ artin_galois_le_lem_2990 h_eq_hyp_7248 ∈ W := fun Z W a b => by
    have c : B D.L (mvpoly_poly_eq_lem_10 D.y₀) (P *ᵥ artin_galois_le_lem_2990 h_eq_hyp_7248) ∈ W := matrix_linear_iff_lem_372 (W := W.comap (B D.L _)) (fun x i => show B D.L _ _ ∈ W from inj_eq_lem_266 (L := D.L) _ _ ▸ b x i) a
    rw [← pi (mvpoly_poly_eq_lem_10 D.y₀), matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1394 ((M.matrix_linear_le_lem_378 _).1 ((pi _).symm ▸ sumDef_200)), mulVec_smul] at c core_arithmetic_le_lem_4224
    exact (W.smul_mem_iff (left_ne_zero_of_smul core_arithmetic_le_lem_4224)).1 c
  have n1 : ∀ x ∈ T, ad D.L ℝ D.y₀ *ᵥ matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 T := fun x a => artin_galois_iff_lem_40.1 (by rw [inj_eq_lem_266, hT]; exact matrix_linear_prop_lem_2132 _ sumDef_200 _ (hT ▸ matrix_linear_iff_lem_140.2 a))
  refine ⟨T, ⟨⟨⟨M.matrix_linear_mem_of_mvpoly_poly_lem_134.1.1, fun x a y b => matrix_linear_iff_lem_140.1 (by rw [matrix_linear_mem_lem_410, hT]; exact sub _ (hT ▸ matrix_linear_iff_lem_140.2 a) _ (hT ▸ matrix_linear_iff_lem_140.2 b)), n1⟩,
    fun Z a b => le Z a (im T _ (hT ▸ mem (.refl ℂ)) fun x i => artin_galois_iff_lem_40.2 (b ⟨n1 x i, _, rfl⟩))⟩,
    fun x a y b => matrix_linear_iff_lem_140.1 (by rw [matrix_linear_mem_lem_410, hT]; exact matrix_linear_prop_lem_2132 _ (matrix_linear_iff_lem_140.2 a) _ (hT ▸ matrix_linear_iff_lem_140.2 b)), ?_, ?_⟩, ?_⟩
  · rw [← finrank_eq_lem_294, ← finrank_eq_lem_294, submodule_iff_lem_50, hT, show core_arithmetic_le_lem 𝔱 = (IsMatrixLinearExistsPred476 H).map P.mulVecLin from Submodule.ext fun x =>
      ⟨fun a => ⟨_, (M.matrix_linear_le_lem_378 _).1 ((pi x).symm ▸ a), pi x⟩, fun ⟨y, a, b⟩ => b ▸ (M.matrix_linear_le_lem_378 y).2 a⟩, hV, ← Submodule.map_inf _ inj,
      ← (equivMapOfInjective _ inj _).finrank_eq, ← (equivMapOfInjective _ inj _).finrank_eq, r.artinGaloisDef_56]
  · obtain ⟨Z, z, y, a, b⟩ : ∃ Z, CoreArithmeticNs3762.IsFinrankEqZeroPred D.y₀ 𝔱 Z ∧ ∃ y ∈ matrixLinearDef_666 Z, (P⁻¹ *ᵥ mvpoly_poly_eq_lem_10 y) h_eq_hyp_7248 ≠ 0 := by
      by_contra! z
      have := im ⊤ (LinearMap.ker (LinearMap.proj h_eq_hyp_7248 ∘ₗ P⁻¹.mulVecLin)) (convex_measure_iff_lem_52.2 fun _ => trivial) fun x _ =>
        M.matrix_linear_mem_of_mvpoly_poly_lem_134.2.2.trans (iSup₂_le (a := ((LinearMap.ker (LinearMap.proj h_eq_hyp_7248 ∘ₗ P⁻¹.mulVecLin)).restrictScalars ℝ).comap
          ((Algebra.linearMap ℝ ℂ).compLeft _)) z) ⟨_, rfl⟩
      replace this : (P⁻¹ *ᵥ P *ᵥ artin_galois_le_lem_2990 h_eq_hyp_7248) h_eq_hyp_7248 = 0 := this
      rw [mulVec_mulVec, nonsing_inv_mul _ u, one_mulVec] at this
      simp at this
    exact fun x c => z.2.2.2 x (le Z z.1.1.2.1 (matrix_linear_mem_of_submodule_lem_70 M.σ (W := (core_arithmetic_le_lem Z).comap P.mulVecLin) (fun g i v j =>
      show P *ᵥ _ ∈ core_arithmetic_le_lem Z from matrix_linear_le_of_matrix_lem_2 g v ▸ matrix_linear_mem_lem_2810 z.2.1 _ ((M.matrix_linear_le_lem_378 g).2 i) _ j) (show P *ᵥ _ ∈ core_arithmetic_le_lem Z from (pi _).symm ▸ artin_galois_iff_lem_40.2 a) b w) c)
  rw [hT, hV, map_span]
  refine congrArg _ (Set.ext fun v => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨o | o | o, rfl⟩, rfl⟩
    exacts [⟨_, o.2, .inl rfl⟩, ⟨_, o.2, .inr (.inl rfl)⟩, ⟨_, o.2, .inr (.inr rfl)⟩]
  · rintro ⟨o, k, rfl | rfl | rfl⟩
    exacts [⟨_, ⟨.inl ⟨o, k⟩, rfl⟩, rfl⟩, ⟨_, ⟨.inr (.inl ⟨o, k⟩), rfl⟩, rfl⟩, ⟨_, ⟨.inr (.inr ⟨o, k⟩), rfl⟩, rfl⟩]

end PureShimura.ArtinGaloisNs1838.MatrixLinearNs2294
