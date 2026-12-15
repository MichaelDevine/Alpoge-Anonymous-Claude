import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticComputable

namespace CoreArithmeticNs2522

variable {β : ℕ → ℕ}

section
open Matrix SchemesCurvesGaloisNs4
open private CoreArithmeticNs522.polynomial_rings_eq_lem_88 MatrixLinearNs780.polynomial_rings_eq_lem_88 MatrixLinearNs54.core_arithmetic_prop_of_card_lem_40 MatrixLinearNs2824.core_arithmetic_prop_of_card_lem_40
  CoreArithmeticNs2958.core_arithmetic_exists_of_matrix_lem from Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart9

theorem core_arithmetic_eq_lem_4504 (hβ : ∀ n, β n ≤ n) (s : CoreArithmeticNs1858 β) : IsComputableExistsPred172 β := by
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨H, hH, f⟩ := MatrixCardStruct
  let t : ℕ → ℕ := fun n => S n + 16 * n
  have ht : Computable t := by fun_prop
  have hs : Computable fun n => t n * t n := LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul ht ht
  have hk : Computable fun n => (H (t n)).factorial := LinearRecurrenceNs142.LinearRecurrenceNatNs8.factorial_2 (hH.comp ht)
  refine ⟨fun n => (t n * t n).factorial * (t n * t n * (t n * t n) + 1) ^ (t n * t n) +
    (H (t n)).factorial * (H (t n)).factorial, LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul (LinearRecurrenceNs142.LinearRecurrenceNatNs8.factorial_2 hs)
      (LinearRecurrenceNs142.LinearRecurrenceNatNs8.pow (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul hs hs) (.const 1)) hs)) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.mul hk hk),
    fun n K _ A e g F hb hd hK good => ?_⟩
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, convex_measure_exists_lem_240, span⟩ := s n K A _ _ _ _ hb hd hK good F.val_fld_6328
  replace hd := hd.trans (hβ n)
  obtain ⟨j', schemes_curves_exists_of_inj_lem, pr⟩ := matrix_linear_exists_of_matrix_lem_58 fac.1
  obtain rfl : j = j' := convex_measure_exists_lem_240.witt_subspace_prop_lem_2 (convex_measure_exists_lem_240.1.trans schemes_curves_exists_of_inj_lem.1.symm)
  have card : Fintype.card (Fin (8 * SchemesCurvesGaloisNs4.dim A) ⊕ Fin (8 * SchemesCurvesGaloisNs4.dim A)) ≤ t n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact le_add_left (by omega)
  replace span : CoreArithmeticNs2872 j (-J _ ℤ) (t n) := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (Nat.le_add_right _ _)))) h.2⟩
  exact ⟨CoreArithmeticNs522.polynomial_rings_eq_lem_88 (MatrixLinearNs2824.core_arithmetic_prop_of_card_lem_40 fac F.val_fld_1082 F.kernel convex_measure_exists_lem_240 (MatrixLinearNs54.core_arithmetic_prop_of_card_lem_40 pr card span))
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)), (CoreArithmeticNs2958.core_arithmetic_exists_of_matrix_lem
      (fac.matrix_linear_prop_of_matrix_lem_76 convex_measure_exists_lem_240 (Nat.factorial_ne_zero _) (f _ j _ _ card pr span))
      (Nat.factorial_ne_zero _) F.val_fld_1082 F.kernel).imp
      fun E h => MatrixLinearNs780.polynomial_rings_eq_lem_88 h (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

theorem core_arithmetic_prop_lem_3086 (hβ : ∀ n, β n ≤ n) (l : SchemesCurvesNs18) (c : IsSchemesCurvesEqPred280)
    (b : IsComputableExistsPred172 β) (i : IsMatrixComputableCardExistsPred) : IsComputableExistsPred26 β := by
  obtain ⟨H, hH, b⟩ := b
  obtain ⟨I, hI, i⟩ := i
  refine ⟨fun n => I (H n + 2 * n), hI.comp (by fun_prop), fun n K _ A e g F hb hg hK good χ hχ => ?_⟩
  obtain ⟨hd, E, hE⟩ := b n K A e g F hb hg hK good
  replace hg := hg.trans (hβ n)
  have hdvd : (H n).factorial ∣ (H n + 2 * n).factorial := Nat.factorial_dvd_factorial (Nat.le_add_right _ _)
  exact i _ _ F.complex F.law χ E _ (by simp; omega) (CoreArithmeticNs522.polynomial_rings_eq_lem_88 hd hdvd) (MatrixLinearNs780.polynomial_rings_eq_lem_88 hE hdvd)
    (c K A e g F χ hχ E _ hE) fun s a ha => (l K A A e g F F a ha).1 s

end

section
open Matrix NumberField Module ArtinGaloisNs2628 ArtinGaloisNs790 CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 CoreArithmeticNs3620

theorem core_arithmetic_prop_lem_2268 (hβ : ∀ n, β n ≤ n) (f : IsMatrixComputableExistsPred) (q : IsFinrankMatrixComputableExistsPred) (s : CoreArithmeticNs1858 β) :
    IsComputableExistsPred202 β := by
  obtain ⟨F, hF, f⟩ := f
  obtain ⟨Q, hQ, q⟩ := q
  obtain ⟨S, hS, s⟩ := s
  have := computable_eq_lem_78
  have hH : Computable fun x : ℕ × ℕ => Q (computableDef_24 (x.1 + 8 + x.2.factorial) + S x.1 +
      (9 * x.1 + (F (S x.1 + 16 * x.1 + x.2)).factorial)) := by
    generalize computableDef_24 = p at this ⊢
    fun_prop
  refine ⟨fun n k => Q (computableDef_24 (n + 8 + k.factorial) + S n + (9 * n + (F (S n + 16 * n + k)).factorial)),
    hH, fun n k K _ A σ U t u hb hA hK good x Ω ⟨h_step_hyp_61992, N, hN, ker, exp⟩ => ?_⟩
  obtain ⟨W, j, factor, low, convex_measure_exists_lem_240, span⟩ := s n K A σ U t u hb hA hK good x
  replace hb := hb.trans (hβ n)
  replace hA := hA.trans (hβ n)
  have inside := f _ _ (S n + 16 * n + k) _ W j Ω (by omega) factor convex_measure_exists_lem_240 (span.mono (by omega))
    ⟨h_step_hyp_61992, N, hN, ker, fun v core_arithmetic_eq_lem_15176 => by
      obtain ⟨a, ha⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left k (S n + 16 * n))
      rw [ha, mul_nsmul]
      exact nsmul_mem (exp v core_arithmetic_eq_lem_15176) a⟩
  have k₀ := k.factorial_ne_zero
  obtain ⟨T, out, -⟩ := coprime_exists_of_sum_lem K n
  obtain ⟨_, ε, _, _, X, ρ, B, rfl, -, r⟩ := schemes_curves_prop_of_matrix_lem_2 (A := IsNormLePred22 A) (g := SchemesCurvesGaloisNs4.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_step_hyp_61992 hN k₀ (fun z o => (ker z o).imp fun _ => Eq.symm)
    fun m => (u.map_nsmul _ _).symm.trans (exp _ ⟨m, rfl⟩)
  obtain ⟨L, _, z, eq, deg, -⟩ := core_arithmetic_prop_of_finrank_matrix_lem (n := n + 8 + k.factorial) (R := 8) (hb.trans (by omega))
    (by omega) (by decide) (by omega) dvd_rfl (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (B.subsetEqualIndicator k₀ r)
    (by omega) k₀ le_add_self fun _ => B.mvpoly_poly_le_of_submodule_lem k₀ r
  exact eq ▸ q _ _ _ _ L z W (le_add_left (by omega)) (Nat.factorial_ne_zero _)
    (le_add_right (le_add_right (le_add_right deg))) factor.1 (low.mono (le_add_right le_add_self)) (eq.symm ▸ inside)

end

section
open ArtinGaloisNs2628 ArtinGaloisNs790 SchemesCurvesNs36 SchemesCurvesNs286.T CoreArithmeticNs1168.K PolynomialRingsNs410 CoreArithmeticNs3620 Matrix Module CoreArithmeticNs1650 CoreArithmeticNs1650.CoreArithmeticNs2796 NumberField Height

attribute [local irreducible] Computable in
theorem core_arithmetic_eq_lem_20386 (hβ : ∀ n, β n ≤ n) (h : IsComputableExistsPred202 β) : IsComputableExistsPred204 β := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨Q, hQ, q⟩ := log_height_finrank_matrix_ne_zero_lem
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ n t, ∃ D, (((16 * t) ^ 2) ^ (2 * n)).factorial * n +
      (16 * t) ^ 2 = D ∧ D + 3 ^ (towerConst D * (n * n.factorial + n + 1)) + (IsFinrankNeZeroPred (n + t) + 3 ^
        (towerConst (IsFinrankNeZeroPred (n + t)) * (n * n.factorial + n + 1))) + (H n t + (n + n + 1 + t)) = B (n, t) := by
    have c₁ : Computable fun x : ℕ × ℕ => (((16 * x.2) ^ 2) ^ (2 * x.1)).factorial * x.1 + (16 * x.2) ^ 2 := by
      fun_prop
    have c₂ : Computable IsFinrankNeZeroPred := by
      unfold IsFinrankNeZeroPred
      fun_prop
    have c₃ : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (towerConst x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by
      have := computable_eq_lem_782
      generalize towerConst = τ at this ⊢
      fun_prop
    exact ⟨_, LinearRecurrenceNatNs8.add (LinearRecurrenceNatNs8.add (c₃.comp (.pair .fst c₁)) (c₃.comp (.pair .fst (c₂.comp (LinearRecurrenceNatNs8.add .fst .snd)))))
      (LinearRecurrenceNatNs8.add hH (by fun_prop : Computable fun x : ℕ × ℕ => x.1 + x.1 + 1 + x.2)), fun _ _ => ⟨_, rfl, rfl⟩⟩
  have hT : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B := by fun_prop
  refine ⟨fun n t => (fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B) (B (n, t)), hT.comp hB,
    fun n t K _ A e g F hb' hg' hK good k M X M₀ CoreArithmeticNs1920 d c => ?_⟩
  have hb := hb'.trans (hβ n)
  have hg := hg'.trans (hβ n)
  obtain ⟨D, hD, b⟩ := b n t
  beta_reduce
  generalize B (n, t) = B at b ⊢
  obtain ⟨L', _, deg_tot_deg_le_lem_6, h_step_hyp_8020, fix⟩ := F.artin_galois_prop_of_discr_finrank_lem_2 c (N := (16 * M) ^ 2) (D := D) (by positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans CoreArithmeticNs1920
  have h_dvd_hyp_98 : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have schemes_curves_exists_of_inj_lem (m : ConvexMeasureNs60 (SchemesCurvesGaloisNs4.dim A) → ℤ) :
      convex_measure_exists_lem_240 X.Ω (polynomial_rings_ne_zero_of_matrix_abs_lem (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, CoreArithmeticNs1168.K.convex_measure_exists_lem_240]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : ConvexMeasureNs60 (SchemesCurvesGaloisNs4.dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (schemes_curves_exists_of_inj_lem (Sum.elim l.1 l.2))⟩
  have exp (m : ConvexMeasureNs60 (SchemesCurvesGaloisNs4.dim A) → ℤ) : k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← schemes_curves_exists_of_inj_lem, ← map, ← map_nsmul, X.exponent]
  have low := h n t K A _ _ _ _ hb' hg' hK good F.val_fld_6328 X.Ω
   ⟨X.absDef_314, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨S, out, size⟩ := coprime_exists_of_sum_lem K n
  obtain ⟨e', ε, _, _, Y, ρ, abs_lt_lem_418, eq', -, r⟩ := schemes_curves_prop_of_matrix_lem_2 (A := IsNormLePred22 A) (g := SchemesCurvesGaloisNs4.dim A) (u := F.exp) rfl
    ⟨F.val_fld_6328.1, F.val_fld_6328.2, F.val_fld_6328.3, F.val_fld_6328.4⟩ X.absDef_314 hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, matrix_linear_eq_lem_10600⟩ := core_arithmetic_prop_of_finrank_matrix_lem (n := n + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left CoreArithmeticNs1920) h_dvd_hyp_98 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (abs_lt_lem_418.subsetEqualIndicator X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => abs_lt_lem_418.mvpoly_poly_le_of_submodule_lem X.ne_zero r
  replace matrix_linear_eq_lem_10600 := core_arithmetic_le_of_log_abs_lem_4 hK size matrix_linear_eq_lem_10600
  replace eq := eq.trans eq'
  have finrankDef_12 := eq' ▸ Y.finrankDef_12
  generalize 3 ^ (towerConst D * _) = x₁, 3 ^ (towerConst _ * _) = x₂, IsFinrankNeZeroPred _ = x₃ at b deg matrix_linear_eq_lem_10600 h_step_hyp_8020
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.absDef_314 (eq ▸ low.mono (by omega)) (combinatorics_graph_eq_of_matrix_lem_60 _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := artin_galois_eq_of_discr_finrank_lem z.i hL (matrix_linear_eq_lem_10600.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ := artin_galois_eq_of_discr_finrank_lem (B := B) (e.comp (algebraMap L' AlgebraicNumbers)) (deg_tot_deg_le_lem_6.trans (by omega))
    (h_step_hyp_8020.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := matrix_linear_eq_of_ncard_lem o₁ o₂
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (abelian_heights_ne_zero_of_matrix_lem_6 X.absDef_314 (even_iff_two_dvd.2 (.trans (by decide) h_dvd_hyp_98)) M₀)
  have val := fun a x => X.log_height_exists_lem_8 M₀ d z eq b₀ a (x := x)
  refine ⟨(matrixMatrixDef_44 M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀, ⟨(l₁.add ((prod_eq_lem_232 s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩, fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.artin_galois_prop_lem_704 M₀ d finrankDef_12 n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end

open CoreArithmeticNs1168.K Module NumberField SchemesCurvesGaloisNs4

attribute [local irreducible] Computable in
theorem CoreArithmeticNs1858.core_arithmetic_prop_of_discr_finrank_lem (hβ : ∀ n, β n ≤ n) (s : CoreArithmeticNs1858 β) : ∃ H : ℕ × ℕ → ℕ, Computable H ∧
    ∀ (K : AlgClosureLoc10) [NumberField K] n N (A : SchemesCurvesNs602 K), 2 ≤ n → n ≤ N → finrank ℚ K ≤ min (β N) n → (discr K).natAbs ≤ n →
      IsArtinGaloisLePred30 (β N) n A → ∃ k m, ∃ c : ArtinGaloisNs2698 (dim A) k m, c.CoreArithmeticModelNs K n ∧ c.ConvexMeasurePermNs (H (n, N)) ∧ c.ArtinGaloisNs138 A := by
  obtain ⟨k, hk, covers⟩ := core_arithmetic_eq_lem_19332 matrix_linear_eq_lem_10028 (core_arithmetic_prop_lem_3086 hβ core_arithmetic_eq_lem_21912 matrix_linear_eq_lem_11408
    (core_arithmetic_eq_lem_4504 hβ s) (matrix_linear_eq_lem_11576 MatrixCardStruct10))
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
  exact ⟨_, m, C, p, q, u⟩

end CoreArithmeticNs2522
