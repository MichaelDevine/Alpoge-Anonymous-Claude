import Proofs.SchemesCurves.AbelianHeightsNs356Algebraic2
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixExistsPred52
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesEqPart5
import Proofs.ArtinGalois.CoreArithmeticNs2522FinrankComputableExists
import Proofs.SchemesCurves.CoreArithmeticNs2522LocalRing
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart2
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesExistsPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEq

namespace AbelianHeightsNs356

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField Height Module
  Matrix IntermediateField IsDedekindDomain SchemesCurvesGaloisNs4 CoreArithmeticNs2522

variable {K : Ground} {A B : AbelianVariety K} {b n m g : ℕ} {β : ℕ → ℕ}

abbrev AbelianVariety.abelianHeightsDef_818 (A : AbelianVariety K) : SchemesCurvesNs602 K := ⟨A.X, A.grp, A.proper, A.integral⟩

abbrev IsAbelianHeightsIffPred16 (A : SchemesCurvesNs602 K) : AbelianVariety K := ⟨.mk A.X, A.proper, A.integral⟩

theorem core_arithmetic_iff_lem_70 {w} : A.ArtinGaloisNs3078 w ↔ SchemesCurvesGaloisNs4.ArtinGaloisNs3078 A.abelianHeightsDef_818 w :=
  ⟨fun h s ⟨E, hs⟩ n P hn hP => ArtinGaloisNs1088.ext (h E.p E.e (.ofRingEquiv (f := s.1) fun z => s.2 z z.2) n P.hom E.above
      (fun z hz => (pow_one z ▸ hs z hz :)) (by simpa [CoreArithmeticNs1746] using hn) hP),
    fun h p _ e s n P he hs hn hP => congrArg ArtinGaloisNs1088.artinGaloisDef_16 (h ⟨s.toRingEquiv, fun z hz => s.commutes ⟨z, hz⟩⟩
      ⟨⟨p, e, he⟩, by simpa [IsNormAbsPrimeLePred] using hs⟩ n (.ofMul P) (by simpa [CoreArithmeticNs1746] using hn) hP)⟩

theorem ideal_iff_lem_84 : A.AbsStruct18 b n.factorial ↔ CoreArithmeticNs2522.IsArtinGaloisLePred30 b n A.abelianHeightsDef_818 := by
  have e : ∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), (n.factorial : 𝓞 K) ∉ w.asIdeal ↔ n < E.p := fun w E => by
    rw [← not_le, ← E.prime.1.dvd_factorial, ← val_iff_lem_74 E, CoreArithmeticNs1746, Int.cast_natCast]
  exact and_congr_right' ⟨fun h w E lt => core_arithmetic_iff_lem_70.1 (h w ((e w E).2 lt)),
    fun h w hw => core_arithmetic_iff_lem_70.2 fun s ⟨E, hs⟩ => h w E ((e w E).1 hw) s ⟨E, hs⟩⟩

theorem core_arithmetic_iff_lem_972 [NumberField K] {δ : 𝓞 K} : A.AbsStruct18 b δ ↔ CoreArithmeticNs2522.AbsStruct18 b (δ : K) A.abelianHeightsDef_818 :=
  and_congr_right' (forall_congr' fun _ => ⟨fun h E u => core_arithmetic_iff_lem_70.1 (h ((ideal_norm_iff_lem E δ).1 u)),
    fun h u => core_arithmetic_iff_lem_70.2 fun s ⟨E, hs⟩ => h E ((ideal_norm_iff_lem E δ).2 u) s ⟨E, hs⟩⟩)

theorem core_arithmetic_iff_lem_938 {o Z} : A.ConvexMeasureConeNs22 o Z ↔ ∃ c : CoreArithmeticNs2522.WittSubspaceNs1084 A.X (Fin m),
    c.SchemesCurvesNs414 (0 : CoreArithmeticNs1034 A.abelianHeightsDef_818).artinGaloisDef_16 o ∧
      ∀ y, (∃ P : CoreArithmeticNs1034 A.abelianHeightsDef_818, c.SchemesCurvesNs414 P.artinGaloisDef_16 y) ↔ y ≠ 0 ∧ y ∈ Z :=
  ⟨fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩,
    fun ⟨c, h⟩ => ⟨⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩, h⟩⟩

theorem abelian_heights_iff_lem_32 {σ Λ} : A.IsDiffOnDiffContExistsPred σ Λ ↔
    ∃ (U : _) (t : Fin (dim A.abelianHeightsDef_818) → _) (u : _ →+ ArtinGaloisNs1088 A.abelianHeightsDef_818 σ), SchemesCurvesStruct78 (U := U) t u ∧ u.ker = Λ :=
  ⟨fun ⟨u, U, t, k, h⟩ => ⟨U, t, u, ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩, k⟩,
    fun ⟨U, t, u, h, k⟩ => ⟨u, U, t, k, h.1, h.2, h.3, h.4⟩⟩

theorem abelian_heights_eq_lem_2760 (h : Isomorphic A.abelianHeightsDef_818 B.abelianHeightsDef_818) : Nonempty (A.toGrp ≅ B.toGrp) := by
  obtain ⟨f, φ, h⟩ := h
  have := A.proper
  have := A.integral
  have := B.proper
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (Limits.pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have mul : μ[A.X] ≫ f.hom = (f.hom ⊗ₘ f.hom) ≫ μ[B.X] :=
    PolynomialRingsNs410.inj_eq_of_mvpoly_poly_lem (S := Set.univ) (Set.image_univ ▸ PolynomialRingsNs410.ideal_mem_of_mvpoly_poly_lem (algebraMap K AlgebraicNumbers) (A.X ⊗ A.X)) fun P _ => by
      have e := (h _).symm.trans ((congrArg ArtinGaloisNs1088.hom (φ.map_add (.ofMul (P ≫ fst _ _)) (.ofMul (P ≫ snd _ _)))).trans
        (congrArg₂ (· * ·) (h _) (h _)))
      rw [← lift_comp_fst_snd P, lift_map_assoc, ← Category.assoc]
      exact e
  refine ⟨Grp.mkIso f (mul_eq_left.1 (?_ : (η[A.X] ≫ f.hom) * _ = _) |>.trans (one_eq_one _).symm) mul⟩
  rw [Hom.mul_def, ← lift_map_assoc, ← mul, ← Category.assoc, ← Hom.mul_def, one_eq_one, _root_.mul_one]

theorem abelian_heights_eq_of_matrix_lem_6 {A : SchemesCurvesNs602 K} {σ U} {t : Fin g → _} {u : _ →+ ArtinGaloisNs1088 A σ} (h : SchemesCurvesStruct78 (U := U) t u)
    {N : Matrix (Fin m) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin m) ℂ} (k : ∀ v, u (Q *ᵥ N *ᵥ v) = u v) : Q * N = 1 := by
  refine ext_iff_mulVec.2 fun v => sub_eq_zero.1 ?_
  have z : ∀ c : ℂ, u (c • ((Q * N) *ᵥ v - 1 *ᵥ v)) = 0 := fun c => by
    rw [smul_sub, map_sub, ← mulVec_smul, ← mulVec_mulVec, k, one_mulVec, sub_self]
  have d := h.deriv.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id (0 : ℂ)).smul_const ((Q * N) *ᵥ v - 1 *ᵥ v)) (by simp)
  simp only [Function.comp_def, id, z] at d
  simpa using d.unique (hasDerivAt_const _ _)

theorem abelian_heights_prop_of_log_height_finrank_lem {M D D' E : ℕ} {L : AlgClosureLoc10} [NumberField L] (z : WittSubspaceNs800 g M L) (M₀ : M ≠ 0) (h_dvd_hyp_98 : 8 ∣ M) {x : ℝ}
    (x₀ : 0 ≤ x) (hL : finrank ℚ L ≤ D) (h : logHeight z.y ≤ E * x) (le : D + E ≤ D') :
    IsLogHeightFinrankExistsPred6 ⟨z.Ω, z.absDef_314⟩ D' (D' * x) :=
  have ⟨y, κ, e, hy⟩ := z.log_height_exists_lem M₀ h_dvd_hyp_98
  ⟨L, ‹_›, z.i, y, κ, e, hL.trans (le_self_add.trans le), hy.trans (h.trans (by gcongr; omega))⟩

theorem abelian_heights_eq_lem_2838 {D E D' E' : ℕ × ℕ × ℕ → ℕ}
    (h : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, CoreArithmeticNs1806 g M d (D (g, d, k)) (E (g, d, k)))
    (h' : ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → IsFinrankMatrixLePred2 g M d k (D' (g, d, k)) (E' (g, d, k))) :
    PolynomialRingsNs100 fun x => D x + E x + (D' x + E' x) := by
  intro K _ A S σ Λ k good hΛ k₀
  obtain ⟨U, t, u, hu, rfl⟩ := abelian_heights_iff_lem_32.1 hΛ
  have : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨?_, fun Ω ⟨N, N₀, h₁, h₂⟩ => ?_⟩
  · obtain ⟨M, M₀, h_dvd_hyp_98, h⟩ := h A.primeSpectrumDef_2
    obtain ⟨L, _, z, N, Q, hL, h₁, h₂, h₃, h₄⟩ :=
      h _ k K A.abelianHeightsDef_818 S σ U t u le_rfl rfl (fun w hw => core_arithmetic_iff_lem_70.1 (good w hw)) hu
    exact ⟨⟨z.Ω, z.absDef_314⟩, ⟨N, Q, abelian_heights_eq_of_matrix_lem_6 hu h₁,
      fun z hz => ((h₃ z).1 hz).imp fun _ => Eq.symm, by rintro _ ⟨n, rfl⟩; exact h₂ n⟩,
      abelian_heights_prop_of_log_height_finrank_lem z M₀ h_dvd_hyp_98 (by positivity) hL h₄ le_self_add⟩
  · obtain ⟨M, M₀, h_dvd_hyp_98, h⟩ := h' A.primeSpectrumDef_2
    obtain ⟨L, _, z, e, hL, h₄⟩ := h _ k k₀ K A.abelianHeightsDef_818 S σ U t u Ω.1 N le_rfl rfl
      (fun w hw => core_arithmetic_iff_lem_70.1 (good w hw)) hu Ω.2 N₀ (fun v core_arithmetic_eq_lem_15176 => (h₁ v core_arithmetic_eq_lem_15176).imp fun _ => Eq.symm)
      fun n => (map_nsmul u _ _).symm.trans (h₂ _ ⟨n, rfl⟩)
    obtain rfl : ⟨z.Ω, z.absDef_314⟩ = Ω := Subtype.ext e
    exact abelian_heights_prop_of_log_height_finrank_lem z M₀ h_dvd_hyp_98 (by positivity) hL h₄ le_add_self

theorem abelian_heights_exists_lem_192 {X : Type*} {r : X → X → Prop} (symm : ∀ x y, r x y → r y x) (N : ℕ)
    {p : X → Prop} (h : ∀ f : Fin (N + 1) → X, (∀ i, p (f i)) → ∃ a b, a ≠ b ∧ r (f a) (f b)) :
    ∃ l : List X, l.length ≤ N ∧ ∀ x, p x → ∃ y ∈ l, r x y := by
  induction N generalizing p with
  | zero => exact ⟨[], le_rfl, fun x hx => (h (fun _ => x) fun _ => hx).elim fun a ⟨b, k, _⟩ => by omega⟩
  | succ N ih =>
    by_cases! k : ∀ x, ¬ p x
    · exact ⟨[], by simp, fun x hx => (k x hx).elim⟩
    obtain ⟨y, hy⟩ := k
    obtain ⟨l, hl, hl'⟩ := ih (p := fun x => p x ∧ ¬ r x y) fun f hf => by
      obtain ⟨a, b, ne, e⟩ := h (Fin.cons y f) (Fin.cases hy fun i => (hf i).1)
      cases a using Fin.cases <;> cases b using Fin.cases
      exacts [(ne rfl).elim, ((hf _).2 (symm _ _ e)).elim, ((hf _).2 e).elim, ⟨_, _, mt (congrArg _) ne, e⟩]
    refine ⟨y :: l, by simpa, fun x hx => ?_⟩
    by_cases c : r x y
    · exact ⟨y, by simp, c⟩
    · exact (hl' x ⟨hx, c⟩).imp fun _ k => ⟨by simp [k.1], k.2⟩

theorem abelian_heights_eq_of_computable_lem_6 (hβ : Computable β) (h : IsComputableExistsPred220 β) : Count2 β := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun n => (β n + 1) * H n, by fun_prop, fun n K _ d D => ?_⟩
  choose l hl hl' using fun g : Fin (β n + 1) => abelian_heights_exists_lem_192
    (r := fun A B : AbelianVariety K => Nonempty (A.toGrp ≅ B.toGrp)) (fun _ _ ⟨f⟩ => ⟨f.symm⟩)
    (H n) (p := fun A => A.primeSpectrumDef_2 = g ∧ A.AbsStruct18 (β n) n.factorial) fun f hf =>
      (h n g g.is_le K (fun i => (f i).abelianHeightsDef_818) d D (fun i => (hf i).1) fun i => (ideal_iff_lem_84.1 (hf i).2).2).imp
        fun _ => Exists.imp fun _ k => ⟨k.1, abelian_heights_eq_lem_2760 k.2⟩
  refine ⟨(List.ofFn l).flatten, ?_, fun A good => (hl' ⟨_, Nat.lt_succ_of_le good.1⟩ A ⟨rfl, good⟩).imp fun B k =>
    ⟨List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨_, rfl⟩, k.1⟩, k.2⟩⟩
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact (Finset.sum_le_card_nsmul _ _ _ fun g _ => hl g).trans_eq (by simp)

theorem prime_spectrum_ideal_iff_lem_4 {t : ℕ → ℕ → ℕ} (h : ∀ g d, SchemesCurvesNs338 g d (t g d)) : Torsion2 t :=
  fun K _ A => (h _ _ K A.abelianHeightsDef_818 le_rfl le_rfl).1

theorem ideal_iff_of_prime_spectrum_lem_30 {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)]
    (S : Finset (HeightOneSpectrum R)) : ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal := by
  have : ∀ w : HeightOneSpectrum R, ∃ x ≠ 0, ∀ v : HeightOneSpectrum R, x ∈ v.asIdeal ↔ w = v := fun w => by
    have m : w.asIdeal ∈ nonZeroDivisors (Ideal R) := mem_nonZeroDivisors_of_ne_zero w.ne_bot
    have e := pow_card_eq_one (x := ClassGroup.mk0 ⟨_, m⟩)
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at e
    obtain ⟨x, hx⟩ := e
    have := fun v : HeightOneSpectrum R => v.isPrime
    refine ⟨x, fun e => pow_ne_zero _ (nonZeroDivisors.ne_zero m) (hx.trans (by simp [e])), fun v => ?_⟩
    rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.submodule_span_eq, ← hx,
      Ideal.IsPrime.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun le => HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top le), fun e => e ▸ le_rfl⟩
  choose x x₀ hx using this
  refine ⟨∏ w ∈ S, x w, Finset.prod_ne_zero_iff.2 fun w _ => x₀ w, fun v => ?_⟩
  have := v.isPrime
  simp [Ideal.IsPrime.prod_mem_iff, hx]

theorem abelian_heights_eq_lem_2560 [NumberField K] : IsPrimeSpectrumIdealPrimeIffPred K :=
  ⟨(Field.exists_primitive_element ℚ K).elim fun α h => ⟨α, by rw [← lift_adjoin_simple, h, lift_top]⟩,
    fun w => (SchemesCurvesNs36.core_arithmetic_eq_lem_4310 w).elim fun E => ⟨E.p, E.prime, E.e, E.above⟩, ideal_iff_of_prime_spectrum_lem_30⟩

theorem abelian_heights_eq_lem_304 [NumberField K] : IsAbsExistsPred284 A := by
  refine ⟨fun w h => core_arithmetic_iff_lem_70.2 (schemes_curves_eq_lem_654 K _ w h), ?_, fun σ => ?_, fun B m o Z h h' => ?_⟩
  · obtain ⟨S, hS⟩ := (core_arithmetic_eq_lem_4054 K A.abelianHeightsDef_818).2
    exact S.finite_toSet.subset fun w hw => by_contra fun k => hw (core_arithmetic_iff_lem_70.2 (hS w k))
  · obtain ⟨U, t, u, h⟩ := core_arithmetic_exists_lem_1310 A.abelianHeightsDef_818 σ
    exact ⟨_, abelian_heights_iff_lem_32.2 ⟨U, t, u, h, rfl⟩⟩
  · obtain ⟨c, o₁, h⟩ := core_arithmetic_iff_lem_938.1 h
    obtain ⟨c', o₂, h'⟩ := core_arithmetic_iff_lem_938.1 h'
    exact abelian_heights_eq_lem_2760 (schemes_curves_prop_lem_506 c c' (fun y => (h y).trans (h' y).symm) o₁ o₂)

open CoreArithmeticNs1168.K in
theorem abelian_heights_ne_zero_lem_270 (Ω : Siegel g) : matrixSumMatrixDef_10 Ω ≠ 0 := fun e => by
  have h : MatrixLinearNs1282 Ω.1 := Ω.2
  refine abs_ne_zero_lem_314 h (by decide : Even 8) (by decide) 0 (funext fun c => ?_)
  have a : Arithmetic2.AbelianHeights.matrixDef_668 8 Ω.1 c = matrixSumMatrixDef_10 Ω c := by
    unfold matrixSumMatrixDef_10 Arithmetic2.AbelianHeights.matrixDef_668 Arithmetic2.AbelianHeights.matrixDef_362
    refine tsum_congr fun n => congrArg Complex.exp ?_
    rw [dotProduct_add, mul_add]
    congr 1
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.zero_apply]
    push_cast
    ring
  rw [sum_eq_of_matrix_lem_112 h.1, e, Pi.zero_apply] at a
  replace a := (mul_eq_zero.1 a).resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
  rw [witt_subspace_ne_zero_lem_248 h, mvpoly_poly_eq_lem_4, zero_add, ← matrixMatrixDef_44, a, mul_zero, Pi.zero_apply]

theorem IsCombinatoricsGraphIffPred16 : CMFieldProperties := by
  refine ⟨fun K _ => ⟨abelian_heights_eq_lem_2560, fun _ => abelian_heights_eq_lem_304⟩, core_arithmetic_eq_lem_2020.1, fun g => ⟨abelian_heights_ne_zero_lem_270, ?_,
    fun n h => have ⟨K, i, A, k⟩ := schemes_curves_eq_lem_1040 g n h; ⟨K, i, IsAbelianHeightsIffPred16 A, k⟩⟩⟩
  obtain ⟨K, _, A, σ, U, t, u, Ω, N, d, hu, h_step_hyp_61992, N₀, h⟩ := matrix_linear_eq_lem_10984 g
  exact ⟨K, ‹_›, IsAbelianHeightsIffPred16 A, d, σ, _, ⟨Ω, h_step_hyp_61992⟩, abelian_heights_iff_lem_32.2 ⟨U, t, u, hu, rfl⟩, N, N₀,
    fun z hz => ((h z).1 hz).imp fun _ => Eq.symm, fun z ⟨n, e⟩ => nsmul_mem ((h z).2 ⟨n, e.symm⟩) 1⟩

theorem computable_dvd_lem_4 [Primcodable Algebraic2] (field : IsComputableEqPred28) : ∃ L : ℕ → _, Computable₂ L ∧
    ∀ M C, IsWittSubspaceNeZeroPred26 M C → (∀ g, polynomialRingsDef_776 g ∣ M g) → ∀ b, ∀ E ≥ artinGaloisDef_1416 M C b, IsDiscrFinrankComputableExistsPred4 (L E) b := by
  obtain ⟨L, hL, h⟩ := artin_galois_eq_lem_3452 field
  have number (α : Algebraic2) : NumberField ℚ⟮α⟯ :=
    have := adjoin.finiteDimensional ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic α).isIntegral
    {}
  have e {K : Ground} {x} {A : AbelianVariety K} : CoreArithmeticNs3336 x A ↔ CoreArithmeticNs2522.CoreArithmeticNs3336 x A.abelianHeightsDef_818 :=
    and_congr_right' (and_congr_right' core_arithmetic_iff_lem_938)
  exact ⟨fun E q => L (E, q), hL, fun M C θ level b E p α δ d o =>
    ⟨fun x hx => ((h E b α δ).1 x hx).elim fun A k => ⟨IsAbelianHeightsIffPred16 A, core_arithmetic_iff_lem_972.2 k.1, e.2 k.2⟩, fun A good =>
      ((h E b α δ).2 M C θ level p d o _ (core_arithmetic_iff_lem_972.1 good)).imp fun _ k => ⟨k.1, e.2 k.2⟩⟩⟩

theorem core_arithmetic_eq_lem_14858 : IsComputableEqPred := by
  refine ⟨IsCombinatoricsGraphIffPred16, fun h => ⟨?_, ?_, fun b => ?_⟩, fun h => ⟨?_, (core_arithmetic_eq_lem_21432.2 h).imp fun _ =>
    And.imp_right prime_spectrum_ideal_iff_lem_4, abelian_heights_eq_of_computable_lem_6 .id ((core_arithmetic_eq_lem_2684 h).core_arithmetic_eq_of_computable_lem_112 .id)⟩, fun field =>
      (computable_dvd_lem_4 field).elim fun L ⟨hL, k⟩ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h₁, h₂, -⟩ := core_arithmetic_eq_lem_6516.2.1 h
    choose M M₀ h_dvd_hyp_98 D E h₁ using h₁
    choose! M' M₁ h_eq_hyp_8048 D' E' h₂ using h₂
    exact ⟨_, abelian_heights_eq_lem_2838 (D := fun x => D x.1 x.2.1) (E := fun x => E x.1 x.2.1) (D' := fun x => D' x.1 x.2.1 x.2.2)
      (E' := fun x => E' x.1 x.2.1 x.2.2) (fun g => ⟨_, M₀ g, h_dvd_hyp_98 g, fun d _ => h₁ g d⟩) fun g => ⟨_, M₁ g, h_eq_hyp_8048 g, h₂ g⟩⟩
  · choose t ht using core_arithmetic_eq_lem_21432.1 h
    exact ⟨t, prime_spectrum_ideal_iff_lem_4 ht⟩
  · obtain ⟨_, _, t, level⟩ := abelian_heights_exists_lem_154 (.inl h)
    exact abelian_heights_eq_of_computable_lem_6 (.const b) ((core_arithmetic_eq_lem_8184 t level b).core_arithmetic_eq_of_computable_lem_112 (.const b))
  · obtain ⟨M, D, -, hD, h₁⟩ := (core_arithmetic_eq_lem_6516.2.2 h).1
    obtain ⟨M', D', E', -, hD', h_exp_le_hyp_114, h₂⟩ := core_arithmetic_eq_lem_25598 h
    have hD : Computable fun x : ℕ × ℕ × ℕ => D x.1 x.2.1 := hD.comp .fst (Computable.fst.comp .snd)
    exact ⟨_, LinearRecurrenceNs142.LinearRecurrenceNatNs8.add (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add hD hD) (LinearRecurrenceNs142.LinearRecurrenceNatNs8.add hD' h_exp_le_hyp_114),
      abelian_heights_eq_lem_2838 (fun g => ⟨_, (h₁ g).1, (h₁ g).2.1, fun d _ => (h₁ g).2.2 d⟩) fun g => ⟨_, h₂ g⟩⟩
  · obtain ⟨M, C, t, level⟩ := abelian_heights_exists_lem_154 (.inl h)
    exact ⟨L, hL, fun b => ⟨_, k M C t level b⟩⟩
  · obtain ⟨M, C, hM, hC, t, level⟩ := computable_exists_lem_2 h
    exact ⟨_, hL.comp ((computable_prop_lem_94 hM hC).comp .snd) .id, fun b => k M C t level b _ le_rfl⟩

end AbelianHeightsNs356
