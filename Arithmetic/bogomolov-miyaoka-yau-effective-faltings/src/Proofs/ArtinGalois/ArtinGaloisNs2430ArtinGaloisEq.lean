import Proofs.ArtinGalois.ArtinGaloisNs2430ArtinGaloisNs2238
import Proofs.MatrixLinear.Data2Mul

noncomputable section

namespace Arithmetic2.EffectiveForm.ArtinGaloisNs2430

open Module CoreArithmeticNs3662 IntermediateField DynamicalSetting Parshin Parshin.Data2 Parshin.CoreArithmeticNs48 MvPolynomial
open scoped Classical

section
variable {P : Type} [PolynomialRingsNs10 P] {S : P → WittSubspaceNs8} {n : P → ℕ}

theorem artin_galois_eq_lem_1770 (normSumDef_16 : tensorLiouvilleDef_22) (wl : IsWittSubspaceExistsPred86) (hS : ArtinGaloisNs2378 S) (hn : ArtinGaloisNs2378 n) :
    IsMatrixLinearEqPred170 ((ComplexAnalyticNs64.ArtinGaloisStruct12 P).abelian_heights_le_lem_14 fun π => WittSubspaceNs64 (S π) (n π) ⊕ CoreArithmeticNs30 (S π)) fun _ x C =>
      ArtinGaloisNs2186 (x.2 ∘ .inl) (x.2 ∘ .inr) C.z := fun _ ρ _ hC =>
  have h := (normSumDef_16.defs.var (Γ := .ArtinGaloisStruct12 P) fun π => WittSubspaceNs64 (S π) (n π) ⊕ CoreArithmeticNs30 (S π)).pull ρ
  artin_galois_eq_lem_7120 normSumDef_16 wl hC (hS.comp ρ.core_arithmetic_prop_of_prime_lem_8) (hn.comp ρ.core_arithmetic_prop_of_prime_lem_8) (.intro fun _ ρ' j => (h.core_arithmetic_exists_lem_24 ρ' fun π => .inl (j π) :))
    (.intro fun _ ρ' j => (h.core_arithmetic_exists_lem_24 ρ' fun π => .inr (j π) :))

theorem artin_galois_eq_of_mvpoly_poly_lem_360 (normSumDef_16 : tensorLiouvilleDef_22) (wl : IsWittSubspaceExistsPred86) (hS : ArtinGaloisNs2378 S) (hn : ArtinGaloisNs2378 n) {n' a : P → ℕ} (hn' : ArtinGaloisNs2378 n') (ha : ArtinGaloisNs2378 a)
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (S π).s) ℤ) (hp : ∀ π j, linear_recurrence_exists_of_abs_lem (p π j) ≤ a π) :
    IsPolynomialRingsEqPred78 (fun π => WittSubspaceNs64 (S π) (n π) ⊕ CoreArithmeticNs30 (S π)) fun π => MatrixLinearNs100 (p π) := by
  have h := normSumDef_16.defs.var (Γ := .ArtinGaloisStruct12 P) fun π => WittSubspaceNs64 (S π) (n π) ⊕ CoreArithmeticNs30 (S π)
  have hc : PolynomialRingsNs1110 ((ComplexAnalyticNs64.ArtinGaloisStruct12 P).abelian_heights_le_lem_14 fun π => WittSubspaceNs64 (S π) (n π) ⊕ CoreArithmeticNs30 (S π)) (fun π => WittSubspaceNs64 (S π) (n π))
      fun _ x => x.2 ∘ .inl := .intro fun _ ρ j => (h.core_arithmetic_exists_lem_24 ρ fun π => .inl (j π) :)
  have h1 := wl.artin_galois_eq_of_mvpoly_poly_lem_104 (Γ := (ComplexAnalyticNs64.ArtinGaloisStruct12 P).abelian_heights_le_lem_14 fun π => WittSubspaceNs64 (S π) (n π) ⊕ CoreArithmeticNs30 (S π)) p (core_arithmetic_eq_lem_304 hS).s (core_arithmetic_eq_lem_304 hS).r hn'
    ha hp (artin_galois_eq_lem_8006 hc) (artin_galois_eq_lem_2314 hc)
  have h2 := normSumDef_16.cur.ex (Γ := (ComplexAnalyticNs64.ArtinGaloisStruct12 P).abelian_heights_le_lem_14 fun π => WittSubspaceNs64 (S π) (n π) ⊕ CoreArithmeticNs30 (S π)) ((ArtinGaloisNs2378.const 2).mul hn)
    (artin_galois_eq_lem_1770 normSumDef_16 wl hS hn)
  exact normSumDef_16.defs.and h1 h2

end

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem inj_sum_eq_lem_6 : Function.Injective (box (n := n)) := fun _ _ h =>
  Prod.ext (Fin.ext (DFunLike.congr_fun h 0)) (Fin.ext (DFunLike.congr_fun h 1))

theorem sum_eq_lem_1664 (a : Fin (n + 1) × Fin (n + 1) → k) (z : Fin 2 → K) :
    aeval z (∑ t, monomial (box t) (a t)) = ∑ t, a t • (z 0 ^ (t.1 : ℕ) * z 1 ^ (t.2 : ℕ)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, Algebra.smul_def]
  rfl

theorem mvpoly_poly_coeff_eq_lem_6 (a : Fin (n + 1) × Fin (n + 1) → k) (t) :
    (∑ t, monomial (box t) (a t) : MvPolynomial (Fin 2) k).coeff (box t) = a t := by
  simp [coeff_monomial, inj_sum_eq_lem_6.eq_iff]

theorem coeff_eq_of_mvpoly_poly_lem_326 {z : Fin 2 → K} {G : MvPolynomial (Fin 2) k} (h : SmoothCurve.MatrixLinearNs1476 n z G) :
    ArtinGaloisNs80 (fun t : Fin (n + 1) × Fin (n + 1) => G.coeff (box t)) z := by
  have e : G = ∑ t : Fin (n + 1) × Fin (n + 1), monomial (box t) (G.coeff (box t)) := by
    ext μ
    by_cases hμ : ∃ t : Fin (n + 1) × Fin (n + 1), box t = μ
    · obtain ⟨t, rfl⟩ := hμ
      rw [mvpoly_poly_coeff_eq_lem_6]
    · have h0 : G.coeff μ = 0 := by
        by_contra h0
        have h1 (j) : μ j ≤ n := (monomial_le_degreeOf j (mem_support_iff.mpr h0)).trans
          ((degreeOf_le_totalDegree G j).trans h.2.2.2)
        exact hμ (coeff_le_lem_132 μ (h1 0) (h1 1))
      push Not at hμ
      simp [h0, coeff_monomial, hμ]
  refine ⟨fun h0 => h.2.1 ?_, ?_⟩
  · rw [e]
    exact Finset.sum_eq_zero fun t _ => by rw [show G.coeff (box t) = 0 from congrFun h0 t, map_zero]
  · rw [← sum_eq_lem_1664, ← e]
    exact h.2.2.1

variable {S : WittSubspaceNs8}

theorem abs_prop_lem_12 [MatrixLinearNs232 k K] (matrix_deriv_coeff_eq_lem : CombinatoricsGraphNs26) (c : WittSubspaceNs64 S n → k) {z : Fin 2 → K} {X : Frame k K}
    {e : ∀ w, Fin (dim S.g w) → K} (hf : ArtinGaloisNs22 S.g S.n₀ S.n₁ S.L S.L z X (matrix_linear_nonempty_lem_12 c) e) : {t | Core c X e t}.Countable := by
  rcases Set.eq_empty_or_nonempty {t | Core c X e t} with h | ⟨_, f, Q, o, -⟩
  · rw [h]
    exact Set.countable_empty
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := matrix_deriv_coeff_eq_lem k K S.g S.n₀ S.n₁ S.m S.s S.r S.L S.L S.L' S.L₁ z X _ e (matrixDef_128 c) hf o.low.2.2.2 o.coreArithmeticDef_826.2.1
    o.coreArithmeticDef_826.2.2 _ _ o.basis.1 o.basis.2
  let T := Subfield.closure ((Z : Set k) ∪ Set.range c)
  have hT : (T : Set k).Countable := Cardinal.le_aleph0_iff_set_countable.mp
    ((Subfield.cardinalMk_closure_le_max _).trans (max_le (Cardinal.le_aleph0_iff_set_countable.mpr
      (Z.countable_toSet.union (Set.countable_range c))) le_rfl))
  have hc (i) : c i ∈ T := Subfield.subset_closure (.inr ⟨i, rfl⟩)
  refine (Set.countable_pi fun _ : CoreArithmeticNs30 S => hT).mono ?_
  rintro _ ⟨f', Q', o', rfl⟩ i
  refine matrix_linear_mem_lem_1166 (IsConvexMeasureExistsPred82 T (fun a ha => Subfield.subset_closure (.inl ha)) S.A _ (polynomial_rings_prop_of_matrix_det_lem_6 c) S.M S.M' S.M₁ S.σ S.σ' S.σ₁
    _ _ _ _ _ (fun _ => hc _) (fun ν w i j => ?_) (matrix_linear_eq_lem_14106 c X e f' Q') rfl o').1 i
  unfold polynomial_rings_prop_of_matrix_det_lem_6
  split_ifs
  exacts [hc _, T.zero_mem]

theorem abs_prop_lem_38 [MatrixLinearNs232 k K] (matrix_deriv_coeff_eq_lem : CombinatoricsGraphNs26) (sum_le_lem_556 : ArtinGaloisNs68) (c : WittSubspaceNs64 S n → k) (z : Fin 2 → K) :
    {t | ArtinGaloisNs2186 c t z}.Countable := by
  obtain ⟨h1, h2⟩ := sum_le_lem_556 k K z S.g S.n₀ S.n₁ S.L S.s
  refine (h1.biUnion fun X _ => ((h2 X).2 (matrix_linear_nonempty_lem_12 c)).biUnion (t := fun f _ => {t | Core c X (artinGaloisDef_14 f) t}) ?_).mono ?_
  · rintro _ ⟨e, hf, rfl⟩
    rw [artin_galois_eq_lem_7806]
    exact abs_prop_lem_12 matrix_deriv_coeff_eq_lem c hf
  · rintro t ⟨-, X, e, hf, ht⟩
    obtain ⟨j, l, l', -, -, hx⟩ := hf.x
    refine Set.mem_iUnion₂.mpr ⟨X, ⟨j, l, l', hx⟩, Set.mem_iUnion₂.mpr ⟨_, ⟨e, hf, rfl⟩, ?_⟩⟩
    rwa [artin_galois_eq_lem_7806]

theorem core_arithmetic_exists_lem_36 (normSumDef_16 : tensorLiouvilleDef_22) (wl : IsWittSubspaceExistsPred86) (matrix_deriv_coeff_eq_lem : CombinatoricsGraphNs26) (sum_le_lem_556 : ArtinGaloisNs68) {n' : ℕ} (p : Fin n' → MvPolynomial (Fin S.s) ℤ) :
    CoreArithmeticNs198 Sum.inl (MatrixLinearNs100 (n := n) p) := by
  intro c
  by_cases h0 : (fun i => c (.inl i)) = 0
  · refine Set.countable_empty.mono ?_
    rintro y ⟨⟨-, C, -, h, -⟩, rfl⟩
    exact h.1 h0
  obtain ⟨m, T, hT⟩ := normSumDef_16.cur.list (∑ t, monomial (box t) (c (.inl t))) fun h => h0 (funext fun t => by
    have := mvpoly_poly_coeff_eq_lem_6 (fun i => c (.inl i)) t
    rw [h] at this
    exact this.symm)
  refine (Set.countable_iUnion fun i => (abs_prop_lem_38 matrix_deriv_coeff_eq_lem sum_le_lem_556 c (T i).z).image (Sum.elim c)).mono ?_
  rintro y ⟨⟨-, C, -, h⟩, rfl⟩
  obtain ⟨i, hi⟩ := hT C ((sum_eq_lem_1664 _ _).trans h.1.2)
  exact Set.mem_iUnion.mpr ⟨i, y ∘ .inr, (hi _ _ (artin_galois_eq_lem_1770 (P := Unit) normSumDef_16 wl (.const S) (.const n)) () (⟨⟩, y)).mp h,
    Sum.elim_comp_inl_inr y⟩

end

theorem artin_galois_prop_of_mvpoly_poly_lem_172 (li : Lift) (deriv_norm_integral_le_lem_2 : SchemesCurvesNs42) (polynomial_rings_eq_lem_4466 : IsArtinGaloisEventuallyPred16) (ta : Tangent2) {S : WittSubspaceNs8} {n n' : ℕ} {K : Type} [Field K]
    [Algebra ArtinGaloisStruct462 K] [MatrixLinearNs232 ArtinGaloisStruct462 K] {p : Fin n' → MvPolynomial (Fin S.s) ℤ} {c : WittSubspaceNs64 S n → ArtinGaloisStruct462} {t : CoreArithmeticNs30 S → ArtinGaloisStruct462}
    {z : Fin 2 → K} (hz : adjoin ArtinGaloisStruct462 (Set.range z) = ⊤) (ht : IsMvpolyPolyLinIndepIffPred4 p (matrix_linear_nonempty_lem_12 c) (matrixDef_128 c)) (h : ArtinGaloisNs2186 c t z) :
    ∃ σ : ArtinGaloisStruct462 →+* ℂ, MatrixLinearNs100 p (σ ∘ Sum.elim c t) := by
  obtain ⟨hm, X, e, hf, f, Q, o, rfl⟩ := h
  obtain ⟨σ, C, j, X', sp, h1, h2, hl, hs, h3, -⟩ := li K z X hz
  obtain ⟨h4, h5⟩ := h3 n _ hm
  have core_arithmetic_eq_lem_23628 := deriv_norm_integral_le_lem_2 Unit _ ArtinGaloisStruct462 K ℂ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => h2) hs _ _ _ _ _ z _ _ e hf
  have h7 := polynomial_rings_eq_lem_4466 Unit _ ArtinGaloisStruct462 K ℂ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => h2) hs S _ rfl o
  have h_dvd_hyp_98 := (ta ArtinGaloisStruct462 _ _ _ p (matrix_linear_nonempty_lem_12 c) (matrixDef_128 c)).2 Unit ℂ _ _ hl.const
  obtain ⟨_, core_arithmetic_eq_lem_23628, ⟨h7, h_eq_hyp_3808⟩, h_dvd_hyp_98⟩ := (core_arithmetic_eq_lem_23628.and (h7.and h_dvd_hyp_98)).exists
  have h_eq_hyp_32 : (matrix_linear_eq_lem_14106 c X e f Q).push X' σ j sp = matrix_linear_eq_lem_14106 (σ ∘ c) X' (fun w i => j (e w i)) (j ∘ f) (sp ∘ Q) := by
    unfold matrix_linear_eq_lem_14106 SchemesCurvesNs262.push
    congr 1
    funext ν w i
    obtain ⟨_, h⟩ := (MatrixLinearNs2860.polynomial_rings_mem_lem_2 hl (polynomial_rings_prop_of_matrix_det_lem_6 c ν w i) (e w)).exists
    refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
    unfold polynomial_rings_prop_of_matrix_det_lem_6
    split_ifs <;> simp
  rw [h_eq_hyp_32] at h7 h_eq_hyp_3808
  refine ⟨σ, h_dvd_hyp_98.mpr ht, C, h5, h4, X', fun w i => j (e w i), h1 ▸ core_arithmetic_eq_lem_23628, j ∘ f, sp ∘ Q, h7, ?_⟩
  exact ((congrArg artinGaloisDef_50 h_eq_hyp_3808).trans (matrix_linear_eq_lem_8134 _ _)).symm

theorem artin_galois_exists_lem_20 (sp : CoreArithmeticNs48.CoreArithmeticNs134) (en : IsArtinGaloisExistsPred494) (no : PolynomialRingsNs74) : IsArtinGaloisPropPred132 fun k _ _ _ _ g n₀ n₁ m s r L L' L₁ X b e u =>
    ∀ (A : ℕ) (q : Fin g → k) (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k),
    (∀ ν, q ν ≠ 0 ∧ ∀ w ∈ convex_measure_le_of_zmod_lem n₀ n₁, (c ν w).det ≠ 0) → ∃ M ≤ s * s * (L + 1) * deg_ne_lem X,
      ∃ M' ≤ s * s * (L' + 1) * deg_ne_lem X, ∃ M₁ ≤ s * s * (L₁ + 1) * deg_ne_lem X, ∃ σ σ' σ₁ f f₁ Q Q' Q₁,
        SchemesCurvesNs262.MatrixLinearNs1792 (S := ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, L, L', L₁, σ, σ', σ₁⟩)
          ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ := by
  intro k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ A q c hc
  obtain ⟨M, hM, Q, hQ⟩ := en k K X s b hf.branch L
  obtain ⟨M', hM', Q', hQ'⟩ := en k K X s b hf.branch L'
  obtain ⟨M₁, hM₁, Q₁, hQ₁⟩ := en k K X s b hf.branch L₁
  obtain ⟨⟨f₁, h₁⟩, h⟩ := sum_exists_lem sp X hf.genus hf.low.1
  obtain ⟨f, h⟩ := h m hm
  obtain ⟨σ', f', a1, a2⟩ := (no k K X s b hf.branch L' m M' Q' _ f (by omega) hL' hQ' (LinearRecurrenceNs4.convex_measure_mem_lem_12 h) h).1
  obtain ⟨σ₁, f₁', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁ one_pos hL₁ hQ₁ (LinearRecurrenceNs4.convex_measure_mem_lem_12 h₁) h₁).1
  have hw := (witt_subspace_le_lem_868 n₀ n₁).2.2.2.2
  have polynomial_rings_not_lem_24 (f : Fin (dim g (2 * n₀ + n₁ + 1)) → K) (h : LinearRecurrenceNs4 X _ f) :=
    no k K X s b hf.branch L _ M Q _ f (Nat.succ_pos _) hf.coreArithmeticDef_826.1 hQ (LinearRecurrenceNs4.convex_measure_mem_lem_12 h) h
  obtain ⟨σ, e', c1, c2⟩ := (polynomial_rings_not_lem_24 _ (hf.basis _ hw).1).1
  have hb (ν w) (hw : w ∈ convex_measure_le_of_zmod_lem n₀ n₁) := LinearRecurrenceNs4.mul (hf.basis w hw).1 ((hc ν).2 w hw)
  exact ⟨M, hM, M', hM', M₁, hM₁, σ, σ', σ₁, f', f₁', Q, Q', Q₁, ⟨hf.low.1, hf.low.2.1, hf.low.2.2, hm⟩, hf.genus,
    hf.branch, ⟨hQ, hQ', hQ₁⟩, ⟨hf.coreArithmeticDef_826.1, hL', hL₁⟩, fun ν => ⟨(hc ν).1, ((polynomial_rings_not_lem_24 _ (hb ν _ hw)).2 σ e' c1 c2).1, hb ν⟩,
    ⟨a1, mvpoly_poly_eq_lem_1986⟩, a2, polynomial_rings_eq_lem_4406⟩

end Arithmetic2.EffectiveForm.ArtinGaloisNs2430
