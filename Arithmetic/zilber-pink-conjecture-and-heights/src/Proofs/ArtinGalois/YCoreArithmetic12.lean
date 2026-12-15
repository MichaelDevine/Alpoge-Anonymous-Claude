import Proofs.ArtinGalois.YCardExistsPred64
import Proofs.ArtinGalois.CoreArithmeticNs1418Matrix10
import Proofs.MatrixLinear.CoreArithmeticNs1418Mono

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.Y
open MatrixLinearNs2372 Matrix MvPolynomial PolynomialRingsNs1114
variable {g : ℕ} {𝓕 : Set (ArtinGaloisNs1088 g → ℂ)} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {S V W W' : Set (ArtinGaloisNs1088 g)}

theorem core_arithmetic_prop_lem_12 (h : Closed2 𝓕 W) : W ⊆ absDef_314 g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ h => h.1

theorem core_arithmetic_eq_lem_244 (h : WellDefined 𝓕 Γ) (W) : BddAbove (chains_2 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by rintro _ ⟨c, h1, h2⟩; exact ⟨c, h1, fun i => ⟨(h2 i).1, core_arithmetic_prop_lem_12 (h2 i).1.1⟩⟩)

theorem abs_le_lem_20 (h : WellDefined 𝓕 Γ) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (core_arithmetic_eq_lem_244 h _) fun _ ⟨c, h1, h2⟩ => ⟨c, h1, fun i => ⟨(h2 i).1, (h2 i).2.trans s⟩⟩

theorem core_arithmetic_lt_lem_440 (h : WellDefined 𝓕 Γ) (a : Subvariety 𝓕 W) (b : Subvariety 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, h1, h2⟩ := Nat.sSup_mem (s := chains_2 𝓕 W)
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨a, subset_rfl⟩⟩ (core_arithmetic_eq_lem_244 h W)
  unfold dim
  generalize sSup (chains_2 𝓕 W) = n at c h1 h2
  refine le_csSup (core_arithmetic_eq_lem_244 h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact (h2 _).2.trans_ssubset s
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact h1 Fin.castSucc_lt_succ
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_last]; exact ⟨b, subset_rfl⟩
    · rw [Fin.snoc_castSucc]; exact ⟨(h2 j).1, (h2 j).2.trans s.subset⟩

theorem artin_galois_exists_lem_518 (h : WellDefined 𝓕 Γ) {P : Set (ArtinGaloisNs1088 g) → Prop} (hP : ∀ Y, P Y → Subvariety 𝓕 Y) (a : P W) :
    ∃ W', W ⊆ W' ∧ Maximal P W' := by
  have b : BddAbove (dim 𝓕 '' {Y | P Y ∧ W ⊆ Y}) :=
    ⟨_, Set.forall_mem_image.2 fun Y hY => abs_le_lem_20 h (core_arithmetic_prop_lem_12 (hP Y hY.1).1)⟩
  obtain ⟨Y, h1, h2⟩ := Nat.sSup_mem (Set.Nonempty.image _ (by exact ⟨W, a, subset_rfl⟩)) b
  exact ⟨Y, h1.2, h1.1, fun Y' p s => by_contra fun n => (core_arithmetic_lt_lem_440 h (hP _ h1.1) (hP _ p) ⟨s, n⟩).not_ge
    (h2 ▸ le_csSup b ⟨Y', ⟨p, h1.2.trans s⟩, rfl⟩)⟩

theorem core_arithmetic_eq_lem_248 (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : AbelianHeightsNs14 g ℤ) τ = τ := by
  rw [arithmeticAction, den, Matrix.map_one _ Int.cast_zero Int.cast_one, ← fromBlocks_one, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

theorem abs_exists_lem_542 (h : WellDefined (forms Γ) Γ) (c : Closed2 (forms Γ) W) {τ} (hτ : τ ∈ W) :
    {τ' | ∃ γ ∈ Γ, τ' = arithmeticAction γ.1 τ} ⊆ W := fun τ' h' => by
  obtain ⟨T, t, rfl⟩ := c
  refine ⟨core_arithmetic_prop_lem_12 (h.1 τ hτ.1).1 h', fun f hf => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := h'
  obtain ⟨k, hk⟩ := t hf
  rw [hk.inv γ hγ τ hτ.1, hτ.2 f hf, mul_zero]

theorem artin_galois_exists_of_abs_lem (h : WellDefined (forms Γ) Γ) (hV : Subvariety (forms Γ) V) (l : IsLeast {S | WittSubspaceNs904 Γ S ∧ V ⊆ S} S) {T τ}
    (t : WittSubspaceNs904 Γ T) (d : dim (forms Γ) V + dim (forms Γ) T < dim (forms Γ) S) (hτ : τ ∈ V ∩ T) :
    ∃ W, Optimal (forms Γ) Γ V W ∧ τ ∈ W ∧ dim (forms Γ) W < dim (forms Γ) V := by
  obtain ⟨W, abelianHeightsDef_260, ⟨a, b, c⟩, complexAnalyticDef_38⟩ := artin_galois_exists_lem_518 h (P := fun Y => Subvariety (forms Γ) Y ∧ Y ⊆ V ∧
    defect (forms Γ) Γ Y ≤ dim (forms Γ) T) (fun _ p => p.1) ⟨h.1 τ (core_arithmetic_prop_lem_12 hV.1 hτ.1), abs_exists_lem_542 h hV.1 hτ.1, by
      have := Nat.sInf_le (s := {n | ∃ S, WittSubspaceNs904 Γ S ∧ {τ' | ∃ γ ∈ Γ, τ' = arithmeticAction γ.1 τ} ⊆ S ∧ dim (forms Γ) S = n})
        ⟨T, t, abs_exists_lem_542 h (h.2.1 T t).1 hτ.2, rfl⟩
      simp only [defect]
      omega⟩
  refine ⟨W, ⟨a, b, fun Y y s1 s2 => not_le.1 fun n => s1.2 (complexAnalyticDef_38 ⟨y, s2, n.trans c⟩ s1.1)⟩, abelianHeightsDef_260 ⟨1, Γ.one_mem, (core_arithmetic_eq_lem_248 τ).symm⟩,
    core_arithmetic_lt_lem_440 h a hV ⟨b, fun e => ?_⟩⟩
  obtain rfl := b.antisymm e
  obtain ⟨S', a', b', k⟩ := Nat.sInf_mem (s := {n | ∃ S, WittSubspaceNs904 Γ S ∧ W ⊆ S ∧ dim (forms Γ) S = n}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := abs_le_lem_20 h (l.2 ⟨a', b'⟩)
  simp only [defect] at c
  omega

theorem matrix_linear_eq_lem_58 {ι : Type} {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (c : ℂ) (x : ι → ℂ) :
    eval (fun i => c * x i) P = c ^ k * eval x P := by
  simp only [eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i ∈ d.support, d i = k := by
    show d.degree = k
    rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring
theorem artin_galois_eq_of_mvpoly_poly_lem_168 {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k) {x : Fin (r + 1) → ℂ} (h : x 0 ≠ 0) :
    eval x P = x 0 ^ k * eval (Fin.cons 1 fun i => x i.succ / x 0) P := by
  rw [← matrix_linear_eq_lem_58 hP]
  congr 2
  funext i
  refine i.cases (by simp) fun i => ?_
  rw [Fin.cons_succ, mul_div_cancel₀ _ h]
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1040 {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k)
    (h : ∀ x : Fin r → ℂ, eval (Fin.cons 1 x) P = 0) : P = 0 := by
  refine (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * P) (q := 0) fun x => ?_)).resolve_left (X_ne_zero _)
  by_cases h0 : x 0 = 0
  · simp [h0]
  · rw [map_mul, artin_galois_eq_of_mvpoly_poly_lem_168 hP h0, h, mul_zero, mul_zero, map_zero]
theorem artin_galois_prop_of_mvpoly_poly_lem_132 (K : Subfield ℂ) {e : ℕ} {P : MvPolynomial (Fin 2) ℂ} (h0 : P ≠ 0) (hP : PolynomialRingsNs232 K e P) {x : Fin 2 → ℂ}
    (hx : x 0 ≠ 0) (h : eval x P = 0) : FinitelyGeneratedOfDegree.GeneralPosition K e {x 1 / x 0} := by
  obtain ⟨⟨k, ke, hk⟩, hc⟩ := hP
  let p : Polynomial K := ∑ m ∈ P.support, Polynomial.monomial (m 1) ⟨P.coeff m, hc m⟩
  have ev : ∀ y : Fin 1 → ℂ, Polynomial.aeval (y 0) p = eval (Fin.cons 1 y) P := fun y => by
    simp only [p, map_sum, Polynomial.aeval_monomial, eval_eq']
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Eq.trans ?_ (Fin.prod_univ_two _).symm)
    exact ((congrArg (· * _) (one_pow _)).trans (one_mul _)).symm
  have p0 : p ≠ 0 := fun e => h0 (polynomial_rings_eq_of_mvpoly_poly_lem_1040 hk fun y => by rw [← ev, e, map_zero])
  have p1 : Polynomial.aeval (x 1 / x 0) p = 0 := (ev fun i => x i.succ / x 0).trans
    ((mul_eq_zero.1 ((artin_galois_eq_of_mvpoly_poly_lem_168 hk hx).symm.trans h)).resolve_left (pow_ne_zero _ hx))
  have hi : IsIntegral K (x 1 / x 0) := IsAlgebraic.isIntegral ⟨p, p0, p1⟩
  refine ⟨_, IntermediateField.adjoin.finiteDimensional hi, ?_, IntermediateField.subset_adjoin _ _⟩
  rw [IntermediateField.adjoin.finrank hi]
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ p1) p0).trans (Polynomial.natDegree_sum_le_of_forall_le _ _
    fun m hm => (Polynomial.natDegree_monomial_le _).trans ?_)
  exact ((Finsupp.le_degree 1 m).trans (le_totalDegree hm)).trans (hk.totalDegree_le.trans ke)
theorem card_prop_lem_94 (K : Subfield ℂ) {ι : Type} (s : Finset ι) (x : ι → ℂ) {n : ℕ} (h : ∀ i, FinitelyGeneratedOfDegree.GeneralPosition K n {x i}) :
    FinitelyGeneratedOfDegree.GeneralPosition K (n ^ s.card) (x '' s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L, _, l1, sqrtNormIntegralDef⟩ := ih
    obtain ⟨L', _, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := h a
    refine ⟨L ⊔ L', inferInstance, (IntermediateField.finrank_sup_le L L').trans ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha, pow_succ]; exact Nat.mul_le_mul l1 core_arithmetic_le_lem_1308
    · rw [Finset.coe_insert, Set.image_insert_eq]
      exact Set.insert_subset ((le_sup_right : L' ≤ _) (core_arithmetic_le_lem_2090 rfl)) fun y hy => (le_sup_left : L ≤ _) (sqrtNormIntegralDef hy)
theorem coeff_mem_of_mvpoly_poly_lem_88 (K : Subfield ℂ) {ι ι' : Type} (f : ι → ι') {P : MvPolynomial ι ℂ} (h : ∀ m, P.coeff m ∈ K) (m) :
    (rename f P).coeff m ∈ K := by
  classical
  rw [P.as_sum, map_sum, coeff_sum]
  refine sum_mem fun d _ => ?_
  rw [rename_monomial, coeff_monomial]
  split_ifs
  exacts [h d, zero_mem K]

variable {K : IntermediateField ℚ ℂ} {M : ℕ} {ω ω' : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

theorem abs_subset_lem_18 (h : WellDefined (forms Γ) Γ) (f : FewOptimal Γ K M ω ω' V) : IsCardExistsPred64 Γ K M ω ω' V := by
  have o : {Q | Maximal (fun Y => WittSubspaceNs904 Γ Y ∧ Y ⊆ V) Q} ⊆ {W | Optimal (forms Γ) Γ V W} := fun Q hQ => by
    refine ⟨h.2.1 Q hQ.1.1, hQ.1.2, fun W w s1 s2 => ?_⟩
    have linear_recurrence_eq_lem_486 := Nat.sInf_le (s := {n | ∃ S, WittSubspaceNs904 Γ S ∧ Q ⊆ S ∧ dim (forms Γ) S = n})
      ⟨Q, hQ.1.1, subset_rfl, rfl⟩
    obtain ⟨S₀, l, -⟩ := h.2.2.2 W w
    obtain ⟨S, a, b, linear_recurrence_eq_lem_500⟩ := Nat.sInf_mem (s := {n | ∃ S, WittSubspaceNs904 Γ S ∧ W ⊆ S ∧ dim (forms Γ) S = n})
      ⟨_, S₀, l.1, l.2, rfl⟩
    have := core_arithmetic_lt_lem_440 h w (h.2.1 S a) ⟨b, fun c => s1.2 (b.trans (hQ.2 ⟨a, c.trans s2⟩ (s1.1.trans b)))⟩
    simp only [defect]
    omega
  refine ⟨(f.1.subset o).toFinset, le_trans (Nat.cast_le.2 ?_) f.2.1, fun Q hQ => ?_, fun S a b => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (f.1.subset o)]; exact Set.ncard_le_ncard o f.1
  · have hQ := (Set.Finite.mem_toFinset _).1 hQ
    obtain ⟨d, S, l, c⟩ := f.2.2 Q (o hQ)
    exact ⟨hQ.1.1, hQ.1.2, d, (l.2 ⟨hQ.1.1, subset_rfl⟩).antisymm l.1.2 ▸ c⟩
  · obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := artin_galois_exists_lem_518 h (P := fun Y => WittSubspaceNs904 Γ Y ∧ Y ⊆ V) (fun Y p => h.2.1 Y p.1) ⟨a, b⟩
    exact ⟨Q, (Set.Finite.mem_toFinset _).2 core_arithmetic_exists_lem_182, witt_subspace_eq_lem_336⟩

theorem artin_galois_prop_lem_2976 (h : WellDefined (forms Γ) Γ) (hn : ∀ τ ∈ absDef_314 g, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ≠ 0) (f : FewOptimal Γ K M ω ω' V) :
    IsCardAbsExistsPred10 Γ K M ω ω' V := fun hV d S l => by
  classical
  choose! p hp using fun (W : Set (ArtinGaloisNs1088 g)) (hW : Optimal (forms Γ) Γ V W) => hW.1.2.1
  refine ⟨f.1.toFinset.image p, le_trans (Nat.cast_le.2 (Finset.card_image_le.trans
    (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1, Finset.forall_mem_image.2 fun W hW =>
      (f.1.mem_toFinset.1 hW).2.1 (hp W (f.1.mem_toFinset.1 hW)), fun T t s d' τ hτ => ?_⟩
  obtain ⟨W, o, m, w⟩ := artin_galois_exists_of_abs_lem h hV l t (by omega) hτ
  have e : ∀ x ∈ W, W ⊆ {τ' | ∃ γ ∈ Γ, τ' = arithmeticAction γ.1 x} := fun x hx => by_contra fun n => by
    have := core_arithmetic_lt_lem_440 h (h.1 _ (core_arithmetic_prop_lem_12 o.1.1 hx)) o.1 ⟨abs_exists_lem_542 h o.1.1 hx, n⟩
    omega
  obtain ⟨core_arithmetic_eq_lem_10620, T₀, l₀, c⟩ := f.2.2 W o
  rw [show dim (forms Γ) W = 0 by omega] at core_arithmetic_eq_lem_10620
  refine ⟨⟨p W, Finset.mem_image_of_mem p ((Set.Finite.mem_toFinset _).2 o), e _ (hp W o) m⟩, ?_, T₀,
    ⟨⟨l₀.1.1, l₀.1.2 m⟩, fun T' t' => l₀.2 ⟨t'.1, (e τ m).trans (abs_exists_lem_542 h (h.2.1 T' t'.1).1 t'.2)⟩⟩, c⟩
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hn τ (core_arithmetic_prop_lem_12 hV.1 hτ.1))
  obtain ⟨L, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := card_prop_lem_94 K.toSubfield Finset.univ (artin_galois_eq_lem_56 M c₀ τ) (n := ⌊ω⌋₊) fun i => by
    obtain ⟨k, P, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := core_arithmetic_eq_lem_10620 ![c₀, i]
    obtain ⟨L, a, b, c⟩ := artin_galois_prop_of_mvpoly_poly_lem_132 K.toSubfield linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 (x := matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ∘ ![c₀, i]) h0 (linear_recurrence_eq_lem_844 τ m)
    exact ⟨L, a, b.trans (Nat.le_floor linear_recurrence_eq_lem_486), c⟩
  refine ⟨L, l1, by simpa [two_mul] using sqrtNormIntegralDef, fun c₁ c => ?_⟩
  have := div_mem (core_arithmetic_le_lem_1308 ⟨c, Finset.mem_univ c, rfl⟩) (core_arithmetic_le_lem_1308 ⟨c₁, Finset.mem_univ c₁, rfl⟩)
  rwa [artin_galois_eq_lem_56, artin_galois_eq_lem_56, div_div_div_cancel_right₀ h0] at this

theorem mvpoly_poly_val_le_lem (f : SchemesCurvesNs450) (hl : ConvexMeasureCellNs8 g M 𝒯) (hG : IsMatrixLinearExistsPred524 g M) (hΓ : Over Γ M) (hV : Subvariety (forms Γ) V) :
    ∃ c : Fin (dim (forms Γ) V + 1) → MatrixLinearNs1568 g M, ∀ (k : ℕ) (P : MvPolynomial (Fin (dim (forms Γ) V + 1)) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ V, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ∘ c) P = 0) → P = 0 := by
  have absDef_164 := f.val_fld_3482 g M 𝒯 hl
  obtain ⟨hno, tensorKronecker⟩ := f.val_fld_4112 _ _ _ _ _ absDef_164
  obtain ⟨-, -, hidx, -, polynomial_rings_eq_lem_148, hinv, -, -⟩ := f.val_fld_3636 g M 𝒯 hl
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  obtain ⟨W, o, m, d⟩ := (CoreArithmeticNs388.core_arithmetic_exists_lem_146 (a := fun (γ : IsMultiplicativeSpectrumPoint g) τ => arithmeticAction γ.1 τ) (W' := V) (f.val_fld_5100 g M 𝒯 hl Γ hΓ) f.val_fld_2810 hno
    (fun τ hτ => ⟨polynomial_rings_mem_lem_82 f.val_fld_4024 τ, fun γ _ => ⟨polynomial_rings_mem_lem_578 f.val_fld_4024 γ hτ, fun δ _ => polynomial_rings_eq_lem_878 f.val_fld_4024 δ γ hτ⟩⟩)
    (fun W hW => ⟨abs_exists_lem_272 f.val_fld_4024 hidx hinv Γ hW, fun γ _ => polynomial_rings_eq_lem_148 γ W hW⟩)
    (fun S hS γ _ => (f.val_fld_5342 g M 𝒯 hl).2.1 S hS γ) (polynomial_rings_iff_lem_408 f.val_fld_4024 hl hΓ)
    (f.val_fld_6206 _ _ _ _ _ _ _ _ _ absDef_164 (f.val_fld_952 g M 𝒯 hl hG)).1 hV.1 ⟨hV, subset_rfl, fun _ _ a b => (a.2 b).elim⟩).2 τ₀ h₀
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (absDef_164.ne τ₀ (core_arithmetic_prop_lem_12 hV.1 h₀))
  obtain ⟨j, hj⟩ := ((f.val_fld_2068 _ _ (((f.val_fld_1576 _ _ _ _ _ absDef_164).2 c₀).1 W o.1 ⟨τ₀, m, h0⟩).1).1 (dim (forms Γ) V)).1
    (d.symm.trans (tensorKronecker W c₀ o.1 ⟨τ₀, m, h0⟩)).le
  refine ⟨Fin.cons c₀ j, fun k P hP h => polynomial_rings_eq_of_mvpoly_poly_lem_1040 hP fun x => ?_⟩
  have ev : ∀ y : Fin (dim (forms Γ) V) → ℂ, aeval y (bind₁ (Fin.cons 1 X) P) = eval (Fin.cons 1 y) P := fun y => by
    rw [aeval_bind₁]
    refine congrArg (fun z => eval z P) (funext fun i => ?_)
    exact i.cases (by simp) fun i => by simp
  rw [← ev, hj (bind₁ (Fin.cons 1 X) P) ?_, map_zero]
  rintro _ ⟨τ, ⟨t1, t2⟩, rfl⟩
  rw [aeval_rename, ev]
  exact (mul_eq_zero.1 ((artin_galois_eq_of_mvpoly_poly_lem_168 hP (x := matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ∘ Fin.cons c₀ j) t2).symm.trans (h τ (o.2.1 t1)))).resolve_left
    (pow_ne_zero _ t2)

theorem artin_galois_prop_lem_1250 (x : SchemesCurvesNs450) (hl : ConvexMeasureCellNs8 g M 𝒯) (hG : IsMatrixLinearExistsPred524 g M) (hΓ : Over Γ M) (h : WellDefined (forms Γ) Γ)
    (f : FewOptimal Γ K M ω ω' V) : IsMvpolyPolyAbsExistsPred48 Γ K M ω V := fun hV S l => by
  classical
  obtain ⟨c, hc⟩ := mvpoly_poly_val_le_lem x hl hG hΓ hV
  let s := f.1.toFinset.filter fun W => dim (forms Γ) W < dim (forms Γ) V
  have key : ∀ W ∈ s, ∃ (k : ℕ) (P : MvPolynomial (Fin (dim (forms Γ) V + 1)) ℂ), (k : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous k ∧
      (∀ m, P.coeff m ∈ K.toSubfield) ∧ ∀ τ ∈ W, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ ∘ c) P = 0 := fun W hW => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hW
    have le : dim (forms Γ) W + 2 ≤ dim (forms Γ) V + 1 := by omega
    obtain ⟨e, P, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, ⟨⟨k, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩, linear_recurrence_eq_lem_372⟩, core_arithmetic_le_of_matrix_zmod_lem⟩ := (f.2.2 W (f.1.mem_toFinset.1 a)).1 (c ∘ Fin.castLE le)
    exact ⟨k, rename (Fin.castLE le) P, (Nat.cast_le.2 linear_recurrence_eq_lem_320).trans linear_recurrence_eq_lem_486, fun e => linear_recurrence_eq_lem_500 (rename_injective _ (Fin.castLE_injective le)
      (e.trans (map_zero _).symm)), linear_recurrence_eq_lem_844.rename_isHomogeneous, coeff_mem_of_mvpoly_poly_lem_88 K.toSubfield _ linear_recurrence_eq_lem_372, fun τ hτ => by
        rw [eval_rename]; exact core_arithmetic_le_of_matrix_zmod_lem τ hτ⟩
  choose! k P p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 core_arithmetic_iff_lem_736 using key
  have hom := IsHomogeneous.prod s P k core_arithmetic_ne_zero_lem_70
  refine ⟨∑ W ∈ s, k W, rename c (∏ W ∈ s, P W), ?_, ⟨⟨_, le_rfl, hom.rename_isHomogeneous⟩,
    coeff_mem_of_mvpoly_poly_lem_88 K.toSubfield _ (WittSubspaceNs26.coeff_prod_mem_of_mvpoly_poly_lem (K := K.toSubfield) s P matrix_linear_le_lem_512)⟩, ?_, fun T t _ d τ hτ => ?_⟩
  · have a : (s.card : ℝ) ≤ ω := le_trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans
      (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1
    rw [Nat.cast_sum, sq]
    refine (Finset.sum_le_card_nsmul _ _ _ p1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right a ((Nat.cast_nonneg _).trans a)
  · by_contra! n
    exact Finset.prod_ne_zero_iff.2 p2 (hc _ _ hom fun τ hτ => by rw [← eval_rename]; exact n τ hτ)
  · obtain ⟨W, o, m, w⟩ := artin_galois_exists_of_abs_lem h hV l t d hτ
    have hW : W ∈ s := Finset.mem_filter.2 ⟨f.1.mem_toFinset.2 o, w⟩
    rw [eval_rename, map_prod]
    exact Finset.prod_eq_zero hW (core_arithmetic_iff_lem_736 W hW τ m)

theorem artin_galois_eq_lem_9686 (x : SchemesCurvesNs450) (zp : ZilberPink) (hl : ConvexMeasureCellNs8 g M 𝒯) (hG : IsMatrixLinearExistsPred524 g M) {C κ} (b : ConvexMeasureNs48 g M C κ) : WittSubspaceWeightsNs4 g M C κ := by
  rintro Γ hΓ V hV δ D e K he hK hc _ _ rfl rfl
  have h := (zp g Γ ⟨M, hl.1, hΓ⟩).1
  have f := (b Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨abs_subset_lem_18 h f, artin_galois_prop_lem_1250 x hl hG hΓ h f, artin_galois_prop_lem_2976 h (x.val_fld_3482 g M 𝒯 hl).ne f⟩

theorem core_arithmetic_prop_lem_1362 (x : SchemesCurvesNs450) (zp : ZilberPink) (hG : IsArtinGaloisExistsPred268) (u : CoreArithmeticNs1418.Uniform2) : Uniform2 := fun g => by
  obtain ⟨M₀, h₀, h⟩ := ((x.val_fld_4652 g).core_arithmetic_eq_lem_264 (hG g)).core_arithmetic_eq_lem_264 (u g)
  refine ⟨M₀, h₀, fun M hM hd => ?_⟩
  obtain ⟨⟨⟨𝒯, l⟩, ga⟩, C, κ, b⟩ := h M hM hd
  exact ⟨C, κ, artin_galois_eq_lem_9686 x zp l ga b⟩
theorem core_arithmetic_eq_lem_15276 (x : SchemesCurvesNs450) (zp : ZilberPink) (good : IsAbelianHeightsLtPred4) (e : CoreArithmeticNs1418.PolynomialRingsNs966) : PolynomialRingsNs966 := fun g M hM hd =>
  artin_galois_eq_lem_9686 x zp (good g M hM hd).polynomial_rings_prop_lem_952 (good g M hM hd).galois_mem_lem_4 (e g M hM hd)

theorem artin_galois_prop_lem_1618 (x : SchemesCurvesNs450) (hq : ∀ g M, 0 < M → ∀ T, T ∈ IsCoreArithmeticIffPred24 g M ↔ ComplexAnalyticNs108.IsCardExistsPred94 T) (good : IsAbelianHeightsLtPred4) (abs_exists_lem_68 : IsAbelianHeightsLePred70) (norm_le_lem_740 : IsAbelianHeightsEqPred1150)
    (eqn : IsAbelianHeightsEqPred796) (ht : IsAbelianHeightsEqPred770) (artinGaloisDef_132 : IsAbelianHeightsLePred10) : PolynomialRingsNs24 := by
  intro g M hM hd Γ hΓ d τ hτ IsPolyCoeffNatDegLePred6
  have tac_step_4 := good g M hM hd
  generalize hb : E 20 M = b at tac_step_4
  have abs_lt_lem_418 := tac_step_4.matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨e1, e2⟩ := norm_le_lem_740 g M b tac_step_4
  have lv : ComplexAnalyticNs108.ConvexMeasureSitesNs g M := ⟨dvd_trans ⟨4, rfl⟩ tac_step_4.dvd, ⟨_, tac_step_4.polynomial_rings_prop_lem_952, hq g M hM⟩, tac_step_4.galois_mem_lem_4, _, e1⟩
  have h := ht g M _ lv ⟨tac_step_4.mono (core_arithmetic_le_lem_4468 30 b), e1, (eqn g M b tac_step_4 lv).mono (up le_rfl)⟩
  rw [abs_le_lem_1444] at h
  have c := artinGaloisDef_132 g M _ (abs_lt_lem_418.E _) (core_arithmetic_le_lem_5026 _ tac_step_4.core_arithmetic_le_lem_1050) hM (core_arithmetic_le_lem_5026 _ tac_step_4.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [abs_le_lem_1444] at c
  have IsMvpolyPolyCoeffEventuallyPred : (0 : ℝ) < N.zmodZmodDef g := by exact_mod_cast N.abelian_heights_lt_lem_88 g
  have artin_galois_le_lem_820 : MatrixLinearNs1524 g (1 / N.zmodZmodDef g) (E (3 + (40 + 30)) b) := (abs_exists_lem_68 g _ b abs_lt_lem_418 tac_step_4.core_arithmetic_le_lem_1050 (one_div_pos.2 IsMvpolyPolyCoeffEventuallyPred)
    (by rw [one_div, inv_inv]; exact_mod_cast tac_step_4.red.2.2)).mono (core_arithmetic_le_lem_6560 le_rfl)
  have k : 2 * E (3 + (40 + 30)) b + 3 ≤ ackermannBound M := by
    refine le_trans (matrix_linear_eq_lem_192 abs_lt_lem_418 (Le.add (Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 le_rfl)) Le.abelian_heights_le_lem_14)) ?_
    rw [← hb, abs_le_lem_1444]
    exact (abs_le_lem_1778 (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  clear h e1 e2 hb
  generalize E (3 + (40 + 30)) b = B at c artin_galois_le_lem_820 k
  generalize ackermannBound M = κ at k
  obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := c d τ hτ IsPolyCoeffNatDegLePred6
  obtain ⟨-, t1, t2⟩ := x.val_fld_5342 g M _ tac_step_4.polynomial_rings_prop_lem_952
  obtain ⟨l, -, matrix_linear_le_lem_2088⟩ := t2 τ hτ
  have d1 : 1 ≤ d := by
    obtain ⟨L, _, polynomial_rings_eq_lem_4406, -⟩ := IsPolyCoeffNatDegLePred6
    exact Module.finrank_pos.trans_le polynomial_rings_eq_lem_4406
  refine ⟨abelian_heights_le_lem_94 Γ (matrixLinearDef_428 M τ), ⟨⟨(polynomial_rings_iff_lem_408 x.val_fld_4024 tac_step_4.polynomial_rings_prop_lem_952 hΓ _).2 ⟨_, l.1.1, rfl⟩, 1, Γ.one_mem, τ, l.1.2, (core_arithmetic_eq_lem_248 τ).symm⟩,
    fun S' hS' => ?_⟩, artin_galois_prop_lem_2592 x tac_step_4.polynomial_rings_prop_lem_952 hΓ (fun τ hτ => (tac_step_4.red.1 τ hτ).imp fun _ => tac_step_4.red.2.1 _) artin_galois_le_lem_820
      ((matrix_linear_le_lem_2088 n).2 ⟨𝔥, h1, h2, h3⟩) ?_⟩
  · obtain ⟨S₀, s0, rfl⟩ := (polynomial_rings_iff_lem_408 x.val_fld_4024 tac_step_4.polynomial_rings_prop_lem_952 hΓ _).1 hS'.1
    obtain ⟨γ, hγ, τ₀, m, e⟩ := hS'.2
    rintro _ ⟨δ, hδ, y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := l.2 ⟨t1 S₀ s0 γ, τ₀, m, e.symm⟩ hy
    refine ⟨δ * γ, mul_mem hδ hγ, z, hz, (polynomial_rings_eq_lem_878 x.val_fld_4024 δ γ ?_).symm⟩
    obtain ⟨_, -, rfl⟩ := s0
    obtain ⟨ε, -, z', hz', rfl⟩ := hz
    exact polynomial_rings_mem_lem_578 x.val_fld_4024 ε hz'.1
  · have : B * n ^ 2 ≤ (κ * d) ^ κ :=
      calc B * n ^ 2 ≤ B * (B * d ^ B) ^ 2 := by gcongr
        _ = B ^ 3 * d ^ (2 * B) := by ring
        _ ≤ κ ^ κ * d ^ κ := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 3).trans
          (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_le_pow_right d1 (by omega))
        _ = _ := (mul_pow _ _ _).symm
    exact_mod_cast this

end CoreArithmeticNs1418.Y
