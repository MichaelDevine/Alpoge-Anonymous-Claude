import Proofs.TensorLiouville.MixedShimuraTensorLiouvilleNs24
import Proofs.TensorLiouville.OptimalSubvarietiesConvexMeasureZmod

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura
open MvPolynomial Filter MatrixLinearNs2372.F
open OptimalSubvarieties (PolynomialRingsStruct232 CoreArithmeticStruct312 artinGaloisDef_56 polynomialRingsDef_528 IsComplexAnalyticEqPred292 ArtinGaloisNs3122 artin_galois_mem_lem_1320 core_arithmetic_mem_lem_608 abs_eq_lem_836 polynomial_rings_prop_lem_1004 artin_galois_eventually_lem_126)
namespace TensorLiouvilleNs24
variable {S S' : TensorLiouvilleNs24} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {p a : ℕ → S.A} {q q' x : S.A}
abbrev artin_galois_eq_lem_88 (S : TensorLiouvilleNs24) (K : Subfield ℂ) (p : S.A) : Set S.A := core_arithmetic_eq_lem_236 S.X S.θ K p
theorem derivDef_10 (S : TensorLiouvilleNs24) : IsMvpolyPolySubmoduleEqZeroPred S.θ AlgebraicNumbers S.X := (S.spec.sub _ S.spec.top).2
theorem MatrixLinearNs2860.convex_measure_mem_lem_12 (h : S.MatrixLinearNs2860 K 𝒰 p q) {V : Set S.A} (hV : Closed2 S.X (IsMvpolyPolyCoeffExistsPred32 S.θ K) V)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ V) : q ∈ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact ⟨h.1, fun f hf => (h.2 f (hT hf)).2 (e.mono fun _ y => y.2 f hf)⟩
theorem MatrixLinearNs2860.artin_galois_eq_lem_88 (h : S.MatrixLinearNs2860 K 𝒰 p q) (h' : S.MatrixLinearNs2860 K 𝒰 p q') : q' ∈ S.artin_galois_eq_lem_88 K q := ⟨h'.1, fun f hf e => (h'.2 f hf).2 ((h.2 f hf).1 e)⟩
theorem tensor_liouville_iff_of_mvpoly_poly_lem {σ : Type} {x : ℕ → σ → ℂ} {ξ : σ → ℂ} (h : ArtinGaloisNs3122 K 𝒰 x ξ) (P : MvPolynomial σ K) :
    aeval ξ P = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), aeval (x m) P = 0 := by
  have := h _ (OptimalSubvarieties.schemes_curves_iff_lem.2 ⟨P, rfl⟩)
  simp only [eval_map] at this
  exact this
theorem matrix_eq_of_val_lem {σ τ : Type} {x : ℕ → σ → ℂ} {y : ℕ → τ → ℂ} {ξ : σ → ℂ} {η : τ → ℂ}
    (h : ArtinGaloisNs3122 K 𝒰 (fun m => Sum.elim (x m) (y m)) (Sum.elim ξ η)) (hη : AlgebraicIndependent K η)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), AlgebraicIndependent K (x m) ∧ ∀ i, y m i ∈ K) : AlgebraicIndependent K (Sum.elim ξ η) := by
  have inv : ∀ P, iterToSum K σ τ (sumToIter K σ τ P) = P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => rw [sumToIter_C, iterToSum_C_C]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => rcases i with i | i <;> simp only [map_mul, a, sumToIter_Xl, sumToIter_Xr, iterToSum_X, iterToSum_C_X]
  refine algebraicIndependent_iff.2 fun P hP => Function.LeftInverse.injective inv ?_
  rw [map_zero]
  ext α : 1
  refine algebraicIndependent_iff.1 hη _ ((tensor_liouville_iff_of_mvpoly_poly_lem (h.comp Sum.inr) _).2 ?_)
  filter_upwards [(tensor_liouville_iff_of_mvpoly_poly_lem h P).1 hP, e] with m u v
  have id : ∀ P : MvPolynomial (σ ⊕ τ) K, aeval (x m) (map (eval fun i => (⟨y m i, v.2 i⟩ : K)) (sumToIter K σ τ P)) =
      aeval (Sum.elim (x m) (y m)) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => simp [sumToIter_C]
    | add _ _ a b => simp only [map_add, a, b]
    | mul_X _ i a => rcases i with i | i <;> simp [a, sumToIter_Xl, sumToIter_Xr] <;> exact Or.inl rfl
  have z := congrArg (fun P => P.coeff α) (algebraicIndependent_iff.1 v.1 _ ((id P).trans u))
  simp only [coeff_map] at z
  have z' : aeval (fun i => (⟨y m i, v.2 i⟩ : K)) ((sumToIter K σ τ P).coeff α) = 0 := z.trans (by simp)
  have := aeval_algebraMap_apply ℂ (fun i => (⟨y m i, v.2 i⟩ : K)) ((sumToIter K σ τ P).coeff α)
  rw [z', map_zero] at this
  exact this
variable (G : PolynomialRingsStruct232) (k : CoreArithmeticStruct312)
include G
theorem polynomial_rings_prop_lem_686 (S : TensorLiouvilleNs24) : ArtinGaloisStruct628 S.X (polynomial_rings_iff_lem_218 S.θ) := (G.f.val_fld_4112 _ _ _ S.θ S.𝒯 S.model).1
theorem mono {W W' : Set S.A} (h : W ⊆ W') : S.matrixLinearDef_510 W ≤ S.matrixLinearDef_510 W' := (G.f.val_fld_2810 _ _ _ (polynomial_rings_prop_lem_686 G S)).2.2.2.1 W W' h
theorem tensor_liouville_eq_lem_194 (h : x ∈ S.X) : Closed2 S.X (IsMvpolyPolyCoeffExistsPred32 S.θ AlgebraicNumbers) (S.sp x) :=
  have h := S.spec.sub _ (S.spec.least x h).1.1
  ((G.f.val_fld_1230 _ _ S.X S.θ).1 _ h.1.1).2.1 _ h.2
theorem tensor_liouville_le_lem_194 [i : IsAlgClosed K] (h : x ∈ S.X) : Subvariety S.X (polynomial_rings_iff_lem_218 S.θ) (S.artin_galois_eq_lem_88 K x) :=
  ((G.f.val_fld_3504 _ _ _ S.θ S.𝒯 S.model).2 S.derivDef_10 K i x h).1
theorem tensor_liouville_eventually_lem_12 (h : q ∈ S.X) (h' : x ∈ S.X) (e : x ∈ S.sp q) : S.sd x ≤ S.sd q :=
  mono G ((S.spec.least x h').2 ⟨(S.spec.least q h).1.1, e⟩)
theorem MatrixLinearNs2860.ev (h : S.MatrixLinearNs2860 K 𝒰 p q) (hp : ∀ m, p m ∈ S.X) : ∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ S.artin_galois_eq_lem_88 K q := by
  obtain ⟨s, s1, s2, witt_subspace_eq_lem_2272⟩ := OptimalSubvarieties.core_arithmetic_exists_lem_676 (polynomial_rings_prop_lem_686 G S) (T := {f ∈ IsMvpolyPolyCoeffExistsPred32 S.θ K | f q = 0})
    fun f hf => OptimalSubvarieties.artin_galois_subset_lem_62 _ (Set.subset_univ _) hf.1
  exact ((eventually_all_finite s2).2 fun f hf => (h.2 f (s1 hf).1).1 (s1 hf).2).mono fun m y =>
    ⟨hp m, fun f hf h0 => witt_subspace_eq_lem_2272 _ (hp m) y f ⟨hf, h0⟩⟩
include k
theorem tensor_liouville_eq_lem_356 [i : IsAlgClosed K] (h : x ∈ S.X) : S.matrixLinearDef_510 (S.artin_galois_eq_lem_88 K x) = artinGaloisDef_56 K (S.θ x) := by
  have n := S.model.ne x h
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  exact eq_of_forall_le_iff fun r => ((((G.f.val_fld_3504 _ _ _ S.θ S.𝒯 S.model).2 S.derivDef_10 K i x h).2 c hc).2 r).trans
    ((k.hRK _ _ K _ _ n n).1 c hc r).symm
theorem tensor_liouville_eventually_lem_42 (h : q ∈ S.X) (e : x ∈ S.artin_galois_eq_lem_88 AlgebraicNumbers q) : S.sd x ≤ S.sd q ∧ S.mvpolyPolyIdealDef_142 x ≤ S.mvpolyPolyIdealDef_142 q :=
  ⟨tensor_liouville_eventually_lem_12 G h e.1 (abs_eq_lem_836 (tensor_liouville_eq_lem_194 G h) (S.spec.least q h).1.2 e), OptimalSubvarieties.artin_galois_le_lem_1860 k.hRK (S.model.ne x e.1) e⟩
omit G in
theorem artin_galois_eq_lem_8862 (R : S.MatrixLinearNs100 S') (𝒰 : Ultrafilter ℕ) {p' : ℕ → S'.A} (hp : ∀ m, p m ∈ S.X) (hp' : ∀ m, p' m ∈ S'.X)
    (e : ∀ᶠ m in (𝒰 : Filter ℕ), R.R (p m) (p' m)) : ∃ q q', S.MatrixLinearNs2860 AlgebraicNumbers 𝒰 p q ∧ S'.MatrixLinearNs2860 AlgebraicNumbers 𝒰 p' q' ∧ R.R q q' ∧
      ∀ n, (∀ᶠ m in (𝒰 : Filter ℕ), n ≤ S.mvpolyPolyIdealDef_142 (p m) ∧ S'.mvpolyPolyIdealDef_142 (p' m) = 0) → S'.mvpolyPolyIdealDef_142 q' + n ≤ S.mvpolyPolyIdealDef_142 q ∧ S'.sd q' + n ≤ S.sd q := by
  obtain ⟨c₀, T, hT, ev⟩ := OptimalSubvarieties.prod_eventually_lem S.model 𝒰 hp
  obtain ⟨h_step_hyp_55408, T', hT', matrix_linear_ne_zero_of_mvpoly_poly_lem_16⟩ := OptimalSubvarieties.prod_eventually_lem S'.model 𝒰 hp'
  obtain ⟨ξ, hξ⟩ := (k.val_fld_2644 _ AlgebraicNumbers 𝒰 (fun m => Sum.elim (linear_recurrence_le_lem S.θ c₀ (p m)) (linear_recurrence_le_lem S'.θ h_step_hyp_55408 (p' m))) inferInstance).1
  obtain ⟨q, a1, a2, a3⟩ := OptimalSubvarieties.tensor_liouville_exists_of_prod_lem S.model S.derivDef_10 le_rfl hp hT ev (hξ.comp Sum.inl)
  obtain ⟨q', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := OptimalSubvarieties.tensor_liouville_exists_of_prod_lem S'.model S'.derivDef_10 le_rfl hp' hT' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (hξ.comp Sum.inr)
  obtain rfl : ξ = Sum.elim (linear_recurrence_le_lem S.θ c₀ q) (linear_recurrence_le_lem S'.θ h_step_hyp_55408 q') := by rw [a3, polynomial_rings_eq_lem_3516]; ext (_ | _) <;> rfl
  obtain ⟨𝓡, r1, r2⟩ := R.cl
  have r : R.R q q' := (r2 q a1 q' mvpoly_poly_eq_lem_1986 _ _ (inv_ne_zero a2) (inv_ne_zero polynomial_rings_eq_lem_4406)).1 fun f hf => by
    rw [← OptimalSubvarieties.convex_measure_prop_of_zmod_lem_308, ← OptimalSubvarieties.convex_measure_prop_of_zmod_lem_308]
    refine (hξ f (r1 f hf)).2 ?_
    filter_upwards [e, ev, matrix_linear_ne_zero_of_mvpoly_poly_lem_16] with m u v v'
    rw [OptimalSubvarieties.convex_measure_prop_of_zmod_lem_308, OptimalSubvarieties.convex_measure_prop_of_zmod_lem_308]
    exact (r2 _ (hp m) _ (hp' m) _ _ (inv_ne_zero v.1) (inv_ne_zero v'.1)).2 u f hf
  refine ⟨q, q', ⟨a1, ?_⟩, ⟨mvpoly_poly_eq_lem_1986, ?_⟩, r, fun n hn => ?_⟩
  · rintro _ ⟨e, P, h1, h2, rfl⟩
    simpa using OptimalSubvarieties.tensor_liouville_iff_of_mvpoly_poly_lem_4 (hξ.comp Sum.inl) a2 h1 h2 id (t := fun _ => 1) fun _ => AlgebraicNumbers.one_mem
  · rintro _ ⟨e, P, h1, h2, rfl⟩
    simpa using OptimalSubvarieties.tensor_liouville_iff_of_mvpoly_poly_lem_4 (hξ.comp Sum.inr) polynomial_rings_eq_lem_4406 h1 h2 id (t := fun _ => 1) fun _ => AlgebraicNumbers.one_mem
  have n1 := S.model.ne q a1
  have polynomial_rings_not_lem_24 := S'.model.ne q' mvpoly_poly_eq_lem_1986
  obtain ⟨-, -, al, -, deriv_norm_integral_le_lem_2⟩ := R.mem q q' r
  obtain ⟨j, -, hj⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰)
    (P := fun (j : Fin n → S.κ) m => AlgebraicIndependent AlgebraicNumbers fun i => linear_recurrence_le_lem S.θ c₀ (p m) (j i)) Set.finite_univ).1 (by
      filter_upwards [hn, ev] with m u v
      have z := S.model.ne _ (hp m)
      exact (((k.hRK _ _ AlgebraicNumbers _ _ z z).1 c₀ v.1 n).1 u.1).imp fun _ h => ⟨trivial, h⟩)
  obtain ⟨j', hj'⟩ := ((k.hRK _ _ AlgebraicNumbers _ _ polynomial_rings_not_lem_24 polynomial_rings_not_lem_24).1 h_step_hyp_55408 polynomial_rings_eq_lem_4406 _).1 le_rfl
  have core_arithmetic_le_lem_2850 := matrix_eq_of_val_lem (x := fun m i => linear_recurrence_le_lem S.θ c₀ (p m) (j i)) (y := fun m i => linear_recurrence_le_lem S'.θ h_step_hyp_55408 (p' m) (j' i))
    (ξ := fun i => linear_recurrence_le_lem S.θ c₀ q (j i)) (by
      have e : ∀ (u : S.κ → ℂ) (v : S'.κ → ℂ), (fun i => Sum.elim u v (Sum.map j j' i)) =
        Sum.elim (fun i => u (j i)) fun i => v (j' i) := fun u v => by ext (_ | _) <;> rfl
      have := hξ.comp (Sum.map j j')
      rw [e, funext fun m => e (linear_recurrence_le_lem S.θ c₀ (p m)) (linear_recurrence_le_lem S'.θ h_step_hyp_55408 (p' m))] at this
      exact this) hj'
    (by filter_upwards [hn, hj] with m u v
        exact ⟨v, fun i => (OptimalSubvarieties.artin_galois_iff_lem_814 k.hRK (S'.model.ne _ (hp' m))).1 u.2 _ _⟩)
  generalize hz : Sum.elim (fun i => linear_recurrence_le_lem S.θ c₀ q (j i)) (fun i => S'.θ q' (j' i) / S'.θ q' h_step_hyp_55408) = z at core_arithmetic_le_lem_2850
  have z0 : (fun o : Option _ => o.elim 1 z) ≠ 0 := fun h => one_ne_zero (congrFun h none)
  have norm_abs_le_lem_50 : ∀ o : Option _, IsAlgebraic (polynomialRingsDef_528 AlgebraicNumbers (S.θ q)) (o.elim 1 z) := by
    rintro (_ | i | i) <;> rw [← hz]
    · exact isAlgebraic_one
    · exact isAlgebraic_algebraMap (⟨_, le_sup_right (a := AlgebraicNumbers) (Subfield.subset_closure ⟨c₀, j i, rfl⟩)⟩ : polynomialRingsDef_528 AlgebraicNumbers (S.θ q))
    · exact al _ _
  have l1 := OptimalSubvarieties.artin_galois_le_lem_2340 k.hRK n1 z0 fun c c' => by rw [div_eq_mul_inv]; exact (norm_abs_le_lem_50 c').mul (norm_abs_le_lem_50 c).inv
  have sqrtNormIntegralDef := ((k.hRK _ _ AlgebraicNumbers _ _ z0 z0).1 none one_ne_zero _).2 ⟨some ∘ finSumFinEquiv.symm, by
    simpa [Function.comp_def] using core_arithmetic_le_lem_2850.comp _ finSumFinEquiv.symm.injective⟩
  obtain ⟨-, u1, core_arithmetic_eq_lem_20322, -⟩ := k.hRK _ _ AlgebraicNumbers _ _ n1 polynomial_rings_not_lem_24
  have wittMvpolyPolyDef_84 := core_arithmetic_eq_lem_20322.1 al
  unfold mvpolyPolyIdealDef_142; omega
end TensorLiouvilleNs24
open TensorLiouvilleNs24

theorem matrix_linear_prop_of_matrix_lem (G : PolynomialRingsStruct232) (k : CoreArithmeticStruct312) : IsPolynomialRingsLePred174 := by
  intro ι S h
  suffices main : ∀ s a (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A) q, (S a).sd q < s → (∀ m, p m ∈ (S a).X) → (S a).MatrixLinearNs2860 AlgebraicNumbers 𝒰 p q →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q + (S a).mvpolyPolyIdealDef_142 (p m) ≤ (S a).sd (p m) + (S a).mvpolyPolyIdealDef_142 q from
    fun a 𝒰 p q => main _ a 𝒰 p q (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => exact fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ s ih =>
  have BinaryPolynomial := fun a => (G.f.val_fld_3504 _ _ _ (S a).θ (S a).𝒯 (S a).model).1
  have MatrixLinearNs1854 := fun a => (G.f.val_fld_6206 _ _ _ (S a).θ (S a).𝒯 _ _ _ _ (S a).model (S a).spec).2.2
  have gen : ∀ a W, Subvariety (S a).X (polynomial_rings_iff_lem_218 (S a).θ) W → W ⊆ (S a).X → ∃ w ∈ W, W ⊆ (S a).artin_galois_eq_lem_88 AlgebraicNumbers w ∧ (S a).matrixLinearDef_510 W ≤ (S a).mvpolyPolyIdealDef_142 w :=
    fun a W abelianHeightsDef_260 complexAnalyticDef_38 => (BinaryPolynomial a W AlgebraicNumbers abelianHeightsDef_260 OptimalSubvarieties.artin_galois_eq_lem_2002).imp fun w u => ⟨u.1, u.2, (mono G u.2).trans (tensor_liouville_eq_lem_356 G k (complexAnalyticDef_38 u.1)).le⟩
  have pos : ∀ a (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A) q, (S a).sd q < s + 1 → (∀ m, p m ∈ (S a).X) → (S a).MatrixLinearNs2860 AlgebraicNumbers 𝒰 p q →
      (∀ᶠ m in (𝒰 : Filter ℕ), 0 < (S a).mvpolyPolyIdealDef_142 (p m)) →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q + (S a).mvpolyPolyIdealDef_142 (p m) ≤ (S a).sd (p m) + (S a).mvpolyPolyIdealDef_142 q := by
    intro a 𝒰 p q hs hp lim ev
    obtain ⟨n, b, R, hR⟩ := (h a).1 _ (core_arithmetic_mem_lem_608 _ _ _ q) (tensor_liouville_le_lem_194 G lim.1)
    obtain ⟨⟨i, e⟩, -, hi⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun (i : Fin n × ℕ) m =>
      ∃ x : (S a).A × (S (b i.1)).A, (x.1 ∈ (S a).artin_galois_eq_lem_88 AlgebraicNumbers q ∧ (R i.1).R x.1 x.2 ∧ 0 < i.2 ∧ i.2 ≤ (S a).mvpolyPolyIdealDef_142 x.1 ∧ (S (b i.1)).mvpolyPolyIdealDef_142 x.2 = 0) ∧
        (R i.1).R (p m) x.2 ∧ (S (b i.1)).sd x.2 + (R i.1).lam + (S a).mvpolyPolyIdealDef_142 (p m) ≤ (S a).sd (p m) + i.2)
      (Set.finite_univ.prod (Set.finite_Iic ((S a).matrixLinearDef_510 ((S a).artin_galois_eq_lem_88 AlgebraicNumbers q))))).1 (by
        filter_upwards [ev, lim.ev G hp] with m u v
        obtain ⟨i, p', W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112, mvpolyPolyDef_388, core_arithmetic_eq_lem_9966⟩ := hR _ v u
        obtain ⟨w, x1, -, core_arithmetic_le_lem_5742⟩ := gen a W abelianHeightsDef_260 fun _ y => (complexAnalyticDef_128 y).1
        exact ⟨(i, _), ⟨trivial, mono G complexAnalyticDef_128⟩, (w, p'), ⟨complexAnalyticDef_128 x1, complexAnalyticDef_66 w x1, mvpolyPolyDef_388, core_arithmetic_le_lem_5742, h_le_hyp_11112⟩, complexAnalyticDef_66 _ complexAnalyticDef_38, core_arithmetic_eq_lem_9966⟩)
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := artin_galois_eventually_lem_126 hi
    have hp' := fun m => ((R i).mem _ _ (x1 m).2.1).2.1
    obtain ⟨q₁, q', l1, sqrtNormIntegralDef, r1, -⟩ := artin_galois_eq_lem_8862 k (R i) 𝒰 hp hp' (core_arithmetic_le_lem_5742.mono fun _ y => y.1)
    obtain ⟨ω, q'', core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090, -, r2⟩ := artin_galois_eq_lem_8862 k (R i) 𝒰 (fun m => (x1 m).1.1) hp' (Eventually.of_forall fun m => (x1 m).2.1)
    have core_arithmetic_le_lem_1694 := r2 e (Eventually.of_forall fun m => (x1 m).2.2.2)
    have y2 := tensor_liouville_eventually_lem_42 G k lim.1 (core_arithmetic_le_lem_1308.convex_measure_mem_lem_12 (core_arithmetic_mem_lem_608 _ _ _ q) (Eventually.of_forall fun m => (x1 m).1))
    have h_val_hyp_172 := tensor_liouville_eventually_lem_42 G k l1.1 (l1.artin_galois_eq_lem_88 lim)
    have IsWittSubspaceLtPred50 := tensor_liouville_eventually_lem_42 G k core_arithmetic_le_lem_2090.1 (core_arithmetic_le_lem_2090.artin_galois_eq_lem_88 sqrtNormIntegralDef)
    have h_eventually_hyp_96 := ((R i).mem _ _ r1).2.2.2.1
    have h_eq_hyp_5448 : 0 < e := (x1 0).2.2.1
    filter_upwards [ih _ 𝒰 _ q'' (by omega) hp' core_arithmetic_le_lem_2090, core_arithmetic_le_lem_5742] with m u v
    have : (S (b i)).sd (x m).2 + (R i).lam + (S a).mvpolyPolyIdealDef_142 (p m) ≤ (S a).sd (p m) + e := v.2
    omega
  intro a 𝒰 p q hs hp lim
  rcases 𝒰.em fun m => 0 < (S a).mvpolyPolyIdealDef_142 (p m) with h0 | h0
  · exact pos a 𝒰 p q hs hp lim h0
  obtain ⟨J, b, R, ArtinGaloisNs636, n, N, ⟨j₀, h₀⟩, matrix_eq_zero_lem_168⟩ := (h a).2
  suffices zero : ∀ t j, N < n j + t → ∀ (p : ℕ → (S a).A) q, (S a).sd q < s + 1 → (∀ m, p m ∈ (S a).X) → (S a).MatrixLinearNs2860 AlgebraicNumbers 𝒰 p q →
      (∀ᶠ m in (𝒰 : Filter ℕ), (S a).mvpolyPolyIdealDef_142 (p m) = 0 ∧ ∃ p', ArtinGaloisNs636 j (p m) p') →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q ≤ (S a).sd (p m) + (S a).mvpolyPolyIdealDef_142 q by
    filter_upwards [h0, zero (N + 1) j₀ (by omega) p q hs hp lim (h0.mono fun m u => ⟨by omega, h₀ _ (hp m)⟩)] with m u v
    omega
  intro t
  induction t with
  | zero => exact fun j u => absurd (matrix_eq_zero_lem_168 j).1 (by omega)
  | succ t h_eq_hyp_3366 =>
  intro j hj p q hs hp lim ev
  obtain ⟨-, g1, ⟨ζ, matrix_linear_mem_lem_1776, g2⟩, coreArithmeticDef_2204⟩ := matrix_eq_zero_lem_168 j
  obtain ⟨p', hp', e1⟩ := artin_galois_eventually_lem_126 (P := fun x => x ∈ (S (b j)).X) (Q := fun m x => ArtinGaloisNs636 j (p m) x ∧ (S (b j)).mvpolyPolyIdealDef_142 x = 0)
    (ev.mono fun m ⟨u, x, v⟩ => by
      obtain ⟨a1, a2, a3, -⟩ := (R j).mem _ _ (g1 _ _ v).1
      exact ⟨x, a2, v, Nat.le_zero.1 ((OptimalSubvarieties.artin_galois_le_lem_2340 k.hRK ((S a).model.ne _ a1) ((S _).model.ne _ a2) a3).trans u.le)⟩)
  obtain ⟨q₁, q', l1, sqrtNormIntegralDef, r1, r2⟩ := artin_galois_eq_lem_8862 k (R j) 𝒰 hp hp' (e1.mono fun _ y => (g1 _ _ y.1).1)
  have core_arithmetic_le_lem_1694 := r2 0 (e1.mono fun _ y => ⟨Nat.zero_le _, y.2⟩)
  have y2 := tensor_liouville_eventually_lem_42 G k l1.1 (l1.artin_galois_eq_lem_88 lim)
  have h_val_hyp_172 := tensor_liouville_eventually_lem_42 G k lim.1 (lim.artin_galois_eq_lem_88 l1)
  have h_eventually_hyp_96 := ((R j).mem _ _ r1).2.2.2.1
  have fin : (∀ᶠ m in (𝒰 : Filter ℕ), (S (b j)).sd q' ≤ (S (b j)).sd (p' m) + (S (b j)).mvpolyPolyIdealDef_142 q') →
      ∀ᶠ m in (𝒰 : Filter ℕ), (S a).sd q ≤ (S a).sd (p m) + (S a).mvpolyPolyIdealDef_142 q := fun u => by
    filter_upwards [u, e1] with m u v
    have := (g1 _ _ v.1).2
    omega
  have hl := sqrtNormIntegralDef.ev G hp'
  rcases 𝒰.em fun m => CoreArithmeticNs78 (S (b j)).X (S (b j)).θ (S (b j)).sp ((S (b j)).artin_galois_eq_lem_88 AlgebraicNumbers q') (p' m) with ju | ju
  · obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := artin_galois_eventually_lem_126 (P := fun x => x ∈ (S (b j)).artin_galois_eq_lem_88 AlgebraicNumbers q' ∧ 0 < (S (b j)).mvpolyPolyIdealDef_142 x)
      (Q := fun m x => p' m ∈ (S (b j)).artin_galois_eq_lem_88 AlgebraicNumbers x ∧ (S (b j)).sd x ≤ (S (b j)).sd (p' m) + (S (b j)).mvpolyPolyIdealDef_142 x)
      (ju.mono fun m ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112⟩ => by
        obtain ⟨w, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := gen _ W abelianHeightsDef_260 fun _ y => (complexAnalyticDef_128 y).1
        exact ⟨w, ⟨complexAnalyticDef_128 x1, lt_of_lt_of_le complexAnalyticDef_66 core_arithmetic_le_lem_5916⟩, core_arithmetic_le_lem_5742 complexAnalyticDef_38, (h_le_hyp_11112 w x1).trans (Nat.add_le_add_left core_arithmetic_le_lem_5916 _)⟩)
    refine fin ?_
    filter_upwards [complexAnalyticDef_38, pos _ 𝒰 w q' (by omega) (fun m => (abelianHeightsDef_260 m).1.1) ⟨sqrtNormIntegralDef.1, fun f hf =>
      ⟨fun x => Eventually.of_forall fun m => (abelianHeightsDef_260 m).1.2 f hf x, fun x => (sqrtNormIntegralDef.2 f hf).2 ((x.and complexAnalyticDef_38).mono fun _ y => y.2.1.2 f hf y.1)⟩⟩
      (Eventually.of_forall fun m => (abelianHeightsDef_260 m).2)] with m u v
    omega
  obtain ⟨t₁, t1, t2, matrix_linear_le_lem_2088⟩ := OptimalSubvarieties.tensor_liouville_subset_lem_6 (polynomial_rings_prop_lem_686 G (S a)) (core_arithmetic_mem_lem_608 _ _ AlgebraicNumbers q) AlgebraicNumbers.zero_mem
  obtain ⟨t₂, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_prop_lem_1706⟩ := OptimalSubvarieties.tensor_liouville_subset_lem_6 (polynomial_rings_prop_lem_686 G (S (b j))) (core_arithmetic_mem_lem_608 _ _ AlgebraicNumbers q') AlgebraicNumbers.zero_mem
  obtain ⟨E, CoreArithmeticNs3744, E2, PolynomialRingsNs606⟩ := OptimalSubvarieties.artin_galois_le_lem_1054 ((((t1.union matrix_linear_lt_lem_352).insert ζ).insert (S a).ζ).insert (S (b j)).ζ)
    (Set.insert_subset (OptimalSubvarieties.artin_galois_iff_lem_484.2 (S _).alg) (Set.insert_subset (OptimalSubvarieties.artin_galois_iff_lem_484.2 (S a).alg)
      (Set.insert_subset (OptimalSubvarieties.artin_galois_iff_lem_484.2 matrix_linear_mem_lem_1776) (Set.union_subset t2 matrix_linear_eq_lem_12402))))
  simp only [Set.insert_subset_iff, Set.union_subset_iff] at E2
  obtain ⟨matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616, polynomialRingsDef_754, h_step_hyp_15942, h_norm_hyp_106⟩ := E2
  have coreArithmeticDef_800 := polynomial_rings_prop_lem_1004 h_step_hyp_15942 matrix_linear_le_lem_2088
  have h_cont_hyp_24 := polynomial_rings_prop_lem_1004 h_norm_hyp_106 matrix_linear_prop_lem_1706
  obtain ⟨c, e, hA⟩ := (S (b j)).arith E _ CoreArithmeticNs3744 h_cont_hyp_24
  rcases 𝒰.em fun m => ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ x, ArtinGaloisNs4 (S (b j)).X (S (b j)).θ σ (p' m) x →
    ∀ d, PolynomialRingsDegreesNs E d ((S (b j)).θ x) → (S (b j)).CoreArithmeticNs2664 ((S (b j)).sp x) (c * d ^ e) with hx | hx
  · have f := k.val_fld_2140 _ _ _ _ _ _ _ _ _ (S (b j)).model (S _).spec (S _).orbit E (OptimalSubvarieties.artin_galois_eq_lem_2002.mono PolynomialRingsNs606).to_subtype matrix_linear_ne_zero_lem_38 _ h_cont_hyp_24 c e
    obtain ⟨Z, -, IsConvexMeasureExistsPred82⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun Z m => Z = (S (b j)).sp (p' m)) f).1 (by
      filter_upwards [hl, e1, ju, hx] with m x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306
      exact ⟨_, ⟨p' m, x1, fun c₀ i => OptimalSubvarieties.artin_galois_le_lem_1196 E ((OptimalSubvarieties.artin_galois_iff_lem_814 k.hRK ((S _).model.ne _ (hp' m))).1 core_arithmetic_le_lem_5742.2 c₀ i), core_arithmetic_le_lem_5916, rfl, core_arithmetic_le_lem_306⟩, rfl⟩)
    refine fin (IsConvexMeasureExistsPred82.mono fun m u => (tensor_liouville_eventually_lem_12 G (hp' m) sqrtNormIntegralDef.1 (sqrtNormIntegralDef.convex_measure_mem_lem_12 (tensor_liouville_eq_lem_194 G (hp' m)) (IsConvexMeasureExistsPred82.mono fun m' v => ?_))).trans (Nat.le_add_right _ _))
    rw [← u, v]; exact ((S _).spec.least _ (hp' m')).1.2
  obtain ⟨F, hF⟩ := coreArithmeticDef_2204 c
  obtain ⟨j', -, polynomial_rings_eq_of_mvpoly_poly_lem_288⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun j' m => ∃ x,
    (x ∈ (S a).artin_galois_eq_lem_88 AlgebraicNumbers q ∧ n j < n j' ∧ (S a).mvpolyPolyIdealDef_142 x = 0 ∧ ∃ x', ArtinGaloisNs636 j' x x') ∧ (S a).artin_galois_eq_lem_88 E x = (S a).artin_galois_eq_lem_88 E (p m) ∧ (S a).sd x = (S a).sd (p m))
    F.finite_toSet).1 (by
      filter_upwards [hl, e1, ju, hx, ev, lim.ev G hp] with m x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916 core_arithmetic_le_lem_306 core_arithmetic_le_lem_2382 core_arithmetic_le_lem_2118
      simp only [not_forall] at core_arithmetic_le_lem_306
      obtain ⟨σ, hσ, y, c1, d, hd, core_arithmetic_le_lem_4224⟩ := core_arithmetic_le_lem_306
      obtain ⟨combinatorics_graph_eq_lem_3330, matrix_eq_zero_lem_198⟩ := ((((MatrixLinearNs1854 _ σ (hσ _ matrix_linear_ne_zero_lem_38)).2 _ _ c1).2 E hσ).2 _ h_cont_hyp_24)
      obtain ⟨σ', y', hσ', c2, id⟩ := (hA d y (combinatorics_graph_eq_lem_3330.1 x1) hd fun j => core_arithmetic_le_lem_5916 (matrix_eq_zero_lem_198 j)).resolve_left core_arithmetic_le_lem_4224
      obtain ⟨x, matrix_linear_eq_lem_12938, -⟩ := (S a).spec.galois_mem_lem_4 σ (hσ _ matrix_linear_mem_lem_616) _ (hp m)
      obtain ⟨x', combinatoricsGraphDef_634, -⟩ := (S a).spec.galois_mem_lem_4 σ' (hσ' _ matrix_linear_mem_lem_616) _ matrix_linear_eq_lem_12938.2.1
      obtain ⟨j', m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := hF _ _ (g2 σ' (hσ' _ polynomialRingsDef_754) _ _ _ _ (g2 σ (hσ _ polynomialRingsDef_754) _ _ _ _ core_arithmetic_le_lem_5742.1 matrix_linear_eq_lem_12938 c1) combinatoricsGraphDef_634 c2) id
      obtain ⟨f1, f2⟩ := (MatrixLinearNs1854 _ σ (hσ _ matrix_linear_mem_lem_616)).2 _ _ matrix_linear_eq_lem_12938
      obtain ⟨linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := (MatrixLinearNs1854 _ σ' (hσ' _ matrix_linear_mem_lem_616)).2 _ _ combinatoricsGraphDef_634
      exact ⟨j', m1, x', ⟨((linear_recurrence_eq_lem_836 E hσ').2 _ coreArithmeticDef_800).1.1 (((f2 E hσ).2 _ coreArithmeticDef_800).1.1 core_arithmetic_le_lem_2118), log_sum_prod_exists_lem,
        (OptimalSubvarieties.artin_galois_iff_lem_814 k.hRK ((S a).model.ne _ combinatoricsGraphDef_634.2.1)).2 (OptimalSubvarieties.tensor_liouville_mem_lem_4 combinatoricsGraphDef_634 (OptimalSubvarieties.tensor_liouville_mem_lem_4 matrix_linear_eq_lem_12938
          ((OptimalSubvarieties.artin_galois_iff_lem_814 k.hRK ((S a).model.ne _ (hp m))).1 core_arithmetic_le_lem_2382.1))), abelian_heights_eq_lem_2914⟩, (linear_recurrence_eq_lem_836 E hσ').1.trans (f2 E hσ).1, linear_recurrence_eq_lem_228.trans f1⟩)
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := artin_galois_eventually_lem_126 polynomial_rings_eq_of_mvpoly_poly_lem_288
  choose x' hx' using fun m => (x1 m).2.2.2
  have convexMeasureDef_464 := fun m => ((matrix_eq_zero_lem_168 j').2.1 _ _ (hx' m)).1
  obtain ⟨q₂, -, core_arithmetic_le_lem_1308, -⟩ := artin_galois_eq_lem_8862 k (R j') 𝒰 (fun m => (x1 m).1.1) (fun m => ((R j').mem _ _ (convexMeasureDef_464 m)).2.1) (Eventually.of_forall convexMeasureDef_464)
  have m1 := core_arithmetic_le_lem_1308.convex_measure_mem_lem_12 (core_arithmetic_mem_lem_608 _ _ _ q) (Eventually.of_forall fun m => (x1 m).1)
  have log_sum_prod_exists_lem : q ∈ (S a).artin_galois_eq_lem_88 E q₂ := ⟨lim.1, fun f hf u => (lim.2 f (OptimalSubvarieties.artin_galois_subset_lem_62 _ PolynomialRingsNs606 hf)).2 (by
    filter_upwards [(core_arithmetic_le_lem_1308.2 f (OptimalSubvarieties.artin_galois_subset_lem_62 _ PolynomialRingsNs606 hf)).1 u, core_arithmetic_le_lem_5742] with m v w
    exact (w.1.ge (artin_galois_mem_lem_1320 _ _ (hp m))).2 f hf v)⟩
  have prod_eq_lem_152 : ∀ y ∈ (S a).X, (S a).mvpolyPolyIdealDef_142 y = artinGaloisDef_56 E ((S a).θ y) := fun y u =>
    ((k.hRK _ _ E _ _ ((S a).model.ne y u) ((S a).model.ne y u)).2.2.2 AlgebraicNumbers PolynomialRingsNs606).2 fun _ => OptimalSubvarieties.artin_galois_le_lem_1196 E
  have abelian_heights_eq_lem_2914 := OptimalSubvarieties.artin_galois_le_lem_1860 k.hRK ((S a).model.ne q lim.1) log_sum_prod_exists_lem
  rw [← prod_eq_lem_152 _ lim.1, ← prod_eq_lem_152 _ core_arithmetic_le_lem_1308.1] at abelian_heights_eq_lem_2914
  have val_fld_1812 : (S a).artin_galois_eq_lem_88 AlgebraicNumbers q₂ = (S a).artin_galois_eq_lem_88 AlgebraicNumbers q := by_contra fun ne => by
    have := ((G.f.val_fld_2810 _ _ _ (polynomial_rings_prop_lem_686 G (S a))).2.2.2.2 _ (tensor_liouville_le_lem_194 G core_arithmetic_le_lem_1308.1)).2 _ (tensor_liouville_le_lem_194 G lim.1)
      ((abs_eq_lem_836 (core_arithmetic_mem_lem_608 _ _ _ q) m1).ssubset_of_ne ne)
    exact absurd (((tensor_liouville_eq_lem_356 G k lim.1).le.trans abelian_heights_eq_lem_2914).trans (tensor_liouville_eq_lem_356 G k core_arithmetic_le_lem_1308.1).ge) (not_le.2 this)
  have h_eq_hyp_5448 := tensor_liouville_eventually_lem_42 G k lim.1 m1
  have h_step_hyp_39538 := tensor_liouville_eventually_lem_42 G k core_arithmetic_le_lem_1308.1 (val_fld_1812.ge (artin_galois_mem_lem_1320 _ _ lim.1))
  have h_le_hyp_4206 := (x1 0).2.1
  filter_upwards [h_eq_hyp_3366 j' (by omega) x q₂ (by omega) (fun m => (x1 m).1.1) core_arithmetic_le_lem_1308
    (Eventually.of_forall fun m => (x1 m).2.2), core_arithmetic_le_lem_5742] with m u v
  omega

theorem artin_galois_ne_zero_lem_226 (G : PolynomialRingsStruct232) (k : CoreArithmeticStruct312) : IsMatrixLinearEqPred322 := by
  intro ι S a co em V hV
  by_contra hinf
  obtain ⟨s, norm_sum_le_lem_88⟩ := ((G.f.val_fld_1230 _ _ (S a).X (S a).θ).1 V hV.1).1
  obtain ⟨n, κ, K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := OptimalSubvarieties.tensor_liouville_exists_lem_94 s
  have coreArithmeticDef_800 : Closed2 (S a).X (IsMvpolyPolyCoeffExistsPred32 (S a).θ K) V := polynomial_rings_prop_lem_1004 (Subfield.closure_le.2 core_arithmetic_le_of_matrix_zmod_lem) norm_sum_le_lem_88
  have VX : V ⊆ (S a).X := by obtain ⟨T, -, rfl⟩ := coreArithmeticDef_800; exact fun _ h => h.1
  have polynomial_rings_prop_lem_664 := fun x u => ((G.f.val_fld_6206 _ _ _ (S a).θ (S a).𝒯 _ _ _ _ (S a).model (S a).spec).2.1 K linear_recurrence_eq_lem_500 x u).2
  let W := Set.Infinite.natEmbedding _ hinf
  have opt : ∀ m, ∀ T ∈ V, (W m).1 ⊆ (S a).artin_galois_eq_lem_88 K T → ((S a).sd T : ℤ) - artinGaloisDef_56 K ((S a).θ T) ≤ defect _ _ (S a).PolynomialRingsNs272 (W m).1 →
      (W m).1 = (S a).artin_galois_eq_lem_88 K T := fun m T hT h1 h2 => by_contra fun ne => by
    have := (W m).2.2.2 _ (tensor_liouville_le_lem_194 G (VX hT)) (h1.ssubset_of_ne ne) (abs_eq_lem_836 coreArithmeticDef_800 hT)
    rw [polynomial_rings_prop_lem_664 T (VX hT) _ (artin_galois_mem_lem_1320 _ _ (VX hT)) subset_rfl] at this
    rw [← tensor_liouville_eq_lem_356 G k (VX hT)] at h2
    exact absurd this (not_lt.2 h2)
  choose p p1 p2 using fun m => (G.f.val_fld_3504 _ _ _ (S a).θ (S a).𝒯 (S a).model).1 (W m).1 K (W m).2.1 (Set.countable_coe_iff.1 linear_recurrence_eq_lem_320)
  have polynomial_rings_eq_lem_934 : ∀ m, p m ∈ V := fun m => (W m).2.2.1 (p1 m)
  have hp := fun m => VX (polynomial_rings_eq_lem_934 m)
  have lo : ∀ m, ((S a).sd (p m) : ℤ) - artinGaloisDef_56 K ((S a).θ (p m)) ≤ defect _ _ (S a).PolynomialRingsNs272 (W m).1 := fun m => by
    have e2 : (S a).matrixLinearDef_510 (W m).1 ≤ _ := (mono G (p2 m)).trans (tensor_liouville_eq_lem_356 G k (hp m)).le
    rw [polynomial_rings_prop_lem_664 _ (hp m) _ (p1 m) (p2 m)]
    exact sub_le_sub_left (by exact_mod_cast e2) _
  obtain ⟨b, e, e1, e2⟩ := em n κ K linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372
  obtain ⟨q, lim, sqrtNormIntegralDef⟩ := e2 (hyperfilter ℕ) p hp
  obtain ⟨i, hi⟩ := (e1 q lim.1).2
  have fin : ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), (W m).1 = (S a).artin_galois_eq_lem_88 K q := by
    filter_upwards [co b _ _ _ (fun m => ((e1 _ (hp m)).1 i).1) (sqrtNormIntegralDef i), lim.ev G hp] with m x y
    refine opt m q (lim.convex_measure_mem_lem_12 coreArithmeticDef_800 (Eventually.of_forall polynomial_rings_eq_lem_934)) ((p2 m).trans (abs_eq_lem_836 (core_arithmetic_mem_lem_608 _ _ _ _) y)) (le_trans ?_ (lo m))
    obtain ⟨-, core_arithmetic_le_lem_1694, -⟩ := (e1 q lim.1).1 i
    obtain ⟨-, y2, h_val_hyp_172⟩ := (e1 _ (hp m)).1 i
    omega
  refine Set.Finite.notMem_hyperfilter (Set.Subsingleton.finite fun m hm m' hm' => ?_) fin
  exact W.injective (Subtype.ext (hm.trans hm'.symm))
end MixedShimura
