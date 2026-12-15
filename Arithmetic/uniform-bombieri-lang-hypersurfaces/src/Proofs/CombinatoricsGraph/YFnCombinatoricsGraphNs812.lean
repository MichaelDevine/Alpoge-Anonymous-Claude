import Proofs.PolynomialRings.SMvpolyPolyFinrank
import Proofs.CoreArithmetic.WSchemesCurvesNs264
import Proofs.MatrixLinear.SBox
import Proofs.PolynomialRings.SFinrankExistsCard
import Proofs.ArtinGalois.MatrixLinearNs2212Mono

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.CombinatoricsGraphFnNs.Y
open MvPolynomial Set IntermediateField
open DynamicalSetting (ArtinGaloisStruct462)
open MatrixLinearNs2212 (PolynomialRingsNs8 CoreArithmeticNs3798 U)
open Fintype (card)
open UniformPoints2.ArtinGaloisNs2448.S (gen matrix_lt_lem_104)
open UniformPoints2.S (IsMvpolyPolyCoeffNeZeroPred tot_deg_le_lem_72)
open UniformPoints2.W (SchemesCurvesNs264 AbelianHeightsNs314)

section fn
variable {L ω μ : Type} [Field L] [Algebra ArtinGaloisStruct462 L] {g j j' : ℕ} {f f' : (ω → L) → L}
def CombinatoricsGraphNs812 (g j : ℕ) (f : (ω → L) → L) : Prop := ∃ P, PolynomialRingsNs8 (U j g) P ∧ ∀ z, aeval z P = f z
theorem CombinatoricsGraphNs812.mono (h : CombinatoricsGraphNs812 g j f) (e : j ≤ j' := by omega) : CombinatoricsGraphNs812 g j' f := h.imp fun _ p => ⟨p.1.mono (MatrixLinearNs2212.core_arithmetic_le_lem_1444 e le_rfl), p.2⟩
theorem CombinatoricsGraphNs812.polynomialRingsDef_42 (h : 2 ≤ g) (i : ω) : CombinatoricsGraphNs812 g j fun z : ω → L => z i := ⟨X i, MatrixLinearNs2212.mvpoly_poly_eq_lem_2430 (h.trans (MatrixLinearNs2212.core_arithmetic_le_lem_1462 _ _)) i, fun z => aeval_X z i⟩
theorem CombinatoricsGraphNs812.matrix_linear_le_lem_2338 (h : CombinatoricsGraphNs812 g j f) {z z' : ω → L} (s : CoreArithmeticNs3798 (U j g) z z') : f z = 0 ↔ f z' = 0 := let ⟨P, a, b⟩ := h; b z ▸ b z' ▸ s P a
variable [Fintype ω] (matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2212.IsMvpolyPolyDerivIffPred2)
include matrix_linear_eq_of_mvpoly_poly_lem_274
theorem CombinatoricsGraphNs812.matrix_linear_mem_of_mvpoly_poly_lem_134 [Fintype μ] (c : card ω + card μ ≤ g) {f : μ → (ω → L) → L} (h : ∀ l, CombinatoricsGraphNs812 g j (f l)) :
    CombinatoricsGraphNs812 g (j + 1) (fun z => ∑ l, f l z) ∧ CombinatoricsGraphNs812 g (j + 1) fun z => ∏ l, f l z := by
  choose P a b using h
  have := (matrix_linear_eq_of_mvpoly_poly_lem_274 L ω μ _ (c.trans (MatrixLinearNs2212.core_arithmetic_le_lem_1462 j g))).2.1 P a
  exact ⟨⟨_, this.1.mono (MatrixLinearNs2212.MatrixLinearNs192 le_rfl), fun z => by simp only [map_sum, b]⟩, _, this.2.mono (MatrixLinearNs2212.MatrixLinearNs192 le_rfl), fun z => by simp only [map_prod, b]⟩
theorem CombinatoricsGraphNs812.mul (c : card ω + 2 ≤ g) (h : CombinatoricsGraphNs812 g j f) (h' : CombinatoricsGraphNs812 g j f') : CombinatoricsGraphNs812 g (j + 1) fun z => f z * f' z := by
  simpa using (CombinatoricsGraphNs812.matrix_linear_mem_of_mvpoly_poly_lem_134 (μ := Fin 2) matrix_linear_eq_of_mvpoly_poly_lem_274 (by simpa) (f := ![f, f']) (Fin.forall_fin_two.2 ⟨h, h'⟩)).2
theorem CombinatoricsGraphNs812.pow {n : ℕ} (c : card ω + n ≤ g) (h : CombinatoricsGraphNs812 g j f) : CombinatoricsGraphNs812 g (j + 1) fun z => f z ^ n := by
  simpa using (CombinatoricsGraphNs812.matrix_linear_mem_of_mvpoly_poly_lem_134 (μ := Fin n) matrix_linear_eq_of_mvpoly_poly_lem_274 (by simpa) (f := fun _ => f) fun _ => h).2
end fn

section core_arithmetic_eq_lem_16174
variable {K L ν : Type} [Field K] [Field L] [Algebra K L] (V : Finset (ν →₀ ℕ))
abbrev mvpolyPolyDef_504 (ξ : ν → L) (l : V) : L := l.1.prod fun i e => ξ i ^ e
def core_arithmetic_eq_lem_16174 (c : V → K) : MvPolynomial ν K := ∑ l : V, monomial l.1 (c l)
theorem coeff_sum_eq_lem_18 (c : V → K) (ξ : ν → L) : aeval ξ (core_arithmetic_eq_lem_16174 V c) = ∑ l, c l • mvpolyPolyDef_504 V ξ l := by
  simp only [core_arithmetic_eq_lem_16174, map_sum, aeval_monomial, Algebra.smul_def]
theorem coeff_eq_zero_lem_10 (c : V → K) (l : V) : (core_arithmetic_eq_lem_16174 V c).coeff l = c l := by
  classical
  simp [core_arithmetic_eq_lem_16174, coeff_monomial]
theorem coeff_tot_deg_sum_eq_zero_lem (c : V → K) {α : ν →₀ ℕ} (h : α ∉ V) : (core_arithmetic_eq_lem_16174 V c).coeff α = 0 := by
  classical
  rw [core_arithmetic_eq_lem_16174, coeff_sum]
  exact Finset.sum_eq_zero fun l _ => (coeff_monomial _ _ _).trans (ite_eq_right fun e : l.1 = α => h (e ▸ l.2))
theorem deg_tot_deg_le_of_sum_lem [Fintype ν] (c : V → K) {n : ℕ} (h : ∀ l ∈ V, ∑ i, l i ≤ n) : (core_arithmetic_eq_lem_16174 V c).totalDegree ≤ n :=
  totalDegree_finsetSum_le fun l _ => (totalDegree_monomial_le _ _).trans ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le (h _ l.2))
theorem mvpoly_poly_supp_le_lem_144 (c : V → K) {i : ν} {n : ℕ} (h : ∀ l ∈ V, l i ≤ n) : (core_arithmetic_eq_lem_16174 V c).degreeOf i ≤ n :=
  degreeOf_le_iff.2 fun m a => h m (by_contra fun r => mem_support_iff.1 a (coeff_tot_deg_sum_eq_zero_lem V c r))
theorem abs_eq_lem_14 [Fintype ν] {a : MvPolynomial ν K} {n : ℕ} (h : a.totalDegree ≤ n) : ∀ γ ∈ a.support, ∑ i, γ i ≤ n := fun γ m =>
  (Finsupp.sum_fintype γ (fun _ e => e) fun _ => rfl).ge.trans ((le_totalDegree m).trans h)

theorem fin [Fintype ν] {N d n : ℕ} (h : d ≤ N) (hV : ∀ l ∈ V, ∑ i, l i ≤ n) (ξ : ν → L) (c : Option (Option (Fin d)) → V → K) (b : ∑ l, c none l • mvpolyPolyDef_504 V ξ l ≠ 0) {Φ : K → Prop}
    (z : Φ 0) (y : ∀ o l, Φ (c o l)) : ∃ a : Option (Fin (N + 1)) → MvPolynomial ν K, (∀ o, (a o).totalDegree ≤ n ∧ ∀ α, Φ ((a o).coeff α)) ∧ aeval ξ (a none) ≠ 0 ∧
      adjoin K (range (IsMvpolyPolyCoeffNeZeroPred (mvpolyPolyDef_504 V ξ) c)) = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Option (Fin d)) (β := Fin (N + 1)) (by simpa)
  refine ⟨fun o => core_arithmetic_eq_lem_16174 V (c (o.map (Function.invFun e))), fun o => ⟨deg_tot_deg_le_of_sum_lem V _ hV, fun α => ?_⟩, (coeff_sum_eq_lem_18 V _ ξ).trans_ne b, congrArg _ ?_⟩
  · by_cases m : α ∈ V
    exacts [(congrArg Φ (coeff_eq_zero_lem_10 V _ ⟨α, m⟩)).mpr (y _ _), (congrArg Φ (coeff_tot_deg_sum_eq_zero_lem V _ m)).mpr z]
  · simp only [coeff_sum_eq_lem_18]
    exact ((Function.invFun_surjective e.injective).range_comp _).symm

theorem ideal_prime_exists_lem_20 [IsAlgClosed K] [Finite ν] {S : Set (ν → K)} {p : ν → K} (m : p ∈ S) : ∃ q ∈ (vanishingIdeal K S).minimalPrimes, p ∈ zeroLocus K q ∧ DynamicalSetting.Irred univ (zeroLocus K q) := by
  obtain ⟨q, a, b⟩ := Ideal.exists_minimalPrimes_le (vanishingIdeal_anti_mono (k := K) (singleton_subset_iff.2 m))
  have n : p ∈ zeroLocus K q := fun A r => b r p rfl
  have h := a.1.1
  exact ⟨q, a, n, ⟨q, Set.ext fun x => ⟨fun r => ⟨trivial, r⟩, fun r => r.2⟩⟩, ⟨p, n⟩, fun A A' r =>
    (h.mem_or_mem ((IsPrime.vanishingIdeal_zeroLocus (K := K) q).le r)).imp (fun a x r => r A a) fun a x r => r A' a⟩

theorem zmodZmodDef [CharZero K] (sub : UniformBounds.IsMatrixLinearEqPred912) {μ : Type} {Γ : MvPolynomial ν K → Prop} {Ψ : (Option μ → MvPolynomial ν K) → Prop}
    (H : ∀ (L : Type) [Field L] [Algebra K L] (ξ : ν → L), (∀ P, aeval ξ P = 0 ↔ Γ P) → adjoin K (range ξ) = ⊤ → ∀ W : IntermediateField K L, GT.GeneralType K W →
      ∃ a, Ψ a ∧ aeval ξ (a none) ≠ 0 ∧ W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)))
    (ξ : ν → L) (mvpolyPolySuppDef_90 : ∀ P, aeval ξ P = 0 ↔ Γ P) (W : IntermediateField K L) (le : W ≤ adjoin K (range ξ)) (gt : GT.GeneralType K W) :
    ∃ a, Ψ a ∧ aeval ξ (a none) ≠ 0 ∧ W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)) := by
  let η : ν → adjoin K (range ξ) := fun i => ⟨ξ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have e : ∀ P : MvPolynomial ν K, (aeval η P).1 = aeval ξ P := fun P => comp_aeval_apply η (adjoin K (range ξ)).val P
  have j := restrictAlgEquiv le
  have t : adjoin K (range (j : W →ₐ[K] restrict le)) = ⊤ := (congrArg _ j.surjective.range_eq).trans (adjoin_univ _ _)
  obtain ⟨a, a1, a2, a3⟩ := H _ η (fun P => by rw [← mvpolyPolySuppDef_90, ← e, ZeroMemClass.coe_eq_zero]) (lift_injective _ (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)) (restrict le)
    (sub K K _ W j gt (by
      obtain ⟨s, hs⟩ := gt.1
      rw [UniformBounds.ArtinGaloisNs, ← show (⊤ : IntermediateField K W).map (j : W →ₐ[K] restrict le) = ⊤ from top_le_iff.1 fun x _ => ⟨j.symm x, trivial, j.apply_symm_apply x⟩, ← hs, adjoin_map]
      exact fg_adjoin_of_finite (s.finite_toSet.image _)) ⟨fun x => isAlgebraic_algebraMap (⟨x, t.ge trivial⟩ : adjoin K _)⟩)
  refine ⟨a, a1, fun z => a2 (Subtype.ext ((e _).trans z)), ?_⟩
  rw [← lift_restrict le, a3, lift_adjoin, ← range_comp]
  exact congrArg _ (congrArg _ (funext fun i => by simp only [← e]; rfl))
theorem nz {σ : Type} {v : σ → L} {R : MvPolynomial σ K} (r : ArtinGaloisNs3042.polyIdealPrimeDef K v = Ideal.span {R}) (n : ¬ AlgebraicIndependent K v) : R ≠ 0 ∧ aeval v R = 0 :=
  ⟨fun o => n ((RingHom.injective_iff_ker_eq_bot _).2 (r.trans (Ideal.span_singleton_eq_bot.2 o))), r.ge (Ideal.mem_span_singleton_self _)⟩
theorem nat_deg_exists_lem_2 {w : Option ν → L} {R : MvPolynomial (Option ν) K} (i : AlgebraicIndependent K (w ∘ some)) (n : R ≠ 0) (z : aeval w R = 0) : 0 < R.degreeOf none := by
  refine Nat.pos_of_ne_zero fun e => ?_
  obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range R some (Option.some_injective _) (by
    rintro (_ | o) m
    exacts [(mem_vars_iff_degreeOf_ne_zero.1 m e).elim, ⟨o, rfl⟩])
  exact n (by rw [algebraicIndependent_iff.1 i Q ((aeval_rename _ _ _).symm.trans z), map_zero])
theorem propIndicator {d D e : ℕ} {w : Option (Fin d) → L} (matrix_linear_iff_lem_120 : ∀ m (f : Option (Fin m) → Option (Fin d)), AlgebraicIndependent K ((w ∘ f) ∘ some) → ¬ AlgebraicIndependent K (w ∘ f) →
      ∃ R, ArtinGaloisNs3042.polyIdealPrimeDef K (w ∘ f) = Ideal.span {R} ∧ R.degreeOf none = tot_deg_le_lem_72 K (w ∘ f) ∧ R.totalDegree ≤ D) (e0 : 0 < e) (n : ¬ AlgebraicIndependent K w)
    (h : ∀ Q ≠ (0 : MvPolynomial _ K), Q.totalDegree ≤ D → aeval w Q = 0 → e ≤ Q.degreeOf none) : AlgebraicIndependent K (w ∘ some) ∧ e ≤ tot_deg_le_lem_72 K w := by
  classical
  have i : ∀ m (f : Fin m → Fin d), f.Injective → AlgebraicIndependent K (w ∘ some ∘ f) := by
    intro m
    induction m with
    | zero => exact fun _ _ => algebraicIndependent_empty_type
    | succ m ih =>
      intro f j
      by_contra c
      have j' := j.comp (_root_.finSuccEquiv m).symm.injective
      have j'' := (Option.some_injective _).comp j'
      have c' : ¬ AlgebraicIndependent K (w ∘ some ∘ f ∘ (_root_.finSuccEquiv m).symm) := fun a => c ((algebraicIndependent_equiv (_root_.finSuccEquiv m).symm).1 a)
      obtain ⟨R, r1, -, matrix_linear_le_lem_238⟩ := matrix_linear_iff_lem_120 m (some ∘ f ∘ (_root_.finSuccEquiv m).symm) (ih ((f ∘ (_root_.finSuccEquiv m).symm) ∘ some) (j'.comp (Option.some_injective _))) c'
      refine (e0.trans_le (h _ ((map_ne_zero_iff _ (rename_injective _ j'')).2 (nz r1 c').1) ((totalDegree_rename_le _ _).trans matrix_linear_le_lem_238)
        ((aeval_rename _ _ _).trans (nz r1 c').2))).not_ge (degreeOf_le_iff.2 fun γ a => ?_)
      rw [support_rename_of_injective j''] at a
      obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 a
      exact (Finsupp.mapDomain_of_notMem_range _ _ (by simp)).le
  obtain ⟨R, r1, r2, matrix_linear_le_lem_238⟩ := matrix_linear_iff_lem_120 d id (i d id Function.injective_id) n
  exact ⟨i d id Function.injective_id, (h R (nz r1 n).1 matrix_linear_le_lem_238 (nz r1 n).2).trans r2.le⟩
end core_arithmetic_eq_lem_16174

variable {K L ι : Type} [Field K] [Field L] [Algebra ArtinGaloisStruct462 K] [Algebra K L] [Algebra ArtinGaloisStruct462 L] [IsScalarTower ArtinGaloisStruct462 K L]
theorem ev {ν : Type} (z : ι → K) (x : ν → L) (A : MvPolynomial (ι ⊕ ν) ArtinGaloisStruct462) :
    aeval x (aeval (Sum.elim (C ∘ z) X : _ → MvPolynomial ν K) A) = aeval (Sum.elim (algebraMap K L ∘ z) x) A :=
  (comp_aeval_apply _ ((aeval x : _ →ₐ[K] L).restrictScalars ArtinGaloisStruct462) A).trans (congrArg (aeval · A) (funext fun o => by cases o <;> simp))
theorem core_arithmetic_prop_lem_2 {N s : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) ArtinGaloisStruct462)} (hT : ∀ A ∈ T, PolynomialRingsNs8 s A) (κ : ι → K) : UniformBounds.GeneralPosition.CutOutInWeight s {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0} := by
  refine ⟨aeval (Sum.elim (C ∘ κ) X) '' T, forall_mem_image.2 fun A m => le_trans ?_ (hT A m).1, Set.ext fun x =>
    ⟨fun h => forall_mem_image.2 fun A m => (ev κ x A).trans (h A m), fun h A m => (ev κ x A).symm.trans (h _ ⟨A, m, rfl⟩)⟩⟩
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun m a => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (mul_le_of_le_one_right' (by cases i <;> simp))).trans (le_totalDegree a))

variable [IsAlgClosed K] [Fintype ι] {N g : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) ArtinGaloisStruct462)} {κ : ι → K} {ξ : Fin N → L} (matrix_linear_eq_of_mvpoly_poly_lem_274 : MatrixLinearNs2212.IsMvpolyPolyDerivIffPred2) (matrixMatrixDef_114 : MatrixLinearNs2212.MatrixLinearNs502) (hT : ∀ A ∈ T, PolynomialRingsNs8 g A)
  (mvpolyPolySuppDef_90 : ∀ P : MvPolynomial (Fin N) K, aeval ξ P = 0 ↔ ∀ x ∈ {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0}, eval x P = 0)
include matrixMatrixDef_114 hT mvpolyPolySuppDef_90
theorem polynomial_rings_eq_of_val_lem_6 {π : Type} [Fintype π] (c : card (ι ⊕ π) + card (Fin N) ≤ g) (o : 1 ≤ g) {p p' : π → K} (h : CoreArithmeticNs3798 (U 9 g) (Sum.elim κ p) (Sum.elim κ p')) :
    CoreArithmeticNs3798 g (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) (Sum.elim (algebraMap K L ∘ Sum.elim κ p') ξ) := by
  have key : ∀ {p p' : π → K}, CoreArithmeticNs3798 (U 9 g) (Sum.elim κ p) (Sum.elim κ p') → ∀ P, PolynomialRingsNs8 g P → aeval (Sum.elim (algebraMap K L ∘ Sum.elim κ p') ξ) P = 0 →
      aeval (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) P = 0 := fun {p p'} h P a e => by
    obtain ⟨x, s⟩ := (matrixMatrixDef_114 K _ _ g c ‹_›).1 L (algebraMap K L ∘ Sum.elim κ p) _ ξ ((MatrixLinearNs2212.CoreArithmeticNs3798.map (IsScalarTower.toAlgHom ArtinGaloisStruct462 K L) _).symm.trans h)
    refine (s P a).2 ((ev (Sum.elim κ p') x P).symm.trans ((mvpolyPolySuppDef_90 _).1 ((ev (Sum.elim κ p') ξ P).trans e) x fun A m => ?_))
    have := (s _ ((hT A m).core_arithmetic_eq_lem_22754 o (f := Sum.map .inl id) (Sum.inl_injective.sumMap Function.injective_id))).1
    rw [aeval_rename, aeval_rename, Sum.elim_comp_map, Sum.elim_comp_map] at this
    exact this ((ev κ ξ A).symm.trans ((mvpolyPolySuppDef_90 _).2 fun y r => (ev κ y A).trans (r A m)))
  exact fun P a => ⟨key h.symm P a, key h P a⟩

include matrix_linear_eq_of_mvpoly_poly_lem_274
theorem mvpoly_poly_eq_lem_4 {σ : Type} [Fintype σ] (V : Finset (Fin N →₀ ℕ)) (τ : Finset (σ →₀ ℕ)) {D : ℕ} (hV : ∀ l ∈ V, ∑ i, l i ≤ D) (hτ : ∀ γ ∈ τ, ∑ i, γ i ≤ D)
    (c : card ((ι ⊕ (Option σ × V) ⊕ τ) ⊕ Fin N) + (card V + card τ + card σ + card (Fin N) + D + 2) ≤ g) {p p' : (Option σ × V) ⊕ τ → K}
    (h : CoreArithmeticNs3798 (U 18 g) (Sum.elim κ p) (Sum.elim κ p')) (b : ∑ l, p (.inl (none, l)) • mvpolyPolyDef_504 V ξ l ≠ 0) (n : core_arithmetic_eq_lem_16174 τ (p ∘ .inr) ≠ 0)
    (r : aeval (IsMvpolyPolyCoeffNeZeroPred (mvpolyPolyDef_504 V ξ) fun o l => p (.inl (o, l))) (core_arithmetic_eq_lem_16174 τ (p ∘ .inr)) = 0) :
    ∑ l, p' (.inl (none, l)) • mvpolyPolyDef_504 V ξ l ≠ 0 ∧ core_arithmetic_eq_lem_16174 τ (p' ∘ .inr) ≠ 0 ∧ aeval (IsMvpolyPolyCoeffNeZeroPred (mvpolyPolyDef_504 V ξ) fun o l => p' (.inl (o, l))) (core_arithmetic_eq_lem_16174 τ (p' ∘ .inr)) = 0 := by
  have u := MatrixLinearNs2212.core_arithmetic_le_lem_1462 9 g
  have s := polynomial_rings_eq_of_val_lem_6 matrixMatrixDef_114 (fun A m => (hT A m).mono u) mvpolyPolySuppDef_90 (by rw [← Fintype.card_sum]; omega) (by omega) (h.norm_sum_le_lem (MatrixLinearNs2212.MatrixLinearNs192 le_rfl))
  have l1 : ∀ {ν : Type} [Fintype ν] {γ : ν →₀ ℕ}, ∑ i, γ i ≤ D → ∀ i, γ i ≤ D := fun h i => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
  obtain ⟨a, ha, matrix_linear_eq_lem_13958⟩ : ∃ a : Option σ → ((ι ⊕ (Option σ × V) ⊕ τ) ⊕ Fin N → L) → L, (∀ o, CombinatoricsGraphNs812 g 4 (a o)) ∧
      ∀ o (p : _ → K), a o (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) = ∑ l, p (.inl (o, l)) • mvpolyPolyDef_504 V ξ l :=
    ⟨fun o z => ∑ l : V, z (.inl (.inr (.inl (o, l)))) * ∏ i, z (.inr i) ^ l.1 i, fun o => (CombinatoricsGraphNs812.matrix_linear_mem_of_mvpoly_poly_lem_134 matrix_linear_eq_of_mvpoly_poly_lem_274 (by omega) fun l => .mul matrix_linear_eq_of_mvpoly_poly_lem_274 (by omega) (.polynomialRingsDef_42 (by omega) _)
      (CombinatoricsGraphNs812.matrix_linear_mem_of_mvpoly_poly_lem_134 matrix_linear_eq_of_mvpoly_poly_lem_274 (by omega) fun i => .pow matrix_linear_eq_of_mvpoly_poly_lem_274 (by have := l1 (hV _ l.2) i; omega) (.polynomialRingsDef_42 (by omega) _)).2).1, fun o p => by simp [mvpolyPolyDef_504, Algebra.smul_def, Finsupp.prod_pow]⟩
  have hH : CombinatoricsGraphNs812 g 9 fun z => ∑ γ : τ, z (.inl (.inr (.inr γ))) * ((∏ o, a (some o) z ^ γ.1 o) * a none z ^ (D - ∑ o, γ.1 o)) :=
    (CombinatoricsGraphNs812.matrix_linear_mem_of_mvpoly_poly_lem_134 matrix_linear_eq_of_mvpoly_poly_lem_274 (by omega) fun γ => .mul matrix_linear_eq_of_mvpoly_poly_lem_274 (by omega) (.polynomialRingsDef_42 (by omega) _) (.mul matrix_linear_eq_of_mvpoly_poly_lem_274 (by omega)
      (CombinatoricsGraphNs812.matrix_linear_mem_of_mvpoly_poly_lem_134 matrix_linear_eq_of_mvpoly_poly_lem_274 (by omega) fun o => .pow matrix_linear_eq_of_mvpoly_poly_lem_274 (by have := l1 (hτ _ γ.2) o; omega) (ha _)).2 (.pow matrix_linear_eq_of_mvpoly_poly_lem_274 (by omega) (ha _).mono))).1
  have coreArithmeticDef_776 : ∀ p : (Option σ × V) ⊕ τ → K, ∑ l, p (.inl (none, l)) • mvpolyPolyDef_504 V ξ l ≠ 0 → (∑ γ : τ, algebraMap K L (p (.inr γ)) * ((∏ o, (∑ l, p (.inl (some o, l)) • mvpolyPolyDef_504 V ξ l) ^ γ.1 o) *
      (∑ l, p (.inl (none, l)) • mvpolyPolyDef_504 V ξ l) ^ (D - ∑ o, γ.1 o)) = 0 ↔ aeval (IsMvpolyPolyCoeffNeZeroPred (mvpolyPolyDef_504 V ξ) fun o l => p (.inl (o, l))) (core_arithmetic_eq_lem_16174 τ (p ∘ .inr)) = 0) := fun p b => by
    rw [← mul_eq_zero_iff_left (pow_ne_zero D b) (b := aeval _ _), coeff_sum_eq_lem_18, Finset.mul_sum]
    refine Eq.congr_left (Finset.sum_congr rfl fun γ _ => ?_)
    rw [Algebra.smul_def, mvpolyPolyDef_504, Finsupp.prod_pow]
    simp only [IsMvpolyPolyCoeffNeZeroPred, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Function.comp_apply, pow_sub₀ _ b (hτ _ γ.2)]
    ring
  have b' := ((ha none).mono.matrix_linear_le_lem_2338 s).not
  have r' := hH.matrix_linear_le_lem_2338 s
  simp only [matrix_linear_eq_lem_13958] at b' r'
  refine ⟨b'.1 b, fun z => n (Finset.sum_eq_zero fun γ _ => monomial_eq_zero.2 ?_), (coreArithmeticDef_776 p' (b'.1 b)).1 (r'.1 ((coreArithmeticDef_776 p b).2 r))⟩
  exact ((CombinatoricsGraphNs812.polynomialRingsDef_42 (by omega) (Sum.inr (Sum.inr γ))).matrix_linear_le_lem_2338 h).2 ((coeff_eq_zero_lem_10 τ (p' ∘ .inr) γ).symm.trans (by rw [z]; rfl))

theorem matrix_linear_prop_of_matrix_lem (polynomial_rings_eq_lem_4616 : UniformPoints2.S.IsMvpolyPolyIdealExistsPred138) (matrix_linear_eq_lem_6916 : UniformPoints2.S.IsMvpolyPolyTotDegExistsPred46) (va : UniformPoints2.PolynomialRingsNs2042.IsAbsExistsPred164) (c0 : card ι + N ≤ g) (top : adjoin K (range ξ) = ⊤) {W : IntermediateField K L} (gt : GT.GeneralType K W) :
    ∃ d ≤ N, ∃ (V : Finset (Fin N →₀ ℕ)) (τ : Finset (Option (Fin d) →₀ ℕ)) (p₀ : (Option (Option (Fin d)) × V) ⊕ τ → K), card ι + card ((Option (Option (Fin d)) × V) ⊕ τ) ≤ SchemesCurvesNs264 7 12 g ∧
      (∀ l ∈ V, ∑ i, l i ≤ SchemesCurvesNs264 7 12 g) ∧ (∀ γ ∈ τ, ∑ i, γ i ≤ SchemesCurvesNs264 7 12 g) ∧ adjoin K (range (IsMvpolyPolyCoeffNeZeroPred (mvpolyPolyDef_504 V ξ) fun o l => p₀ (.inl (o, l)))) = W ∧
      ∀ p, CoreArithmeticNs3798 (U 27 (SchemesCurvesNs264 7 12 g)) (Sum.elim κ p₀) (Sum.elim κ p) → let w := IsMvpolyPolyCoeffNeZeroPred (mvpolyPolyDef_504 V ξ) fun o l => p (.inl (o, l)); (∑ l, p (.inl (none, l)) • mvpolyPolyDef_504 V ξ l ≠ 0 ∧ map (eval p) (gen K _ τ) ≠ 0 ∧
        AlgebraicIndependent K (w ∘ some) ∧ (gen K (Option (Option (Fin d)) × V) τ).degreeOf none ≤ tot_deg_le_lem_72 K w) ∧ aeval w (map (eval p) (gen K _ τ)) = 0 := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 K).injective
  obtain ⟨d, cont_eq_lem_108, w, tb, submoduleDef_184, hw⟩ := matrix_linear_eq_lem_6916 va K L N g _ ξ (core_arithmetic_prop_lem_2 hT κ) mvpolyPolySuppDef_90 top W gt ⟨W.val⟩
  obtain ⟨a, b, a1, mvpoly_poly_eq_lem_1986, matrix_linear_eq_lem_4104, e⟩ := hw W.val
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := UniformPoints2.ArtinGaloisNs2448.S.core_arithmetic_eq_lem_24 tb submoduleDef_184
  rw [show W.val ∘ w = _ from funext e] at f1 f2 linear_recurrence_eq_lem_228
  clear hw e tb submoduleDef_184
  have c1 : AbelianHeightsNs314 7 4 g ((g + 2) ^ 2 ^ (N + 16)) := .pow (.computable_eq_lem_30 .coreArithmeticDef_56) (.pow .abelian_heights_le_lem_14 (.add .coreArithmeticDef_56 .abelian_heights_le_lem_14))
  have matrix_linear_iff_lem_120 := polynomial_rings_eq_lem_4616 K L N g _ ξ (core_arithmetic_prop_lem_2 hT κ) mvpolyPolySuppDef_90 top _ (le_self_add.trans (Nat.le_self_pow (Nat.two_pow_pos (N + 16)).ne' (g + 2)))
  generalize (g + 2) ^ 2 ^ (N + 16) = c at a1 mvpoly_poly_eq_lem_1986 c1 matrix_linear_iff_lem_120
  have d1 : AbelianHeightsNs314 7 7 g ((N + 1) * (c + 2) ^ N) := .mul (.computable_eq_lem_30 .coreArithmeticDef_56) (.pow (.computable_eq_lem_30 c1) .coreArithmeticDef_56)
  generalize (N + 1) * (c + 2) ^ N = D at d1 matrix_linear_iff_lem_120
  obtain ⟨V, v1, v2⟩ := UniformPoints2.ArtinGaloisNs2448.S.box (Fin N) c
  obtain ⟨B, u1, core_arithmetic_eq_lem_20322⟩ := UniformPoints2.ArtinGaloisNs2448.S.box (Option (Fin d)) D
  simp only [Fintype.card_option, Fintype.card_fin] at core_arithmetic_eq_lem_20322 v2
  have v3 : AbelianHeightsNs314 7 9 g V.card := (v2.trans_le (Nat.choose_le_pow _ _)).trans (AbelianHeightsNs314.pow (.add c1.mono .coreArithmeticDef_56) .coreArithmeticDef_56)
  have wittMvpolyPolyDef_84 : AbelianHeightsNs314 7 9 g B.card := (core_arithmetic_eq_lem_20322.trans_le (Nat.choose_le_pow _ _)).trans (AbelianHeightsNs314.pow (.add d1 (.computable_eq_lem_30 .coreArithmeticDef_56)) (.computable_eq_lem_30 .coreArithmeticDef_56))
  have z : AbelianHeightsNs314 7 12 g ((d + 1 + 1) * V.card + 20 * SchemesCurvesNs264 7 9 g + 9) := .add (.add (.mul (.computable_eq_lem_30 (.computable_eq_lem_30 .coreArithmeticDef_56)) v3) (.mul .abelian_heights_le_lem_14 le_rfl)) .abelian_heights_le_lem_14
  have c2 : AbelianHeightsNs314 7 9 g c := c1.mono
  have d2 : AbelianHeightsNs314 7 9 g D := d1.mono
  have g2 : AbelianHeightsNs314 7 9 g g := .coreArithmeticDef_56
  dsimp only [AbelianHeightsNs314] at v3 wittMvpolyPolyDef_84 z c2 d2 g2
  generalize SchemesCurvesNs264 7 12 g = G at z ⊢
  generalize SchemesCurvesNs264 7 9 g = y at v3 wittMvpolyPolyDef_84 z c2 d2 g2
  have k : ∀ Q : MvPolynomial (Option (Fin d)) K, Q.totalDegree ≤ D → card Q.support ≤ y := fun Q h =>
    (Fintype.card_coe _).trans_le ((Finset.card_le_card fun γ m => (u1 γ).2 (abs_eq_lem_14 h γ m)).trans wittMvpolyPolyDef_84)
  have t := fun Q (h : totalDegree Q ≤ D) => @mvpoly_poly_eq_lem_4 K L ι _ _ _ _ _ _ _ _ N G T κ ξ matrix_linear_eq_of_mvpoly_poly_lem_274 matrixMatrixDef_114 (fun A m => (hT A m).mono (by omega)) mvpolyPolySuppDef_90 _ _ V Q.support y (fun l m => ((v1 l).1 m).trans c2)
    (abs_eq_lem_14 (h.trans d2)) (by have := k Q h; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe V]; omega)
  obtain ⟨R, r1, r2, matrix_linear_le_lem_238⟩ := matrix_linear_iff_lem_120 _ a b a1 mvpoly_poly_eq_lem_1986 f1 f2
  have matrixLinearDef_184 : ∀ o : Option (Option (Fin d)), (o.elim b a).totalDegree ≤ c := by
    rintro (_ | o)
    exacts [mvpoly_poly_eq_lem_1986, a1 o]
  obtain ⟨p, p1, p2⟩ : ∃ p : (Option (Option (Fin d)) × V) ⊕ R.support → K, (∀ o, ∑ l : V, p (.inl (o, l)) • mvpolyPolyDef_504 V ξ l = aeval ξ (o.elim b a)) ∧ core_arithmetic_eq_lem_16174 _ (p ∘ .inr) = R :=
    ⟨Sum.elim (fun q => (q.1.elim b a).coeff q.2) fun γ => R.coeff γ, fun o => UniformPoints2.ArtinGaloisNs2448.S.coeff_deg_le_of_mvpoly_poly_lem V (R := o.elim b a) (fun γ m => (v1 γ).2 (abs_eq_lem_14 (matrixLinearDef_184 o) γ m)) ξ,
      UniformPoints2.ArtinGaloisNs2448.S.rep _ subset_rfl⟩
  have q : IsMvpolyPolyCoeffNeZeroPred (mvpolyPolyDef_504 V ξ) (fun o l => p (.inl (o, l))) = fun o => aeval ξ (a o) / aeval ξ b := funext fun o => congrArg₂ (· / ·) (p1 (some o)) (p1 none)
  rw [← q] at f1 f2 linear_recurrence_eq_lem_228 r1
  have k' : card (ι ⊕ (Option (Option (Fin d)) × V) ⊕ R.support) + y ≤ G := by
    have := k R matrix_linear_le_lem_238
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe V]
    omega
  refine ⟨d, cont_eq_lem_108, V, _, p, Fintype.card_sum.ge.trans (le_self_add.trans k'), fun l m => ((v1 l).1 m).trans (by omega), abs_eq_lem_14 (matrix_linear_le_lem_238.trans (by omega)), linear_recurrence_eq_lem_228, fun p' h => ?_⟩
  obtain ⟨n0, n1⟩ := nz r1 f2
  obtain ⟨b', n', r'⟩ := t R matrix_linear_le_lem_238 (h.norm_sum_le_lem MatrixLinearNs2212.core_arithmetic_le_lem_1444) ((p1 none).trans_ne matrix_linear_eq_lem_4104) (p2.trans_ne n0) (p2.symm ▸ n1)
  have := propIndicator (D := D) (fun m f => ?_) (nat_deg_exists_lem_2 f1 n0 n1) (fun i => n' (algebraicIndependent_iff.1 i _ r')) fun Q n h' r => ?_
  · rw [matrix_lt_lem_104]
    exact ⟨⟨b', n', this.1, (UniformPoints2.ArtinGaloisNs2448.S.tot_deg_le_of_mvpoly_poly_lem_302 _ fun γ m => monomial_le_degreeOf none m).trans this.2⟩, r'⟩
  · have := matrix_linear_iff_lem_120 _ (fun o => core_arithmetic_eq_lem_16174 V fun l => p' (.inl (some (f o), l))) (core_arithmetic_eq_lem_16174 V fun l => p' (.inl (none, l))) (fun o => deg_tot_deg_le_of_sum_lem V _ fun l => (v1 l).1) (deg_tot_deg_le_of_sum_lem V _ fun l => (v1 l).1)
    simp only [coeff_sum_eq_lem_18] at this
    exact this
  obtain ⟨x, s⟩ := (matrixMatrixDef_114 K _ Q.support (U 18 G) ((Nat.add_le_add_left (k Q h') _).trans (k'.trans (MatrixLinearNs2212.core_arithmetic_le_lem_1462 _ _))) ‹_›).1 K _ _ (fun γ => Q.coeff γ) (h.symm.norm_sum_le_lem (MatrixLinearNs2212.MatrixLinearNs192 le_rfl))
  have e := UniformPoints2.ArtinGaloisNs2448.S.rep (R := Q) _ subset_rfl
  obtain ⟨-, m, m'⟩ := t Q h' (p := Sum.elim (p' ∘ .inl) fun γ => Q.coeff γ) (p' := Sum.elim (p ∘ .inl) x) (fun P a => by
    have := s _ (a.core_arithmetic_eq_lem_22754 (le_trans (by omega) (MatrixLinearNs2212.core_arithmetic_le_lem_1462 _ G)) (f := Sum.elim (.inl ∘ .inl) (Sum.elim (.inl ∘ .inr ∘ .inl) .inr)) (by rintro (_ | _ | _) (_ | _ | _) <;> simp))
    rwa [aeval_rename, aeval_rename, Sum.comp_elim, Sum.comp_elim, Sum.comp_elim, Sum.comp_elim] at this) b' (e.trans_ne n) ((congrArg _ e).trans r)
  obtain ⟨H, hH⟩ := Ideal.mem_span_singleton.1 (r1.le m')
  refine le_trans ?_ (mvpoly_poly_supp_le_lem_144 _ (Sum.elim (p ∘ .inl) x ∘ .inr) fun γ a => monomial_le_degreeOf none a)
  rw [hH, degreeOf_mul_eq n0 (right_ne_zero_of_mul (hH ▸ m))]
  exact le_self_add
end UniformPoints2.CombinatoricsGraphFnNs.Y
