import Proofs.PolynomialRings.MatrixLinearNs1610PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs860SumExistsLin
import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsStruct336

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimuraBounds.U.PolynomialRingsNs1360
open PureShimura PureShimura.MatrixLinearNs806.MatrixLinearNs1610 Matrix MvPolynomial Function
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218)
variable {D E E' : PolynomialRingsNs280} {j : ℕ} {κ : Type}
section
variable (u : Fin j → κ → ℂ) (c : Fin j → κ)
theorem matrix_eq_lem_724 (i t) : ∏ l, u l (update c i t l) = (∏ l ∈ Finset.univ.erase i, u l (c l)) * u i t := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), update_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l m => by rw [update_of_ne (Finset.ne_of_mem_erase m)])
theorem finrankSubmoduleDef_8 (c' : Fin j → κ) : (∏ l, u l (c' l)) * (∏ l, u l (c l)) ^ j = (∏ l, u l (c l)) * ∏ i, ∏ l, u l (update c i (c' i) l) := by
  rw [← Finset.prod_mul_distrib, ← Fin.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [matrix_eq_lem_724, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]; ring
variable {u}
theorem matrix_linear_eq_of_matrix_lem_4 {v : Fin j → κ → ℂ} (h : ∀ i, ConvexMeasureNs1122 (u i) (v i)) : ConvexMeasureNs1122 (fun c : Fin j → κ => ∏ i, u i (c i)) fun c => ∏ i, v i (c i) := by
  choose s n h using h
  exact ⟨∏ i, s i, Finset.prod_ne_zero_iff.2 fun i _ => n i, funext fun c => by simp [h, Finset.prod_mul_distrib]⟩
end
theorem convexMeasureDef_26 [Fintype κ] {A B : Type} {X : Set A} {θ : A → κ → ℂ} {𝒯} (m : MatrixLinearNs2372.F.ArtinGaloisNs80 X θ 𝒯) {Y : Set B} {π : B → Fin j → A}
    (h : ∀ z ∈ Y, ∀ i, π z i ∈ X) (h' : ∀ p, (∀ i, p i ∈ X) → ∃ z ∈ Y, π z = p) :
    ∃ h_step_hyp_59978, MatrixLinearNs2372.F.ArtinGaloisNs80 Y (fun z (c : Fin j → κ) => ∏ i, θ (π z i) (c i)) h_step_hyp_59978 := by
  classical
  refine ⟨Finset.univ.image fun p : (Fin j → κ) × (Fin j → 𝒯) => insert p.1 (Finset.univ.biUnion fun i => (p.2 i).1.image (update p.1 i)),
    fun z a => ?_, fun z a => ?_, ?_⟩
  · choose c n using fun i => ne_iff.1 (m.ne _ (h z a i))
    exact ne_iff.2 ⟨c, Finset.prod_ne_zero_iff.2 fun i _ => n i⟩
  · choose c n using fun i => ne_iff.1 (m.ne _ (h z a i))
    choose T t k using fun i => m.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (h z a i)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (c, fun i => ⟨T i, t i⟩)), Finset.prod_ne_zero_iff.2 fun d o => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_image] at o
    rcases o with rfl | ⟨i, -, s, o, rfl⟩
    · exact Finset.prod_ne_zero_iff.2 fun i _ => n i
    · rw [matrix_eq_lem_724 fun i => θ (π z i)]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n i) (Finset.prod_ne_zero_iff.1 (k i) s o)
  · rintro x - ⟨_, o, k⟩ r
    obtain ⟨⟨c, T⟩, -, rfl⟩ := Finset.mem_image.1 o
    rw [Finset.prod_ne_zero_iff] at k
    have n := k c (Finset.mem_insert_self _ _)
    choose p a s s0 hs using fun i => m.image (x ∘ update c i) (ne_iff.2 ⟨c i, by simpa using n⟩)
      ⟨_, (T i).2, Finset.prod_ne_zero_iff.2 fun t o => k _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.2
        ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ o⟩))⟩ fun l P q v => (eval_rename _ _ _).symm.trans
      (r l _ q.rename_isHomogeneous fun z b => by
        rw [eval_rename, show (fun c : Fin j → κ => ∏ i, θ (π z i) (c i)) ∘ update c i = (∏ l ∈ Finset.univ.erase i, θ (π z l) (c l)) • θ (π z i) from
          _root_.funext (matrix_eq_lem_724 (fun i => θ (π z i)) c i), MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 q, v _ (h z b i), mul_zero])
    obtain ⟨z, b, rfl⟩ := h' p a
    refine ⟨z, b, x c * (∏ i, s i) / x c ^ j, div_ne_zero (mul_ne_zero n (Finset.prod_ne_zero_iff.2 fun i _ => s0 i)) (pow_ne_zero _ n),
      _root_.funext fun d => ?_⟩
    have q := IsHomogeneous.prod Finset.univ _ _ fun i _ => isHomogeneous_X ℂ (update c i (d i))
    rw [Fin.sum_const, smul_eq_mul, mul_one] at q
    have := r _ _ (((isHomogeneous_X ℂ d).mul (isHomogeneous_X_pow c j)).sub ((isHomogeneous_X ℂ c).mul q)) fun z _ => by simp only [map_sub, map_mul, map_pow, map_prod, eval_X, finrankSubmoduleDef_8 (fun i => θ (π z i)), sub_self]
    simp only [map_sub, map_mul, map_pow, map_prod, eval_X, sub_eq_zero, show ∀ i, x (update c i (d i)) = s i * θ (π z i) (d i) from
      fun i => congrFun (hs i) _, Finset.prod_mul_distrib] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, mul_assoc, ← this, mul_div_cancel_right₀ _ (pow_ne_zero _ n)]
theorem schemesCurvesDef_318 [Fintype κ] {m : ℕ} {Q : MvPolynomial κ ℂ} {R : MvPolynomial (Fin j → κ) ℂ} (q : Q.IsHomogeneous m) (r : R.IsHomogeneous m) :
    ∃ H : MvPolynomial (Fin (j + 1) → κ) ℂ, H.IsHomogeneous m ∧
      ∀ x x', eval (fun c => x (c 0) * x' (Fin.tail c)) H = eval x Q * eval x' R := by
  obtain ⟨ι, _, c, a, h⟩ := MatrixLinearNs806.PolynomialRingsNs860.sum_exists_of_lin_indep_lem q
  obtain ⟨ι', _, c', a', h'⟩ := MatrixLinearNs806.PolynomialRingsNs860.sum_exists_of_lin_indep_lem r
  obtain ⟨H, k, e⟩ := MatrixLinearNs806.PolynomialRingsNs860.abs_eq_lem_1284 (fun p : ι × ι' => c p.1 * c' p.2) fun p l => (Fin.cons (a p.1 l) (a' p.2 l) : Fin (j + 1) → κ)
  refine ⟨H, k, fun x x' => ?_⟩
  simp only [e, h, h', Fin.cons_zero, Fin.tail_cons, Finset.sum_mul_sum, Fintype.sum_prod_type, Finset.prod_mul_distrib, mul_mul_mul_comm]

section
variable (e : Fin j × Fin D.n ≃ Fin E.n)
def matrixLinearDef_486 {R : Type} (p : Fin j → IsPolynomialRingsEqPred490 D.n R) : IsPolynomialRingsEqPred490 E.n R := fun k => p (e.symm k).1 (e.symm k).2
def PolynomialRingsNs922 : Prop := (∀ (R : Type) [CommRing R] x y, ad E.L R (matrixLinearDef_486 e x) *ᵥ matrixLinearDef_486 e y = matrixLinearDef_486 e fun i => ad D.L R (x i) *ᵥ y i) ∧
  (∀ p, matrixLinearDef_486 e p ∈ E.X ↔ ∀ i, p i ∈ D.X) ∧ E.y₀ = matrixLinearDef_486 e fun _ => D.y₀
def sumDef_8 (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (z : IsPolynomialRingsEqPred490 E.n ℝ) (c : Fin j → κ) : ℂ := ∏ i, θ (fun a => z (e (i, a))) (c i)
theorem matrix_linear_eq_lem_4802 {R : Type} (p : Fin j → IsPolynomialRingsEqPred490 D.n R) (i a) : matrixLinearDef_486 e p (e (i, a)) = p i a := by simp [matrixLinearDef_486]
theorem prod_exists_lem_6 {R : Type} (z : IsPolynomialRingsEqPred490 E.n R) : ∃ p, z = matrixLinearDef_486 e p := ⟨fun i a => z (e (i, a)), funext fun k => by simp [matrixLinearDef_486]⟩
theorem prod_exists_lem_24 (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (p) : sumDef_8 e θ (matrixLinearDef_486 e p) = fun c => ∏ i, θ (p i) (c i) := funext fun c => by simp only [sumDef_8, matrix_linear_eq_lem_4802]
theorem PolynomialRingsNs922.c (h : PolynomialRingsNs922 e) (k l m) : E.L.c k l m = 0 ∨ ∃ a b d, E.L.c k l m = D.L.c a b d := by
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective k
  obtain ⟨⟨i', b⟩, rfl⟩ := e.surjective l
  obtain ⟨⟨i'', d⟩, rfl⟩ := e.surjective m
  have s : ∀ i a, matrixLinearDef_486 e (Pi.single i (Pi.single a (1 : ℤ))) = Pi.single (e (i, a)) 1 := fun i a => funext (e.surjective.forall.2 fun p => by
    rw [matrix_linear_eq_lem_4802]; simp only [Pi.single_apply, ite_apply, EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff, ite_and, Pi.zero_apply])
  have t : ∀ {n} (L : MatrixMatrixSumStruct n) a b d, (ad L ℤ (Pi.single a 1) *ᵥ Pi.single d 1) b = L.c a b d := fun L a b d => by
    simp [ad, Pi.single_apply, -zsmul_eq_mul]
  have := congrFun (h.1 ℤ (Pi.single i (Pi.single a 1)) (Pi.single i'' (Pi.single d 1))) (e (i', b))
  rw [s, s, t, matrix_linear_eq_lem_4802] at this
  by_cases o : i' = i
  · by_cases o' : i' = i''
    · exact .inr ⟨a, b, d, by rw [this, ← o, ← o', Pi.single_eq_same, Pi.single_eq_same, t]⟩
    · exact .inl (by rw [this, Pi.single_eq_of_ne o', mulVec_zero]; rfl)
  · exact .inl (by rw [this, Pi.single_eq_of_ne o, L.sum_eq_zero_lem_176, zero_mulVec]; rfl)
def core_arithmetic_le_lem : Fin D.n ⊕ Fin E.n ≃ Fin (j + 1) × Fin D.n where
  toFun := Sum.elim (fun a => (0, a)) fun k => ((e.symm k).1.succ, (e.symm k).2)
  invFun p := Fin.cases (.inl p.2) (fun i => .inr (e (i, p.2))) p.1
  left_inv := by rintro (a | k) <;> simp
  right_inv := by rintro ⟨i, a⟩; cases i using Fin.cases <;> simp
variable (e' : Fin (j + 1) × Fin D.n ≃ Fin E'.n)
theorem matrix_linear_eq_lem_9378 {R : Type} (p : Fin (j + 1) → IsPolynomialRingsEqPred490 D.n R) : matrixLinearDef_486 e' p = tendstoDef_18 ((core_arithmetic_le_lem e).trans e') (p 0) (matrixLinearDef_486 e (Fin.tail p)) :=
  core_arithmetic_eq_lem_20350 ((core_arithmetic_le_lem e).trans e') (fun _ => by rw [core_arithmetic_eq_lem_24196]; exact matrix_linear_eq_lem_4802 _ _ _ _) fun _ => by rw [core_arithmetic_eq_lem_24196]; exact matrix_linear_eq_lem_4802 _ _ _ _
theorem matrix_linear_iff_lem_622 {R : Type} (x : IsPolynomialRingsEqPred490 D.n R) (p) : tendstoDef_18 ((core_arithmetic_le_lem e).trans e') x (matrixLinearDef_486 e p) = matrixLinearDef_486 e' (Fin.cons x p) := (matrix_linear_eq_lem_9378 e e' (Fin.cons x p)).symm
variable {e e'}
theorem PolynomialRingsNs922.card_prod_le_lem_40 (h : PolynomialRingsNs922 e) : MatrixLinearNs806.MatrixLinearStruct24 ((core_arithmetic_le_lem e).trans e') ↔ PolynomialRingsNs922 e' := by
  refine ⟨fun k => ⟨fun R _ x y => ?_, fun p => ?_, ?_⟩, fun k => ⟨fun R _ x x' => toLin'.injective (LinearMap.ext fun y => ?_), fun x x' => ?_, ?_⟩⟩
  · rw [matrix_linear_eq_lem_9378 e, matrix_linear_eq_lem_9378 e, matrix_linear_eq_lem_9378 e, core_arithmetic_eq_lem_24304 k, h.1]; rfl
  · rw [matrix_linear_eq_lem_9378 e, core_arithmetic_iff_lem_788 k, h.2.1, Fin.forall_fin_succ]; rfl
  · rw [matrix_linear_eq_lem_9378 e, core_arithmetic_iff_lem_954 k, h.2.2]; rfl
  · obtain ⟨y, y', rfl⟩ := core_arithmetic_iff_lem_196 ((core_arithmetic_le_lem e).trans e') y
    obtain ⟨p, rfl⟩ := prod_exists_lem_6 e x'
    obtain ⟨q, rfl⟩ := prod_exists_lem_6 e y'
    rw [toLin'_apply, toLin'_apply, core_arithmetic_eq_lem_2506, inj_lt_lem_12, supp_sum_mem_lem, matrix_linear_iff_lem_622, matrix_linear_iff_lem_622, k.1, matrix_linear_eq_lem_9378 e, h.1]; rfl
  · obtain ⟨p, rfl⟩ := prod_exists_lem_6 e x'
    rw [supp_sum_mem_lem, matrix_linear_iff_lem_622, k.2.1, h.2.1, Fin.forall_fin_succ]; rfl
  · rw [k.2.2, matrix_linear_eq_lem_9378 e, h.2.2]; rfl
end
theorem tensorPower (D : PolynomialRingsNs280) (j : ℕ) : ∃ (E : PolynomialRingsNs280) (e : Fin j × Fin D.n ≃ Fin E.n), PolynomialRingsNs922 e := by
  induction j with
  | zero =>
    have m : (0 : IsPolynomialRingsEqPred490 0 ℝ) ∈ matrix_linear_nonempty_lem_12 ⟨Fin.elim0, (·.elim0), (·.elim0)⟩ := ⟨Subsingleton.elim _ _, by convert PosDef.one (n := Fin 0) (R := ℝ); exact Subsingleton.elim _ _⟩
    exact ⟨⟨0, _, 0, m⟩, Equiv.equivOfIsEmpty _ (Fin 0), fun _ _ _ _ => funext (·.elim0),
      fun p => ⟨fun _ => (·.elim0), fun _ => Set.mem_of_eq_of_mem (funext (·.elim0)) (mem_connectedComponentIn m)⟩, funext (·.elim0)⟩
  | succ j ih =>
    obtain ⟨E, e, h⟩ := ih
    obtain ⟨E', ε, k⟩ := matrix_eq_lem_36 D E
    exact ⟨E', (core_arithmetic_le_lem e).symm.trans ε, h.card_prod_le_lem_40.1 (by rwa [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans])⟩

variable (ch : N.PolynomialRingsMapsNs) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (lv : F.CanonicalHeights) [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {k M : ℕ} (abelian_heights_eq_lem_2914 : 3 ∣ M)
include ch cn lv abelian_heights_eq_lem_2914
theorem core_arithmetic_eq_lem_90 (matrixLinearDef_580 : ∀ m f, D.ArtinGaloisNs1316 M (k * m) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous m ∧ ∀ y ∈ D.X, f y = eval (θ y) P) (j : ℕ) :
    ∀ (E : PolynomialRingsNs280) (e : Fin j × Fin D.n ≃ Fin E.n), PolynomialRingsNs922 e → (∀ i, ∀ g ∈ D.IsNormAbsExistsPred8, (fun z : IsPolynomialRingsEqPred490 E.n ℝ => g fun a => z (e (i, a))) ∈ E.IsNormAbsExistsPred8) ∧
      (∀ m f, E.ArtinGaloisNs1316 M (k * m) f → ∃ P : MvPolynomial _ ℂ, P.IsHomogeneous m ∧ ∀ z ∈ E.X, f z = eval (sumDef_8 e θ z) P) ∧
      ∀ p q, matrixLinearDef_486 e q ∈ abelian_heights_le_lem_94 (E.core_arithmetic_eq_of_matrix_lem_476 M) {matrixLinearDef_486 e p} ↔ ∀ i, q i ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {p i} := by
  induction j with
  | zero =>
    intro E e _
    have := e.symm.isEmpty
    exact ⟨(·.elim0), fun m f _ => ⟨C (f 0) * X default ^ m, (isHomogeneous_X_pow _ _).C_mul _, fun z _ => by simp [sumDef_8, Subsingleton.elim z 0]⟩,
      fun p q => ⟨fun _ => (·.elim0), fun _ => ⟨1, one_mem _, _, rfl, Subsingleton.elim _ _⟩⟩⟩
  | succ j ih =>
    intro E' e' h'
    obtain ⟨E, e, h⟩ := tensorPower D j
    obtain ⟨a, b, c⟩ := ih E e h
    have h := h.card_prod_le_lem_40.2 h'
    refine ⟨fun i g m => ?_, fun m f u => ?_, fun p q => ?_⟩
    · cases i using Fin.cases with
      | zero => exact polynomial_rings_mem_lem_274 h ch m
      | succ i => simpa [core_arithmetic_le_lem] using polynomial_rings_mem_lem_628 h ch (a i g m)
    · obtain ⟨N, Q, R, ho, q⟩ := MatrixLinearNs1232.artin_galois_eq_lem_6386 D.X E.X θ (sumDef_8 e θ) (fun p q => f (tendstoDef_18 ((core_arithmetic_le_lem e).trans e') p q)) m m
        (fun q hq => matrixLinearDef_580 _ _ (polynomial_rings_eq_lem_5438 h ch lv abelian_heights_eq_lem_2914 u cn hq)) fun p hp => b _ _ (polynomial_rings_eq_lem_162 h ch lv abelian_heights_eq_lem_2914 u cn hp)
      choose H h1 h2 using fun i => schemesCurvesDef_318 (ho i).1 (ho i).2
      refine ⟨∑ i, H i, .sum _ _ _ fun i _ => h1 i, fun z o => ?_⟩
      obtain ⟨p, rfl⟩ := prod_exists_lem_6 e' z
      rw [prod_exists_lem_24, matrix_linear_eq_lem_9378 e] at *
      rw [show f _ = _ from q _ ((core_arithmetic_iff_lem_788 h _ _).1 o).1 _ ((core_arithmetic_iff_lem_788 h _ _).1 o).2, map_sum]
      simp only [← h2, prod_exists_lem_24, Fin.prod_univ_succ]; rfl
    · rw [matrix_linear_eq_lem_9378 e, matrix_linear_eq_lem_9378 e, Fin.forall_fin_succ]
      refine .trans ⟨?_, ?_⟩ (and_congr_right fun _ => c (Fin.tail p) (Fin.tail q))
      · rintro ⟨γ, g, _, rfl, o⟩
        obtain ⟨α, s, β, t, rfl⟩ := (core_arithmetic_iff_lem_34 h lv abelian_heights_eq_lem_2914 γ).1 g
        rw [core_arithmetic_iff_lem_100, core_arithmetic_iff_lem_662] at o
        exact ⟨⟨α, s, _, rfl, o.1⟩, β, t, _, rfl, o.2⟩
      · rintro ⟨⟨α, s, _, rfl, o⟩, β, t, _, rfl, o'⟩
        exact ⟨_, (core_arithmetic_iff_lem_34 h lv abelian_heights_eq_lem_2914 _).2 ⟨α, s, β, t, rfl⟩, _, rfl, by rw [core_arithmetic_iff_lem_100, o, o']⟩
theorem tac_step_34 (base : IsConvexMeasureEqPred2) (polynomial_rings_eq_lem_776 : MvpolyPolyCoeffStruct26) (m0 : 0 < M) {𝒯} (B : D.Base M θ 𝒯) {e : Fin j × Fin D.n ≃ Fin E.n} (h : PolynomialRingsNs922 e) (W) :
    MatrixLinearNs806.ConvexMeasureGenNs E M W ↔ MatrixLinearNs2372.F.Closed2 E.X (polynomial_rings_iff_lem_218 (sumDef_8 e θ)) W := by
  obtain ⟨k, linear_recurrence_eq_lem_476, matrixLinearDef_580⟩ := B.full
  obtain ⟨a, b, c⟩ := core_arithmetic_eq_lem_90 ch cn lv abelian_heights_eq_lem_2914 (fun m f => (matrixLinearDef_580 m f).1) j E e h
  refine ⟨fun cl => ?_, ?_⟩
  · obtain ⟨r, Θ, 𝒮, A⟩ := base E M m0 abelian_heights_eq_lem_2914
    obtain ⟨T, hT, rfl⟩ := (polynomial_rings_eq_lem_776 E M _ Θ 𝒮 m0 abelian_heights_eq_lem_2914 A W).2 cl
    obtain ⟨l, -, artinGaloisDef_1418⟩ := A.full
    have key : ∀ F ∈ T, ∃ G ∈ polynomial_rings_iff_lem_218 (sumDef_8 e θ), ∀ z ∈ E.X, F z = 0 ↔ G z = 0 := fun F hF => by
      obtain ⟨i, P, hP, -, rfl⟩ := hT hF
      obtain ⟨Q, q, s⟩ := b (l * i) (fun u => eval (Θ u) (P ^ k)) (by
        rw [show k * (l * i) = l * (i * k) by ring]; exact (artinGaloisDef_1418 _ _).2 ⟨_, hP.pow _, fun _ _ => rfl⟩)
      exact ⟨_, ⟨_, Q, q, fun _ => trivial, rfl⟩, fun z o => by simp only [← s z o, map_pow, pow_eq_zero_iff linear_recurrence_eq_lem_476.ne']⟩
    choose! G hG h_le_hyp_10430 using key
    exact ⟨G '' T, by rintro _ ⟨F, a, rfl⟩; exact hG F a, Set.ext fun z => and_congr_right fun o =>
      (forall₂_congr fun F a => h_le_hyp_10430 F a z o).trans (by simp)⟩
  · rintro ⟨T, hT, rfl⟩
    refine ⟨⟨T, fun F o => ?_, rfl⟩, Set.Subset.antisymm ?_ (WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _)⟩
    · obtain ⟨j, P, -, -, rfl⟩ := hT o
      exact matrix_linear_mem_lem_1800 (s := sumDef_8 e θ) (fun d => CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_1202 ((CombinatoricsGraphNs1064.P.CoreArithmeticNs3660 E).prod_mem (t := Finset.univ) fun i _ => a i _ (B.artin_galois_prop_lem_1672 (d i)))
        fun _ _ => by simp [sumDef_8]) P
    · rintro _ ⟨γ, g, z, ⟨o, t⟩, rfl⟩
      have o' := WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (((lv E M).1 γ).1 g).1 o
      refine ⟨o', fun F hF => ?_⟩
      obtain ⟨j, P, hP, -, rfl⟩ := hT hF
      obtain ⟨p, rfl⟩ := prod_exists_lem_6 e z
      obtain ⟨q, w⟩ := prod_exists_lem_6 e (arithmeticAction γ (matrixLinearDef_486 e p))
      rw [w] at o' ⊢
      obtain ⟨s, -, hs⟩ := matrix_linear_eq_of_matrix_lem_4 fun i => (B.sep _ ((h.2.1 p).1 o i) _ ((h.2.1 q).1 o' i)).2
        (let ⟨δ, d, _, x, y⟩ := (c p q).1 ⟨γ, g, _, rfl, w.symm⟩ i; ⟨δ, d, x ▸ y⟩)
      have := t _ hF
      simp only [prod_exists_lem_24] at this ⊢
      rw [hs, MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP, this, mul_zero]
theorem matrix_linear_iff_lem_1214 (base : IsConvexMeasureEqPred2) (polynomial_rings_eq_lem_776 : MvpolyPolyCoeffStruct26) (dq : MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336) (m0 : 0 < M) (C : D.LinearRecurrenceNs6) {e : Fin j × Fin D.n ≃ Fin E.n} (h : PolynomialRingsNs922 e) :
    (∃ 𝒯, MatrixLinearNs2372.F.ArtinGaloisNs80 E.X (sumDef_8 e (C.θ M)) 𝒯) ∧ MatrixLinearNs2372.F.IsMvpolyPolySubmoduleEqZeroPred (sumDef_8 e (C.θ M)) MatrixLinearNs2372.F.AlgebraicNumbers E.X ∧
    (∀ W, MatrixLinearNs806.ConvexMeasureGenNs E M W ↔ MatrixLinearNs2372.F.Closed2 E.X (polynomial_rings_iff_lem_218 (sumDef_8 e (C.θ M))) W) ∧
    ∀ p q, matrixLinearDef_486 e q ∈ abelian_heights_le_lem_94 (E.core_arithmetic_eq_of_matrix_lem_476 M) {matrixLinearDef_486 e p} ↔ ∀ i, q i ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) {p i} := by
  obtain ⟨B, z⟩ := C.base M m0 abelian_heights_eq_lem_2914
  obtain ⟨k, -, matrixLinearDef_580⟩ := B.full
  refine ⟨convexMeasureDef_26 B.model (π := fun (z : IsPolynomialRingsEqPred490 E.n ℝ) i a => z (e (i, a))) (fun z o => ?_) fun p o => ⟨_, (h.2.1 p).2 o, by simp only [matrix_linear_eq_lem_4802]⟩,
    dq _ _ _ _ MatrixLinearNs2372.F.AlgebraicNumbers ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1).to_subtype fun σ s x o => ?_, tac_step_34 ch cn lv abelian_heights_eq_lem_2914 base polynomial_rings_eq_lem_776 m0 B h,
    (core_arithmetic_eq_lem_90 ch cn lv abelian_heights_eq_lem_2914 (fun m f => (matrixLinearDef_580 m f).1) j E e h).2.2⟩
  · obtain ⟨p, rfl⟩ := prod_exists_lem_6 e z
    simpa only [matrix_linear_eq_lem_4802] using (h.2.1 p).1 o
  · obtain ⟨p, rfl⟩ := prod_exists_lem_6 e x
    obtain ⟨a, b⟩ := C.ex M σ m0 abelian_heights_eq_lem_2914 (s _ (mem_algebraicClosure_iff.2 z))
    choose q u m c using fun i => a _ ((h.2.1 p).1 o i)
    refine ⟨matrixLinearDef_486 e q, o, (h.2.1 q).2 fun i => (b _ _ _ (m i) (c i)).2.1, ?_⟩
    simp only [prod_exists_lem_24, map_prod]
    exact matrix_linear_eq_of_matrix_lem_4 (u := fun i l => σ (C.θ M (p i) l)) fun i => (b _ _ _ (m i) (c i)).2.2

end PureShimuraBounds.U.PolynomialRingsNs1360
