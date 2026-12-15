import Proofs.MatrixLinear.UIdealIdeal
import Proofs.PolynomialRings.PolynomialRingsNs1114PolynomialRingsMem
import Proofs.CoreArithmetic.CoreArithmeticNs1604CardEq462

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.U.PolynomialRingsNs954
open MatrixLinearNs2372 Matrix MvPolynomial PolynomialRingsNs1114
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j M : ℕ}

theorem tensorLiouvilleDef_6 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hm]
  ring

theorem artin_galois_mem_of_mvpoly_poly_lem_72 {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := eval₂Hom_bind₁ _ _ _ _

theorem computable_eq_lem_108 {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (h : F.Closed2 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1

theorem abs_le_lem_20 (f : SchemesCurvesNs450) (lv : ConvexMeasureSitesNs g M) {W : Set (ArtinGaloisNs1088 g)} (hW : Sub M W) {K : Set ℂ} {w : ℕ} {ω : ℝ}
    (h : IsMvpolyPolyExistsPred94 K M w ω W) : matrixLinearDef_510 M W ≤ w := by
  have finrankDef_12 := f.val_fld_3482 g M _ lv.1
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (finrankDef_12.ne τ (computable_eq_lem_108 hW.1 hτ))
  have e : matrixLinearDef_510 M W = _ := (f.val_fld_4112 _ _ _ _ _ finrankDef_12).2 W c₀ hW ⟨τ, hτ, h0⟩
  by_contra k
  obtain ⟨i, hi⟩ := ((f.val_fld_2068 _ _ (((f.val_fld_1576 _ _ _ _ _ finrankDef_12).2 c₀).1 W hW ⟨τ, hτ, h0⟩).1).1 (w + 1)).1 (by omega)
  obtain ⟨-, P, -, P0, ⟨⟨n, -, hn⟩, -⟩, z⟩ := h (Fin.cons c₀ i)
  have ev : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → eval (fun a => x a.succ / x 0)
      (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) = (x 0)⁻¹ ^ n * eval x P := fun x x0 => by
    rw [artin_galois_mem_of_mvpoly_poly_lem_72, ← tensorLiouvilleDef_6 hn]
    congr 2
    funext a
    refine Fin.cases ?_ (fun a => ?_) a
    · simp [x0]
    · simp [div_eq_inv_mul]
  have CoreArithmeticNs3418 := hi (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) (by
    rw [F.mvpolyPolyIdealDef_66, mem_vanishingIdeal_iff]
    rintro _ ⟨σ, ⟨a, b⟩, rfl⟩
    rw [aeval_eq_eval, eval_rename]
    exact (ev (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M σ ∘ Fin.cons c₀ i) b).trans (by rw [z σ a, mul_zero]))
  refine mul_ne_zero (X_ne_zero (0 : Fin (w + 2))) P0 (MvPolynomial.funext fun x => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
  intro x0
  have := ev x x0
  rw [CoreArithmeticNs3418, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (inv_ne_zero x0))

theorem coeff_mem_of_mvpoly_poly_lem_56 {σ τ : Type} (c : σ → τ) {P : MvPolynomial σ ℂ} (h : ∀ m, P.coeff m ∈ ComplexAnalyticNs62) (m) :
    (rename c P).coeff m ∈ ComplexAnalyticNs62 := by
  choose q hq using h
  have : P = MvPolynomial.map (Rat.castHom ℂ) (∑ m ∈ P.support, monomial m (q m)) := by simp [map_monomial, hq]
  rw [this, ← map_rename, coeff_map]
  exact ⟨_, rfl⟩

theorem matrix_eq_lem_724 {α : Type} {V : Set α} {τ : Fin j → α} (h : ∀ i, τ i ∈ V) (i : Fin j) {x : α} (hx : x ∈ V) (l : Fin j) :
    Function.update τ i x l ∈ V := by
  rw [Function.update_apply]
  split_ifs
  exacts [hx, h l]

theorem diff_on_diff_eq_lem_22 (core_arithmetic_eq_lem_17920 : MatrixLinearNs1632) {P : MvPolynomial (MatrixLinearNs1568 (j * g) M) ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {τ : Fin j → ArtinGaloisNs1088 g}
    (h : ∀ i, τ i ∈ absDef_314 g) (i : Fin j) : ∃ Q : MvPolynomial (MatrixLinearNs1568 g M) ℂ, Q.IsHomogeneous k ∧
      ∀ x ∈ absDef_314 g, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x) Q = eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (matrixLinearDef_486 (Function.update τ i x))) P := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (τ l) (c ∘ Sum.map (idealIdealDef l) (idealIdealDef l))) *
    X (c ∘ Sum.map (idealIdealDef i) (idealIdealDef i))) P, by
      simpa only [one_mul] using hP.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x hx => ?_⟩
  rw [artin_galois_mem_of_mvpoly_poly_lem_72]
  congr 2
  funext c
  rw [((core_arithmetic_eq_lem_17920 g j).1 _ (matrix_eq_lem_724 h i hx)).2, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, map_mul,
    eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])

theorem both {V : Set (ArtinGaloisNs1088 g)} (hV : Sub M V) {P Q : MvPolynomial (MatrixLinearNs1568 g M) ℂ} {k l : ℕ} (hP : P.IsHomogeneous k)
    (hQ : Q.IsHomogeneous l) {a b : ArtinGaloisNs1088 g} (ha : a ∈ V) (hb : b ∈ V) (pa : eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M a) P ≠ 0)
    (artin_galois_exists_lem_488 : eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M b) Q ≠ 0) : ∃ x ∈ V, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x) P ≠ 0 ∧ eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x) Q ≠ 0 := by
  have cl : ∀ {P : MvPolynomial (MatrixLinearNs1568 g M) ℂ} {k : ℕ}, P.IsHomogeneous k →
      Closed2 (artinGaloisDef_872 M) {τ ∈ absDef_314 g | eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P = 0} := fun {P k} h =>
    ⟨{fun τ => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P}, Set.singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  by_contra hn
  rcases hV.2.2 _ _ (cl hP) (cl hQ) (fun x hx => by
    by_cases e : eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M x) P = 0
    · exact Or.inl ⟨computable_eq_lem_108 hV.1 hx, e⟩
    · exact Or.inr ⟨computable_eq_lem_108 hV.1 hx, by_contra fun e' => hn ⟨x, hx, e, e'⟩⟩) with h | h
  exacts [pa (h ha).2, artin_galois_exists_lem_488 (h hb).2]

def PolynomialRingsNs300 (V : Set (ArtinGaloisNs1088 g)) (P : MvPolynomial (MatrixLinearNs1568 (j * g) M) ℂ) : Prop :=
  ∃ τ : Fin j → ArtinGaloisNs1088 g, (∀ i, τ i ∈ V) ∧ eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (matrixLinearDef_486 τ)) P ≠ 0

theorem PolynomialRingsNs300.mul (core_arithmetic_eq_lem_17920 : MatrixLinearNs1632) {V : Set (ArtinGaloisNs1088 g)} (hV : Sub M V) {P Q : MvPolynomial (MatrixLinearNs1568 (j * g) M) ℂ} {k l : ℕ}
    (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) (p : PolynomialRingsNs300 V P) (q : PolynomialRingsNs300 V Q) : PolynomialRingsNs300 V (P * Q) := by
  have key : ∀ s : Finset (Fin j), ∃ a b : Fin j → ArtinGaloisNs1088 g, (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
      eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (matrixLinearDef_486 a)) P ≠ 0 ∧ eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (matrixLinearDef_486 b)) Q ≠ 0 ∧ ∀ i ∈ s, a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := q
      exact ⟨a, b, a1, mvpoly_poly_eq_lem_1986, a2, polynomial_rings_eq_lem_4406, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, b, a1, mvpoly_poly_eq_lem_1986, a2, polynomial_rings_eq_lem_4406, e⟩ := ih
      obtain ⟨P', p1, p2⟩ := diff_on_diff_eq_lem_22 core_arithmetic_eq_lem_17920 hP (fun i => computable_eq_lem_108 hV.1 (a1 i)) i
      obtain ⟨Q', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := diff_on_diff_eq_lem_22 core_arithmetic_eq_lem_17920 hQ (fun i => computable_eq_lem_108 hV.1 (mvpoly_poly_eq_lem_1986 i)) i
      obtain ⟨x, hx, x1, core_arithmetic_le_lem_5742⟩ := both hV p1 witt_subspace_eq_lem_336 (a1 i) (mvpoly_poly_eq_lem_1986 i)
        (by rwa [p2 _ (computable_eq_lem_108 hV.1 (a1 i)), Function.update_eq_self])
        (by rwa [core_arithmetic_exists_lem_182 _ (computable_eq_lem_108 hV.1 (mvpoly_poly_eq_lem_1986 i)), Function.update_eq_self])
      refine ⟨_, _, matrix_eq_lem_724 a1 i hx, matrix_eq_lem_724 mvpoly_poly_eq_lem_1986 i hx, p2 x (computable_eq_lem_108 hV.1 hx) ▸ x1, core_arithmetic_exists_lem_182 x (computable_eq_lem_108 hV.1 hx) ▸ core_arithmetic_le_lem_5742, fun l hl => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, b, a1, -, a2, polynomial_rings_eq_lem_4406, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact ⟨a, a1, by rw [map_mul]; exact mul_ne_zero a2 polynomial_rings_eq_lem_4406⟩

theorem core_arithmetic_eq_lem_19680 (core_arithmetic_eq_lem_17920 : MatrixLinearNs1632) {V : Set (ArtinGaloisNs1088 g)} (hV : Sub M V) (D : ℕ) (t : Finset (Set (ArtinGaloisNs1088 (j * g))))
    (h : ∀ W ∈ t, ∃ P, PolynomialRingsNs232 Set.univ D P ∧ PolynomialRingsNs300 V P ∧ ∀ T ∈ W, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M T) P = 0) :
    ∃ (Θ : MvPolynomial (MatrixLinearNs1568 (j * g) M) ℂ) (k : ℕ), k ≤ t.card * D ∧ Θ.IsHomogeneous k ∧ PolynomialRingsNs300 V Θ ∧
      ∀ W ∈ t, ∀ T ∈ W, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M T) Θ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨1, 0, Nat.zero_le _, isHomogeneous_one _ _, ⟨fun _ => x, fun _ => hx, by simp⟩, by simp⟩
  | insert W t hW ih =>
    obtain ⟨Θ, k, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := ih fun W' m => h W' (Finset.mem_insert_of_mem m)
    obtain ⟨P, ⟨⟨l, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩, -⟩, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h W (Finset.mem_insert_self _ _)
    refine ⟨Θ * P, k + l, by rw [Finset.card_insert_of_notMem hW, add_mul, one_mul]; omega, a2.mul polynomial_rings_eq_lem_4406,
      a3.mul core_arithmetic_eq_lem_17920 hV a2 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516, fun W' m T hT => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [polynomial_rings_exists_lem_690 T hT, mul_zero]
    · rw [polynomial_rings_le_lem_1128 W' m T hT, zero_mul]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_786 (core_arithmetic_eq_lem_17920 : MatrixLinearNs1632) {V : Set (ArtinGaloisNs1088 g)} (hV : Sub M V) {Θ : MvPolynomial (MatrixLinearNs1568 (j * g) M) ℂ} {k D : ℕ} (hk : k ≤ D)
    (hΘ : Θ.IsHomogeneous k) (nz : PolynomialRingsNs300 V Θ) (z : ∀ W : Fin j → Set (ArtinGaloisNs1088 g), (∀ i, Sub M (W i) ∧ W i ⊆ V ∧
      polynomial_rings_prop_lem_664 M (W i) < polynomial_rings_prop_lem_664 M V) → ∀ τ : Fin j → ArtinGaloisNs1088 g, (∀ i, τ i ∈ W i) → eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (matrixLinearDef_486 τ)) Θ = 0) : CoreArithmeticNs2354 M D V := by
  by_contra hn
  have key : ∀ s : Finset (Fin j), ∃ a : Fin j → ArtinGaloisNs1088 g, (∀ i, a i ∈ V) ∧ eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (matrixLinearDef_486 a)) Θ ≠ 0 ∧
      ∀ i ∈ s, ∃ W, (Sub M W ∧ W ⊆ V ∧ polynomial_rings_prop_lem_664 M W < polynomial_rings_prop_lem_664 M V) ∧ a i ∈ W := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := nz
      exact ⟨a, a1, a2, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := diff_on_diff_eq_lem_22 core_arithmetic_eq_lem_17920 hΘ (fun i => computable_eq_lem_108 hV.1 (a1 i)) i
      by_contra hc
      refine hn ⟨Q, ⟨⟨k, hk, witt_subspace_eq_lem_336⟩, fun _ => trivial⟩, ⟨a i, a1 i, by
        rwa [core_arithmetic_exists_lem_182 _ (computable_eq_lem_108 hV.1 (a1 i)), Function.update_eq_self]⟩, fun W abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 x hx => by_contra fun x0 =>
          hc ⟨_, matrix_eq_lem_724 a1 i (complexAnalyticDef_38 hx), core_arithmetic_exists_lem_182 x (computable_eq_lem_108 hV.1 (complexAnalyticDef_38 hx)) ▸ x0, fun l hl => ?_⟩⟩
      rw [Function.update_apply]
      split_ifs with h
      exacts [⟨W, ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩, hx⟩, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  choose W abelianHeightsDef_260 complexAnalyticDef_38 using fun i => e i (Finset.mem_univ i)
  exact a2 (z W abelianHeightsDef_260 a complexAnalyticDef_38)

theorem matrix_linear_exists_lem_1428 (f : SchemesCurvesNs450) (lv : ConvexMeasureSitesNs g M) {Z P : Set (ArtinGaloisNs1088 g)} {b : ℕ} (hb : ∀ W, Sub M W → W ⊆ Z → matrixLinearDef_510 M W ≤ b)
    (hP : Sub M P) (s : P ⊆ Z) : ∃ W, OptimalWithin M Z W ∧ P ⊆ W ∧ polynomial_rings_prop_lem_664 M W ≤ polynomial_rings_prop_lem_664 M P := by
  have n1 := (f.val_fld_2810 _ _ _ (f.val_fld_4112 _ _ _ _ _ (f.val_fld_3482 g M _ lv.1)).1).2.2.2.2
  have IsMvpolyPolyCardExistsPred10 : BddAbove {n | ∃ W, (Sub M W ∧ W ⊆ Z ∧ P ⊆ W ∧ polynomial_rings_prop_lem_664 M W ≤ polynomial_rings_prop_lem_664 M P) ∧ matrixLinearDef_510 M W = n} :=
    ⟨b, by rintro _ ⟨W, w, rfl⟩; exact hb W w.1 w.2.1⟩
  obtain ⟨W, w, e⟩ := Nat.sSup_mem (by exact ⟨_, P, ⟨hP, s, subset_rfl, le_rfl⟩, rfl⟩) IsMvpolyPolyCardExistsPred10
  refine ⟨W, ⟨w.1, w.2.1, fun W' a b c => lt_of_not_ge fun d => ?_⟩, w.2.2⟩
  have h1 : matrixLinearDef_510 M W < matrixLinearDef_510 M W' := (n1 W w.1).2 W' a b
  have h2 := le_csSup IsMvpolyPolyCardExistsPred10 ⟨W', ⟨a, c, w.2.2.1.trans b.1, d.trans w.2.2.2⟩, rfl⟩
  omega

theorem polynomial_rings_mem_lem_338 (f : SchemesCurvesNs450) (lv : ConvexMeasureSitesNs g M) {K : Subfield ℂ} (hK : IsAlgClosed K) {p : ArtinGaloisNs1088 g} (hp : p ∈ absDef_314 g) :
    Sub M (F.core_arithmetic_eq_lem_236 (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) K p) ∧ F.core_arithmetic_eq_lem_236 (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) K p ⊆ matrixLinearDef_428 M p ∧
      ∀ W, p ∈ W → W ⊆ F.core_arithmetic_eq_lem_236 (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) K p → polynomial_rings_prop_lem_664 M W = sd p - matrixLinearDef_510 M W := by
  have finrankDef_12 := f.val_fld_3482 g M _ lv.1
  have sp := f.val_fld_952 g M _ lv.1 lv.2
  obtain ⟨a, b⟩ := (f.val_fld_6206 _ _ _ _ _ _ _ _ _ finrankDef_12 sp).2.1 K hK p hp
  refine ⟨((f.val_fld_3504 _ _ _ _ _ finrankDef_12).2 (sp.sub _ sp.top).2 K hK p hp).1, a, fun W x y => ?_⟩
  rw [← ((f.val_fld_5342 g M _ lv.1).2.2 p hp).2.1]
  exact b W x y

theorem polynomial_rings_le_lem_1256 (f : SchemesCurvesNs450) (lv : ConvexMeasureSitesNs g M) {W : Set (ArtinGaloisNs1088 g)} (hW : Sub M W) {p : ArtinGaloisNs1088 g} (hp : p ∈ W) :
    (sd p : ℤ) - matrixLinearDef_510 M W ≤ polynomial_rings_prop_lem_664 M W := by
  have finrankDef_12 := f.val_fld_3482 g M _ lv.1
  obtain ⟨a, b, -⟩ := (f.val_fld_5342 g M _ lv.1).2.2 p (computable_eq_lem_108 hW.1 hp)
  obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ := Nat.sInf_mem (s := {n | ∃ S, WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M) S ∧ W ⊆ S ∧ dim (artinGaloisDef_872 M) S = n})
    ⟨_, _, (f.val_fld_952 g M _ lv.1 lv.2).top, computable_eq_lem_108 hW.1, rfl⟩
  have : matrixLinearDef_510 M (matrixLinearDef_428 M p) ≤ matrixLinearDef_510 M S := (f.val_fld_2810 _ _ _ (f.val_fld_4112 _ _ _ _ _ finrankDef_12).1).2.2.2.1 _ _ (a.2 ⟨s1, s2 hp⟩)
  rw [polynomial_rings_prop_lem_664, defect, ← witt_subspace_eq_lem_2272, ← b]
  exact sub_le_sub_right (Nat.cast_le.2 this) _

theorem artinGaloisDef_450 (f : SchemesCurvesNs450) (alg : IsMatrixLinearEqZeroPred42) (lv : ConvexMeasureSitesNs g M) {V : Set (ArtinGaloisNs1088 g)} {𝔩 : Lie g} {τ₀ q : ArtinGaloisNs1088 g} (n : ArtinGaloisNs1668 𝔩 τ₀)
    (hV : V ⊆ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ₀)) (hq : q ∈ submoduleAbsDef 𝔩 τ₀) :
    polynomial_rings_prop_lem_664 M V + matrixLinearDef_510 M V + Module.finrank ℂ ↥(slice 𝔩 q ⊓ slice (submoduleDef_14 q) q) ≤ sd q + finrankDef_12 𝔩 τ₀ := by
  obtain ⟨a1, a2, a3⟩ := (f.val_fld_1554 g 𝔩 τ₀ n).2.1 q hq
  obtain ⟨𝔥, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, polynomial_rings_eq_lem_3516⟩ := (f.val_fld_6634 g q).2.2.1 𝔩 a1
  obtain ⟨c1, c2, -⟩ := (f.val_fld_6634 g q).2.1 𝔥 mvpoly_poly_eq_lem_1986
  rw [a2, c2] at polynomial_rings_eq_lem_4406
  have := Nat.sInf_le (s := {n | ∃ S, WittSubspaceNs904 (artin_galois_exists_of_submodule_lem g M) S ∧ V ⊆ S ∧ dim (artinGaloisDef_872 M) S = n})
    ⟨_, ((f.val_fld_5342 g M _ lv.1).1 _).2 ⟨𝔥, q, mvpoly_poly_eq_lem_1986, rfl⟩, fun x hx =>
      let ⟨γ, u, y, v, w⟩ := hV hx; ⟨γ, u, y, polynomial_rings_eq_lem_4406 v, w⟩, ((alg g M _ lv.1).1 𝔥 q c1).2⟩
  rw [polynomial_rings_prop_lem_664, defect, sub_add_cancel]
  omega

theorem polynomial_rings_exists_lem_382 (f : SchemesCurvesNs450) (alg : IsMatrixLinearEqZeroPred42) : IsMatrixLinearEqPred1506 := by
  intro core_arithmetic_eq_lem_17920 up low gen cut g j M μ δ ω R V lv matrixLinearDef_832 hR hM hω hj hV abs_sum_le_of_matrix_det_lem deg
  classical
  obtain ⟨K, K1, K2⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K := by
    haveI := CoreArithmeticNs1604.card_eq_lem_462 ∅
    exact ⟨_, CoreArithmeticNs1604.core_arithmetic_prop_lem_3812 (Subfield.closure ((∅ : Finset ℂ) : Set ℂ)),
      CoreArithmeticNs1604.core_arithmetic_prop_lem_2574 _⟩
  have sV := computable_eq_lem_108 hV.1
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ : ∃ Z, Z = {T ∈ absDef_314 (j * g) | ∀ P ∈ {P : MvPolynomial (MatrixLinearNs1568 (j * g) M) ℂ | PolynomialRingsNs232 ComplexAnalyticNs62 δ P ∧
    ∀ T ∈ matrixLinearDef_486 '' {τ : Fin j → ArtinGaloisNs1088 g | ∀ i, τ i ∈ V}, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M T) P = 0}, eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M T) P = 0} := ⟨_, rfl⟩
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := abs_sum_le_of_matrix_det_lem Z ⟨_, fun P h => h.1, IsConvexMeasureExistsPred82⟩
  have derivDef_74 : ∀ W, Sub M W → W ⊆ Z → matrixLinearDef_510 M W ≤ μ + j * matrixLinearDef_510 M V := fun W a b => abs_le_lem_20 f matrixLinearDef_832 a (K := ComplexAnalyticNs62) (ω := δ) fun c => by
    obtain ⟨e, P, e1, P0, ⟨⟨n, n1, polynomial_rings_not_lem_24⟩, cf⟩, z⟩ := deg c
    refine ⟨e, P, e1, P0, ⟨⟨n, n1, polynomial_rings_not_lem_24⟩, cf⟩, fun T hT => ?_⟩
    rw [← eval_rename]
    exact (IsConvexMeasureExistsPred82.subset (b hT)).2 _ ⟨⟨⟨n, n1.trans (Nat.cast_le.1 e1), polynomial_rings_not_lem_24.rename_isHomogeneous⟩, coeff_mem_of_mvpoly_poly_lem_56 c cf⟩,
      fun T' h => by rw [eval_rename]; exact z T' h⟩
  obtain ⟨x, hx⟩ := hV.2.1
  have ex : ∃ k, ∃ 𝔩 τ, ArtinGaloisNs1668 𝔩 τ ∧ V ⊆ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ) ∧ finrankDef_12 𝔩 τ = k := by
    obtain ⟨-, -, 𝔰, a, b, -⟩ := (f.val_fld_6634 g x).2.2.2 (sV hx)
    obtain ⟨c1, c2, -⟩ := (f.val_fld_6634 g x).2.1 𝔰 a
    exact ⟨_, 𝔰, x, c1, fun y hy => ⟨1, one_mem _, y, c2 ▸ b ▸ sV hy, (polynomial_rings_mem_lem_82 f.val_fld_4024 y).symm⟩, rfl⟩
  obtain ⟨𝔩, τ₀, n, hl, mvpolyPolyDef_862⟩ := Nat.find_spec ex
  obtain ⟨p₀, g1, g2, -⟩ := gen g j M (fun _ => V) K lv matrixLinearDef_832 K1 K2 fun _ => hV
  have lo := low g j M V p₀ _ lv hV (fun i => (g1 i).1) (fun h_step_hyp_27536 τ a b => Nat.find_min' ex ⟨h_step_hyp_27536, τ, a, b, rfl⟩)
    fun τ h => (polynomial_rings_mem_lem_338 f matrixLinearDef_832 K2 ((core_arithmetic_eq_lem_17920 g j).1 p₀ fun i => sV (g1 i).1).1).2.1 (g2 τ h)
  rw [← mvpolyPolyDef_862] at lo
  obtain ⟨Θ, k, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := core_arithmetic_eq_lem_19680 core_arithmetic_eq_lem_17920 hV (E 1 R) (matrix_linear_le_lem_2040.toFinset.filter fun W => matrixLinearDef_486 p₀ ∉ W) fun W m => by
    obtain ⟨m1, log_sum_prod_exists_lem⟩ := Finset.mem_filter.1 m
    have abelian_heights_eq_lem_2914 := matrix_linear_le_lem_2040.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := cut _ M ω R W matrixLinearDef_832 hR hM hω abelian_heights_eq_lem_2914.1 (core_arithmetic_le_lem_1400 W abelian_heights_eq_lem_2914)
    by_contra hc
    refine log_sum_prod_exists_lem (c2.superset ⟨((core_arithmetic_eq_lem_17920 g j).1 p₀ fun i => sV (g1 i).1).1, fun P hP => by_contra fun P0 =>
      hc ⟨P, c1 P hP, ⟨p₀, fun i => (g1 i).1, P0⟩, fun T hT => (c2.subset hT).2 P hP⟩⟩)
  refine polynomial_rings_prop_of_mvpoly_poly_lem_786 core_arithmetic_eq_lem_17920 hV (t1.trans ?_) t2 matrix_linear_le_lem_2088 fun W hW τ hτ => ?_
  · have : (matrix_linear_le_lem_2040.toFinset.filter fun W => matrixLinearDef_486 p₀ ∉ W).card ≤ R :=
      (Finset.card_filter_le _ _).trans ((Set.ncard_eq_toFinset_card _ matrix_linear_le_lem_2040 ▸ polynomial_rings_le_lem_1078).trans hω)
    exact matrix_linear_eq_lem_192 (k := 1) hR ((Le.mul (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 1 this)) (Le.coreArithmeticDef_56 le_rfl) : Le 1 _ _).mono)
  obtain ⟨p, h1, h2, h3⟩ := gen g j M W K lv matrixLinearDef_832 K1 K2 fun i => (hW i).1
  have polynomial_rings_eq_lem_934 := fun i => (hW i).2.1 (h1 i).1
  have bp := ((core_arithmetic_eq_lem_17920 g j).1 p fun i => sV (polynomial_rings_eq_lem_934 i)).1
  obtain ⟨d1, -, d2⟩ := polynomial_rings_mem_lem_338 f matrixLinearDef_832 K2 bp
  obtain ⟨W', abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := matrix_linear_exists_lem_1428 f matrixLinearDef_832 derivDef_74 d1 fun T hT => IsConvexMeasureExistsPred82.superset ⟨hT.1, fun P ⟨⟨⟨n, _, polynomial_rings_not_lem_24⟩, cf⟩, z⟩ =>
    hT.2 _ ⟨n, P, polynomial_rings_not_lem_24, fun m => let ⟨q, e⟩ := cf m; e ▸ SubfieldClass.ratCast_mem K q, rfl⟩ (z _ ⟨p, polynomial_rings_eq_lem_934, rfl⟩)⟩
  refine matrix_linear_lt_lem_352 W' (Finset.mem_filter.2 ⟨matrix_linear_le_lem_2040.mem_toFinset.2 abelianHeightsDef_260, fun m => ?_⟩) _ (complexAnalyticDef_38 (h2 τ hτ))
  choose γ _ q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun i => hl (polynomial_rings_eq_lem_934 i)
  obtain ⟨γ', hγ⟩ := (core_arithmetic_eq_lem_17920 g j).2.2 γ
  have e1 : sd (matrixLinearDef_486 p) = sd (matrixLinearDef_486 q) := by
    rw [funext core_arithmetic_exists_lem_182, ← hγ q fun i => (witt_subspace_eq_lem_336 i).1]
    exact polynomial_rings_eq_lem_3068 f.val_fld_4024 f.val_fld_6048 γ' ((core_arithmetic_eq_lem_17920 g j).1 q fun i => (witt_subspace_eq_lem_336 i).1).1
  have u := up g j 𝔩 τ₀ q n witt_subspace_eq_lem_336
  have s1 : ∑ i, (Module.finrank ℂ ↥(slice 𝔩 (q i) ⊓ slice (submoduleDef_14 (q i)) (q i)) + (matrixLinearDef_510 M V + 1)) ≤
      ∑ i, (matrixLinearDef_510 M (W i) + finrankDef_12 𝔩 τ₀) := Finset.sum_le_sum fun i _ => by
    have a := artinGaloisDef_450 f alg lv n hl (witt_subspace_eq_lem_336 i)
    have b := (polynomial_rings_mem_lem_338 f lv K2 (sV (polynomial_rings_eq_lem_934 i))).2.2 _ (h1 i).1 (h1 i).2
    have c := (hW i).2.2
    have d : sd (p i) = sd (q i) := by rw [core_arithmetic_exists_lem_182 i]; exact polynomial_rings_eq_lem_3068 f.val_fld_4024 f.val_fld_6048 _ (witt_subspace_eq_lem_336 i).1
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at s1
  have a := polynomial_rings_le_lem_1256 f matrixLinearDef_832 abelianHeightsDef_260.1 m
  have b := derivDef_74 W' abelianHeightsDef_260.1 abelianHeightsDef_260.2.1
  have c := d2 _ (by exact ⟨bp, fun _ _ h => h⟩) subset_rfl
  omega

end CoreArithmeticNs1418.U.PolynomialRingsNs954
