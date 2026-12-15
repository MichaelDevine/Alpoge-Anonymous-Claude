import Proofs.PolynomialRings.UMatrixLinear486
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearMemPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1604CardEq462
import Proofs.CoreArithmetic.CoreArithmeticNs1418InjCardAbs

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.U.ArtinGaloisNs1764
open PureShimura MvPolynomial
open CoreArithmeticNs1418 (PolynomialRingsNs232 Le SchemesCurvesNs450)
open MatrixLinearNs2372.F (polynomial_rings_iff_lem_218 IsMvpolyPolyCoeffExistsPred32 core_arithmetic_eq_lem_236)
variable {Y Y' κ : Type} {j : ℕ}

section
variable {𝒳 V : Set Y} {θ : Y → κ → ℂ} {𝓕 : Set (Y → ℂ)}
theorem computable_eq_lem_108 (h : MatrixLinearNs2372.F.Closed2 𝒳 𝓕 V) : V ⊆ 𝒳 := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1
theorem matrix_eq_lem_724 {τ : Fin j → Y} (h : ∀ i, τ i ∈ V) (i : Fin j) {x : Y} (hx : x ∈ V) (l : Fin j) : Function.update τ i x l ∈ V := by
  rw [Function.update_apply]
  split_ifs
  exacts [hx, h l]
variable (θ)
def tensorPower (τ : Fin j → Y) (c : Fin j → κ) : ℂ := ∏ i, θ (τ i) (c i)
def PolynomialRingsNs300 (V : Set Y) (P : MvPolynomial (Fin j → κ) ℂ) : Prop := ∃ τ : Fin j → Y, (∀ i, τ i ∈ V) ∧ eval (tensorPower θ τ) P ≠ 0
theorem diff_on_diff_eq_lem_22 {P : MvPolynomial (Fin j → κ) ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (τ : Fin j → Y) (i : Fin j) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ ∀ x, eval (θ x) Q = eval (tensorPower θ (Function.update τ i x)) P := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, θ (τ l) (c l)) * X (c i)) P, by
    simpa only [one_mul] using hP.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x => ?_⟩
  refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (funext fun c => ?_))
  change eval (θ x) _ = _
  rw [tensorPower, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, map_mul, eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
variable {θ}
theorem polynomial_rings_prop_of_mvpoly_poly_lem_786 {Θ : MvPolynomial (Fin j → κ) ℂ} {k : ℕ} (hΘ : Θ.IsHomogeneous k) (nz : PolynomialRingsNs300 θ V Θ) {S : Set Y} (s : S ⊆ V)
    (z : ∀ τ : Fin j → Y, (∀ i, τ i ∈ S) → eval (tensorPower θ τ) Θ = 0) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ (∃ y ∈ V, eval (θ y) Q ≠ 0) ∧ ∀ y ∈ S, eval (θ y) Q = 0 := by
  by_contra hn
  have key : ∀ t : Finset (Fin j), ∃ a : Fin j → Y, (∀ i, a i ∈ V) ∧ eval (tensorPower θ a) Θ ≠ 0 ∧ ∀ i ∈ t, a i ∈ S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact nz.imp fun a h => ⟨h.1, h.2, by simp⟩
    | insert i t _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := diff_on_diff_eq_lem_22 θ hΘ a i
      by_contra hc
      refine hn ⟨Q, witt_subspace_eq_lem_336, ⟨a i, a1 i, by rwa [core_arithmetic_exists_lem_182, Function.update_eq_self]⟩, fun x hx => by_contra fun x0 =>
        hc ⟨_, matrix_eq_lem_724 a1 i (s hx), core_arithmetic_exists_lem_182 x ▸ x0, fun l hl => ?_⟩⟩
      rw [Function.update_apply]
      split_ifs with h
      exacts [hx, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  exact a2 (z a fun i => e i (Finset.mem_univ i))
theorem matrix_linear_exists_lem_1428 (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (no : MatrixLinearNs2372.F.ArtinGaloisStruct628 𝒳 𝓕) (PolynomialRingsNs272 : Set Y → Prop) {W₀ : Set Y} (h : MatrixLinearNs2372.F.Subvariety 𝒳 𝓕 W₀) (s : W₀ ⊆ V) :
    ∃ W, W₀ ⊆ W ∧ MatrixLinearNs2372.F.Optimal 𝒳 𝓕 PolynomialRingsNs272 V W ∧ MatrixLinearNs2372.F.defect 𝒳 𝓕 PolynomialRingsNs272 W ≤ MatrixLinearNs2372.F.defect 𝒳 𝓕 PolynomialRingsNs272 W₀ := by
  have IsMvpolyPolyCardExistsPred10 : BddAbove (MatrixLinearNs2372.F.dim 𝒳 𝓕 '' {W | MatrixLinearNs2372.F.Subvariety 𝒳 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ MatrixLinearNs2372.F.defect 𝒳 𝓕 PolynomialRingsNs272 W ≤ MatrixLinearNs2372.F.defect 𝒳 𝓕 PolynomialRingsNs272 W₀}) :=
    ⟨MatrixLinearNs2372.F.dim 𝒳 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 Y 𝒳 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) IsMvpolyPolyCardExistsPred10
  refine ⟨W, complexAnalyticDef_38, ⟨abelianHeightsDef_260, complexAnalyticDef_128, fun W' u v w => lt_of_le_of_lt complexAnalyticDef_66 (not_le.1 fun z => ?_)⟩, complexAnalyticDef_66⟩
  exact absurd (((n1 Y 𝒳 𝓕 no).2.2.2.2 W abelianHeightsDef_260).2 W' u v) (not_lt.2 ((le_csSup IsMvpolyPolyCardExistsPred10 ⟨W', ⟨u, complexAnalyticDef_38.trans v.le, w, z⟩, rfl⟩).trans e.ge))
variable (hV : MatrixLinearNs2372.F.Subvariety 𝒳 (polynomial_rings_iff_lem_218 θ) V)
include hV
theorem both {P Q : MvPolynomial κ ℂ} {k l : ℕ} (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) {a b : Y} (ha : a ∈ V) (hb : b ∈ V)
    (pa : eval (θ a) P ≠ 0) (artin_galois_exists_lem_488 : eval (θ b) Q ≠ 0) : ∃ x ∈ V, eval (θ x) P ≠ 0 ∧ eval (θ x) Q ≠ 0 := by
  have cl : ∀ {P : MvPolynomial κ ℂ} {k : ℕ}, P.IsHomogeneous k → MatrixLinearNs2372.F.Closed2 𝒳 (polynomial_rings_iff_lem_218 θ) {τ ∈ 𝒳 | eval (θ τ) P = 0} := fun {P k} h =>
    ⟨{fun τ => eval (θ τ) P}, Set.singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  by_contra hn
  rcases hV.2.2 _ _ (cl hP) (cl hQ) (fun x hx => by
    by_cases e : eval (θ x) P = 0
    · exact Or.inl ⟨computable_eq_lem_108 hV.1 hx, e⟩
    · exact Or.inr ⟨computable_eq_lem_108 hV.1 hx, by_contra fun e' => hn ⟨x, hx, e, e'⟩⟩) with h | h
  exacts [pa (h ha).2, artin_galois_exists_lem_488 (h hb).2]
theorem artin_galois_prop_of_mvpoly_poly_lem_296 {P Q : MvPolynomial (Fin j → κ) ℂ} {k l : ℕ} (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) (p : PolynomialRingsNs300 θ V P)
    (q : PolynomialRingsNs300 θ V Q) : PolynomialRingsNs300 θ V (P * Q) := by
  have key : ∀ s : Finset (Fin j), ∃ a b : Fin j → Y, (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
      eval (tensorPower θ a) P ≠ 0 ∧ eval (tensorPower θ b) Q ≠ 0 ∧ ∀ i ∈ s, a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := q
      exact ⟨a, b, a1, mvpoly_poly_eq_lem_1986, a2, polynomial_rings_eq_lem_4406, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, b, a1, mvpoly_poly_eq_lem_1986, a2, polynomial_rings_eq_lem_4406, e⟩ := ih
      obtain ⟨P', p1, p2⟩ := diff_on_diff_eq_lem_22 θ hP a i
      obtain ⟨Q', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := diff_on_diff_eq_lem_22 θ hQ b i
      obtain ⟨x, hx, x1, core_arithmetic_le_lem_5742⟩ := both hV p1 witt_subspace_eq_lem_336 (a1 i) (mvpoly_poly_eq_lem_1986 i) (by rwa [p2, Function.update_eq_self]) (by rwa [core_arithmetic_exists_lem_182, Function.update_eq_self])
      refine ⟨_, _, matrix_eq_lem_724 a1 i hx, matrix_eq_lem_724 mvpoly_poly_eq_lem_1986 i hx, p2 x ▸ x1, core_arithmetic_exists_lem_182 x ▸ core_arithmetic_le_lem_5742, fun l hl => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, b, a1, -, a2, polynomial_rings_eq_lem_4406, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact ⟨a, a1, by rw [map_mul]; exact mul_ne_zero a2 polynomial_rings_eq_lem_4406⟩
theorem core_arithmetic_eq_lem_19680 (η : Y' → (Fin j → κ) → ℂ) (d : ℕ) (t : Finset (Set Y'))
    (h : ∀ W ∈ t, ∃ P, PolynomialRingsNs232 Set.univ d P ∧ PolynomialRingsNs300 θ V P ∧ ∀ T ∈ W, eval (η T) P = 0) : ∃ (Θ : MvPolynomial (Fin j → κ) ℂ) (k : ℕ),
      k ≤ t.card * d ∧ Θ.IsHomogeneous k ∧ PolynomialRingsNs300 θ V Θ ∧ ∀ W ∈ t, ∀ T ∈ W, eval (η T) Θ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨1, 0, Nat.zero_le _, isHomogeneous_one _ _, ⟨fun _ => x, fun _ => hx, by simp⟩, by simp⟩
  | insert W t hW ih =>
    obtain ⟨Θ, k, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := ih fun W' m => h W' (Finset.mem_insert_of_mem m)
    obtain ⟨P, ⟨⟨l, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩, -⟩, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h W (Finset.mem_insert_self _ _)
    refine ⟨Θ * P, k + l, by rw [Finset.card_insert_of_notMem hW, add_mul, one_mul]; omega, a2.mul polynomial_rings_eq_lem_4406,
      artin_galois_prop_of_mvpoly_poly_lem_296 hV a2 polynomial_rings_eq_lem_4406 a3 polynomial_rings_eq_lem_3516, fun W' m T hT => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [polynomial_rings_exists_lem_690 T hT, mul_zero]
    · rw [polynomial_rings_le_lem_1128 W' m T hT, zero_mul]
end

theorem abs_le_lem_1170 (k x : ℕ) : CoreArithmeticNs1418.absDef_436 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, CoreArithmeticNs1418.artin_galois_eq_lem_8892, pow_add]
    have h1 : 2 ^ CoreArithmeticNs1418.absDef_436 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ CoreArithmeticNs1418.absDef_436 k x = z at h1 ⊢
    omega
theorem matrix_linear_le_lem_576 {k R a : ℕ} (B : ContainsSpecialLinear R) (h : Le k R a) (u : k ≤ R) : a ≤ A 1 R :=
  ((h B).trans (abs_le_lem_1170 k R)).trans (((ack_mono_right 4 (((show R + k ≤ 2 * R + 3 by omega).trans (ack_two R).ge).trans
    (ack_mono_left R (show 2 ≤ 4 + 1 by norm_num)))).trans (ack_succ_succ 4 R).ge).trans (ack_succ_right_le_ack_succ_left (4 + 1) R))

structure IsMultiplicativeSpectrumPoint (D : PolynomialRingsNs280) (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) : Prop where
  mono : ∀ W W', W ⊆ W' → matrixLinearDef_510 D θ W ≤ matrixLinearDef_510 D θ W'
  al : ∀ U y, D.ArtinGaloisNs1668 U y → MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y)) ∧ matrixLinearDef_510 D θ (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y)) = D.finrankDef_12 U y
  sp : ∀ S, D.PolynomialRingsNs272 S ↔ ∃ U y, D.ConvexMeasureNs1540 U y ∧ S = abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y)
  le : ∀ p ∈ D.X, IsLeast {S | D.PolynomialRingsNs272 S ∧ p ∈ S} (D.matrixLinearDef_428 p)
variable {D : PolynomialRingsNs280} {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {p q : IsPolynomialRingsEqPred490 D.n ℝ} {W : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {U : MatrixLinearNs1520 D.n}
theorem coprime_exists_of_ideal_lem (f : SchemesCurvesNs450) (bs : IsConvexMeasureEqPred2) (polynomial_rings_eq_lem_776 : MvpolyPolyCoeffStruct26) (alg : PureShimura.ArtinGaloisStruct436) (t0 : PureShimura.F.IsAbsIffPred14) [Fintype κ] {𝒯} (mvpolyPolyDef_182 : MatrixLinearNs2372.F.ArtinGaloisNs80 D.X θ 𝒯)
    (h : ∀ W, MatrixLinearNs806.ConvexMeasureGenNs D 3 W ↔ MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) W) : IsMultiplicativeSpectrumPoint D θ := by
  obtain ⟨r, θ', h_step_hyp_59978, b⟩ := bs D 3 three_pos dvd_rfl
  have e : MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) = MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ') := funext fun W =>
    propext ((h W).symm.trans (polynomial_rings_eq_lem_776 D 3 _ θ' h_step_hyp_59978 three_pos dvd_rfl b W).symm)
  have d : ∀ W, MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) W = MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ') W := fun W => by simp only [MatrixLinearNs2372.F.dim, MatrixLinearNs2372.F.chains_2, MatrixLinearNs2372.F.Subvariety, e]
  obtain ⟨t1, t2⟩ := t0 D 3 _ θ' h_step_hyp_59978 three_pos dvd_rfl b rfl
  exact ⟨(f.val_fld_2810 _ _ _ (f.val_fld_4112 _ _ _ _ _ mvpolyPolyDef_182).1).2.2.2.1, fun U y n => let ⟨u, v⟩ := alg D 3 _ θ' h_step_hyp_59978 three_pos dvd_rfl b U y n
    ⟨(congrFun e _).mpr u.1, (d _).trans v⟩, t1, fun p m => (t2 p m).1⟩
theorem top (h : p ∈ D.X) : D.ConvexMeasureNs1540 ⊤ p ∧ D.X ⊆ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef ⊤ p) :=
  ⟨⟨h, fun _ _ _ _ => trivial, L.matrix_linear_mem_lem_2534⟩, fun _ m => WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _ ⟨m, L.matrix_linear_mem_lem_2534⟩⟩
variable (s : IsMultiplicativeSpectrumPoint D θ)
include s
theorem IsMultiplicativeSpectrumPoint.complexAnalyticDef_4 (h : p ∈ D.X) : matrixLinearDef_510 D θ (D.matrixLinearDef_428 p) = D.sd p := (s.al _ p (L.abelian_heights_eq_lem_404 (L.matrix_linear_eq_lem_13516 h))).2
theorem IsMultiplicativeSpectrumPoint.low (h : p ∈ W) (w : W ⊆ D.X) : (D.sd p : ℤ) - matrixLinearDef_510 D θ W ≤ polynomial_rings_prop_lem_664 D θ W := by
  obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ := Nat.sInf_mem (s := {n | ∃ S, D.PolynomialRingsNs272 S ∧ W ⊆ S ∧ MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) S = n})
    ⟨_, _, (s.sp _).2 ⟨_, _, (top (w h)).1, rfl⟩, w.trans (top (w h)).2, rfl⟩
  exact sub_le_sub_right (Nat.cast_le.2 (((s.complexAnalyticDef_4 (w h)).ge.trans (s.mono _ _ ((s.le p (w h)).2 ⟨s1, s2 h⟩))).trans witt_subspace_eq_lem_2272.le)) _
theorem IsMultiplicativeSpectrumPoint.up (a : D.ConvexMeasureNs1540 U p) (w : W ⊆ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U p)) : polynomial_rings_prop_lem_664 D θ W ≤ D.finrankDef_12 U p - matrixLinearDef_510 D θ W :=
  sub_le_sub_right (Nat.cast_le.2 (Nat.sInf_le (s := {n | ∃ S, D.PolynomialRingsNs272 S ∧ W ⊆ S ∧ MatrixLinearNs2372.F.dim D.X (polynomial_rings_iff_lem_218 θ) S = n})
    ⟨_, (s.sp _).2 ⟨_, _, a, rfl⟩, w, (s.al _ _ (L.abelian_heights_eq_lem_404 a)).2⟩)) _
theorem IsMultiplicativeSpectrumPoint.matrix_linear_le_lem_1994 (h : p ∈ D.X) (h' : q ∈ D.X) (o : p ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) {q}) : D.sd p ≤ D.sd q :=
  let ⟨γ, u, _, v, w⟩ := o
  ((s.complexAnalyticDef_4 h).ge.trans (s.mono _ _ ((s.le p h).2 ⟨(s.le q h').1.1, γ, u, q, WittSubspaceNs26.matrix_linear_mem_lem_1500 h', w.trans (congrArg _ v)⟩))).trans (s.complexAnalyticDef_4 h').le
theorem IsMultiplicativeSpectrumPoint.polynomialRingsDef_528 [Fintype κ] (linear_recurrence_eq_lem_320 : MatrixLinearNs2372.F.PolynomialRingsNs1298) (c : MatrixLinearNs2372.F.Closed2 D.X (polynomial_rings_iff_lem_218 θ) W) : ∃ t : Set ℂ, t.Countable ∧ ∀ K : Subfield ℂ, t ⊆ K →
    ∀ S ∈ insert W {S | D.PolynomialRingsNs272 S}, ∀ p ∈ S, core_arithmetic_eq_lem_236 D.X θ K p ⊆ S := by
  have : Countable (MatrixLinearNs1520 D.n) := Function.Surjective.countable (f := fun t : Finset (IsPolynomialRingsEqPred490 D.n ℚ) => Submodule.span ℚ (t : Set (IsPolynomialRingsEqPred490 D.n ℚ)))
    fun U => IsNoetherian.noetherian U
  choose! t ht using fun S (m : S ∈ insert W {S | D.PolynomialRingsNs272 S}) => (((linear_recurrence_eq_lem_320 _ κ D.X θ).1 S) (m.elim (fun e => e ▸ c) fun m =>
    let ⟨_, _, a, e⟩ := (s.sp S).1 m; e ▸ (s.al _ _ (L.abelian_heights_eq_lem_404 a)).1)).1
  refine ⟨⋃ S ∈ insert W {S | D.PolynomialRingsNs272 S}, ↑(t S), Set.Countable.biUnion (Set.Countable.insert _ (Set.Countable.mono (s₁ := {S | D.PolynomialRingsNs272 S})
    (fun S m => m.imp fun _ e => e.2.2.symm) (Set.countable_range fun U => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (IsAbsExistsPred6 D.L D.y₀ U)))) fun S _ => (t S).countable_toSet,
    fun K h S m p u x w => ?_⟩
  obtain ⟨T, t1, t2⟩ := ht S m
  refine t2.ge ⟨w.1, fun f v => w.2 f ?_ ((t2.le u).2 f v)⟩
  obtain ⟨k, P, a, b, e⟩ := t1 v
  exact ⟨k, P, a, fun n => Subfield.closure_le.2 ((Set.subset_biUnion_of_mem (u := fun S => (t S : Set ℂ)) m).trans h) (b n), e⟩
omit s

theorem polynomial_rings_exists_lem_382 (f : SchemesCurvesNs450) (bs : IsConvexMeasureEqPred2) (polynomial_rings_eq_lem_776 : MvpolyPolyCoeffStruct26) (alg : PureShimura.ArtinGaloisStruct436) (t0 : PureShimura.F.IsAbsIffPred14) (val_fld_3436 : PureShimura.F.MatrixLinearNs2856) (val_fld_5530 : PureShimura.F.ArtinGaloisNs2432) (matrix_linear_iff_lem_1214 : IsPolynomialRingsIffPred18) (up : TensorLiouvilleNs96)
    (low : IsMatrixLinearLePred112) (gen : PolynomialRingsNs1888) : PolynomialRingsNs954 := fun D E j e C combinatorics_graph_eq_lem_5482 μ R V Z hR hM hj hV IsConvexMeasureExistsPred82 h_eq_hyp_8082 derivDef_74 ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ => by
  classical
  obtain ⟨⟨𝒯, mvpolyPolyDef_182⟩, dq, cl, IsNormAbsLtPred⟩ := matrix_linear_iff_lem_1214 D E j e C combinatorics_graph_eq_lem_5482
  have b := (C.base 3 three_pos dvd_rfl).1
  have h_step_hyp_36044 := coprime_exists_of_ideal_lem f bs polynomial_rings_eq_lem_776 alg t0 b.model fun W => (polynomial_rings_eq_lem_776 D 3 _ _ _ three_pos dvd_rfl b W).symm
  have artinGaloisDef_678 := coprime_exists_of_ideal_lem f bs polynomial_rings_eq_lem_776 alg t0 mvpolyPolyDef_182 cl
  replace up := up D E j e C combinatorics_graph_eq_lem_5482
  replace low := low D E j e C combinatorics_graph_eq_lem_5482
  replace gen := gen D E j e C combinatorics_graph_eq_lem_5482
  have e0 : ∀ p, sumDef_8 e (C.θ 3) (matrixLinearDef_486 e p) = tensorPower (C.θ 3) p := fun p => funext fun c => by simp only [sumDef_8, matrixLinearDef_486, tensorPower, Equiv.symm_apply_apply]
  have c0 : Fintype.card (Fin j → Fin (C.r 3)) ≤ R := by simpa using hM
  have mvpoly_poly_eq_lem_126 := fun p => (combinatorics_graph_eq_lem_5482.2.1 p).2
  beta_reduce at gen
  generalize sumDef_8 e (C.θ 3) = η at *
  obtain ⟨t, t1, t2⟩ := artinGaloisDef_678.polynomialRingsDef_528 f.val_fld_1230 IsConvexMeasureExistsPred82
  obtain ⟨K, K1, K2, PolynomialRingsNs1298⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ t ⊆ K := by
    have : Countable (Subfield.closure t) := Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le t1.le_aleph0 le_rfl))
    exact ⟨_, CoreArithmeticNs1418.CoreArithmeticNs1604.core_arithmetic_prop_lem_3812 (Subfield.closure t), CoreArithmeticNs1418.CoreArithmeticNs1604.core_arithmetic_prop_lem_2574 _, fun x m =>
      IntermediateField.algebraMap_mem _ (⟨x, Subfield.subset_closure m⟩ : Subfield.closure t)⟩
  have abelianHeightsDef_64 := fun p m => t2 K PolynomialRingsNs1298 _ (Or.inr (artinGaloisDef_678.le p m).1.1) p (artinGaloisDef_678.le p m).1.2
  have sV := computable_eq_lem_108 hV.1
  obtain ⟨x, hx⟩ := hV.2.1
  have ex : ∃ k, ∃ U y, D.ArtinGaloisNs1668 U y ∧ V ⊆ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 3) (D.submoduleAbsDef U y) ∧ D.finrankDef_12 U y = k :=
    ⟨_, ⊤, x, L.abelian_heights_eq_lem_404 (top (sV hx)).1, sV.trans (top (sV hx)).2, rfl⟩
  obtain ⟨U, y₀, n, hl, mvpolyPolyDef_862⟩ := Nat.find_spec ex
  obtain ⟨p₀, g1, g2, -⟩ := gen (fun _ => V) K K1 K2 fun _ => hV
  have lo := low V p₀ _ hV (fun i => (g1 i).1) (fun U' y a b => Nat.find_min' ex ⟨U', y, a, b, rfl⟩)
    fun τ h => abelianHeightsDef_64 _ (mvpoly_poly_eq_lem_126 p₀ fun i => sV (g1 i).1) (g2 τ h)
  rw [← mvpolyPolyDef_862] at lo
  obtain ⟨Θ, k, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := core_arithmetic_eq_lem_19680 hV η ((R + 2) ^ ArtinGaloisNs298.A.IsCoreArithmeticLePred110 (Fintype.card (Fin j → Fin (C.r 3))))
    (matrix_linear_le_lem_2040.toFinset.filter fun W => matrixLinearDef_486 e p₀ ∉ W) fun W m => by
    obtain ⟨m1, log_sum_prod_exists_lem⟩ := Finset.mem_filter.1 m
    have abelian_heights_eq_lem_2914 := matrix_linear_le_lem_2040.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := ArtinGaloisNs298.A.card_prop_lem_8 f mvpolyPolyDef_182 abelian_heights_eq_lem_2914.1 (Nat.add_le_add_right c0 2) fun c =>
      let ⟨_, P, a, b, ⟨⟨k, u, v⟩, w⟩, z⟩ := core_arithmetic_le_lem_1400 W abelian_heights_eq_lem_2914 c
      ⟨P, b, ⟨⟨k, (u.trans (Nat.cast_le.1 a)).trans le_self_add, v⟩, w⟩, z⟩
    by_contra hc
    exact log_sum_prod_exists_lem (c2.superset ⟨mvpoly_poly_eq_lem_126 p₀ fun i => sV (g1 i).1, fun P hP => by_contra fun P0 =>
      hc ⟨P, c1 P hP, ⟨p₀, fun i => (g1 i).1, e0 p₀ ▸ P0⟩, fun T hT => (c2.subset hT).2 P hP⟩⟩)
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_786 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 (S := {y | ∃ W, (LinearRecurrenceNs128 D (C.θ 3) W ∧ W ⊆ V ∧ polynomial_rings_prop_lem_664 D (C.θ 3) W < polynomial_rings_prop_lem_664 D (C.θ 3) V) ∧ y ∈ W})
    (fun _ ⟨_, a, b⟩ => a.2.1 b) fun τ hτ => by
    choose W hW hτ using hτ
    obtain ⟨p, h1, h2, h3⟩ := gen W K K1 K2 fun i => (hW i).1
    have polynomial_rings_eq_lem_934 := fun i => (hW i).2.1 (h1 i).1
    have bp := mvpoly_poly_eq_lem_126 p fun i => sV (polynomial_rings_eq_lem_934 i)
    obtain ⟨W', complexAnalyticDef_38, abelianHeightsDef_260, complexAnalyticDef_128⟩ := matrix_linear_exists_lem_1428 f.val_fld_2810 (f.val_fld_4112 _ _ _ _ _ mvpolyPolyDef_182).1 E.PolynomialRingsNs272 ((f.val_fld_3504 _ _ _ _ _ mvpolyPolyDef_182).2 dq K K2 _ bp).1
      (t2 K PolynomialRingsNs1298 Z (Or.inl rfl) _ (h_eq_hyp_8082 p polynomial_rings_eq_lem_934))
    rw [← e0]
    refine u4 W' (Finset.mem_filter.2 ⟨matrix_linear_le_lem_2040.mem_toFinset.2 abelianHeightsDef_260, fun m => ?_⟩) _ (complexAnalyticDef_38 (h2 τ hτ))
    choose γ abelianHeightsDef_526 q r1 r2 using fun i => hl (polynomial_rings_eq_lem_934 i)
    have e1 := artinGaloisDef_678.matrix_linear_le_lem_1994 bp (mvpoly_poly_eq_lem_126 q fun i => (r1 i).1) ((IsNormAbsLtPred q p).2 fun i => ⟨γ i, abelianHeightsDef_526 i, _, rfl, r2 i⟩)
    have u := up U y₀ q n r1
    have s1 : ∑ i, (Module.finrank ℂ ↥(D.slice U (q i) ⊓ D.slice (D.submoduleDef_14 (q i)) (q i)) + (matrixLinearDef_510 D (C.θ 3) V + 1)) ≤
        ∑ i, (matrixLinearDef_510 D (C.θ 3) (W i) + D.finrankDef_12 U y₀) := Finset.sum_le_sum fun i _ => by
      obtain ⟨a1, a2⟩ := (val_fld_3436 D U y₀ n).1 _ (r1 i)
      obtain ⟨a3, polynomial_rings_le_lem_1128⟩ := (val_fld_5530 D U (q i)).2 a1
      have a := h_step_hyp_36044.up a3 (W := V) fun y m => let ⟨δ, u, z, v, w⟩ := hl m
        ⟨δ, u, z, ⟨v.1, WittSubspaceNs26.submodule_iff_lem_134 le_sup_left ((WittSubspaceNs26.closed_eq_lem_28 (r1 i).2).ge v).2⟩, w⟩
      have b := h_step_hyp_36044.low (h1 i).1 ((hW i).2.1.trans sV)
      have c := (hW i).2.2
      have d := h_step_hyp_36044.matrix_linear_le_lem_1994 (r1 i).1 (sV (polynomial_rings_eq_lem_934 i)) ⟨(γ i)⁻¹, inv_mem (abelianHeightsDef_526 i), _, rfl, by rw [r2 i, ← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel, WittSubspaceNs26.core_arithmetic_eq_lem_248]⟩
      omega
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_add, mul_one] at s1
    have a := (artinGaloisDef_678.low m (computable_eq_lem_108 abelianHeightsDef_260.1.1)).trans (complexAnalyticDef_128.trans (artinGaloisDef_678.up (L.matrix_linear_eq_lem_13516 bp) (abelianHeightsDef_64 _ bp)))
    have b := derivDef_74 W' abelianHeightsDef_260.2.1 abelianHeightsDef_260.1
    rw [show E.finrankDef_12 (E.submoduleDef_14 (matrixLinearDef_486 e p)) (matrixLinearDef_486 e p) = E.sd (matrixLinearDef_486 e p) from rfl] at a
    omega
  refine ⟨Q, ⟨⟨k, u1.trans (matrix_linear_le_lem_576 (k := 8) hR (Le.mul (Le.coreArithmeticDef_56 ((Finset.card_filter_le _ _).trans ?_))
    (Le.pow (Le.add (Le.coreArithmeticDef_56 le_rfl) Le.abelian_heights_le_lem_14) (Le.mul (Le.pow Le.abelian_heights_le_lem_14 (Le.mul (Le.add (Le.coreArithmeticDef_56 c0) Le.abelian_heights_le_lem_14) (Le.add (Le.coreArithmeticDef_56 c0) Le.abelian_heights_le_lem_14)))
      (Le.pow (Le.add (Le.coreArithmeticDef_56 c0) Le.abelian_heights_le_lem_14) Le.abelian_heights_le_lem_14)))) (le_trans (by norm_num) hR)), witt_subspace_eq_lem_336⟩, fun _ => trivial⟩, core_arithmetic_exists_lem_182,
    fun W a b c y m => matrix_linear_ne_zero_lem_334 y ⟨W, ⟨a, b, c⟩, m⟩⟩
  rwa [Nat.cast_le, Set.ncard_eq_toFinset_card _ matrix_linear_le_lem_2040] at polynomial_rings_le_lem_1078

end PureShimuraBounds.U.ArtinGaloisNs1764
