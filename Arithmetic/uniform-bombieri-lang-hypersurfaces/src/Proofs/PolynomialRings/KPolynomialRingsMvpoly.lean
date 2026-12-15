import Proofs.CoreArithmetic.Grp
import Proofs.ArtinGalois.MatrixLinearNs2212Mono
import Proofs.PolynomialRings.MatrixLinearNs2040ComplexAnalytic58
import Proofs.PolynomialRings.ArtinGaloisNs2964LinearRecurrence
import Proofs.PolynomialRings.PolynomialRingsNs1638Iff8
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs750CoreArithmeticEq
import Proofs.ArtinGalois.ArtinGaloisNs2964MvpolyPolyCard
import Proofs.PolynomialRings.PolynomialRingsNs1214ConvexMeasureEqPart2
import Proofs.ArtinGalois.ArtinGaloisNs3144MvpolyPolyDeriv
set_option autoImplicit false
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2964 MatrixLinearNs360.EffectiveForm
open PolynomialRingsNs1172 (tensorLiouvilleDef_134 core_arithmetic_le_lem_5026 core_arithmetic_le_lem_3080 core_arithmetic_le_lem_6424 core_arithmetic_le_lem_3260)
open PolynomialRingsNs1172.B.Z (mvpoly_poly_eq_lem_672 mvpoly_poly_eq_lem_126 coreArithmeticDef_2754 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_468 deriv_eq_lem_116 witt_subspace_le_lem_1258 inj_coeff_le_of_mvpoly_poly_lem mvpoly_poly_supp_le_lem_98 polynomial_rings_eq_of_mvpoly_poly_lem_1084)
open Fintype (card)
open scoped Classical
noncomputable section
namespace MatrixLinearNs2212.K
namespace MatrixLinearNs2040

variable {ι σ κ : Type} {g g' : ℕ}
theorem polynomial_rings_prop_of_mvpoly_poly_lem_206 {P : MvPolynomial σ ℤ} (b : Bounded2 g P) {f : σ → MvPolynomial κ ℤ} (h : ∀ i, Bounded2 g' (f i)) :
    Bounded2 (g + g * g') (aeval f P) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, k, -⟩ := PolynomialRingsNs1172.matrixLinearDef_486 σ κ g g' P P
  exact k b f h
theorem sum_prod_prop_of_mvpoly_poly_lem_2 [Fintype κ] {f : κ → MvPolynomial σ ℤ} (h : ∀ i, Bounded2 g (f i)) :
    Bounded2 (g + card κ) (∑ i, f i) ∧ Bounded2 (card κ * g) (∏ i, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ := PolynomialRingsNs1172.matrixLinearDef_486 σ κ g g 0 0
  exact k _ f fun i _ => h i
theorem coeff_eq_of_mvpoly_poly_lem_104 {R : MvPolynomial (σ ⊕ κ) ℤ} (b : Bounded2 g R) (m : σ →₀ ℕ) : Bounded2 g ((sumAlgEquiv ℤ σ κ R).coeff m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, k, -⟩ := PolynomialRingsNs1172.matrixLinearDef_486 σ κ g g 0 0
  exact k R b m
theorem core_arithmetic_lt_lem_330 {P : MvPolynomial σ ℤ} (b : Bounded2 g P) : Bounded2 g (-P) ∧ ∀ i, Bounded2 (2 * g) (pderiv i P) := by
  obtain ⟨-, -, -, -, k, -, -, -, k', -⟩ := PolynomialRingsNs1172.matrixLinearDef_486 σ σ g g P P
  exact ⟨k b, k' b⟩
theorem absDef_12 (g : ℕ) : g + 65536 ≤ PolynomialRingsNs1172.T 0 g := le_rfl
theorem lin_indep_iff_of_mvpoly_poly_lem (k g : ℕ) : 1 ≤ PolynomialRingsNs1172.T k g := le_trans (by decide : 1 ≤ 65536) (PolynomialRingsNs1172.core_arithmetic_le_lem_6122 k g)
theorem core_arithmetic_eq_lem_19620 {k a : ℕ} (h : a ≤ PolynomialRingsNs1172.T k g) (e : k ≤ 99 := by omega) : a ≤ U 1 g := h.trans (core_arithmetic_le_lem_3872 (c := 0) (core_arithmetic_le_lem_1462 0 g) e)
theorem coeff_abs_eq_zero_lem (j k n : ℕ) (h : j + k + 1 ≤ n := by omega) : PolynomialRingsNs1172.T j (PolynomialRingsNs1172.T k g) ≤ PolynomialRingsNs1172.T n g := PolynomialRingsNs1172.core_arithmetic_le_lem_1264 (core_arithmetic_le_lem_6424 le_rfl) h le_rfl
theorem fin_place_log_lt_lem {a : ArtinGaloisStruct462} (h : MatrixLinearNs1586 g a) : 1 ≤ g :=
  let ⟨_, o, d, _, e⟩ := CombinatoricsGraphNs568.nat_deg_ne_zero_lem_6.1 h
  (Polynomial.natDegree_pos_of_aeval_root o e fun x z => by simpa using z).trans_le d
theorem polynomial_rings_le_of_mvpoly_poly_lem_112 {P : MvPolynomial σ ArtinGaloisStruct462} (h : PolynomialRingsNs8 g P) : 1 ≤ g := fin_place_log_lt_lem (h.2 0)

def CombinatoricsGraphNs734 (g : ℕ) : Finset ArtinGaloisStruct462 := (CombinatoricsGraphNs568.card_le_of_mvpoly_poly_lem_20 g).choose
theorem polynomial_rings_iff_lem_84 {a : ArtinGaloisStruct462} : a ∈ CombinatoricsGraphNs734 g ↔ MatrixLinearNs1586 g a := (Set.ext_iff.1 (CombinatoricsGraphNs568.card_le_of_mvpoly_poly_lem_20 g).choose_spec.1 a).symm
theorem card_le_lem_366 : card (CombinatoricsGraphNs734 g) ≤ PolynomialRingsNs1172.T 10 g := (Fintype.card_coe _).trans_le (CombinatoricsGraphNs568.card_le_of_mvpoly_poly_lem_20 g).choose_spec.2
theorem core_arithmetic_le_lem [Fintype σ] (c : card σ ≤ g) : card (σ ⊕ CombinatoricsGraphNs734 g) ≤ PolynomialRingsNs1172.T 11 g :=
  Fintype.card_sum.trans_le (tensorLiouvilleDef_134 1 10 (.add (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 10 c)) (.coreArithmeticDef_56 card_le_lem_366)))
theorem mvpoly_poly_eq_lem_1388 [Fintype σ] (c : card σ ≤ g) {Q : MvPolynomial σ ArtinGaloisStruct462} (h : PolynomialRingsNs8 g Q) : ∃ P : MvPolynomial (σ ⊕ CombinatoricsGraphNs734 g) ℤ,
    Bounded2 (PolynomialRingsNs1172.T 4 g) P ∧ ∀ (B : Type) [CommRing B] [Algebra ArtinGaloisStruct462 B] (ξ : σ → B),
      complexAnalyticDef_58 (Sum.elim ξ fun n : CombinatoricsGraphNs734 g => algebraMap ArtinGaloisStruct462 B n) P = aeval ξ Q := by
  have x : ∀ {j}, PolynomialRingsNs1172.Le j (PolynomialRingsNs1172.T 0 g) g := .coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g)
  refine ⟨∑ m ∈ Q.support, rename Sum.inl (monomial m 1) * X (.inr ⟨_, polynomial_rings_iff_lem_84.2 (h.2 m)⟩),
    mvpoly_poly_eq_lem_672 (CoreArithmeticNs2252.zmodDef_96 fun m k => CoreArithmeticNs2252.mvpoly_poly_le_lem_86 m ((le_totalDegree k).trans h.1) _ _) ((Nat.add_le_add_left (CoreArithmeticNs2252.coreArithmeticDef_100 h.1) _).trans
      (tensorLiouvilleDef_134 4 0 (.add (.add x .abelian_heights_le_lem_14) (.pow (.add x .abelian_heights_le_lem_14) (x.core_arithmetic_le_lem_78 c))))), fun B _ _ ξ => ?_⟩
  rw [map_sum]
  conv_rhs => rw [Q.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_rename, aeval_monomial, aeval_monomial, aeval_X, map_one, one_mul]
  exact mul_comm _ _
theorem polynomial_rings_prop_of_mvpoly_poly_lem_536 [Fintype ι] {c : ι → ArtinGaloisStruct462} {H : MvPolynomial ι ℤ} (l : card ι ≤ g) (h : ∀ i, MatrixLinearNs1586 g (c i)) (b : Bounded2 g H) :
    MatrixLinearNs1586 (PolynomialRingsNs1172.T 20 g) (complexAnalyticDef_58 c H) :=
  PolynomialRingsNs1638.val_iff_lem_8.2 ((ArtinGaloisNs2964.mvpoly_poly_exists_of_ideal_prime_lem ArtinGaloisStruct462 Empty ι g Empty.elim c algebraicIndependent_empty_type (Nat.zero_le _) l fun i => PolynomialRingsNs1638.val_iff_lem_8.1 (h i)).2.1 _
    ⟨H, 1, b, mvpoly_poly_eq_lem_1986, by rw [map_one]; exact one_ne_zero, by rw [map_one]; exact one_mul _⟩)
theorem computable_eq_lem_998 [Fintype κ] {H : MvPolynomial ι ℤ} {f : ι → MvPolynomial κ ArtinGaloisStruct462} (c : card κ ≤ g) (b : Bounded2 g H)
    (h : ∀ i, PolynomialRingsNs8 g (f i)) : PolynomialRingsNs8 (PolynomialRingsNs1172.T 31 g) (complexAnalyticDef_58 f H) := by
  refine ⟨(tot_deg_le_of_mvpoly_poly_lem_316 f H fun i => (h i).1).trans (tensorLiouvilleDef_134 1 0 (.mul (.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 b.1)) (.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g)))), fun m => ?_⟩
  choose F hF e using fun i => mvpoly_poly_eq_lem_1388 c (h i)
  have r : complexAnalyticDef_58 f H = complexAnalyticDef_58 (Sum.elim X fun n : CombinatoricsGraphNs734 g => algebraMap ArtinGaloisStruct462 (MvPolynomial κ ArtinGaloisStruct462) n) (aeval F H) :=
    (congrArg (fun c => complexAnalyticDef_58 c H) (_root_.funext fun i => ((e i _ X).trans (aeval_X_left_apply _)).symm)).trans (sum_prod_eq_of_mvpoly_poly_lem_8 _ F H).symm
  rw [r, mvpoly_poly_coeff_eq_lem_146 (fun n : CombinatoricsGraphNs734 g => (n : ArtinGaloisStruct462))]
  exact (polynomial_rings_prop_of_mvpoly_poly_lem_536 card_le_lem_366 (fun n => (polynomial_rings_iff_lem_84.1 n.2).mono (core_arithmetic_le_lem_3080 10 g)) (coeff_eq_of_mvpoly_poly_lem_104 (mvpoly_poly_eq_lem_672 (polynomial_rings_prop_of_mvpoly_poly_lem_206 b hF)
    (tensorLiouvilleDef_134 2 4 (.add (.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 4 g)) (.mul (.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 4 g)) (.coreArithmeticDef_56 le_rfl))))) m)).mono (coeff_abs_eq_zero_lem 20 10 31)
theorem polynomial_rings_prop_of_mvpoly_poly_lem_14 [Fintype σ] [Fintype κ] {P : MvPolynomial σ ArtinGaloisStruct462} {f : σ → MvPolynomial κ ArtinGaloisStruct462} (c : card σ ≤ g) (c' : card κ ≤ g)
    (h : PolynomialRingsNs8 g P) (hf : ∀ i, PolynomialRingsNs8 g (f i)) : PolynomialRingsNs8 (PolynomialRingsNs1172.T 36 g) (bind₁ f P) := by
  obtain ⟨R, b, e⟩ := mvpoly_poly_eq_lem_1388 c h
  have : PolynomialRingsNs8 (PolynomialRingsNs1172.T 31 (PolynomialRingsNs1172.T 4 g)) (aeval f P) := by
    rw [← e _ f]
    refine computable_eq_lem_998 (core_arithmetic_le_lem_5026 4 c') b ?_
    rintro (i | n)
    exacts [(hf i).mono (core_arithmetic_le_lem_3080 4 g), (mvpoly_poly_le_lem_318 (polynomial_rings_le_of_mvpoly_poly_lem_112 h) (polynomial_rings_iff_lem_84.1 n.2)).mono (core_arithmetic_le_lem_3080 4 g)]
  exact this.mono (coeff_abs_eq_zero_lem 31 4 36)
theorem polynomial_rings_prop_of_mvpoly_poly_lem_992 [Fintype σ] {P : MvPolynomial σ ArtinGaloisStruct462} {f : σ → MvPolynomial σ ArtinGaloisStruct462} (c : card σ ≤ g) (h : PolynomialRingsNs8 g P)
    (hf : ∀ i, PolynomialRingsNs8 g (f i)) (b : ℕ) : PolynomialRingsNs8 ((ArtinGaloisNs2964.A 0)^[b] g) ((bind₁ f)^[b] P) := by
  induction b with
  | zero => exact h
  | succ b ih =>
    have l := ArtinGaloisNs2964.polynomial_rings_le_lem_384 0 b g
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (polynomial_rings_prop_of_mvpoly_poly_lem_14 (c.trans l) (c.trans l) ih fun i => (hf i).mono l).mono (ArtinGaloisNs2964.artin_galois_le_lem_592 0 (by omega) le_rfl)
theorem polynomial_rings_eq_of_surj_lem_6 {P : MvPolynomial σ ArtinGaloisStruct462} (h : PolynomialRingsNs8 g P) (i : σ) : PolynomialRingsNs8 (PolynomialRingsNs1172.T 21 g) (pderiv i P) := by
  refine ⟨(matrix_eq_lem_36 P i).1.trans (core_arithmetic_le_lem_5026 21 h.1), fun m => ?_⟩
  have := absDef_12 g
  obtain e | ⟨m', n, l, e⟩ := (matrix_eq_lem_36 P i).2 m
  · rw [e]; exact artin_galois_eq_zero_lem_864 (lin_indep_iff_of_mvpoly_poly_lem _ _)
  · rw [e]
    exact (polynomial_rings_prop_of_mvpoly_poly_lem_536 (g := PolynomialRingsNs1172.T 0 g) (Fintype.card_unit.trans_le (lin_indep_iff_of_mvpoly_poly_lem _ _)) (fun _ => (h.2 m').mono (core_arithmetic_le_lem_3080 0 g)) (mvpoly_poly_eq_lem_672 (deriv_eq_lem_116 (mvpoly_poly_eq_lem_126 ())
      (coreArithmeticDef_2754 (g := g) ((Int.natAbs_natCast n).trans_le ((l.trans h.1).trans Nat.lt_two_pow_self.le)))) (by omega))).mono (coeff_abs_eq_zero_lem 20 0 21)
theorem coeff_eq_of_mvpoly_poly_lem_362 {H : MvPolynomial σ ℤ} (b : Bounded2 g H) : PolynomialRingsNs8 (g + 2) (map (algebraMap ℤ ArtinGaloisStruct462) H) :=
  ⟨(mvpoly_poly_supp_le_lem_58 _ H).trans (b.1.trans le_self_add), fun m => ⟨X () - C (H.coeff m), wittSubspaceDef_1026 _, polynomial_rings_eq_lem_468 (g := g + 1) (mvpoly_poly_eq_lem_672 (mvpoly_poly_eq_lem_126 ()) (by omega))
    (mvpoly_poly_eq_lem_672 (coreArithmeticDef_2754 ((supp_coeff_le_of_mvpoly_poly_lem_24 H m).trans b.2)) (by omega)), by simp [coeff_map]⟩⟩
theorem mvpoly_poly_ncard_le_lem [Fintype σ] (c : card σ ≤ g) : {P : MvPolynomial σ ArtinGaloisStruct462 | PolynomialRingsNs8 g P}.encard ≤ (PolynomialRingsNs1172.T 21 g : ℕ) := by
  have : {P : MvPolynomial σ ArtinGaloisStruct462 | PolynomialRingsNs8 g P} ⊆ (fun H => complexAnalyticDef_58 (Sum.elim X fun n : CombinatoricsGraphNs734 g => algebraMap ArtinGaloisStruct462 (MvPolynomial σ ArtinGaloisStruct462) n) H) ''
      {H | Bounded2 (PolynomialRingsNs1172.T 4 g) H} := fun P h =>
    let ⟨R, b, e⟩ := mvpoly_poly_eq_lem_1388 c h; ⟨R, b, (e _ X).trans (aeval_X_left_apply _)⟩
  exact (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans ((PolynomialRingsNs1172.B.PolynomialRingsNs1214.mvpolyPolySuppDef_10 _ _).trans (Nat.cast_le.2
    (core_arithmetic_le_lem_6424 (k := 12) (tensorLiouvilleDef_134 1 11 (.add (.coreArithmeticDef_56 (core_arithmetic_le_lem_3260 (by omega) le_rfl)) (.coreArithmeticDef_56 (core_arithmetic_le_lem c))))))))
theorem pull {A L K : Type} [CommRing A] [IsDomain A] [CommRing L] [CommRing K] (φ : A →+* L) (hφ : Function.Injective φ)
    (ψ : A →+* K) {β : A} {t : σ → A} (n : β ≠ 0) (z : ψ β = 0) (h : AlgOfSize g (φ ∘ t) (φ β)) : Exceptional g (ψ ∘ t) := by
  obtain ⟨H, o, b, e⟩ := h
  have e' : aeval (fun o : Option σ => o.elim β t) H = 0 := hφ (by
    rw [mvpoly_poly_supp_le_lem_98, map_zero]
    exact (congrArg (fun c => aeval c H) (_root_.funext fun o => by cases o <;> rfl)).trans e)
  obtain ⟨j, a, d, hd⟩ := coeff_exists_of_poly_lem_2 _ β n _ ((map_ne_zero_iff _ (optionEquivLeft ℤ σ).injective).2 o) ((polynomial_rings_eq_of_mvpoly_poly_lem_1084 β t H).trans e')
  exact ⟨_, a, inj_coeff_le_of_mvpoly_poly_lem b j, (mvpoly_poly_supp_le_lem_98 ψ t _).symm.trans ((congrArg ψ hd).trans (by rw [map_mul, z, zero_mul]))⟩

variable {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] [Fintype κ] {y : κ → K} (i : AlgebraicIndependent ArtinGaloisStruct462 y) (c : card κ ≤ g)
section
include i
omit [Fintype κ] in
theorem polynomial_rings_le_lem_230 : ¬ Exceptional g y := fun ⟨P, o, _, e⟩ =>
  o (algebraicIndependent_iff.1 (i.restrictScalars (algebraMap ℤ ArtinGaloisStruct462).injective_int) P e)
include c
theorem polynomial_rings_le_lem_1744 : (1 ≤ g → ∀ t, MatrixLinearNs466 y g (y t)) ∧ ∀ a, MatrixLinearNs1586 g a → MatrixLinearNs466 y g (algebraMap ArtinGaloisStruct462 K a) :=
  (ArtinGaloisNs2964.mvpoly_poly_exists_of_ideal_prime_lem K κ Empty g y Empty.elim i c (Nat.zero_le _) (·.elim)).2.2.2.2
theorem polynomial_rings_eq_lem_2708 [Fintype σ] (c' : card σ ≤ g) {w : σ → K} (hw : ∀ l, MatrixLinearNs466 y g (w l)) {a : K} (h : PolynomialRingsNs2 g w a) : MatrixLinearNs466 y (PolynomialRingsNs1172.T 32 g) a := by
  obtain ⟨p, q, hp, hq, n, e⟩ := h
  obtain ⟨P, IsConvexMeasureLtPred50, coreArithmeticDef_660⟩ := mvpoly_poly_eq_lem_1388 c' hp
  obtain ⟨Q, bQ, coreArithmeticDef_482⟩ := mvpoly_poly_eq_lem_1388 c' hq
  rw [← coreArithmeticDef_482 K w] at n e
  rw [← coreArithmeticDef_660 K w] at e
  refine ((ArtinGaloisNs2964.mvpoly_poly_exists_of_ideal_prime_lem K κ (σ ⊕ CombinatoricsGraphNs734 g) (PolynomialRingsNs1172.T 11 g) y (Sum.elim w fun n : CombinatoricsGraphNs734 g => algebraMap ArtinGaloisStruct462 K n) i (core_arithmetic_le_lem_5026 11 c) (core_arithmetic_le_lem c') ?_).2.1 a
    ⟨P, Q, mvpoly_poly_eq_lem_672 IsConvexMeasureLtPred50 (core_arithmetic_le_lem_3260 (by omega) le_rfl), mvpoly_poly_eq_lem_672 bQ (core_arithmetic_le_lem_3260 (by omega) le_rfl), n, e⟩).mono (coeff_abs_eq_zero_lem 20 11 32)
  rintro (l | n)
  exacts [(hw l).mono (core_arithmetic_le_lem_3080 11 g), ((polynomial_rings_le_lem_1744 i c).2 _ (polynomial_rings_iff_lem_84.1 n.2)).mono (core_arithmetic_le_lem_3080 11 g)]
theorem absDef_294 : {a | MatrixLinearNs466 y g a}.encard ≤ (PolynomialRingsNs1172.T 12 g : ℕ) := by
  obtain ⟨s, l, h⟩ := CombinatoricsGraphNs750.card_le_of_mvpoly_poly_lem_20 (c := g) (polynomial_rings_le_lem_230 i)
  have x : ∀ {j}, PolynomialRingsNs1172.Le j (PolynomialRingsNs1172.T 0 g) g := .coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g)
  have a : g + card (Option κ) ≤ PolynomialRingsNs1172.T 2 g := by
    rw [Fintype.card_option]; exact tensorLiouvilleDef_134 2 0 (.add x (.add (x.core_arithmetic_le_lem_78 c) .abelian_heights_le_lem_14))
  refine (Set.encard_le_encard (t := s) fun a k => h a k.2).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
  exact l.trans (tensorLiouvilleDef_134 1 11 (.mul (.coreArithmeticDef_56 (core_arithmetic_le_lem_6424 (j := 8) (k := 2) a)) (.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 11 g))))
theorem polynomial_rings_eq_lem_3332 {a : K} (h : MatrixLinearNs466 y g a) (δ : Derivation ArtinGaloisStruct462 K K) (hδ : ∀ t, MatrixLinearNs466 y g (δ (y t))) : MatrixLinearNs466 y (PolynomialRingsNs1172.T 27 g) (δ a) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ArtinGaloisStruct462 K).injective
  obtain ⟨ρ, b, e, n⟩ := PolynomialRingsNs1172.B.PolynomialRingsNs1214.convex_measure_eq_lem_564 K κ y a g (polynomial_rings_le_lem_230 i) h.2
  have x : ∀ {j}, PolynomialRingsNs1172.Le j (PolynomialRingsNs1172.T 0 g) g := .coreArithmeticDef_56 (core_arithmetic_le_lem_3080 0 g)
  have core_arithmetic_le_lem_306 : PolynomialRingsNs1172.Le 4 (PolynomialRingsNs1172.T 0 g) (2 * (2 ^ g * g)) := .mul .abelian_heights_le_lem_14 (.mul (.pow .abelian_heights_le_lem_14 x) x)
  have k := ArtinGaloisNs2890.ArtinGaloisNs3144.log_card_sum_le_lem δ (fun o : Option κ => o.elim a y) ρ
  rw [e, map_zero, Fintype.sum_option] at k
  refine ((ArtinGaloisNs2964.mvpoly_poly_exists_of_ideal_prime_lem K κ (Option κ ⊕ κ) (PolynomialRingsNs1172.T 6 g) y (Sum.elim (fun o => o.elim a y) fun t => δ (y t)) i (core_arithmetic_le_lem_5026 6 c) ?_ ?_).2.1 (δ a)
    ⟨-∑ t, X (.inr t) * rename .inl (pderiv (some t) ρ), rename .inl (pderiv none ρ),
      mvpoly_poly_eq_lem_672 (core_arithmetic_lt_lem_330 (sum_prod_prop_of_mvpoly_poly_lem_2 fun t => deriv_eq_lem_116 (mvpoly_poly_eq_lem_126 _) (witt_subspace_le_lem_1258 ((core_arithmetic_lt_lem_330 b).2 _) _)).1).1 (tensorLiouvilleDef_134 6 0 (.add (.add .abelian_heights_le_lem_14 core_arithmetic_le_lem_306) (x.core_arithmetic_le_lem_78 c))),
      mvpoly_poly_eq_lem_672 (witt_subspace_le_lem_1258 ((core_arithmetic_lt_lem_330 b).2 _) _) (tensorLiouvilleDef_134 4 0 core_arithmetic_le_lem_306), by rw [aeval_rename]; exact n, ?_⟩).mono (coeff_abs_eq_zero_lem 20 6 27)
  · rw [Fintype.card_sum, Fintype.card_option]
    exact tensorLiouvilleDef_134 2 0 (.add (.add (x.core_arithmetic_le_lem_78 c) .abelian_heights_le_lem_14) (x.core_arithmetic_le_lem_78 c))
  · rintro ((_ | t) | t)
    exacts [h.mono (core_arithmetic_le_lem_3080 6 g), (polynomial_rings_le_lem_1744 i (core_arithmetic_le_lem_5026 6 c)).1 (lin_indep_iff_of_mvpoly_poly_lem _ _) t, (hδ t).mono (core_arithmetic_le_lem_3080 6 g)]
  · simp only [map_neg, map_sum, map_mul, aeval_rename, aeval_X]
    exact (mul_comm _ _).trans (eq_neg_of_add_eq_zero_left k.symm)
end
omit [Fintype κ] in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_1064 [Fintype σ] (c : card σ ≤ g) {z : σ → K} {P : MvPolynomial σ ArtinGaloisStruct462} (o : P ≠ 0) (h : PolynomialRingsNs8 g P) (e : aeval z P = 0) :
    Exceptional (PolynomialRingsNs1172.T 33 g) z := by
  obtain ⟨L, _, _, φ, hφ, i, v⟩ := mvpoly_poly_exists_lem_126 ArtinGaloisStruct462 σ
  have := absDef_12 g
  have s := (polynomial_rings_eq_lem_2708 i (core_arithmetic_le_lem_5026 0 c) (core_arithmetic_le_lem_5026 0 c) ((polynomial_rings_le_lem_1744 i (core_arithmetic_le_lem_5026 0 c)).1 (lin_indep_iff_of_mvpoly_poly_lem _ _)) (artin_galois_le_lem_3234 (h.mono (core_arithmetic_le_lem_3080 0 g)) (by omega))).2
  rw [v] at s
  have r := pull φ.toRingHom hφ (aeval z : MvPolynomial σ ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] K).toRingHom (t := X) o e s
  rw [show ⇑(aeval z : MvPolynomial σ ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] K).toRingHom ∘ X = z from _root_.funext (aeval_X z)] at r
  exact artin_galois_le_lem_988 (coeff_abs_eq_zero_lem 32 0 33) r
end MatrixLinearNs2040
open MatrixLinearNs2040
theorem polynomial_rings_eq_lem_6240 : IsMvpolyPolyDerivIffPred2 := fun K σ κ _ _ _ _ g c => by
  have h_card_hyp_20 : card σ ≤ g := by omega
  have h_eq_hyp_3782 : card κ ≤ g := by omega
  have := absDef_12 g
  refine ⟨fun P h => ⟨fun e => ⟨(IsPolyCoeffNatDegNeZeroPred P e).trans h.1, fun m => ?_⟩, fun i => (polynomial_rings_eq_of_surj_lem_6 h i).mono (core_arithmetic_eq_lem_19620 le_rfl),
    fun f hf => (polynomial_rings_prop_of_mvpoly_poly_lem_14 h_card_hyp_20 h_eq_hyp_3782 h hf).mono (core_arithmetic_eq_lem_19620 le_rfl), fun f hf b l => (polynomial_rings_prop_of_mvpoly_poly_lem_992 h_card_hyp_20 h hf b).mono
      ((ArtinGaloisNs2964.abs_le_of_mono_lem_12 0 (by omega) le_rfl).trans (core_arithmetic_le_lem_5122 (c := 0) (core_arithmetic_le_lem_1462 0 g))), fun f => ?_, fun a ha => ?_⟩, fun f hf => ⟨?_, ?_⟩,
    fun H b => coeff_eq_of_mvpoly_poly_lem_362 b, (mvpoly_poly_ncard_le_lem h_card_hyp_20).trans (Nat.cast_le.2 (core_arithmetic_eq_lem_19620 le_rfl)),
    (tensorPower (mvpoly_poly_ncard_le_lem h_card_hyp_20) Ideal.span fun I h => ⟨_, fun P p => p.2, h⟩).trans
      (Nat.cast_le.2 (core_arithmetic_eq_lem_19620 (k := 23) (tensorLiouvilleDef_134 2 21 (.pow .abelian_heights_le_lem_14 (.coreArithmeticDef_56 le_rfl))))),
    fun z ⟨P, o, h, e⟩ => artin_galois_le_lem_988 (core_arithmetic_eq_lem_19620 le_rfl) (polynomial_rings_prop_of_mvpoly_poly_lem_1064 h_card_hyp_20 o h e), fun y i => ⟨(absDef_294 i h_eq_hyp_3782).trans (Nat.cast_le.2 (core_arithmetic_eq_lem_19620 le_rfl)),
      fun w hw => ⟨fun a h => (polynomial_rings_eq_lem_2708 i h_eq_hyp_3782 h_card_hyp_20 hw h).mono (core_arithmetic_eq_lem_19620 le_rfl), fun δ hδ l => (polynomial_rings_eq_lem_3332 i h_eq_hyp_3782 (hw l) δ hδ).mono (core_arithmetic_eq_lem_19620 le_rfl)⟩⟩⟩
  · rw [coeff_homogeneousComponent]
    split_ifs
    exacts [h.2 m, artin_galois_eq_zero_lem_864 (polynomial_rings_le_of_mvpoly_poly_lem_112 h)]
  · rw [mvpoly_poly_coeff_eq_lem_210]
    exact (polynomial_rings_prop_of_mvpoly_poly_lem_14 (core_arithmetic_le_lem_5026 0 h_card_hyp_20) (core_arithmetic_le_lem_5026 0 h_eq_hyp_3782) (h.mono (core_arithmetic_le_lem_3080 0 g)) fun i => mvpoly_poly_eq_lem_2430 (by omega) _).mono (core_arithmetic_eq_lem_19620 (coeff_abs_eq_zero_lem 36 0 37))
  · rw [← mvpoly_poly_coeff_ne_zero_lem_40 (κ := σ)]
    exact ((polynomial_rings_prop_of_mvpoly_poly_lem_14 h_card_hyp_20 h_card_hyp_20 h fun i => mvpoly_poly_le_lem_318 (polynomial_rings_le_of_mvpoly_poly_lem_112 h) (ha i)).2 0).mono (core_arithmetic_eq_lem_19620 le_rfl)
  · rw [← (mvpoly_poly_tot_deg_le_lem_232 f).1]
    exact (computable_eq_lem_998 (core_arithmetic_le_lem_5026 0 h_card_hyp_20) (mvpoly_poly_eq_lem_672 (sum_prod_prop_of_mvpoly_poly_lem_2 mvpoly_poly_eq_lem_126).1 (by omega)) fun l => (hf l).mono (core_arithmetic_le_lem_3080 0 g)).mono (core_arithmetic_eq_lem_19620 (coeff_abs_eq_zero_lem 31 0 32))
  · rw [← (mvpoly_poly_tot_deg_le_lem_232 f).2]
    exact (computable_eq_lem_998 h_card_hyp_20 (mvpoly_poly_eq_lem_672 (sum_prod_prop_of_mvpoly_poly_lem_2 mvpoly_poly_eq_lem_126).2 (by omega)) hf).mono (core_arithmetic_eq_lem_19620 le_rfl)
end MatrixLinearNs2212.K
