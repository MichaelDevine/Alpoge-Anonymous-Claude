import Proofs.PolynomialRings.MPolynomialRingsEqPart3
import Proofs.PolynomialRings.KCoreArithmeticExists
import Proofs.CoreArithmetic.PCoreArithmeticEqPart7

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.ComplexAnalyticNs128
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 Matrix MvPolynomial PolynomialRingsNs274 K
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4)
open K.P (matrix_linear_le_lem_576 IsCoreArithmeticEqPred2)
open scoped Classical
variable {R R' : ℕ} {κ κ' ρ ρ' Φ Φ' : Type}

def MatrixLinearNs100 (ι : Φ → ρ → κ) (w : κ → ℂ) (p : ρ → ℂ) : Prop := ∀ f k l, w (ι f k) * p l = w (ι f l) * p k
theorem matrix_linear_eq_lem_7370 {α β : Type} [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℂ β] {a : α} {b : β} (h : ArtinGaloisNs2632 ℂ R a b) (l : R ≤ R') : ArtinGaloisNs2632 ℂ R' a b :=
  fun j => (h j).imp fun _ h => ⟨polynomial_rings_eq_lem_1320 h.1 l, h.2⟩

theorem matrix_linear_le_lem_538 {k l : ℕ} (h : k ≤ l) (R : ℕ) : A k R ≤ A l R := Function.monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
theorem matrix_linear_eq_lem_13836 {α : Type} [MatrixLinearNs44 ℂ α] [Fintype κ] {a : α} {w : κ → ℂ} (h : ArtinGaloisNs2632 ℂ R a w) (i : κ) : ArtinGaloisNs2632 ℂ R a (w i) := fun _ => h (i, ())
theorem matrix_linear_eq_lem_3862 {α : Type} [MatrixLinearNs44 ℂ α] [Fintype κ] {a : α} {u v : κ → ℂ} (h : ∀ i, ArtinGaloisNs2632 ℂ R a (u i)) (h' : ∀ i, ArtinGaloisNs2632 ℂ R a (v i)) :
    ArtinGaloisNs2632 ℂ R a fun i => (u i, v i) := by
  rintro ⟨i, _ | _⟩
  exacts [h i (), h' i ()]

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem matrix_linear_prop_of_mvpoly_poly_lem_14 [Fintype κ] [Fintype κ'] {F : ℕ → ℕ} (r1 : IsMatrixLinearEqPred1538 F) (b : ContainsSpecialLinear R) (l : A 1 R ≤ R') {n k : ℕ} (n1 : Fintype.card κ ≤ R)
    (polynomial_rings_not_lem_24 : Fintype.card κ' ≤ R) (convexMeasureDef_106 : n ≤ R) (polynomial_rings_le_lem_1608 : k ≤ R) {P : MvPolynomial κ ℂ} {P' : MvPolynomial κ' ℂ} (p : PolynomialRingsNs8 R P) (p' : PolynomialRingsNs8 R P')
    {w : κ → ℂ} {w' : κ' → ℂ} {δ c : ℂ} (h : ArtinGaloisNs2632 ℂ R' w w') (h' : ArtinGaloisNs2632 ℂ R' w δ) (i : κ) (j : κ') (z : eval w' P' * w i ^ (k * (n + 1)) ≠ 0)
    (e : c * (eval w' P' * w i ^ (k * (n + 1))) = δ * eval w P * w' j) : ArtinGaloisNs2632 ℂ (F R') w c := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card κ) 0 := ⟨n1⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card κ') 0 := ⟨polynomial_rings_not_lem_24⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) n 0 := ⟨convexMeasureDef_106⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) k 0 := ⟨polynomial_rings_le_lem_1608⟩
  have := CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 b) p
  have := CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (s := witt_subspace_le_lem_560 b) p'
  have q : MatrixLinearNs2040 ℂ ((witt_subspace_le_lem_560 b).convex_measure_le_lem_54 50) fun a : ((κ → ℂ) × (κ' → ℂ) × ℂ) × ℂ => a.2 * (eval a.1.2.1 P' * a.1.1 i ^ (k * (n + 1))) -
      a.1.2.2 * eval a.1.1 P * a.1.2.1 j := mvpoly_poly_coeff_ne_zero_lem (witt_subspace_le_lem_560 b) 50
  exact r1 _ ((κ' → ℂ) × ℂ) _ (le_trans b ((matrix_linear_le_lem_576 1 R).trans l)) ((polynomial_rings_le_of_abs_lem_2 b _).trans l) ((polynomial_rings_le_of_abs_lem_2 b _).trans l) w (w', δ) c (Sum.rec h h')
    (polynomial_rings_eq_lem_2100 (K.P.mono q ((polynomial_rings_le_lem_248 b 50).trans l)) (sub_eq_zero.2 e) ⟨c + 1, by simpa only [← e, add_mul, one_mul, add_sub_cancel_left] using z⟩)

section
variable [Fintype κ] [Fintype κ'] [Fintype ρ] [Fintype ρ'] {G : (ρ → ℂ) × (ρ' → ℂ) → Prop} {Y : (κ' → ℂ) → Prop} {ι' : Φ' → ρ' → κ'}
  {l : κ'} {w' : κ' → ℂ} (b : ContainsSpecialLinear R) (polynomial_rings_not_lem_24 : Fintype.card κ' ≤ R) (convexMeasureDef_106 : Fintype.card ρ ≤ R) (polynomial_rings_le_lem_1608 : Fintype.card ρ' ≤ R) (g : IsArtinGaloisEqPred1512 R G) (y : IsArtinGaloisEqPred1512 R Y)
include b polynomial_rings_not_lem_24 convexMeasureDef_106 polynomial_rings_le_lem_1608 g y

set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem sum_eq_lem_20 (n1 : Fintype.card κ ≤ R) {ι : Φ → ρ → κ} {w : κ → ℂ} (h : Y w' ∧ w' l = 1 ∧ ∃ p, G p ∧ MatrixLinearNs100 ι w p.1 ∧ MatrixLinearNs100 ι' w' p.2)
    (c : {w' | Y w' ∧ w' l = 1 ∧ ∃ p, G p ∧ MatrixLinearNs100 ι w p.1 ∧ MatrixLinearNs100 ι' w' p.2}.Countable) : ArtinGaloisNs2632 ℂ (A 3 R) w w' := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card κ) 0 := ⟨n1⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card κ') 0 := ⟨polynomial_rings_not_lem_24⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card ρ) 0 := ⟨convexMeasureDef_106⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card ρ') 0 := ⟨polynomial_rings_le_lem_1608⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 b) g).comp
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := witt_subspace_le_lem_560 b) y).comp
  have d : IsArtinGaloisEqPred1512 (A 1 R) fun q : (κ → ℂ) × (κ' → ℂ) => Y q.2 ∧ q.2 l = 1 ∧ ∃ p, G p ∧ MatrixLinearNs100 ι q.1 p.1 ∧ MatrixLinearNs100 ι' q.2 p.2 := by
    unfold MatrixLinearNs100
    exact polynomial_rings_prop_of_abs_lem_6 b
  exact ((CoreArithmeticNs186.polynomial_rings_eq_lem_1386 _ _ (A 1 R) (le_trans b (matrix_linear_le_lem_576 1 R)) (polynomial_rings_le_of_abs_lem_2 b _) (polynomial_rings_le_of_abs_lem_2 b _) _ d () w w' h).2 c).1

theorem deriv_eq_lem_426 {θ : ρ' → ℂ} (matrixLinearDef_936 : ∃ p, G (p, θ)) (g1 : ∀ p, G p → ∃ s : ℂ, s ≠ 0 ∧ p.2 = s • θ) (h : Y w' ∧ w' l = 1 ∧ MatrixLinearNs100 ι' w' θ)
    (u : ∀ w (s : ℂ), s ≠ 0 → Y w → w l = 1 → MatrixLinearNs100 ι' w (s • θ) → w = w') : IsArtinGaloisEqPred1018 ℂ (A 4 R) w' := by
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 b) (Fintype.card κ') 0 := ⟨polynomial_rings_not_lem_24⟩
  obtain ⟨p, matrixLinearDef_936⟩ := matrixLinearDef_936
  refine CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 (Empty → ℂ) _ (A 3 R) (le_trans b (matrix_linear_le_lem_576 3 R)) ((polynomial_rings_le_of_abs_lem_2 b _).trans (matrix_linear_le_lem_538 (by omega) R))
    ((polynomial_rings_le_of_abs_lem_2 b _).trans (matrix_linear_le_lem_538 (by omega) R)) 0 w' (fun j => j.1.elim) (sum_eq_lem_20 b polynomial_rings_not_lem_24 convexMeasureDef_106 polynomial_rings_le_lem_1608 g y (ι' := ι') (l := l) (Φ := Empty)
      (ι := fun f _ => f) (by simp) ⟨h.1, h.2.1, _, matrixLinearDef_936, fun f => f.elim, h.2.2⟩ ((Set.countable_singleton w').mono ?_))
  rintro w ⟨a, a', p, k, -, r⟩
  obtain ⟨s, s0, e⟩ := g1 p k
  exact u w s s0 a a' (e ▸ r)
end

section
variable {T : CombinatoricsGraphNs618} {m m' : T.MatrixLinearNs1644} {f : T.R}
theorem polynomial_rings_le_lem_500 (h : MatrixLinearNs14 m R) (l : R ≤ R') : MatrixLinearNs14 m R' := ⟨le_trans h.1 l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l,
  h.2.2.2.2.1.trans l, P.matrix_linear_eq_lem_5486 h.2.2.2.2.2 l⟩
theorem matrix_linear_le_lem_2462 (h : ArtinGaloisNs2070 m R) (l : R ≤ R') : ArtinGaloisNs2070 m R' := ⟨polynomial_rings_le_lem_500 h.1 l, fun I => (h.2 I).imp fun _ k => ⟨polynomial_rings_eq_lem_1320 k.1 l, k.2⟩⟩
theorem polynomial_rings_eq_lem_4984 (h : PolynomialRingsNs90 m R f) (l : R ≤ R') : PolynomialRingsNs90 m R' f :=
  h.imp fun _ h => ⟨h.1, h.2.1.trans l, fun i => (h.2.2.1 i).imp fun _ k => ⟨polynomial_rings_eq_lem_1320 k.1 l, k.2⟩, h.2.2.2⟩
theorem matrixLinearDef_252 (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g⁻¹ f) = T.ev (g • x) f := by rw [← T.matrix_linear_eq_lem_3452 g⁻¹ f, inv_smul_smul]
theorem matrix_linear_exists_lem_1130 (m : T.MatrixLinearNs1644) (t : ℂˣ) (x : T.X) (i : m.κ) : polynomial_rings_eq_lem_4492 m (t • x) i = t * polynomial_rings_eq_lem_4492 m x i := (m.matrix_linear_mem_lem_1776 i t x).trans (by rw [pow_one, polynomial_rings_eq_lem_4492])
theorem IsSubmoduleAbsExistsPred2 (m : T.MatrixLinearNs1644) (x : T.X) : ∃ I, polynomial_rings_eq_lem_4492 m x (I 0) ≠ 0 ∧ T.ev x (m.J I) ≠ 0 :=
  (m.core_arithmetic_eq_lem_19028 x).imp fun _ h => mul_ne_zero_iff.1 ((map_mul (T.ev x) _ _).symm.trans_ne h.1)
theorem norm_integral_eq_of_measurable_lem {x : T.X} {l : m.κ} (h : polynomial_rings_eq_lem_4492 m x l ≠ 0) : polynomial_rings_eq_lem_4492 m ((Units.mk0 _ h)⁻¹ • x) = fun i => polynomial_rings_eq_lem_4492 m x i / polynomial_rings_eq_lem_4492 m x l :=
  funext fun i => by rw [matrix_linear_exists_lem_1130, Units.val_inv_eq_inv_val, Units.val_mk0, div_eq_inv_mul]
theorem polynomial_rings_exists_lem_338 {x : T.X} {l : m.κ} (t : ℂˣ) (h : polynomial_rings_eq_lem_4492 m x l = 1) : polynomial_rings_eq_lem_4492 m x = fun i => polynomial_rings_eq_lem_4492 m (t • x) i / polynomial_rings_eq_lem_4492 m (t • x) l :=
  funext fun i => by rw [matrix_linear_exists_lem_1130, matrix_linear_exists_lem_1130, h, mul_div_mul_left _ _ t.ne_zero, div_one]
theorem mvpoly_poly_nat_deg_le_lem_56 (h : IsMultiplicativeSpectrumPoint m R f) : ∃ P : MvPolynomial m.κ ℂ, PolynomialRingsNs8 R P ∧ ∀ x, T.ev x f = eval (polynomial_rings_eq_lem_4492 m x) P := by
  obtain ⟨P, p, rfl⟩ := h
  refine ⟨map (algebraMap AlgebraicNumbers ℂ) P, ⟨le_trans (Finset.sup_mono (support_map_subset _ P)) p.1, fun μ => ?_⟩, fun x => ?_⟩
  · rw [coeff_map]; exact K.P.coeff_ne_zero_lem_18 _ (p.2 μ)
  · rw [eval_map, ← aeval_def]; exact comp_aeval_apply _ _ P
theorem abelian_heights_le_lem_94 {x x' : T.X} (h : polynomial_rings_eq_lem_4492 m x' = polynomial_rings_eq_lem_4492 m x) : ∃ γ : T.G, x' = γ • x :=
  (m.sep m.Γ m.op.1 le_rfl x x' fun f k => Algebra.adjoin_le (S := AlgHom.equalizer (T.ev x') (T.ev x))
    (by rintro _ ⟨i, rfl⟩; exact congrFun h i) ((m.full f).1 k)).imp fun _ h => h.2

theorem combinatoricsGraphDef_34 {θ : T.X → ρ → ℂ} {a : ℕ} (e : m.κ ≃ (Fin (a + 1) → ρ)) (h : ∀ x, ∃ s : ℂ, ∀ i, polynomial_rings_eq_lem_4492 m x i = s * ∏ j, θ x (e i j)) :
    ∃ ι : (Fin a → ρ) → ρ → m.κ, (∀ x, MatrixLinearNs100 ι (polynomial_rings_eq_lem_4492 m x) (θ x)) ∧
      ∀ x x' (s : ℂ), s ≠ 0 → MatrixLinearNs100 ι (polynomial_rings_eq_lem_4492 m x) (s • θ x') → ∃ t : ℂˣ, polynomial_rings_eq_lem_4492 m (t • x) = polynomial_rings_eq_lem_4492 m x' := by
  choose s h using h
  refine ⟨fun f k => e.symm (Fin.cons k f), fun x f k l => ?_, fun x x' c c0 r => ?_⟩
  · simp only [h, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    ring
  obtain ⟨I, i0, -⟩ := IsSubmoduleAbsExistsPred2 m x
  obtain ⟨I', core_arithmetic_le_lem_4728, -⟩ := IsSubmoduleAbsExistsPred2 m x'
  simp only [h x, Fin.prod_univ_succ, mul_ne_zero_iff] at i0
  obtain ⟨s0, t0, p0⟩ := i0
  have k : ∀ k, θ x' k = θ x' (e (I 0) 0) / θ x (e (I 0) 0) * θ x k := fun k => by
    have := r (fun j => e (I 0) j.succ) k (e (I 0) 0)
    simp only [h, Equiv.apply_symm_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul] at this
    rw [div_mul_eq_mul_div, eq_div_iff t0]
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero s0 p0) c0) (by linear_combination -this)
  generalize θ x' (e (I 0) 0) / θ x (e (I 0) 0) = μ at k
  have q : ∀ i, polynomial_rings_eq_lem_4492 m x' i = s x' * μ ^ (a + 1) / s x * polynomial_rings_eq_lem_4492 m x i := fun i => by
    simp only [h, k, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    field_simp
  exact ⟨.mk0 _ (left_ne_zero_of_mul (q _ ▸ core_arithmetic_le_lem_4728)), funext fun i => (matrix_linear_exists_lem_1130 ..).trans (q i).symm⟩

variable {F : ℕ → ℕ} (g : PolynomialRingsNs712 F)
include g
theorem polynomial_rings_le_lem_80 (j : ℕ) (x : ℕ) (h : j ≤ 9 := by omega) : A j x ≤ F x := (matrix_linear_le_lem_538 h x).trans (g.le x)
theorem abs_exists_lem (j : ℕ) (h : j ≤ 99 := by omega) : F^[j] R ≤ IsCombinatoricsGraphLePred60 F R := Function.monotone_iterate_of_id_le (polynomial_rings_le_lem_80 g 0) h R

theorem tensorLiouvilleDef_6 (r1 : IsMatrixLinearEqPred1538 F) (de : IsAnalyticDerivExistsPred F) (can : T.IsCompactAbsExistsPred2) (h : ArtinGaloisNs2070 m R) (h' : ArtinGaloisNs2070 m' R) {ξ : T.X} (ge : GeneralPosition ξ) (γ : T.G)
    (IsMvpolyPolyCoeffNeZeroPred : ∀ l, polynomial_rings_eq_lem_4492 m' (γ • ξ) l ≠ 0 → ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) fun i => polynomial_rings_eq_lem_4492 m' (γ • ξ) i / polynomial_rings_eq_lem_4492 m' (γ • ξ) l) (j : m'.κ) :
    ArtinGaloisNs2632 ℂ (F (F (F R))) (polynomial_rings_eq_lem_4492 m ξ) (polynomial_rings_eq_lem_4492 m' (γ • ξ) j) := by
  have b := h.1.1
  obtain ⟨I, i0, ideal_zmod_eventually_lem⟩ := IsSubmoduleAbsExistsPred2 m ξ
  obtain ⟨I', core_arithmetic_le_lem_4728, mvpolyPolyDef_950⟩ := IsSubmoduleAbsExistsPred2 m' (γ • ξ)
  obtain ⟨e, he⟩ : ∃ e : T.Ω →+* ℂ, ∀ f, e (T.ι f) = T.ev ξ f :=
    ⟨IsFractionRing.lift (g := (T.ev ξ : T.R →+* ℂ)) ge, IsFractionRing.lift_algebraMap _⟩
  have coreArithmeticDef_1672 : ∀ f, T.ext (T.ρ γ⁻¹).toRingEquiv (T.ι f) = T.ι (T.ρ γ⁻¹ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _
  choose t ht using fun b : Fin T.n => (T.matrix_linear_iff_lem_150 _).2 ⟨1, _, _, m.matrix_linear_mem_lem_1776 (I b.succ), m.matrix_linear_mem_lem_1776 (I 0), rfl⟩
  choose t' ht' using fun b : Fin T.n => (T.matrix_linear_iff_lem_150 _).2 ⟨1, _, _, m'.matrix_linear_mem_lem_1776 (I' b.succ), m'.matrix_linear_mem_lem_1776 (I' 0), rfl⟩
  choose u hu using fun b : Fin T.n => show T.ι (T.ρ γ⁻¹ _) / T.ι (T.ρ γ⁻¹ _) ∈ T.φ.range from
    (T.matrix_linear_iff_lem_150 _).2 ⟨1, _, _, (can γ⁻¹).2.1 _ _ (m'.matrix_linear_mem_lem_1776 (I' b.succ)), (can γ⁻¹).2.1 _ _ (m'.matrix_linear_mem_lem_1776 (I' 0)), rfl⟩
  have e1 : T.ev ξ (m.J I) = polynomial_rings_eq_lem_4492 m ξ (I 0) ^ (T.k * (T.n + 1)) * e (T.convex_measure_eq_lem_7024 t) := by
    rw [← he, m.jac I t ht, map_mul, map_pow, he, polynomial_rings_eq_lem_4492]
  have e2 : T.ev (γ • ξ) (m'.J I') = polynomial_rings_eq_lem_4492 m' (γ • ξ) (I' 0) ^ (T.k * (T.n + 1)) * e (T.convex_measure_eq_lem_7024 u) := by
    rw [← matrixLinearDef_252, ← he, ← coreArithmeticDef_1672, m'.jac I' t' ht', (can γ⁻¹).2.2 t' u fun b => by rw [hu, ht', map_div₀, coreArithmeticDef_1672, coreArithmeticDef_1672], map_mul, map_pow, coreArithmeticDef_1672,
      map_mul, map_pow, he, matrixLinearDef_252, polynomial_rings_eq_lem_4492]
  obtain ⟨P, p1, p2⟩ := mvpoly_poly_nat_deg_le_lem_56 (h.2 I)
  obtain ⟨P', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := mvpoly_poly_nat_deg_le_lem_56 (h'.2 I')
  have matrix_linear_eq_lem_9940 := (core_arithmetic_exists_lem_182 _).symm.trans (SchemesCurvesNs.P.core_arithmetic_eq_lem_18068 I' (Units.mk0 _ core_arithmetic_le_lem_4728)⁻¹ (γ • ξ))
  rw [norm_integral_eq_of_measurable_lem core_arithmetic_le_lem_4728, Units.val_inv_eq_inv_val, Units.val_mk0] at matrix_linear_eq_lem_9940
  have l1 : R ≤ F R := polynomial_rings_le_lem_80 g 0 R
  have sqrtNormIntegralDef : F R ≤ F (F R) := polynomial_rings_le_lem_80 g 0 _
  have d := de T m (F R) (polynomial_rings_le_lem_500 h.1 l1) ξ e t u ge he (matrix_linear_eq_lem_3862
    (fun b' => matrix_linear_eq_lem_7370 (poly_nat_deg_eq_lem_22 b h.1.2.1 (mvpoly_poly_eq_lem_2430 (IsCoreArithmeticEqPred2 b) (I b'.succ)) (mvpoly_poly_eq_lem_2430 (IsCoreArithmeticEqPred2 b) (I 0))
      (by rwa [eval_X]) (by rw [eval_X, eval_X, ht, map_div₀, he, he]; exact div_mul_cancel₀ _ i0)) (polynomial_rings_le_lem_80 g 1 R))
    fun b' => by rw [hu, map_div₀, he, he, matrixLinearDef_252, matrixLinearDef_252]; exact matrix_linear_eq_lem_13836 (matrix_linear_eq_lem_7370 (IsMvpolyPolyCoeffNeZeroPred _ core_arithmetic_le_lem_4728) l1) (I' b'.succ))
  have v0 : e (T.convex_measure_eq_lem_7024 t) ≠ 0 := right_ne_zero_of_mul (e1 ▸ ideal_zmod_eventually_lem)
  refine matrix_linear_prop_of_mvpoly_poly_lem_14 r1 b ((polynomial_rings_le_lem_80 g 1 R).trans sqrtNormIntegralDef) h.1.2.1 h'.1.2.1 h.1.2.2.2.1 h.1.2.2.2.2.1 p1 witt_subspace_eq_lem_336 (matrix_linear_eq_lem_7370 (IsMvpolyPolyCoeffNeZeroPred _ core_arithmetic_le_lem_4728) (l1.trans sqrtNormIntegralDef)) d (I 0) j
    (mul_ne_zero (matrix_linear_eq_lem_9940.trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero core_arithmetic_le_lem_4728)) mvpolyPolyDef_950)) (pow_ne_zero _ i0)) ?_
  simp only [matrix_linear_eq_lem_9940, ← p2, e1, e2, map_div₀, pow_succ _ (T.k * _), inv_pow]
  field_simp
end

section
variable {D D' D'' : PolynomialRingsNs280} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D''.n) (Fin D'.n) ℚ}
theorem core_arithmetic_eq_lem_9512 (y : IsPolynomialRingsEqPred490 D.n ℝ) : mvpoly_poly_eq_lem_4 (β * α) y = mvpoly_poly_eq_lem_4 β (mvpoly_poly_eq_lem_4 α y) := by
  rw [mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, mvpoly_poly_eq_lem_4, mulVec_mulVec]
  exact congrArg (· *ᵥ y) (Matrix.map_mul (f := Rat.castHom ℝ))
theorem matrix_linear_ne_zero_lem_240 (y : IsPolynomialRingsEqPred490 D.n ℝ) : mvpoly_poly_eq_lem_4 (D' := D) 1 y = y := by simp [mvpoly_poly_eq_lem_4]
theorem sum_mem_lem_286 (h : D.Hom D' α) (h' : D'.Hom D'' β) : D.Hom D'' (β * α) :=
  ⟨fun x => by rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, h'.1, mulVec_mulVec, Matrix.mul_assoc],
    fun y k => Set.mem_of_eq_of_mem (core_arithmetic_eq_lem_9512 y) (h'.2 _ (h.2 y k))⟩
theorem witt_subspace_eq_lem_6 (h : D.Hom D' α) : MatrixLinearNs898 D D' α 0 := by
  refine ⟨h.1, ⟨by ext i j; simp [ad, Matrix.mul_apply], le_bot_iff.1 (Submodule.span_le.2 ?_)⟩, fun y k => Set.mem_of_eq_of_mem (add_zero _) (h.2 y k)⟩
  rintro _ ⟨x, -, y, h, rfl⟩
  have k : ∀ x, ∀ z ∈ (⊥ : MatrixLinearNs1520 D'.n), ad D'.L ℚ x *ᵥ z ∈ (⊥ : MatrixLinearNs1520 D'.n) := fun x z u => by
    rw [(Submodule.mem_bot ℚ).1 u, mulVec_zero]; exact zero_mem _
  exact k x y ((show D'.submoduleDef_14 0 ≤ ⊥ from sInf_le ⟨fun x _ => k x, zero_mem _⟩) h)
theorem combinatorics_graph_eq_lem_462 {T : CombinatoricsGraphNs618} (o : ArtinGaloisNs300 T D) {d : ℕ} (h : ArtinGaloisNs3002 D D' d α) {y : IsPolynomialRingsEqPred490 D'.n ℝ} (k : y ∈ D'.X) : ∃ x, mvpoly_poly_eq_lem_4 α (o.pr x) = y := by
  obtain ⟨-, -, β, mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406, -⟩ := h
  obtain ⟨x, e⟩ := o.im.1.ge (mvpoly_poly_eq_lem_1986.2 y k)
  exact ⟨x, by rw [e]; exact (core_arithmetic_eq_lem_9512 y).symm.trans (polynomial_rings_eq_lem_4406 ▸ matrix_linear_ne_zero_lem_240 y)⟩
theorem matrix_linear_eq_lem_4484 {T : CombinatoricsGraphNs618} (o : ArtinGaloisNs300 T D) (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
end

abbrev CoreArithmeticNs646 : PolynomialRingsNs280 := ⟨0, ⟨0, (·.elim0), (·.elim0)⟩, 0, Subsingleton.elim _ _, (congrArg PosDef (Matrix.ext (·.elim0))).mp PosDef.one⟩
theorem matrix_linear_exists_lem_784 (b : ContainsSpecialLinear R) : ArtinGaloisNs818 CoreArithmeticNs646 R := ⟨b, ⟨Nat.zero_le _, (·.elim0)⟩, (·.1.elim0)⟩

variable {F : ℕ → ℕ} {S : WittSubspaceNs1120}
theorem IsConvexMeasureExistsPred2 (N : ExplicitInequalities F S) {D : PolynomialRingsNs280} {M : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (s : ArtinGaloisNs818 D R) (l : ConvexMeasureSitesNs M R) (c : D.CombinatoricsGraphNs366 y) (a : IsArtinGaloisEqPred1018 ℝ R y) :
    ∃ G : (Fin ((S.C CoreArithmeticNs646).r M) → ℂ) × (Fin ((S.C D).r M) → ℂ) → Prop, IsArtinGaloisEqPred1512 (F R) G ∧ (∃ p, G (p, (S.C D).θ M y)) ∧
      ∀ p, G p → ∃ s : ℂ, s ≠ 0 ∧ p.2 = s • (S.C D).θ M y := by
  have e : ∀ u : IsPolynomialRingsEqPred490 CoreArithmeticNs646.n ℝ, submoduleMatrixMatrixDef_2 (0 : Matrix (Fin D.n) (Fin CoreArithmeticNs646.n) ℚ) *ᵥ u + y = y := fun u => by simp [submoduleMatrixMatrixDef_2]
  refine ⟨_, N.matrixLinearDef_1292 CoreArithmeticNs646 D 0 y M M R (matrix_linear_exists_lem_784 s.1) s l l (fun _ j => j.elim0) a ⟨fun _ => Matrix.ext fun _ j => j.elim0,
    ⟨Matrix.ext fun _ j => j.elim0, c.2⟩, fun u _ => Set.mem_of_eq_of_mem (e u) c.1⟩,
    ⟨_, _, mem_connectedComponentIn CoreArithmeticNs646.mem, 1, 1, one_ne_zero, one_ne_zero, by simp only [e, one_smul]; rfl⟩, ?_⟩
  rintro _ ⟨u, -, -, s, -, s0, rfl⟩
  exact ⟨s, s0, by simp only [e]⟩

theorem matrix_linear_eq_lem_6868 (g : PolynomialRingsNs712 F) (N : ExplicitInequalities F S) : IsPolynomialRingsEqPred1466 (IsCombinatoricsGraphLePred60 F) S := fun D M R y s l c a i j => by
  have b : ContainsSpecialLinear (F R) := le_trans s.1 (polynomial_rings_le_lem_80 g 0 R)
  obtain z | z := eq_or_ne ((S.C D).θ M y j) 0
  · rw [z, div_zero]; exact polynomial_rings_le_lem_102 ((IsCoreArithmeticEqPred2 b).trans (abs_exists_lem g 1))
  obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ := IsConvexMeasureExistsPred2 N s l c a
  have n := (Fintype.card_fin _).trans_le (N.nm D M R s l).r
  refine polynomial_rings_le_lem_1476 (deriv_eq_lem_426 b n ((Fintype.card_fin _).trans_le (N.nm CoreArithmeticNs646 M R (matrix_linear_exists_lem_784 s.1) l).r) n g1 (Y := fun _ => True) (fun _ _ _ _ _ => id)
    (ι' := fun (_ : Unit) k => k) (l := j) (w' := fun i => (S.C D).θ M y i / (S.C D).θ M y j) g2 coreArithmeticDef_2204
    ⟨trivial, div_self z, fun _ k l => by ring⟩ (fun w t t0 _ abelianHeightsDef_260 r => funext fun k => ?_) (i, ())) ((polynomial_rings_le_lem_80 g 4 _).trans (abs_exists_lem g 2))
  have := r () k j
  simp only [abelianHeightsDef_260, Pi.smul_apply, smul_eq_mul] at this
  exact eq_div_of_mul_eq z (mul_left_cancel₀ t0 (by linear_combination this))

theorem matrix_linear_exists_of_surj_lem (g : PolynomialRingsNs712 F) (N : ExplicitInequalities F S) (r1 : IsMatrixLinearEqPred1538 F) (no : IsPolynomialRingsExistsPred142 F) (en : IsMatrixLinearExistsPred330 F) (de : IsAnalyticDerivExistsPred F) : IsMatrixLinearEqPred678 (IsCombinatoricsGraphLePred60 F) S := by
  intro R T D D' o α M m h
  obtain ⟨-, s', lv, ms, d, hk⟩ := h.sz
  obtain ⟨a, e, v, -⟩ := h.is.prodDef_104
  obtain ⟨ι, v1, v2⟩ := combinatoricsGraphDef_34 (θ := fun x => (S.C D').θ M (mvpoly_poly_eq_lem_4 α (o.pr x))) e v
  have l1 : R ≤ F R := polynomial_rings_le_lem_80 g 0 R
  have b : ContainsSpecialLinear (F R) := le_trans s'.1 l1
  have n := (Fintype.card_fin _).trans_le (N.nm D' M R s' lv).r
  refine ⟨fun D'' β M' m' γ η h' sq eq j => ?_, fun y c al => ?_⟩
  · obtain ⟨-, s'', matrixLinearDef_832, ms', d', hk'⟩ := h'.sz
    obtain ⟨a', e', v', -⟩ := h'.is.prodDef_104
    obtain ⟨ι', abelianHeightsDef_260, complexAnalyticDef_38⟩ := combinatoricsGraphDef_34 (θ := fun x => (S.C D'').θ M' (mvpoly_poly_eq_lem_4 β (o.pr x))) e' v'
    obtain ⟨ξ, ge⟩ := (no T m R ms.1).2.1
    have ho : D'.Hom D'' η := by
      obtain ⟨-, -, α', mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406, -⟩ := hk
      obtain ⟨_, -, k, -⟩ := (o.inj.2 _).1 ⟨γ, rfl⟩
      have := sum_mem_lem_286 mvpoly_poly_eq_lem_1986 (eq ▸ sum_mem_lem_286 k hk'.2.1)
      rwa [Matrix.mul_assoc, polynomial_rings_eq_lem_4406, Matrix.mul_one] at this
    have mv : ∀ x, submoduleMatrixMatrixDef_2 η *ᵥ mvpoly_poly_eq_lem_4 α (o.pr x) + 0 = mvpoly_poly_eq_lem_4 β (o.pr (γ • x)) := fun x => by
      rw [add_zero, o.eqv, ← core_arithmetic_eq_lem_9512, ← eq, core_arithmetic_eq_lem_9512]; rfl
    have : Countable T.G := o.inj.1.countable (β := Fin D.n → Fin D.n → ℚ)
    have sqrtNormIntegralDef : ∀ j, R ≤ F^[j] R := fun j => Function.id_le_iterate_of_id_le (polynomial_rings_le_lem_80 g 0) j R
    refine polynomial_rings_eq_lem_4984 ((en T m (F^[5] R) (polynomial_rings_le_lem_500 ms.1 (sqrtNormIntegralDef 5)) _).1 ξ ge ?_) (abs_exists_lem g 6)
    rw [matrixLinearDef_252]
    refine tensorLiouvilleDef_6 g r1 de o.can.1 (matrix_linear_le_lem_2462 ms (sqrtNormIntegralDef 2)) (matrix_linear_le_lem_2462 ms' (sqrtNormIntegralDef 2)) ge γ (fun l convexMeasureDef_642 => matrix_linear_eq_lem_7370
      (sum_eq_lem_20 b (ms'.1.2.1.trans l1) n ((Fintype.card_fin _).trans_le (N.nm D'' M' R s'' matrixLinearDef_832).r)
        (N.matrixLinearDef_1292 D' D'' η 0 M M' R s' s'' lv matrixLinearDef_832 sq (fun _ => polynomial_rings_le_lem_102 (IsCoreArithmeticEqPred2 s'.1)) (witt_subspace_eq_lem_6 ho)) (polynomial_rings_le_lem_500 ms'.1 l1).2.2.2.2.2 (ι' := ι') (l := l)
        (ms.1.2.1.trans l1) (ι := ι) ⟨⟨_, norm_integral_eq_of_measurable_lem convexMeasureDef_642⟩, div_self convexMeasureDef_642, _, ⟨_, hk.2.1.2 _ (o.im.1.le ⟨ξ, rfl⟩), 1, 1, one_ne_zero, one_ne_zero, rfl⟩,
          ?_, ?_⟩ ((Set.countable_range fun (δ : T.G) i => polynomial_rings_eq_lem_4492 m' (γ • δ • ξ) i / polynomial_rings_eq_lem_4492 m' (γ • δ • ξ) l).mono ?_)) (polynomial_rings_le_lem_80 g 3 _)) j
    · simp only [one_smul]
      exact v1 ξ
    · have := abelianHeightsDef_260 ((Units.mk0 _ convexMeasureDef_642)⁻¹ • γ • ξ)
      rw [norm_integral_eq_of_measurable_lem convexMeasureDef_642, matrix_linear_eq_lem_4484, ← mv] at this
      simp only [one_smul]
      exact this
    · rintro _ ⟨⟨x', rfl⟩, x1, _, ⟨y, hy, s, s', s0, s1, rfl⟩, k, k'⟩
      obtain ⟨x, rfl⟩ := combinatorics_graph_eq_lem_462 o hk hy
      simp only [mv] at k'
      obtain ⟨t, ht⟩ := v2 ξ x s s0 k
      obtain ⟨t', ht'⟩ := complexAnalyticDef_38 x' _ s' s1 k'
      obtain ⟨δ, rfl⟩ := abelian_heights_le_lem_94 ht.symm
      refine ⟨δ, ((polynomial_rings_exists_lem_338 t' x1).trans (funext fun i => ?_)).symm⟩
      rw [ht', T.polynomialRingsDef_124, T.polynomialRingsDef_124, matrix_linear_exists_lem_1130, matrix_linear_exists_lem_1130, mul_div_mul_left _ _ t.ne_zero]
  · obtain ⟨x, rfl⟩ := combinatorics_graph_eq_lem_462 o hk c.1
    obtain ⟨I, i0, -⟩ := IsSubmoduleAbsExistsPred2 m x
    obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ := IsConvexMeasureExistsPred2 N s' lv c al
    refine ⟨(Units.mk0 _ i0)⁻¹ • x, by rw [matrix_linear_eq_lem_4484], fun j => polynomial_rings_le_lem_1476 (deriv_eq_lem_426 b (ms.1.2.1.trans l1)
      ((Fintype.card_fin _).trans_le (N.nm CoreArithmeticNs646 M R (matrix_linear_exists_lem_784 s'.1) lv).r) n g1 (polynomial_rings_le_lem_500 ms.1 l1).2.2.2.2.2 (ι' := ι) (l := I 0) g2 coreArithmeticDef_2204
      ⟨⟨_, rfl⟩, (congrFun (norm_integral_eq_of_measurable_lem i0) _).trans (div_self i0), by simpa only [matrix_linear_eq_lem_4484] using v1 ((Units.mk0 _ i0)⁻¹ • x)⟩ ?_ j)
      ((polynomial_rings_le_lem_80 g 4 _).trans (abs_exists_lem g 2))⟩
    rintro _ s s0 ⟨x', rfl⟩ x1 k
    obtain ⟨t, ht⟩ := v2 x' x s s0 k
    rw [norm_integral_eq_of_measurable_lem i0, polynomial_rings_exists_lem_338 t x1, ht]

end PureShimuraBounds.M.ComplexAnalyticNs128
