import Proofs.PolynomialRings.AnySectorSector

noncomputable section
namespace Arithmetic2.Deduction.AnySector
open MvPolynomial Arithmetic2.Deduction.BinaryValues Arithmetic2.Deduction.SectorPacking

namespace PolynomialRingsNs1854

def matrix_linear_prop_of_mvpoly_poly_lem_16 {K : Type*} [CommRing K] (a b c d : K) : Fin 2 → MvPolynomial (Fin 2) K :=
  ![C a * X 0 + C b * X 1, C c * X 0 + C d * X 1]

@[simp] theorem polynomial_rings_eq_lem_5154 {K : Type*} [CommRing K] (a b c d : K) (x : Fin 2 → K) :
    eval x (matrix_linear_prop_of_mvpoly_poly_lem_16 a b c d 0) = a * x 0 + b * x 1 := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16]

@[simp] theorem polynomial_rings_eq_lem_5900 {K : Type*} [CommRing K] (a b c d : K) (x : Fin 2 → K) :
    eval x (matrix_linear_prop_of_mvpoly_poly_lem_16 a b c d 1) = c * x 0 + d * x 1 := by
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_526 {K : Type*} [CommRing K] (x : Fin 2 → K) (T : Fin 2 → MvPolynomial (Fin 2) K)
    (p : MvPolynomial (Fin 2) K) : eval x (aeval T p) = eval (fun i => eval x (T i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add (aeval T), map_add (eval x), hp, hq, map_add]
  | mul_X p i hp => rw [map_mul (aeval T), map_mul (eval x), hp, aeval_X, map_mul, eval_X]

theorem mvpoly_poly_eq_lem_1676 {K : Type*} [CommRing K] [IsDomain K] [Infinite K] (a b c d a' b' c' d' : K)
    (h : ∀ x y : K, a * (a' * x + b' * y) + b * (c' * x + d' * y) = x ∧
      c * (a' * x + b' * y) + d * (c' * x + d' * y) = y) :
    (aeval (matrix_linear_prop_of_mvpoly_poly_lem_16 a' b' c' d')).comp (aeval (matrix_linear_prop_of_mvpoly_poly_lem_16 a b c d)) = AlgHom.id K (MvPolynomial (Fin 2) K) := by
  refine MvPolynomial.algHom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;>
    refine MvPolynomial.funext fun x => ?_ <;>
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, polynomial_rings_eq_of_mvpoly_poly_lem_526, polynomial_rings_eq_lem_5154,
      polynomial_rings_eq_lem_5900, eval_X]
  · exact (h (x 0) (x 1)).1
  · exact (h (x 0) (x 1)).2

theorem mvpoly_poly_tot_deg_le_lem_136 {K : Type*} [CommRing K] [Nontrivial K] (a : K) (j : Fin 2) :
    (C a * X j : MvPolynomial (Fin 2) K).totalDegree ≤ 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

theorem mvpoly_poly_tot_deg_le_lem_178 {K : Type*} [CommRing K] [Nontrivial K] (a b c d : K) (i : Fin 2) :
    (matrix_linear_prop_of_mvpoly_poly_lem_16 a b c d i).totalDegree ≤ 1 := by
  fin_cases i <;>
    exact (totalDegree_add _ _).trans (max_le (mvpoly_poly_tot_deg_le_lem_136 _ _) (mvpoly_poly_tot_deg_le_lem_136 _ _))

theorem tot_deg_le_of_mvpoly_poly_lem_124 {K : Type*} [CommRing K] [Nontrivial K]
    (T : Fin 2 → MvPolynomial (Fin 2) K) (hT : ∀ i, (T i).totalDegree ≤ 1)
    (f : MvPolynomial (Fin 2) K) : (aeval T f).totalDegree ≤ f.totalDegree := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine le_trans ?_ (le_totalDegree hd)
  rw [Finsupp.prod, Finsupp.sum]
  refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (d i) (hT i))

theorem det_abs_lt_lem (p : ArtinGaloisNs1844) : (p.a * p.d - p.b * p.c) * (p.a * p.d - p.b * p.c) = 1 := by
  rcases p.det with h | h <;> rw [h] <;> norm_num

theorem polynomial_rings_eq_lem_3166 {R : Type*} [CommRing R] (p : ArtinGaloisNs1844) :
    ((p.a : R) * p.d - p.b * p.c) * ((p.a : R) * p.d - p.b * p.c) = 1 := by
  have h := congrArg (Int.cast : ℤ → R) (det_abs_lt_lem p)
  push_cast at h
  exact h

def polynomialRingsDef_84 (p : ArtinGaloisNs1844) (w : ℤ × ℤ) : ℤ × ℤ :=
  ((p.a * p.d - p.b * p.c) * (p.d * w.1 - p.b * w.2), (p.a * p.d - p.b * p.c) * (p.a * w.2 - p.c * w.1))

theorem polynomial_rings_eq_lem_6234 (p : ArtinGaloisNs1844) (w : ℤ × ℤ) :
    p.a * (polynomialRingsDef_84 p w).1 + p.b * (polynomialRingsDef_84 p w).2 = w.1 ∧ p.c * (polynomialRingsDef_84 p w).1 + p.d * (polynomialRingsDef_84 p w).2 = w.2 :=
  ⟨by simp only [polynomialRingsDef_84]; linear_combination w.1 * det_abs_lt_lem p,
    by simp only [polynomialRingsDef_84]; linear_combination w.2 * det_abs_lt_lem p⟩

theorem inj_eq_lem_248 (p : ArtinGaloisNs1844) : Function.Injective (polynomialRingsDef_84 p) := fun w w' h => by
  have h1 := polynomial_rings_eq_lem_6234 p w
  have h2 := polynomial_rings_eq_lem_6234 p w'
  rw [h] at h1
  exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)

theorem polynomial_rings_mem_lem_160 {p : ArtinGaloisNs1844} {w : ℤ × ℤ} (hw : ((w.1 : ℚ), (w.2 : ℚ)) ∈ IsAbsLePred38 p.α) :
    (((polynomialRingsDef_84 p w).1 : ℚ), ((polynomialRingsDef_84 p w).2 : ℚ)) ∈ p.set := by
  have h := polynomial_rings_eq_lem_6234 p w
  have e1 : (p.a : ℚ) * ((polynomialRingsDef_84 p w).1 : ℚ) + p.b * ((polynomialRingsDef_84 p w).2 : ℚ) = w.1 := by exact_mod_cast h.1
  have e2 : (p.c : ℚ) * ((polynomialRingsDef_84 p w).1 : ℚ) + p.d * ((polynomialRingsDef_84 p w).2 : ℚ) = w.2 := by exact_mod_cast h.2
  show ((p.a : ℚ) * _ + p.b * _, (p.c : ℚ) * _ + p.d * _) ∈ IsAbsLePred38 p.α
  rw [e1, e2]
  exact hw

def polynomialRingsDef_950 (p : ArtinGaloisNs1844) : Fin 2 → BinaryPolynomial := matrix_linear_prop_of_mvpoly_poly_lem_16 (p.a : ℚ) p.b p.c p.d

def polynomialRingsDef_198 (p : ArtinGaloisNs1844) : Fin 2 → BinaryPolynomial :=
  matrix_linear_prop_of_mvpoly_poly_lem_16 (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.d) (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.b))
    (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.c)) (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.a)

theorem polynomial_rings_eq_lem_102 (p : ArtinGaloisNs1844) : (aeval (polynomialRingsDef_198 p)).comp (aeval (polynomialRingsDef_950 p)) = AlgHom.id ℚ BinaryPolynomial :=
  mvpoly_poly_eq_lem_1676 _ _ _ _ _ _ _ _ fun x y => by
    push_cast
    exact ⟨by linear_combination x * polynomial_rings_eq_lem_3166 (R := ℚ) p,
      by linear_combination y * polynomial_rings_eq_lem_3166 (R := ℚ) p⟩

theorem polynomial_rings_eq_lem_1574 (p : ArtinGaloisNs1844) : (aeval (polynomialRingsDef_950 p)).comp (aeval (polynomialRingsDef_198 p)) = AlgHom.id ℚ BinaryPolynomial :=
  mvpoly_poly_eq_lem_1676 _ _ _ _ _ _ _ _ fun x y => by
    push_cast
    exact ⟨by linear_combination x * polynomial_rings_eq_lem_3166 (R := ℚ) p,
      by linear_combination y * polynomial_rings_eq_lem_3166 (R := ℚ) p⟩

def subst (p : ArtinGaloisNs1844) : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial :=
  AlgEquiv.ofAlgHom (aeval (polynomialRingsDef_198 p)) (aeval (polynomialRingsDef_950 p)) (polynomial_rings_eq_lem_102 p) (polynomial_rings_eq_lem_1574 p)

theorem polynomial_rings_eq_lem_7406 (p : ArtinGaloisNs1844) (z : ℚ × ℚ) : CombinatoricsGraphNs350 (subst p) z =
    ((((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.d) * z.1 + (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.b)) * z.2,
      (-(((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.c)) * z.1 + (((p.a * p.d - p.b * p.c : ℤ) : ℚ) * p.a) * z.2) := by
  simp only [CombinatoricsGraphNs350, subst, AlgEquiv.ofAlgHom_apply, aeval_X, ev, polynomialRingsDef_198, polynomial_rings_eq_lem_5154, polynomial_rings_eq_lem_5900]
  simp

theorem polynomial_rings_eq_lem_576 (p : ArtinGaloisNs1844) (w : ℤ × ℤ) :
    CombinatoricsGraphNs350 (subst p) ((w.1 : ℚ), (w.2 : ℚ)) = (((polynomialRingsDef_84 p w).1 : ℚ), ((polynomialRingsDef_84 p w).2 : ℚ)) := by
  rw [polynomial_rings_eq_lem_7406]
  refine Prod.ext ?_ ?_ <;> simp only [polynomialRingsDef_84] <;> push_cast <;> ring

theorem tot_deg_eq_lem_34 (p : ArtinGaloisNs1844) (f : BinaryPolynomial) : (subst p f).totalDegree = f.totalDegree := by
  refine le_antisymm (tot_deg_le_of_mvpoly_poly_lem_124 _ (mvpoly_poly_tot_deg_le_lem_178 _ _ _ _) f) ?_
  have h : aeval (polynomialRingsDef_950 p) (subst p f) = f := AlgHom.congr_fun (polynomial_rings_eq_lem_1574 p) f
  calc f.totalDegree = (aeval (polynomialRingsDef_950 p) (subst p f)).totalDegree := by rw [h]
    _ ≤ (subst p f).totalDegree := tot_deg_le_of_mvpoly_poly_lem_124 _ (mvpoly_poly_tot_deg_le_lem_178                     _ _ _ _) _

theorem polynomial_rings_exists_lem_50 (p : ArtinGaloisNs1844) : CombinatoricsGraphNs350 (subst p) 0 = 0 := by
  rw [polynomial_rings_eq_lem_7406]
  simp

theorem polynomial_rings_eq_lem_5360 (p : ArtinGaloisNs1844) (z : ℤ × ℤ) :
    ∃ w : ℤ × ℤ, CombinatoricsGraphNs350 (subst p) ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)) := by
  refine ⟨(p.a * z.1 + p.b * z.2, p.c * z.1 + p.d * z.2), ?_⟩
  rw [polynomial_rings_eq_lem_7406]
  refine Prod.ext ?_ ?_ <;> push_cast
  · linear_combination (z.1 : ℚ) * polynomial_rings_eq_lem_3166 (R := ℚ) p
  · linear_combination (z.2 : ℚ) * polynomial_rings_eq_lem_3166 (R := ℚ) p

theorem polynomial_rings_lt_lem_104 (p : ArtinGaloisNs1844) : p.set ⊆ CombinatoricsGraphNs350 (subst p) '' IsAbsLePred38 p.α := by
  intro z hz
  refine ⟨((p.a : ℚ) * z.1 + p.b * z.2, (p.c : ℚ) * z.1 + p.d * z.2), hz, ?_⟩
  rw [polynomial_rings_eq_lem_7406]
  refine Prod.ext ?_ ?_ <;> push_cast
  · linear_combination z.1 * polynomial_rings_eq_lem_3166 (R := ℚ) p
  · linear_combination z.2 * polynomial_rings_eq_lem_3166 (R := ℚ) p

theorem polynomial_rings_le_lem_298 {q α : ℝ} (hq : 0 < q) (h_step_hyp_47564 : q ≤ α) : IsAbsLePred38 q ⊆ IsAbsLePred38 α := by
  rintro z ⟨h0, h1⟩
  have h_deriv_hyp_28 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
  have hx : (0 : ℝ) ≤ z.1 := by nlinarith
  exact ⟨h0, h1.trans (mul_le_mul_of_nonneg_right h_step_hyp_47564 hx)⟩

theorem polynomial_rings_prop_of_tot_deg_abs_lem (hR : IsTotDegLePred6) (hC : IsAbsMemPred48) {g : BinaryPolynomial} {α : ℝ}
    (hinj : Set.InjOn (val g) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsAbsLePred38 α})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsAbsLePred38 α → 0 ≤ val g z) (hnt : ¬ CoreArithmeticNs198 g)
    (hd : 3 ≤ g.totalDegree) {q : ℚ} (hq : 0 < q) (h_step_hyp_47564 : (q : ℝ) ≤ α) : IsAbsEqZeroPred28 g (IsAbsLePred38 q) := by
  have hsub := polynomial_rings_le_lem_298 (by exact_mod_cast hq) h_step_hyp_47564
  rcases hR g q hq hd with h | h | h | ⟨-, hb⟩
  · exact h
  · exact (hC g _ h (hinj.mono fun z hz => hsub hz)).elim
  · exact absurd h hnt
  · exact absurd ⟨1, 0, one_pos, fun z hz _ _ => hnn z (hsub hz)⟩ hb

theorem polynomial_rings_prop_of_tot_deg_abs_lem_2 (hL : IsAbsLePred84) (hR : IsTotDegLePred6) (hY : ConvexMeasureNs108) (hC : IsAbsMemPred48)
    {g : BinaryPolynomial} {α : ℝ} (hα : 0 < α)
    (hinj : Set.InjOn (val g) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsAbsLePred38 α})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsAbsLePred38 α → 0 ≤ val g z) (hnt : ¬ CoreArithmeticNs198 g)
    (hd : 3 ≤ g.totalDegree) : IsAbsEqZeroPred28 g (IsAbsLePred38 α) := by
  by_cases hirr : Irrational α
  · obtain ⟨κ, c, hκ, hc, hs⟩ := (hY g α⁻¹ hd (inv_pos.2 hα) hirr.inv).resolve_right hnt
    have hak : 0 < α⁻¹ + κ := by positivity
    obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := exists_rat_btwn
      (show (α⁻¹ + κ)⁻¹ < α by rw [inv_lt_comm₀ hak hα]; linarith)
    obtain ⟨A, hA⟩ := exists_rat_gt c
    have hq : (0 : ℝ) < q := (inv_pos.2 hak).trans polynomial_rings_eq_lem_774
    have hq3 : 1 < (q : ℝ) * (α⁻¹ + κ) := by
      have := mul_lt_mul_of_pos_right polynomial_rings_eq_lem_774 hak
      rwa [inv_mul_cancel₀ hak.ne'] at this
    refine (hL g).1 _ _ ?_ ((hL g).2.1 _ _
      (polynomial_rings_prop_of_tot_deg_abs_lem hR hC hinj hnn hnt hd (by exact_mod_cast hq) norm_le_lem_540.le)
      ((hL g).2.1 _ _ hs ((hL g).2.2 A).2))
    rintro z ⟨h0, h1⟩
    have h_deriv_hyp_28 : (0 : ℝ) ≤ z.2 := by exact_mod_cast h0
    by_cases hz : (z.2 : ℝ) ≤ c
    · refine Or.inr (Or.inr ?_)
      show |z.2| ≤ A
      rw [abs_of_nonneg h0]
      exact_mod_cast hz.trans hA.le
    by_cases hz' : (z.2 : ℝ) ≤ q * z.1
    · exact Or.inl ⟨h0, hz'⟩
    rw [not_le] at hz hz'
    refine Or.inr (Or.inl ⟨?_, hz⟩)
    simp only [Rat.cast_one, Real.rpow_one]
    have e1 : α⁻¹ * z.2 ≤ z.1 := by rwa [inv_mul_le_iff₀ hα]
    have e2 : (q : ℝ) * (z.1 - (α⁻¹ + κ) * z.2) < 0 := by nlinarith
    have matrix_linear_eq_lem_9940 : (z.1 : ℝ) - (α⁻¹ + κ) * z.2 < 0 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    rw [abs_of_nonneg (sub_nonneg.2 e1)]
    linarith
  · obtain ⟨q, rfl⟩ : ∃ q : ℚ, (q : ℝ) = α := Set.mem_range.1 (not_not.1 hirr)
    exact polynomial_rings_prop_of_tot_deg_abs_lem hR hC hinj hnn hnt hd (by exact_mod_cast hα) le_rfl

theorem polynomial_rings_prop_of_tot_deg_abs_lem_4 (hL : IsAbsLePred84) (h_le_hyp_5486 : IsMatrixLinearExistsPred6) (hR : IsTotDegLePred6) (hY : ConvexMeasureNs108)
    (hC : IsAbsMemPred48) {f : BinaryPolynomial} {S : Set (ℚ × ℚ)} (hnt : ¬ CoreArithmeticNs198 f)
    (hinj : Set.InjOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S})
    (hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → 0 ≤ val f z) (hd : 3 ≤ f.totalDegree)
    (p : ArtinGaloisNs1844) (hp : p.set ⊆ S) : IsAbsEqZeroPred28 f p.set := by
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_12, -, -, h_step_hyp_14172, -, -, mvpoly_poly_submodule_exists_lem_6⟩ := h_le_hyp_5486 (subst p) f (IsAbsLePred38 p.α) (polynomial_rings_exists_lem_50 p)
  have zmodDef_48 : ∀ w : ℤ × ℤ, val (subst p f) w = val f (polynomialRingsDef_84 p w) := fun w => by
    show ev (subst p f) _ = ev f _
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, polynomial_rings_eq_lem_576]
  refine (hL f).1 _ _ (polynomial_rings_lt_lem_104 p) (mvpoly_poly_submodule_exists_lem_6 (polynomial_rings_eq_lem_5360 p)
    (polynomial_rings_prop_of_tot_deg_abs_lem_2 hL hR hY hC p.pos ?_ ?_ (fun h => hnt (h_step_hyp_14172 h)) (by rw [tot_deg_eq_lem_34]; exact hd)))
  · intro w hw w' hw' h
    rw [zmodDef_48, zmodDef_48] at h
    exact inj_eq_lem_248 p (hinj (hp (polynomial_rings_mem_lem_160 hw)) (hp (polynomial_rings_mem_lem_160 hw')) h)
  · intro w hw
    rw [zmodDef_48]
    exact hnn _ (hp (polynomial_rings_mem_lem_160 hw))

end PolynomialRingsNs1854

open PolynomialRingsNs1854 in
theorem polynomial_rings_eq_lem_3932 : IsPolynomialRingsEqPred1540 := by
  intro hL h_le_hyp_5486 hR hY hC hT hF f S hS hP hd
  obtain ⟨P, -, h_step_hyp_36616⟩ := hS
  have hnt : ¬ CoreArithmeticNs198 f := fun ht => by
    obtain ⟨n, hn⟩ := hF f (hT f ht)
    obtain ⟨z, -, hz⟩ := hP.surjOn ⟨n, rfl⟩
    exact hn ⟨z, hz⟩
  have hnn : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → 0 ≤ val f z := fun z hz => by
    obtain ⟨n, hn⟩ := hP.mapsTo hz
    rw [← hn]
    exact Nat.cast_nonneg n
  have hU : ∀ Q : List ArtinGaloisNs1844, (∀ p ∈ Q, p.set ⊆ S) → IsAbsEqZeroPred28 f {z | ∃ p ∈ Q, z ∈ p.set} := by
    intro Q
    induction Q with
    | nil => exact fun _ => (hL f).1 _ _ (fun z hz => by simp at hz) ((hL f).2.2 0).1
    | cons p Q ih =>
      intro hQ
      refine (hL f).1 _ _ ?_ ((hL f).2.1 _ _ (polynomial_rings_prop_of_tot_deg_abs_lem_4 hL h_le_hyp_5486 hR hY hC hnt hP.injOn hnn hd p
        (hQ p List.mem_cons_self)) (ih fun q hq => hQ q (List.mem_cons_of_mem _ hq)))
      rintro z ⟨q, hq, hz⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact Or.inl hz
      · exact Or.inr ⟨q, hq, hz⟩
  exact (hL f).1 _ _ (fun z hz => (h_step_hyp_36616 z).1 hz) (hU P fun p hp z hz => (h_step_hyp_36616 z).2 ⟨p, hp, hz⟩)

end Arithmetic2.Deduction.AnySector
