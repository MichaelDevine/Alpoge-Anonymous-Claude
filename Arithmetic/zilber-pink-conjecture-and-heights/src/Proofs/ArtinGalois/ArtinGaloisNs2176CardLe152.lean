import Proofs.PolynomialRings.CoreArithmeticNs3352PolynomialRingsNs1066
import Proofs.MatrixLinear.PolynomialRingsNs274MatrixLinearLe
import Proofs.MatrixLinear.PMono
import Proofs.SchemesCurves.AbelianHeightsNs490ComputableAbsExists
import Proofs.ArtinGalois.ArtinGaloisNs2568Mul
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352.ArtinGaloisNs2176
open MvPolynomial PureShimura PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1968 PolynomialRingsNs274 NumberField

variable {σ τ : Type} [Fintype σ] [Fintype τ] {R R' : ℕ}
theorem card_le_lem_152 (h : Fintype.card σ ≤ R) : diff_deriv_eq_lem ℂ (σ → ℂ) ≤ R := (Fintype.card_congr (Equiv.prodPUnit σ)).trans_le h
theorem artin_galois_le_lem_978 (b : ContainsSpecialLinear R) (k : ℕ) : ContainsSpecialLinear (A k R) := b.trans (matrix_linear_le_lem_576 k R)
theorem abs_eq_lem_924 {x : σ → ℂ} {z : τ → ℂ} (h : ArtinGaloisNs2632 ℂ R x z) (l : R ≤ R') : ArtinGaloisNs2632 ℂ R' x z := fun j => (h j).imp fun _ k => ⟨polynomial_rings_eq_lem_1320 k.1 l, k.2⟩
theorem supp_coeff_iff_of_mvpoly_poly_lem_6 {K : Type} [CommRing K] [Algebra K ℂ] {P : MvPolynomial σ K} (d : P.totalDegree ≤ R)
    (h : ∀ m, PolynomialRingsNs410 R (algebraMap K ℂ (P.coeff m))) : PolynomialRingsNs8 R (map (algebraMap K ℂ) P) :=
  ⟨(Finset.sup_mono (support_map_subset _ P)).trans d, fun m => by rw [coeff_map]; exact h m⟩
theorem artin_galois_eq_of_mvpoly_poly_lem_324 {a a' : (σ → ℂ) × (τ → ℂ)} {w w'} (e : Eqv artinGaloisDef_1422 R w a w' a') {P Q : MvPolynomial (σ ⊕ τ) ℂ} (p : PolynomialRingsNs8 R P) (q : PolynomialRingsNs8 R Q)
    (h : eval (Sum.elim a.1 a.2) P = eval (Sum.elim a.1 a.2) Q) : eval (Sum.elim a'.1 a'.2) P = eval (Sum.elim a'.1 a'.2) Q := by
  let f : σ ⊕ τ → MatrixLinearNs44.ι ℂ ((σ → ℂ) × (τ → ℂ)) := Sum.map (·, ()) (·, ())
  have i : Function.Injective f := (Prod.mk_left_injective ()).sumMap (Prod.mk_left_injective ())
  have k : ∀ (a : (σ → ℂ) × (τ → ℂ)) P, ev a (rename f P) = eval (Sum.elim a.1 a.2) P := fun a P =>
    (eval_rename _ _ _).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  have := (e _ _ (artin_galois_prop_of_mvpoly_poly_lem_46 i p) (artin_galois_prop_of_mvpoly_poly_lem_46 i q)).1
  rw [k, k, k, k] at this
  exact this h
theorem artin_galois_exists_lem_164 (k : IntermediateField ℚ ℂ) (f : FiniteDimensional ℚ k) {x : σ → ℂ} (h : ∀ i, x i ∈ k) : ∃ η, CoreArithmeticNs1650 k η x := by
  classical
  have : Algebra.IsAlgebraic ℤ k := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  obtain ⟨s, s0, hs⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image fun i => (⟨x i, h i⟩ : k))
  have a : ∀ i : Option σ, IsIntegral ℤ (s * i.elim 1 x) := by
    rintro (_ | i)
    · simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := s)
    · simpa using map_isIntegral_int (algebraMap k ℂ) (hs _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  obtain ⟨η, hη⟩ := ((Set.finite_iUnion fun i : Option σ => (minpoly ℤ (s * i.elim 1 x : ℂ)).rootSet_finite ℂ).image norm).bddAbove
  refine ⟨|η|, f, abs_nonneg _, s, Int.cast_ne_zero.2 s0, fun i => ⟨mul_mem (intCast_mem _ s) (by cases i; exacts [one_mem _, h _]), a i,
    fun t => (hη ⟨_, Set.mem_iUnion.2 ⟨i, (minpoly.monic (a i)).mem_rootSet.2 ?_⟩, rfl⟩).trans (by
      linarith [le_abs_self η, Real.add_one_le_exp |η|])⟩⟩
  exact (Polynomial.aeval_algHom_apply t.toRingHom.toIntAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])
theorem artin_galois_mem_lem_948 {k η} {z : τ → ℂ} (h : CoreArithmeticNs1650 k η z) (j : τ) : z j ∈ k ∧ ArtinGaloisNs2100 η (z j) := by
  obtain ⟨-, -, s, a, b⟩ := h
  have c := b none
  rw [Option.elim_none, mul_one] at c
  exact ⟨inv_mul_cancel_left₀ a (z j) ▸ mul_mem (inv_mem c.1) (b (some j)).1, s, a, c.2, (b (some j)).2⟩

theorem IsSubmoduleMatrixMatrixIffPred (cont_eq_lem_72 : K.IsPolynomialRingsEqPred660) (hg : K.FinrankCardStruct) (coreArithmeticDef_224 : SubmoduleMatrixStruct) : FinrankStruct40 := fun κ κ' _ _ R 𝓡 b n n' p x k X f hX h ⟨z, hz⟩ => by
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (cont_eq_lem_72 (κ → ℂ) (κ' → ℂ) R b (card_le_lem_152 n) (card_le_lem_152 n') (fun _ a => ∀ f ∈ 𝓡, aeval (Sum.elim a.1 a.2) f = 0)
    (fun _ a _ a' e h f m => by
      simpa only [eval_map, eval_C, aeval_def] using artin_galois_eq_of_mvpoly_poly_lem_324 e (supp_coeff_iff_of_mvpoly_poly_lem_6 (p f m).1 fun μ => K.P.coeff_ne_zero_lem_18 _ ((p f m).2 μ))
        (mvpoly_poly_le_lem_318 (polynomial_rings_le_lem_102 (PureShimuraBounds.K.P.IsCoreArithmeticEqPred2 b))) (by simpa only [eval_map, eval_C, aeval_def] using h f m)) () x z hz).1
  obtain ⟨η, hη⟩ := artin_galois_exists_lem_164 k f fun i => (h i).1
  obtain ⟨k', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := hg _ _ _ x z k η (artin_galois_le_lem_978 b 2) (n.trans (matrix_linear_le_lem_576 _ _)) (n'.trans (matrix_linear_le_lem_576 _ _)) hη matrix_linear_ne_zero_lem_38
  have := coreArithmeticDef_224 _ _ _ x z X (artin_galois_le_lem_978 b 2) (n.trans (matrix_linear_le_lem_576 _ _)) hX (fun i => (h i).2) matrix_linear_ne_zero_lem_38
  rw [core_arithmetic_le_lem_2860] at linear_recurrence_eq_lem_500 this
  exact ⟨z, k', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320.1, linear_recurrence_eq_lem_500, fun i => ⟨(artin_galois_mem_lem_948 linear_recurrence_eq_lem_320 i).1, this i⟩, matrix_linear_mem_lem_1776⟩

theorem convex_measure_eq_lem_120 {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s K N} (g : CoreArithmeticNs3762.MatrixDetStruct4 C s K N) [FiniteDimensional ℚ K] (p : Fin (C.r 3) → ℂ) :
    {x : g.R →+* ℂ | x ∘ g.f = p}.Finite := by
  have : NumberField K := {}
  have : Finite (𝓞 K →+* ℂ) := .of_injective _ RingHom.toIntAlgHom_injective
  refine (Set.finite_iUnion fun ι : 𝓞 K →+* ℂ => (?_ : {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}.Finite)).subset
    fun x m => Set.mem_iUnion.2 ⟨_, rfl, m⟩
  obtain e | ⟨x₀, a, b⟩ := Set.eq_empty_or_nonempty {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}
  · exact Set.finite_empty.subset e.le
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := g.eta
  refine (AbelianHeightsNs490.fin _ core_arithmetic_eq_lem_20322 x₀).subset fun x m => ?_
  have l : Set.range g.o ∪ Set.range g.f ⊆ x.eqLocus x₀ := Set.union_subset (Set.range_subset_iff.2
    (DFunLike.congr_fun (m.1.trans a.symm))) (Set.range_subset_iff.2 (congrFun (m.2.trans b.symm)))
  exact Subring.closure_le (t := x.eqLocus x₀).2 (Set.insert_subset ((map_units_inv x u).trans
    ((congrArg _ (Subring.closure_le.2 l u1)).trans (map_units_inv x₀ u).symm)) l)

def CoreArithmeticNs4008 (P : σ → MvPolynomial τ ℤ) (a : σ → ℂ) (b : τ → ℂ) : Prop := a = fun l => aeval b (P l)
theorem core_arithmetic_eq_lem_12164 (b : ContainsSpecialLinear R) {S : (τ → ℂ) → Prop} (d : IsArtinGaloisEqPred1512 R S) {P : σ → MvPolynomial τ ℤ} (p : ∀ l, MatrixLinearNs466 R (P l)) :
    IsArtinGaloisEqPred1512 R fun a : (σ → ℂ) × (τ → ℂ) => S a.2 ∧ CoreArithmeticNs4008 P a.1 a.2 := fun _ a _ a' e h => ⟨d _ _ _ _ (matrix_linear_prop_lem_2128 e) h.1, funext fun l => by
  have k : ∀ a : (σ → ℂ) × (τ → ℂ), eval (Sum.elim a.1 a.2) (rename Sum.inr (map (algebraMap ℤ ℂ) (P l))) = aeval a.2 (P l) := fun a => by
    rw [eval_rename, eval_map]; rfl
  have := artin_galois_eq_of_mvpoly_poly_lem_324 e (mvpoly_poly_eq_lem_2430 (K.P.IsCoreArithmeticEqPred2 b) (.inl l)) (artin_galois_prop_of_mvpoly_poly_lem_46 Sum.inr_injective (supp_coeff_iff_of_mvpoly_poly_lem_6 (p l).1 fun μ => polynomial_rings_le_of_abs_lem_8 ((p l).2 μ) (K.P.IsCoreArithmeticEqPred2 b)))
  rw [eval_X, eval_X, k, k] at this
  exact this (congrFun h.2 l)⟩

theorem abs_exists_lem_532 (x : σ → ℂ) {ζ : ℂ} (h : PolynomialRingsNs410 R ζ) : ∃ P : MvPolynomial (MatrixLinearNs44.ι ℂ ((σ → ℂ) × ℂ)) ℂ, PolynomialRingsNs8 R P ∧ ev (x, ζ) P = 0 ∧ ∃ t : ℂ, ev (x, t) P ≠ 0 := by
  classical
  have o := abs_le_lem_52 h
  obtain ⟨p, p0, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h
  let y : MatrixLinearNs44.ι ℂ ((σ → ℂ) × ℂ) := Sum.inr ()
  have k : ∀ t : ℂ, ev (x, t) (∑ i ∈ Finset.range (R + 1), monomial (Finsupp.single y i) (p.coeff i : ℂ)) = Polynomial.aeval t p := fun t => by
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le p1), ev, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [eval_monomial, zsmul_eq_mul]; exact congrArg _ (Finsupp.prod_single_index (h := fun n e => MatrixLinearNs44.e (x, t) n ^ e) (pow_zero _))
  refine ⟨_, ⟨totalDegree_finsetSum_le fun i m => (totalDegree_monomial_le _ _).trans (by simpa [Nat.lt_succ_iff] using m), fun m => ?_⟩,
    (k ζ).trans core_arithmetic_ne_zero_lem_70, not_forall.1 fun z => p0 (Polynomial.map_injective (algebraMap ℤ ℂ) Int.cast_injective (Polynomial.funext fun t => ?_))⟩
  · rw [coeff_sum, Finset.sum_eq_ite (m y) fun i _ n => by
      rw [coeff_monomial, if_neg fun e => n (by rw [← e, Finsupp.single_eq_same])], coeff_monomial]
    split_ifs
    exacts [polynomial_rings_le_of_abs_lem_8 (p2 _) o, polynomial_rings_le_lem_102 o, polynomial_rings_le_lem_102 o]
  · rw [Polynomial.eval_map_algebraMap, ← k, z]; simp

theorem gen (hg : K.FinrankCardStruct) (pt : IsPolynomialRingsExistsPred100) : PolynomialRingsNs1888 := fun D C s K N g R fd b r matrix_linear_le_lem_2338 ζ ⟨n, υ, _, z, _, _, e, _⟩ a => by
  have nR : n ≤ R := by simpa using z.1
  refine ⟨n, nR, υ, fun S h a => Subring.closure_le.2 (Set.range_subset_iff.2 h) (z.2.1.ge trivial), fun x y E k η o i ⟨val_fld_3528, t, t0, hs⟩ => ?_⟩
  obtain ⟨m, -, f, -⟩ := g.fr x y E o
  obtain ⟨k', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := hg _ _ (A 4 R) (x ∘ g.f) (fun i : Option _ => i.elim ζ (x ∘ υ)) k η (artin_galois_le_lem_978 b 4) (by simpa using r.trans (matrix_linear_le_lem_576 4 R))
    (by simpa using (nR.trans_lt (lt_ack_right 6 R)).trans_le (mono_eq_lem_126 (by omega : 1 ≤ 4) R)) ⟨i.2.1, val_fld_3528, t * C.θ 3 y g.i,
    mul_ne_zero t0 fun e => (C.base 3 three_pos dvd_rfl).1.model.ne y m (funext fun j => by rw [← f, e, mul_zero]; rfl),
    Option.forall.2 ⟨by simpa using hs _, fun j => by
      rw [show t * C.θ 3 y g.i * (some j).elim 1 (x ∘ g.f) = t * C.θ 3 y j from (mul_assoc _ _ _).trans
        (congrArg _ ((mul_comm _ _).trans (f j)))]
      exact hs j⟩⟩ (by
      rintro ⟨_ | j, _⟩
      exacts [abs_exists_lem_532 _ (polynomial_rings_le_lem_1476 a (matrix_linear_le_lem_576 4 R)), pt D C s K N g R fd b r matrix_linear_le_lem_2338 n υ z e x (j, ())])
  rw [core_arithmetic_le_lem_2860] at linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
  exact ⟨k', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_320.1, linear_recurrence_eq_lem_500, artin_galois_mem_lem_948 linear_recurrence_eq_lem_320⟩
end PureShimuraBounds.CoreArithmeticNs3352.ArtinGaloisNs2176
