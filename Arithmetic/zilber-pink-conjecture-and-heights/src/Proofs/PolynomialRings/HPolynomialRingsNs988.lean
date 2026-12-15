import Proofs.CombinatoricsGraph.MatrixLinearNs1568MatrixLinearNs1520
import Proofs.ArtinGalois.FArtinGaloisEq
import Proofs.MatrixLinear.KCoreArithmeticNs2824
import Proofs.CoreArithmetic.CoreArithmeticNs186PolyIdealPrime

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Q.H
open MvPolynomial PureShimuraBounds.K PureShimuraBounds.MatrixLinearNs1644 PureShimuraBounds.B.MatrixLinearNs1568 Set Pointwise
variable {B : Type} {r N : ℕ} (X : Set B) (φ : B → Fin r → ℂ)
def PolynomialRingsNs988 (𝒢 : Set (MvPolynomial (Fin r) ℂ)) : Set B := {y ∈ X | ∀ P ∈ 𝒢, ∀ s : ℂ, s ≠ 0 → eval (s • φ y) P = 0}
def ArtinGaloisNs2926 (W : Set B) : Set (Fin r → ℂ) := {x | ∃ y ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • φ y}
abbrev mvpolyPolyDef_780 (W : Set B) := vanishingIdeal ℂ (ArtinGaloisNs2926 φ W)
variable {X φ} {W Z : Set B} {𝒢 𝒢' : Set (MvPolynomial (Fin r) ℂ)} {P f g : MvPolynomial (Fin r) ℂ} {x x' : Fin r → ℂ}
  {p : Ideal (MvPolynomial (Fin r) ℂ)}
theorem polynomial_rings_ne_zero_lem_26 : P ∈ mvpolyPolyDef_780 φ W ↔ ∀ y ∈ W, ∀ s : ℂ, s ≠ 0 → eval (s • φ y) P = 0 :=
  ⟨fun h y u s s0 => h _ ⟨y, u, s, s0, rfl⟩, fun h _ ⟨y, u, s, s0, e⟩ => (congrArg (eval · P) e).trans (h y u s s0)⟩
theorem polynomial_rings_le_lem_978 (h : W ⊆ Z) : mvpolyPolyDef_780 φ Z ≤ mvpolyPolyDef_780 φ W := fun _ a => polynomial_rings_ne_zero_lem_26.2 fun y u => polynomial_rings_ne_zero_lem_26.1 a y (h u)
theorem polynomial_rings_le_lem_226 (h : 𝒢 ⊆ 𝒢') : PolynomialRingsNs988 X φ 𝒢' ⊆ PolynomialRingsNs988 X φ 𝒢 := fun _ a => ⟨a.1, fun P b => a.2 P (h b)⟩
theorem polynomial_rings_le_lem_328 (x : W ⊆ X) (h : p ≤ mvpolyPolyDef_780 φ W) : W ⊆ PolynomialRingsNs988 X φ p := fun y u => ⟨x u, fun _ a => polynomial_rings_ne_zero_lem_26.1 (h a) y u⟩
theorem ideal_subset_lem_2 (h : mvpolyPolyDef_780 φ (PolynomialRingsNs988 X φ 𝒢) ≤ p) : PolynomialRingsNs988 X φ p ⊆ PolynomialRingsNs988 X φ 𝒢 := polynomial_rings_le_lem_226 fun P a => h (polynomial_rings_ne_zero_lem_26.2 fun _ u => u.2 P a)
theorem ideal_prime_subset_lem (h : p = Ideal.span 𝒢) : PolynomialRingsNs988 X φ 𝒢 ⊆ PolynomialRingsNs988 X φ p := polynomial_rings_le_lem_328 (sep_subset _ _) (h.le.trans (Ideal.span_le.2 fun P a =>
  polynomial_rings_ne_zero_lem_26.2 fun _ u => u.2 P a))
theorem card_abs_prod_le_lem (n : W.Nonempty) (x : W ⊆ X) (h : ∀ f g, W ⊆ PolynomialRingsNs988 X φ {f} ∪ PolynomialRingsNs988 X φ {g} → W ⊆ PolynomialRingsNs988 X φ {f} ∨ W ⊆ PolynomialRingsNs988 X φ {g}) : (mvpolyPolyDef_780 φ W).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun a => n.elim fun y u => by simpa using polynomial_rings_ne_zero_lem_26.1 a y u 1 one_ne_zero, fun {f g} a =>
    (h f g fun y u => ?_).imp (fun l => polynomial_rings_ne_zero_lem_26.2 fun y u => (l u).2 f rfl) fun l => polynomial_rings_ne_zero_lem_26.2 fun y u => (l u).2 g rfl⟩
  have k : ∀ (P : MvPolynomial (Fin r) ℂ) s, (aeval (fun i => Polynomial.C (φ y i) * Polynomial.X) P).eval s = eval (s • φ y) P := fun P s => by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q a b => rw [map_add, Polynomial.eval_add, a, b, map_add]
    | mul_X p i a => rw [map_mul, Polynomial.eval_mul, a, map_mul, aeval_X, eval_X, Polynomial.eval_C_mul, Polynomial.eval_X, mul_comm _ s]; rfl
  have z : ∀ f, aeval (fun i => Polynomial.C (φ y i) * Polynomial.X) f = 0 → y ∈ PolynomialRingsNs988 X φ {f} := fun f e =>
    ⟨x u, fun P a s _ => by rw [← k, a, e, Polynomial.eval_zero]⟩
  exact (mul_eq_zero.1 ((map_mul _ _ _).symm.trans (Polynomial.funext fun s => (k _ s).trans
    ((polynomial_rings_eq_zero_of_mvpoly_poly_lem_64 (polynomial_rings_ne_zero_lem_26.1 a y u) s).trans Polynomial.eval_zero.symm)))).imp (z f) (z g)
theorem det_deriv_eq_zero_lem (l : 1 ≤ N) (e : Eqv artinGaloisDef_1422 N () x () x') (h : PolynomialRingsNs8 N P) : eval x P = 0 ↔ eval x' P = 0 := by
  have k : ∀ x : Fin r → ℂ, ev x (rename (fun i => (i, ())) P : MvPolynomial (Fin r × Unit) ℂ) = eval x P := fun x => eval_rename _ _ _
  have := e _ 0 (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h) ⟨Nat.zero_le _, fun _ => PolynomialRingsNs274.polynomial_rings_le_lem_102 l⟩
  rwa [k, k, ev, ev, map_zero, map_zero] at this
theorem polynomial_rings_mem_lem_532 (l : 1 ≤ N) (d : IsArtinGaloisEqPred1512 N (· ∈ ArtinGaloisNs2926 φ X)) (h : ∀ P ∈ 𝒢, PolynomialRingsNs8 N P) : IsArtinGaloisEqPred1512 N (· ∈ ArtinGaloisNs2926 φ (PolynomialRingsNs988 X φ 𝒢)) := by
  rintro _ _ _ x' e ⟨y, u, s, s0, rfl⟩
  obtain ⟨y', u', s', s1, rfl⟩ := d _ _ _ _ e ⟨y, u.1, s, s0, rfl⟩
  refine ⟨y', ⟨u', fun P a t t0 => ?_⟩, s', s1, rfl⟩
  have := (poly_eq_lem_2 P (s' • φ y')).2 (fun n k => (det_deriv_eq_zero_lem l e ⟨(homogeneousComponent_isHomogeneous n P).totalDegree_le.trans (k.trans (h P a).1),
    fun m => by
      rw [coeff_homogeneousComponent]
      split_ifs
      exacts [(h P a).2 m, PolynomialRingsNs274.polynomial_rings_le_lem_102 l]⟩).1 ((poly_eq_lem_2 P (s • φ y)).1 (fun t t0 => by
        rw [smul_smul]; exact u.2 P a _ (mul_ne_zero t0 s0)) n k)) _ (div_ne_zero t0 s1)
  rwa [smul_smul, div_mul_cancel₀ _ s1] at this
theorem ideal_prime_card_le_lem (σ : Type) [Fintype σ] : diff_deriv_eq_lem ℂ (σ → ℂ) = Fintype.card σ := (Fintype.card_congr (β := σ × Unit) (Equiv.refl _)).trans (by simp)
theorem complex_analytic_eq_lem_98 (b : ContainsSpecialLinear N) (c : r ≤ N) (d : IsArtinGaloisEqPred1512 N (· ∈ ArtinGaloisNs2926 φ W)) (h : p ∈ insert (mvpolyPolyDef_780 φ W) (mvpolyPolyDef_780 φ W).minimalPrimes) :
    p = Ideal.span {f ∈ p | PolynomialRingsNs8 (A 11 N) f} := by
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (diff_deriv_eq_lem ℂ (Fin r → ℂ)) 0 := ⟨((ideal_prime_card_le_lem _).trans (Fintype.card_fin r)).trans_le c⟩
  have := ((CoreArithmeticNs186.polyIdealPrimeDef Unit (Fin r) (A 2 N) (fun a => a.2 ∈ ArtinGaloisNs2926 φ W) () (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b) (absDef (coreArithmeticDef_2880 b) _ 2) ((Fintype.card_fin r).le.trans (ArtinGaloisNs2270.IsIdealAbsExistsPred c))
    (CoreArithmeticNs2824.up (j := 2) ((CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) d).comp (Unit × (Fin r → ℂ)) Prod.snd _)).h).2 p h).2 (·.elim)
  rwa [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at this
variable {C : Set B → Prop} (cl : ∀ 𝒢, C (PolynomialRingsNs988 X φ 𝒢)) (submoduleDef_248 : ∀ V, C V → ∃ 𝒢, V = PolynomialRingsNs988 X φ 𝒢)
include cl submoduleDef_248
theorem complex_analytic_eq_zero_of_mvpoly_poly_lem_12 (x : Z ⊆ X) (m : p ∈ (mvpolyPolyDef_780 φ Z).minimalPrimes) (n : (PolynomialRingsNs988 X φ p).Nonempty) : MatrixLinearNs1520 C (PolynomialRingsNs988 X φ p) := by
  classical
  refine ⟨cl _, n, fun U V a b l => by_contra fun k => ?_⟩
  obtain ⟨𝒜, rfl⟩ := submoduleDef_248 U a
  obtain ⟨ℬ, rfl⟩ := submoduleDef_248 V b
  obtain ⟨f, f1, f2⟩ := not_subset.1 fun h => k (.inl (polynomial_rings_le_lem_226 h))
  obtain ⟨g, g1, g2⟩ := not_subset.1 fun h => k (.inr (polynomial_rings_le_lem_226 h))
  obtain ⟨T, t⟩ : ∃ T : Finset (Ideal _), ∀ q, q ∈ T ↔ q ≠ p ∧ q ∈ (mvpolyPolyDef_780 φ Z).minimalPrimes :=
    ⟨(Ideal.finite_minimalPrimes_of_isNoetherianRing _ (mvpolyPolyDef_780 φ Z)).toFinset.erase p, fun q => by rw [Finset.mem_erase, Finite.mem_toFinset]⟩
  have : Ideal.span {f * g} ⊓ T.inf id ≤ p := le_trans (fun u h => polynomial_rings_ne_zero_lem_26.2 fun y o => by
    have o' := singleton_subset_iff.2 o
    have := card_abs_prod_le_lem (φ := φ) (singleton_nonempty y) (o'.trans x) fun _ _ => by simp only [singleton_subset_iff]; exact id
    obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := Ideal.exists_minimalPrimes_le (polynomial_rings_le_lem_978 (φ := φ) o')
    rcases eq_or_ne q p with rfl | e
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h.1
      intro s s0
      rw [map_mul, map_mul]
      exact mul_eq_zero_of_right _ (mul_eq_zero.2 ((l (polynomial_rings_le_lem_328 (o'.trans x) core_arithmetic_exists_lem_182 rfl)).imp (·.2 f f1 s s0) (·.2 g g1 s s0)))
    · exact polynomial_rings_ne_zero_lem_26.1 (core_arithmetic_exists_lem_182 (Finset.inf_le (f := id) ((t q).2 ⟨e, witt_subspace_eq_lem_336⟩) h.2)) y rfl) m.1.2
  rcases m.1.1.inf_le.1 this with h | h
  · exact (m.1.1.mem_or_mem ((Ideal.span_singleton_le_iff_mem _).1 h)).elim f2 g2
  · obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := m.1.1.inf_le'.1 h
    exact ((t q).1 witt_subspace_eq_lem_336).1 (core_arithmetic_exists_lem_182.antisymm (m.2 ((t q).1 witt_subspace_eq_lem_336).2.1 core_arithmetic_exists_lem_182))
theorem polynomial_rings_mem_lem_614 {G : Type} [Group G] [MulAction G B] {Λ : Subgroup G} {T j C' S S' K K'} (q : MatrixLinearNs972 Λ T j C C' S S' K K') (b : ContainsSpecialLinear N) (c : r ≤ N)
    (d : IsArtinGaloisEqPred1512 N (· ∈ ArtinGaloisNs2926 φ X)) (h : ∀ P ∈ 𝒢, PolynomialRingsNs8 N P) (i : IsNormAbsLtPred Λ (PolynomialRingsNs988 X φ 𝒢) ⊆ PolynomialRingsNs988 X φ 𝒢) (w : Maximal (fun Y => MatrixLinearNs1520 C' Y ∧ Y ⊆ PolynomialRingsNs988 X φ 𝒢) W) :
    IsArtinGaloisEqPred1512 (A 11 N) (· ∈ ArtinGaloisNs2926 φ W) := by
  obtain ⟨Y, a, rfl⟩ := q.val_mem_lem w.1.1
  rintro _ _ _ x' e ⟨_, ⟨γ, g, y, u, rfl⟩, s, s0, rfl⟩
  have o := q.combinatorics_graph_eq_lem_582 g a
  have l : γ • Y ⊆ PolynomialRingsNs988 X φ 𝒢 := complex_analytic_subset_lem_8.trans ((matrix_linear_mem_lem_608 g).le.trans w.1.2)
  have := card_abs_prod_le_lem (φ := φ) o.2.1 (l.trans (sep_subset _ _)) fun _ _ => o.2.2 _ _ (cl _) (cl _)
  obtain ⟨p, m, k⟩ := Ideal.exists_minimalPrimes_le (polynomial_rings_le_lem_978 (φ := φ) l)
  have t := polynomial_rings_le_lem_328 (l.trans (sep_subset _ _)) k
  obtain ⟨y', u', z⟩ := polynomial_rings_mem_lem_532 (𝒢 := {f ∈ p | PolynomialRingsNs8 (A 11 N) f}) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by decide)) (PureShimuraBounds.F.artin_galois_le_lem_1798 d (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)) (fun _ => And.right) _ _ _ _ e
    ⟨_, polynomial_rings_le_lem_226 (fun _ => And.left) (t (smul_mem_smul_set u)), s, s0, rfl⟩
  exact ⟨y', w.2 ⟨q.sbo (complex_analytic_eq_zero_of_mvpoly_poly_lem_12 cl submoduleDef_248 (sep_subset _ _) m (o.2.1.mono t)), (combinatorics_graph_mem_lem_284 (ideal_subset_lem_2 m.1.2)).trans i⟩ ((matrix_linear_mem_lem_608 g).ge.trans (combinatorics_graph_mem_lem_284 t))
    (complex_analytic_subset_lem_8 (ideal_prime_subset_lem (complex_analytic_eq_lem_98 b c (polynomial_rings_mem_lem_532 (le_trans (by decide) b) d h) (.inr m)) u')), z⟩

end PureShimuraBounds.Q.H
