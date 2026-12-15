import Proofs.PolynomialRings.ROpt
import Proofs.PolynomialRings.RAlgebraicNumbers
import Proofs.CombinatoricsGraph.MatrixLinearNs1510MatrixLinearMatrix

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.K.R
open MvPolynomial Matrix Function PolynomialRingsNs274 P
variable {R n : ℕ} {β σ τ : Type} [MatrixLinearNs44 ℂ β] [Fintype σ] [Fintype τ]
instance {b : ContainsSpecialLinear R} : ArtinGaloisNs1484 IsMvpolyPolyValNePred (coreArithmeticDef_2880 b) := MatrixLinearNs1510.val_ne_lem_12.coreArithmeticDef_2880 b
theorem artin_galois_eq_lem_8528 {a : σ → ℂ} {c : β} (h : ArtinGaloisNs2632 ℂ n a c) (x) : CoreArithmeticNs3162 n a (MatrixLinearNs44.e (K := ℂ) c x) := by
  obtain ⟨P, s, z, t, o⟩ := h x
  obtain ⟨Q, -, rfl⟩ := lift s
  rw [supp_coeff_iff_of_mvpoly_poly_lem_6] at s
  obtain ⟨p, d, q, e⟩ := opt Q
  have e : ∀ t, p.eval₂ (aeval a : _ →ₐ[AlgebraicNumbers] ℂ) t = ev (a, t) (map (algebraMap AlgebraicNumbers ℂ) Q) := fun t => (e ℂ a t).trans
    ((congrArg (eval₂ _ · Q) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))).trans (eval_map ..).symm)
  exact ⟨p, d.trans s.1, fun l => ⟨(q l).1.trans s.1, fun m => ((q l).2 m).elim fun m' r => r ▸ s.2 m'⟩, (e _).trans z, fun r => o (by
    rw [← e, Polynomial.eval₂_eq_eval_map]; exact (congrArg _ r).trans Polynomial.eval_zero)⟩
section
variable {B C : Type} [CommRing B] [Algebra AlgebraicNumbers B] [CommRing C] [Algebra AlgebraicNumbers C] {a : σ → B} {c : B}
omit [Fintype σ]
theorem inj_iff_lem_38 (h : CoreArithmeticNs3162 n a c) (l : n ≤ R) : CoreArithmeticNs3162 R a c := h.imp fun _ q => ⟨q.1.trans l, fun i => polynomial_rings_eq_lem_1320 (q.2.1 i) l, q.2.2⟩
theorem core_arithmetic_iff_lem_1044 {ψ : B →ₐ[AlgebraicNumbers] C} (i : Injective ψ) : CoreArithmeticNs3162 n (ψ ∘ a) (ψ c) ↔ CoreArithmeticNs3162 n a c := exists_congr fun p => by
  rw [(polynomial_rings_eq_of_mvpoly_poly_lem_418 ψ a p).1, (polynomial_rings_eq_of_mvpoly_poly_lem_418 ψ a p).2, map_eq_zero_iff ψ i, Polynomial.map_ne_zero_iff i]
end
variable (b : ContainsSpecialLinear R) (s : Fintype.card σ ≤ R)
include b s
theorem core_arithmetic_eq_lem_236 (polyIdealPrimeDef : CardStruct106) (t : Fintype.card τ ≤ R) {S : (σ → ℂ) → Prop} (h : IsArtinGaloisEqPred1512 R S) {a} (m : S a)
    (l : ∀ w, S w → ∀ P : MvPolynomial σ AlgebraicNumbers, aeval a P = 0 → aeval w P = 0) {c : τ → ℂ} (u : ∀ x, CoreArithmeticNs3162 R a (c x)) (P : MvPolynomial (σ ⊕ τ) AlgebraicNumbers)
    (z : aeval (Sum.elim a c) P = 0) : P ∈ Ideal.span {Q | PolynomialRingsNs8 (A 21 R) Q ∧ aeval (Sum.elim a c) Q = 0} := by
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨s⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨t⟩
  choose p d q e o using u
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) h).comp
  have := fun x => (CoreArithmeticNs226.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) (polynomial_rings_eq_of_mvpoly_poly_lem_80 b s (d x) (q x))).comp₂ (g := fun (w : σ → ℂ) (t : ℂ) => (p x).eval₂ (aeval w : _ →ₐ[AlgebraicNumbers] ℂ) t)
  have D : IsArtinGaloisEqPred1512 (A 12 R) fun w : Unit × (σ ⊕ τ → ℂ) => S (w.2 ∘ .inl) ∧ ∀ x, (p x).eval₂ (aeval (w.2 ∘ .inl) : _ →ₐ[AlgebraicNumbers] ℂ) (w.2 (.inr x)) = 0 :=
    polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 12
  obtain ⟨J, g, le, k⟩ := matrix_linear_prop_lem_120 (Z := {w | S (w ∘ .inl) ∧ ∀ x, (p x).eval₂ (aeval (w ∘ .inl) : _ →ₐ[AlgebraicNumbers] ℂ) (w (.inr x)) = 0}) (c := c)
    ⟨m, e⟩ (fun w y => l _ y.1) (fun w y => y.2) o
  have := (((polyIdealPrimeDef Unit (σ ⊕ τ) _ _ () (mvpoly_poly_card_le_lem_30 b 12) (absDef (coreArithmeticDef_2880 b) _ 12) (absDef (coreArithmeticDef_2880 b) _ 12) D).2 J (.inr g)).2 nofun).le (k P z)
  refine ideal_mem_of_mvpoly_poly_lem_12 (L := ℂ) (Ideal.span_mono ?_ this)
  rintro f ⟨v, y⟩
  obtain ⟨Q, y', rfl⟩ := lift y
  exact ⟨Q, ⟨polynomial_rings_eq_lem_1320 y' (IsSubmoduleIffPred42 9 12 R).le, (aeval_map_algebraMap ℂ _ Q).symm.trans (le _ v)⟩, rfl⟩
theorem rep {S : (σ → ℂ) × ℂ → Prop} (h : IsArtinGaloisEqPred1512 R S) {P : MvPolynomial σ ℂ} (d : P.totalDegree ≤ R) (e : ∀ w, S w → w.2 = eval w.1 P) :
    ∃ Q : MvPolynomial σ AlgebraicNumbers, PolynomialRingsNs8 (A 19 R) Q ∧ Q.support ⊆ P.support ∧ ∀ w, S w → w.2 = aeval w.1 Q := by
  classical
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨s⟩
  have c : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card P.support) 2 := ⟨(card_supp_le_of_tot_deg_lem_6 d).1.trans (absDef (coreArithmeticDef_2880 b) _ 2)⟩
  have := fun m x => (⟨(card_supp_le_of_tot_deg_lem_6 d).2 m x⟩ : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0)
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) h).comp
  obtain ⟨κ, u, v⟩ := (abs_exists_lem_80 (mvpoly_poly_card_le_lem_30 b 2) (card_le_lem_12 c.le) (j := 12) (c := fun m => P.coeff m.1)
    (S := fun κ : P.support → ℂ => ∀ w, S w → w.2 = ∑ m, κ m * ∏ x, w.1 x ^ m.1 x) (matrix_linear_eq_lem_5486 (polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 14) (IsSubmoduleIffPred42 12 2 R).ge) fun w y => by
      rw [e w y, eval_eq', ← Finset.sum_coe_sort]).1
  have g : ∀ m, (∑ x : P.support, monomial x.1 (κ x)).coeff m = if o : m ∈ P.support then κ ⟨m, o⟩ else 0 := fun m => by
    simp only [coeff_sum, coeff_monomial]
    split_ifs with o
    · rw [Fintype.sum_eq_single (⟨m, o⟩ : P.support) fun x y => if_neg (mt Subtype.ext y), if_pos rfl]
    · exact Finset.sum_eq_zero fun x _ => if_neg fun y : x.1 = m => o (y ▸ x.2)
  have g' : (∑ x : P.support, monomial x.1 (κ x)).support ⊆ P.support := fun m y => by_contra fun o => mem_support_iff.1 y ((g m).trans (dif_neg o))
  obtain ⟨Q, y, z⟩ := lift (n := A 19 R) ⟨polynomial_rings_le_lem_956 _ ((totalDegree_le_of_support_subset g').trans d), fun m => by
    rw [g]; split_ifs with o; exacts [polynomial_rings_le_lem_1476 (v (⟨m, o⟩, ())) (IsSubmoduleIffPred42 17 2 R).le, polynomial_rings_le_lem_102 (IsCoreArithmeticEqPred2 (mvpoly_poly_card_le_lem_30 b 19))]⟩
  refine ⟨Q, y, support_map_of_injective Q (algebraMap AlgebraicNumbers ℂ).injective ▸ z ▸ g', fun w o => ?_⟩
  rw [u w o, ← aeval_map_algebraMap ℂ, z]
  simp [aeval_monomial, Finsupp.prod_fintype]
theorem artin_galois_exists_lem (fl : MvpolyPolyMatrixStruct24) {μ : Type} (t : Fintype.card τ ≤ R) {M : Matrix μ τ (MvPolynomial σ AlgebraicNumbers)} (h : ∀ i j, PolynomialRingsNs8 R (M i j)) :
    Ab (A 3 R) fun _ V => ∀ L : IntermediateField ℚ ℂ, (∀ z, PolynomialRingsNs410 R z → z ∈ L) → ∀ x, (∀ i a, (((M *ᵥ x) i).coeff a).1 ∈ V ∧
      (((M *ᵥ x) i).coeff a).1 ∈ L) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j a, ((y j).coeff a).1 ∈ V ∧ ((y j).coeff a).1 ∈ L := fun p hp l V v L c x u => by
  have e : M.map (map (algebraMap AlgebraicNumbers ℂ)) *ᵥ (map (algebraMap AlgebraicNumbers ℂ) ∘ x) = fun i => map (algebraMap AlgebraicNumbers ℂ) ((M *ᵥ x) i) :=
    funext fun i => (RingHom.map_mulVec ..).symm
  obtain ⟨y, f, g⟩ := fl σ μ τ R (M.map (map (algebraMap AlgebraicNumbers ℂ))) b s t (fun i j => supp_coeff_iff_of_mvpoly_poly_lem_6.2 (h i j)) p hp l V v _ fun i a => by rw [e, coeff_map]; exact (u i a).1
  exact artin_galois_exists_lem_598 V (L.toSubfield.comap (algebraMap AlgebraicNumbers ℂ)) (fun i j a => c _ (coeff_ne_zero_lem_18 _ ((h i j).2 a))) (fun i a => (u i a).2) g (f.trans e)

end PureShimuraBounds.K.R
