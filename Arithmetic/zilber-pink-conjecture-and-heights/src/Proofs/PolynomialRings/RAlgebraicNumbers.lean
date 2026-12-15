import Proofs.CoreArithmetic.PolynomialRingsNs1080CoreArithmeticEq
import Proofs.PolynomialRings.PolynomialRingsNs1080Lift
import Proofs.PolynomialRings.MatrixLinearNs2644MvpolyPolyCoeff
import Proofs.MatrixLinear.KCoreArithmeticNs2824

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.K.R
open MvPolynomial Matrix Function PolynomialRingsNs274 P
abbrev AlgebraicNumbers := algebraicClosure ℚ ℂ
variable {R n i j k : ℕ} {α β γ σ τ : Type} [MatrixLinearNs44 ℂ α] [MatrixLinearNs44 ℂ β] [MatrixLinearNs44 ℂ γ]
instance {b : ContainsSpecialLinear R} : ArtinGaloisNs1484 artinGaloisDef_1422 (coreArithmeticDef_2880 b) := PolynomialRingsNs1080.core_arithmetic_eq_lem_8224.coreArithmeticDef_2880 b
theorem IsSubmoduleIffPred42 (i j R : ℕ) : A i (A j R) = A (j + i) R := add_comm i j ▸ (iterate_add_apply _ i j R).symm
theorem polynomial_rings_le_lem_956 (j : ℕ) (h : n ≤ R) : n ≤ A j R := h.trans (id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R)
theorem polynomial_rings_le_lem_1662 (h : i ≤ j := by omega) : A i R ≤ A j R := monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
instance h_step_hyp_44096 {b : ContainsSpecialLinear R} [h : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) n j] : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (A k n) (j + k) := ⟨((ack_mono_right 6).iterate k h.le).trans_eq (IsSubmoduleIffPred42 k j R)⟩
theorem card_le_lem_12 [Fintype σ] (h : Fintype.card σ ≤ n) : diff_deriv_eq_lem ℂ (σ → ℂ) ≤ n := ((Fintype.card_prod σ Unit).trans (mul_one _)).trans_le h
instance : Countable AlgebraicNumbers := (Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h
theorem polynomial_rings_mem_lem_318 {z : ℂ} (h : PolynomialRingsNs410 n z) : z ∈ AlgebraicNumbers :=
  let ⟨P, a, _, _, e⟩ := h; mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨P, a, e⟩)
theorem supp_coeff_iff_of_mvpoly_poly_lem_6 {Q : MvPolynomial σ AlgebraicNumbers} : PolynomialRingsNs8 n (map (algebraMap AlgebraicNumbers ℂ) Q) ↔ PolynomialRingsNs8 n Q :=
  and_congr (by rw [totalDegree, support_map_of_injective _ (algebraMap AlgebraicNumbers ℂ).injective]; rfl)
    (forall_congr' fun m => by rw [coeff_map]; exact ⟨polynomial_rings_eq_of_coeff_lem_18 _, coeff_ne_zero_lem_18 _⟩)
theorem lift {P : MvPolynomial σ ℂ} (h : PolynomialRingsNs8 n P) : ∃ Q : MvPolynomial σ AlgebraicNumbers, PolynomialRingsNs8 n Q ∧ map (algebraMap AlgebraicNumbers ℂ) Q = P := by
  obtain ⟨Q, rfl⟩ := mem_range_map_iff_coeffs_subset (f := algebraMap AlgebraicNumbers ℂ).2 fun x (m : x ∈ P.coeffs) =>
    let ⟨ν, _, e⟩ := mem_coeffs_iff.1 m; ⟨⟨_, polynomial_rings_mem_lem_318 (h.2 ν)⟩, e.symm⟩
  exact ⟨Q, supp_coeff_iff_of_mvpoly_poly_lem_6.1 h, rfl⟩
theorem coeff_tot_deg_eq_of_mvpoly_poly_lem_12 {K : Type} [CommRing K] {P : MvPolynomial σ K} {f : σ → τ} (e : Injective f) (h : PolynomialRingsNs8 n P) : PolynomialRingsNs8 n (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans h.1, fun m => by
    by_cases z : (rename f P).coeff m = 0
    · exact z ▸ polynomial_rings_le_lem_102 (abs_le_lem_52 (h.2 0))
    · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero f P m z
      exact coeff_rename_mapDomain f e P u ▸ h.2 u⟩
theorem abs_eq_lem_924 {a : α} {c : β} (h : ArtinGaloisNs2632 ℂ n a c) (l : n ≤ R) : ArtinGaloisNs2632 ℂ R a c := fun x => (h x).imp fun _ q => ⟨polynomial_rings_eq_lem_1320 q.1 l, q.2⟩
theorem card_le_of_mvpoly_poly_lem_20 (a : α) : {c : β | ArtinGaloisNs2632 ℂ n a c}.Countable := by
  have u : ∀ P : MvPolynomial (MatrixLinearNs44.ι ℂ (α × ℂ)) ℂ, ∃ p : Polynomial ℂ, ∀ t, p.eval t = ev (a, t) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨.C c, fun t => Polynomial.eval_C.trans (eval_C c).symm⟩
    | add p q x y => exact x.elim fun x e => y.elim fun y e' => ⟨x + y, fun t => by rw [Polynomial.eval_add, e, e']; exact (map_add _ _ _).symm⟩
    | mul_X p l x => exact x.elim fun x e => ⟨x * Sum.elim (fun l => .C (MatrixLinearNs44.e a l)) (fun _ => .X) l, fun t => by
        rw [Polynomial.eval_mul, e, ev, ev, map_mul, eval_X]
        exact congrArg _ (l.rec (fun _ => Polynomial.eval_C) fun _ => Polynomial.eval_X)⟩
  choose p e using u
  have : Countable (MvPolynomial (MatrixLinearNs44.ι ℂ (α × ℂ)) AlgebraicNumbers) := Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  refine ((Set.countable_univ_pi fun _ => Set.countable_iUnion fun Q => ((p (map (algebraMap AlgebraicNumbers ℂ) Q)).rootSet_finite ℂ).countable).preimage
    (MatrixLinearNs44.e (K := ℂ) (α := β)).injective).mono fun c h => Set.mem_univ_pi.2 fun x => ?_
  obtain ⟨P, s, z, t, o⟩ := h x
  obtain ⟨Q, -, rfl⟩ := lift s
  exact Set.mem_iUnion.2 ⟨Q, Polynomial.mem_rootSet.2 ⟨fun q => o (by rw [← e, q, Polynomial.eval_zero]), (Polynomial.eval₂_id.trans (e _ _)).trans z⟩⟩
def CoreArithmeticNs3162 (n : ℕ) {B : Type} [CommRing B] [Algebra AlgebraicNumbers B] (a : σ → B) (c : B) : Prop := ∃ p : Polynomial (MvPolynomial σ AlgebraicNumbers), p.natDegree ≤ n ∧
  (∀ i, PolynomialRingsNs8 n (p.coeff i)) ∧ p.eval₂ (aeval a : _ →ₐ[AlgebraicNumbers] B) c = 0 ∧ p.map (aeval a : _ →ₐ[AlgebraicNumbers] B).toRingHom ≠ 0
variable [Fintype σ] [Fintype τ]
theorem polynomial_rings_eq_of_mvpoly_poly_lem_200 {P : MvPolynomial σ AlgebraicNumbers} (h : PolynomialRingsNs8 n P) : MatrixLinearNs2040 ℂ n fun w : σ → ℂ => aeval w P := fun _ =>
  ⟨rename (·, ()) (map (algebraMap AlgebraicNumbers ℂ) P), coeff_tot_deg_eq_of_mvpoly_poly_lem_12 (fun _ _ => congrArg Prod.fst) (supp_coeff_iff_of_mvpoly_poly_lem_6.2 h), fun w =>
    by rw [ev, eval_rename, eval_map]; rfl⟩
variable (b : ContainsSpecialLinear R)
include b
theorem mvpoly_poly_card_le_lem_30 (j : ℕ) : ContainsSpecialLinear (A j R) := polynomial_rings_le_lem_956 j b
theorem polynomial_rings_eq_of_mvpoly_poly_lem_80 (s : Fintype.card σ ≤ R) {p : Polynomial (MvPolynomial σ AlgebraicNumbers)} (d : p.natDegree ≤ R) (h : ∀ i, PolynomialRingsNs8 R (p.coeff i)) :
    MatrixLinearNs2040 ℂ (A 6 R) fun w : (σ → ℂ) × ℂ => p.eval₂ (aeval w.1 : _ →ₐ[AlgebraicNumbers] ℂ) w.2 := by
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨s⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨d⟩
  have := fun l => (CoreArithmeticNs226.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) (polynomial_rings_eq_of_mvpoly_poly_lem_200 (h l))).comp
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range, RingHom.coe_coe]
  exact mvpoly_poly_coeff_ne_zero_lem (coreArithmeticDef_2880 b) 6
variable (p : diff_deriv_eq_lem ℂ α ≤ R) (q : diff_deriv_eq_lem ℂ β ≤ R)
include p q
theorem polynomial_rings_eq_lem_2384 : IsArtinGaloisEqPred1512 (A 9 R) fun x : α × β => ArtinGaloisNs2632 ℂ R x.1 x.2 := by
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨p⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨q⟩
  have := fun P : {P : MvPolynomial (MatrixLinearNs44.ι ℂ (α × ℂ)) ℂ // PolynomialRingsNs8 R P} => (CoreArithmeticNs226.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) (show MatrixLinearNs2040 ℂ R fun x : α × ℂ => ev x P.1 from fun _ => ⟨_, P.2, fun _ => rfl⟩)).comp₂
    (g := fun (a : α) (t : ℂ) => ev (a, t) P.1)
  have := fun l => (CoreArithmeticNs226.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) (co (matrix_linear_eq_lem_5714 (K := ℂ) (α := β) (IsCoreArithmeticEqPred2 b)) l)).comp
  have : IsArtinGaloisEqPred1512 (A 9 R) fun x : α × β => ∀ l, ∃ P : {P : MvPolynomial (MatrixLinearNs44.ι ℂ (α × ℂ)) ℂ // PolynomialRingsNs8 R P}, ev (x.1, MatrixLinearNs44.e (K := ℂ) x.2 l) P.1 = 0 ∧ ∃ t : ℂ, ¬ ev (x.1, t) P.1 = 0 :=
    polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 9
  simpa only [Subtype.exists, exists_prop, ArtinGaloisNs2632, ne_eq] using this
theorem coeff_nat_deg_sum_iff_lem {S : α × β → Prop} (h : IsArtinGaloisEqPred1512 (A j R) S) {a c} (m : S (a, c)) : (∃ c', S (a, c') ∧ ArtinGaloisNs2632 ℂ (A (j + 2) R) a c') ∧
    ({c' | S (a, c')}.Countable → ArtinGaloisNs2632 ℂ (A (j + 2) R) a c ∧ {c' | S (a, c')}.ncard ≤ A (j + 2) R) :=
  IsSubmoduleIffPred42 2 j R ▸ PolynomialRingsNs1080.polynomial_rings_eq_lem_1386 α β _ (mvpoly_poly_card_le_lem_30 b j) (polynomial_rings_le_lem_956 j p) (polynomial_rings_le_lem_956 j q) _ h () a c m
theorem abs_exists_lem_532 {a : α} {c : β} (h : IsArtinGaloisEqPred1018 ℂ (A j R) a) (r : ArtinGaloisNs2632 ℂ (A j R) a c) : IsArtinGaloisEqPred1018 ℂ (A (j + 1) R) c :=
  IsSubmoduleIffPred42 1 j R ▸ MatrixLinearNs2644.artin_galois_ne_zero_of_mvpoly_poly_lem_36.1 α β _ (mvpoly_poly_card_le_lem_30 b j) (polynomial_rings_le_lem_956 j p) (polynomial_rings_le_lem_956 j q) a c h r
omit p in
theorem abs_exists_lem_80 {S : β → Prop} (h : IsArtinGaloisEqPred1512 (A j R) S) {c} (m : S c) : (∃ c', S c' ∧ IsArtinGaloisEqPred1018 ℂ (A (j + 5) R) c') ∧
    ({c' | S c'}.Countable → IsArtinGaloisEqPred1018 ℂ (A (j + 5) R) c) := by
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨q⟩
  have u : diff_deriv_eq_lem ℂ Unit ≤ R := absDef (coreArithmeticDef_2880 b) _ 0
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) h).comp
  have := coeff_nat_deg_sum_iff_lem b u q (j := j + 2) (S := fun x : Unit × β => S x.2) (polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) _) (a := ()) m
  exact ⟨this.1.imp fun _ r => ⟨r.1, abs_exists_lem_532 b u q nofun r.2⟩, fun r => abs_exists_lem_532 b u q nofun (this.2 r).1⟩
variable (r : diff_deriv_eq_lem ℂ γ ≤ R) {a : α} {c : β} {d : γ}
include r
theorem polynomial_rings_prop_of_abs_lem_46 {S : (α × β) × γ → Prop} (h : IsArtinGaloisEqPred1512 (A 12 R) S) (u : ArtinGaloisNs2632 ℂ R a c) (m : S ((a, c), d)) (f : ∀ c', {d' | S ((a, c'), d')}.Countable) :
    ArtinGaloisNs2632 ℂ (A 18 R) a d := by
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨p⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨q⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨r⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) h).comp _ (fun x : (α × γ) × β => ((x.1.1, x.2), x.1.2)) _ (h' := .mk' (h := .mk'))
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) (polynomial_rings_eq_lem_2384 b p q)).comp₂ (S := fun _ (a : α) (c : β) => ArtinGaloisNs2632 ℂ R a c)
  exact ((coeff_nat_deg_sum_iff_lem b p r (j := 16) (S := fun x => ∃ c' : β, ArtinGaloisNs2632 ℂ R x.1 c' ∧ S ((x.1, c'), x.2)) (polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 16) ⟨c, u, m⟩).2
    (((card_le_of_mvpoly_poly_lem_20 a).biUnion fun c' _ => f c').mono fun _ ⟨c', x, y⟩ => Set.mem_biUnion x y)).1
theorem polynomial_rings_eq_lem_1800 (u : ArtinGaloisNs2632 ℂ R a c) (v : ArtinGaloisNs2632 ℂ R (a, c) d) : ArtinGaloisNs2632 ℂ (A 18 R) a d :=
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨p⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨q⟩
  polynomial_rings_prop_of_abs_lem_46 b p q r (matrix_linear_eq_lem_5486 (polynomial_rings_eq_lem_2384 (mvpoly_poly_card_le_lem_30 b 1) (absDef (coreArithmeticDef_2880 b) _ 1) (polynomial_rings_le_lem_956 1 r)) ((IsSubmoduleIffPred42 9 1 R).trans_le polynomial_rings_le_lem_1662)) u (abs_eq_lem_924 v (polynomial_rings_le_lem_956 1 le_rfl)) fun _ => card_le_of_mvpoly_poly_lem_20 _
theorem matrix_linear_eq_lem_11242 {f : α × β → γ} (h : MatrixLinearNs2040 ℂ (A 8 R) f) (u : ArtinGaloisNs2632 ℂ R a c) : ArtinGaloisNs2632 ℂ (A 18 R) a (f (a, c)) := by
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨p⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨q⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨r⟩
  have := (CoreArithmeticNs226.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) h).comp
  exact polynomial_rings_prop_of_abs_lem_46 b p q r (S := fun x => x.2 = f x.1) (polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 12) u rfl fun c => Set.countable_singleton (f (a, c))
omit p q r
variable (s : Fintype.card σ ≤ R)
include s
theorem polynomial_rings_eq_lem_2256 {a : σ → ℂ} {c : ℂ} (h : CoreArithmeticNs3162 R a c) : ArtinGaloisNs2632 ℂ (A 11 R) a c := by
  obtain ⟨p, d, q, e, o⟩ := h
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨s⟩
  have := CoreArithmeticNs226.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) (polynomial_rings_eq_of_mvpoly_poly_lem_80 b s d q)
  exact ((coeff_nat_deg_sum_iff_lem b (card_le_lem_12 s) (absDef (coreArithmeticDef_2880 b) _ 0) (j := 9) (S := fun w => p.eval₂ (aeval w.1 : _ →ₐ[AlgebraicNumbers] ℂ) w.2 = 0) (polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) _) e).2
    ((Polynomial.finite_setOf_isRoot o).countable.mono fun t z => (Polynomial.eval₂_eq_eval_map _).symm.trans z)).1

end PureShimuraBounds.K.R
