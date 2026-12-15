import Proofs.WittSubspace.MatrixLinearNs2554ComplexAnalyticNs58
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs6MvpolyPolyLe
import Proofs.MatrixLinear.CCoreArithmeticLe
import Proofs.ArtinGalois.KCoreArithmeticEq
set_option autoImplicit false

namespace MatrixLinearNs2554.G
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 PolynomialRingsNs1172 PolynomialRingsNs1172.C Function
open ArtinGaloisNs3042.ArtinGaloisNs1668 (mvpoly_poly_eq_zero_lem_108 prime_iff_lem_40)
open ArtinGaloisNs2890.K (artinGaloisDef_56 Top ArtinGaloisNs2186 CoreArithmeticNs146)
open MatrixLinearNs2160.ArtinGaloisNs2462 (convex_measure_eq_lem_4730 mvpoly_poly_coeff_eq_lem_28 mvpoly_poly_coeff_mem_lem_20)
open MatrixLinearNs2160.PolynomialRingsNs6 (MatrixLinearNs98 mvpoly_poly_tot_deg_ne_zero_lem_12)
attribute [local irreducible] absDef_436
variable {M δ e n x r : ℕ} {p : Ideal (ArtinGaloisNs1316 M ArtinGaloisStruct462)} {S : AbelianHeightsNs384.PolynomialRingsNs6.MvpolyPolyStruct48 (M := M) affineHeight δ e n} {Ω : Type} [Field Ω] [Algebra ArtinGaloisStruct462 Ω] {z : Fin (M + 1) → Ω}

def V (S : AbelianHeightsNs384.PolynomialRingsNs6.MvpolyPolyStruct48 (M := M) affineHeight δ e n) (x : ℕ) : Set (ArtinGaloisNs1316 M ArtinGaloisStruct462) :=
  {P | ∃ e ≤ x, P.IsHomogeneous e ∧ ∀ a ∈ S.S, PolynomialRingsNs1906 (MatrixLinearNs98 S.g) δ x a → eval a P = 0}
def LinearRecurrenceNatNs8 (S : AbelianHeightsNs384.PolynomialRingsNs6.MvpolyPolyStruct48 (M := M) affineHeight δ e n) (x r : ℕ) : Set (Ideal (ArtinGaloisNs1316 M ArtinGaloisStruct462)) :=
  {p | p.IsPrime ∧ V S x ⊆ p ∧ ∃ u : Fin r → Fin (M + 1), ∀ P, rename u P ∈ p → P = 0}
theorem LinearRecurrenceNatNs8.norm_sum_le_lem {x' : ℕ} (h : x ≤ x') : LinearRecurrenceNatNs8 S x' r ⊆ LinearRecurrenceNatNs8 S x r := fun _ a => ⟨a.1, fun _ ⟨e, b, c, d⟩ =>
  a.2.1 ⟨e, b.trans h, c, fun y u v => d y u (v.mono h)⟩, a.2.2⟩
theorem tot_deg_iff_lem_2 : ArtinGaloisNs2890.K.PolynomialRingsLemmasNs (V S x) x := fun _ ⟨_, a, b, _⟩ => b.totalDegree_le.trans a
theorem ideal_iff_of_mvpoly_poly_lem_4 {u : Fin r → Fin (M + 1)} : CoreArithmeticNs146 (z ∘ u) ↔ ∀ P, rename u P ∈ polyIdealPrimeDef ArtinGaloisStruct462 z → P = 0 :=
  algebraicIndependent_iff.trans (forall_congr' fun P => by rw [← aeval_rename]; rfl)
theorem prime_iff_lem_16 : polyIdealPrimeDef ArtinGaloisStruct462 z ∈ LinearRecurrenceNatNs8 S x r ↔ ArtinGaloisNs2186 (V S x) z ∧ (r : ℕ∞) ≤ artinGaloisDef_56 ArtinGaloisStruct462 z := by
  refine (and_iff_right (RingHom.ker_isPrime _)).trans (and_congr Iff.rfl ⟨fun ⟨u, h⟩ => (ArtinGaloisNs2890.K.ncard_iff_lem.1 (ideal_iff_of_mvpoly_poly_lem_4.2 h)).trans
    (Matroid.eRk_mono _ (Set.range_comp_subset_range _ _)), fun h => ?_⟩)
  obtain ⟨I, a, b, c⟩ := (Matroid.le_eRk_iff).1 h
  have := (Set.finite_of_encard_eq_coe c).to_subtype
  have ε : I ≃ Fin r := Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, Set.ncard_def, c]; rfl)
  choose u hu using fun i => a (ε.symm i).2
  exact ⟨u, ideal_iff_of_mvpoly_poly_lem_4.1 (by
    rw [show z ∘ u = Subtype.val ∘ ε.symm from funext hu]
    exact AlgebraicIndependent.comp (AlgebraicIndependent.matroid_indep_iff.1 b) _ ε.symm.injective)⟩
theorem top (h : LinearRecurrenceNatNs8 S x (r + 1) = ∅) (m : polyIdealPrimeDef ArtinGaloisStruct462 z ∈ LinearRecurrenceNatNs8 S x r) : Top (V S x) z := ⟨(prime_iff_lem_16.1 m).1, fun _ _ _ _ z' o _ =>
  le_trans (Order.le_of_lt_add_one (not_le.1 fun k => h.le (prime_iff_lem_16.2 ⟨o, by exact_mod_cast k⟩))) (prime_iff_lem_16.1 m).2⟩
theorem tensorPower {c y : ℕ} (h : c ≤ Q.T 20 y) (h' : y ≤ 3 * x) : x ^ c ≤ T 6 x := tensorLiouvilleDef_134 6 0 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 _ _)).pow (.core_arithmetic_le_lem_78 h
  ((((Le.mul Le.abelian_heights_le_lem_14 (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_3080 _ _))).core_arithmetic_le_lem_78 h').add Le.abelian_heights_le_lem_14).pow ((Le.mul (a := 1024) (b := 1024) Le.abelian_heights_le_lem_14 Le.abelian_heights_le_lem_14).core_arithmetic_le_lem_78 (by norm_num)))))
theorem card_le_of_mvpoly_poly_lem_20 (l : M + 2 ≤ x) (h : LinearRecurrenceNatNs8 S x (r + 1) = ∅) : (LinearRecurrenceNatNs8 S x r).encard ≤ (T 6 x : ℕ) := by
  obtain ⟨c, b, g⟩ := ArtinGaloisNs2890.K.CombinatoricsGraphNs6.combinatorics_graph_eq_lem_5334 (Fin (M + 1))
  obtain ⟨Ps, a, g, -⟩ := g x _ (by omega) (tot_deg_iff_lem_2 (S := S))
  refine (Set.encard_le_encard (t := Ps) fun p m => ?_).trans ((Set.encard_coe_eq_coe_finsetCard _).trans_le
    (Nat.cast_le.2 (a.trans (tensorPower b (by rw [Fintype.card_fin]; omega)))))
  obtain ⟨L, _, _, z, rfl, -⟩ := mvpoly_poly_eq_zero_lem_108 p m.1
  exact g L z (top h m)
theorem sum_exists_lem_6 (l : M + 2 ≤ x) (t : Top (V S x) z) : ∃ ρ : ArtinGaloisNs1316 M ArtinGaloisStruct462, ρ.totalDegree ≤ T 6 x ∧ aeval z ρ ≠ 0 ∧
    ∀ (L : Type) [Field L] [Algebra ArtinGaloisStruct462 L] (w : Fin (M + 1) → L), ArtinGaloisNs2186 (V S x) w → convex_measure_eq_lem_4730 w ρ ≠ 0 → ∀ P ∈ polyIdealPrimeDef ArtinGaloisStruct462 z, convex_measure_eq_lem_4730 w P = 0 := by
  obtain ⟨c, b, g⟩ := ArtinGaloisNs2890.K.CombinatoricsGraphNs6.combinatorics_graph_eq_lem_1974 (Fin (M + 1))
  obtain ⟨ρ, a, g1, g2⟩ := g x _ Ω z (by omega) tot_deg_iff_lem_2 t
  refine ⟨ρ, a.trans (tensorPower b (by rw [Fintype.card_fin]; omega)), g1, fun L _ _ w o n P m => ?_⟩
  have k : P * ρ ∈ (Ideal.span (V S x)).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ArtinGaloisStruct462)]
    exact fun a h => (map_mul _ _ _).trans (mul_eq_zero.2 (or_iff_not_imp_right.2 fun n =>
      g2 a (fun q u => h q (Ideal.subset_span u)) n m))
  replace k := RingHom.mem_ker.1 ((RingHom.ker_isPrime (aeval (R := ArtinGaloisStruct462) fun i => Polynomial.C (w i) * Polynomial.X)).radical_le_iff.2
    (Ideal.span_le.2 fun q u => by
      obtain ⟨_, -, v, -⟩ := id u
      exact (poly_eq_of_mvpoly_lem_150 w v).trans (by rw [o q u, map_zero, zero_mul])) k)
  rw [map_mul] at k
  exact (mul_eq_zero.1 k).resolve_right n
theorem polynomial_rings_eq_zero_lem_506 {P : ArtinGaloisNs1316 M ArtinGaloisStruct462} (h : convex_measure_eq_lem_4730 z P = 0) : aeval z P = 0 := by
  simpa [h] using (mvpoly_poly_coeff_eq_lem_28 (x := z) P 1).symm
theorem hom (l : M + 2 ≤ x) (t : Top (V S x) z) : Hom (polyIdealPrimeDef ArtinGaloisStruct462 z) := fun P m j =>
  let ⟨_, _, a, b⟩ := sum_exists_lem_6 l t
  (mvpoly_poly_coeff_mem_lem_20 P j).symm.trans (by rw [b Ω z t.1 (mt polynomial_rings_eq_zero_lem_506 a) P m, Polynomial.coeff_zero])

variable (A : AbelianHeightsNs384.PolynomialRingsNs6.MvpolyPolyStruct48 (M := M) affineHeight δ e n)
theorem polynomial_rings_dvd_of_mvpoly_poly_lem (l : e ≤ x) {a : MatrixLinearNs2554.MatrixLinearStruct196 M} (o : ArtinGaloisNs2186 (V A x) a) (h : MatrixLinearNs98 A.g a = 0) : a = 0 := by_contra fun k =>
  let ⟨P, b, c, d⟩ := A.nd a k h
  d (o P ⟨e, l, b, fun y u _ => c y u⟩)
theorem push (two : 2 ≤ δ) (l : M + δ + e ≤ x) (h : LinearRecurrenceNatNs8 A x (r + 1) = ∅) (m : p ∈ LinearRecurrenceNatNs8 A (δ * x) r) :
    p.comap (bind₁ A.g) ∈ LinearRecurrenceNatNs8 A x r := by
  obtain ⟨L, _, _, z, rfl, -⟩ := mvpoly_poly_eq_zero_lem_108 p m.1
  have t := top h (LinearRecurrenceNatNs8.norm_sum_le_lem (Nat.le_mul_of_pos_left _ (by omega)) m)
  rw [show (polyIdealPrimeDef ArtinGaloisStruct462 z).comap (bind₁ A.g) = polyIdealPrimeDef ArtinGaloisStruct462 (matrix_linear_exists_lem_20 A.g z) from Ideal.ext fun P => Eq.congr_left (aeval_bind₁ z A.g P)]
  refine prime_iff_lem_16.2 ⟨fun P ⟨d, a, b, c⟩ => (aeval_bind₁ z A.g P).symm.trans (m.2.1 ⟨_, Nat.mul_le_mul_left _ a, b.aeval _ A.hom,
    fun y u v => (mvpoly_poly_tot_deg_ne_zero_lem_12 _ _ _).trans (c _ (A.mem y u).2.2 (v.next (by omega)))⟩), (prime_iff_lem_16.1 m).2.trans (ArtinGaloisNs2890.K.card_ncard_le_lem_4 ?_)⟩
  obtain ⟨N, g, c⟩ := TensorLiouvilleTellNs.mvpoly_poly_sum_exists_lem_2 (I := polyIdealPrimeDef ArtinGaloisStruct462 z) (F := A.g) fun a o => polynomial_rings_dvd_of_mvpoly_poly_lem A (by omega) fun q u => o (t.1 q u)
  rintro _ ⟨i, rfl⟩
  refine ArtinGaloisNs2890.K.matrix_linear_iff_lem_780.2 (ArtinGaloisNs3042.ArtinGaloisNs1668.artin_galois_prop_lem_658 _ fun O o k => (O.valuation_le_one_iff _).1 ?_).isAlgebraic
  rcases eq_or_ne z 0 with rfl | z0
  · simp
  exact (TensorLiouvilleTellNs.val_le_lem_162 O z i).trans ((pow_le_one_iff (by omega)).1 ((TensorLiouvilleTellNs.artin_galois_exists_lem_16 (hom (by omega) t) A.hom c O
    (fun _ _ _ => (O.valuation_le_one_iff _).2 (o _)) le_rfl z0).trans ((one_mul _).trans_le (Finset.sup_le fun j _ =>
      (O.valuation_le_one_iff _).2 (k _ (Algebra.subset_adjoin ⟨j, rfl⟩))))))
theorem abs_sum_le_of_matrix_det_lem (l : M + 2 ≤ x) (l' : x ≤ n + 1) (h : LinearRecurrenceNatNs8 A x 2 = ∅) : n < T 6 x := by
  let w : Fin (n + 1) → Fin (M + 1) → RatFunc ArtinGaloisStruct462 := fun a => (RatFunc.X : RatFunc ArtinGaloisStruct462) • (algebraMap ArtinGaloisStruct462 _ ∘ (A.u a).1)
  have ev : ∀ a {P : ArtinGaloisNs1316 M ArtinGaloisStruct462} {d}, P.IsHomogeneous d → (P ∈ polyIdealPrimeDef ArtinGaloisStruct462 (w a) ↔ eval (A.u a).1 P = 0) := fun a P d u => by
    rw [prime_iff_lem_40, PolynomialRingsNs.matrix_linear_eq_lem_5798 u, aeval_algebraMap_apply, mul_eq_zero, or_iff_right (pow_ne_zero _ RatFunc.X_ne_zero), map_eq_zero]
    rfl
  choose i hi using fun a => Function.ne_iff.1 (A.mem _ (A.u a).2).1
  have := (Set.encard_le_encard_of_injOn (s := Set.univ) (t := LinearRecurrenceNatNs8 A x 1) (f := fun a => polyIdealPrimeDef ArtinGaloisStruct462 (w a)) (fun a _ => ⟨RingHom.ker_isPrime _,
    fun P ⟨d, _, b, c⟩ => (ev a b).2 (c _ (A.u a).2 (PolynomialRingsNs1906.mono l' ((A.matrix_linear_le_lem_2338 a).imp fun _ s => by exact_mod_cast s))),
    fun _ => i a, ideal_iff_of_mvpoly_poly_lem_4.1 (algebraicIndependent_unique_type_iff.2 fun k =>
      RatFunc.transcendental_X (by
        have := k.mul (isAlgebraic_algebraMap ((A.u a).1 (i a))⁻¹)
        rwa [map_inv₀, show (w a ∘ fun _ : Fin 1 => i a) default = RatFunc.X * algebraMap ArtinGaloisStruct462 _ ((A.u a).1 (i a)) from rfl,
          mul_inv_cancel_right₀ ((map_ne_zero _).2 (hi a))] at this))⟩) fun a _ b _ k => A.inj a b ((A.u a).1 (i b) / (A.u b).1 (i b))
      (funext fun j => by
        have u := (isHomogeneous_C_mul_X ((A.u b).1 (i b)) j).sub (isHomogeneous_C_mul_X ((A.u b).1 j) (i b))
        have := (ev a u).1 (k.ge ((ev b u).2 (by simp [mul_comm])))
        simp only [map_sub, map_mul, eval_C, eval_X] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (hi b)]
        linear_combination this)).trans (card_le_of_mvpoly_poly_lem_20 l h)
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at this
  exact Nat.cast_le.1 this
theorem abs_le_lem_10 (l : ℕ) : ∃ g : Fin (M + 1) → ArtinGaloisNs1316 M ArtinGaloisStruct462, (∀ j, (g j).IsHomogeneous (δ ^ l)) ∧ MatrixLinearNs98 g = (MatrixLinearNs98 A.g)^[l] ∧
    ∀ p : Ideal (ArtinGaloisNs1316 M ArtinGaloisStruct462), (Ideal.comap (bind₁ A.g))^[l] p = p.comap (bind₁ g) := by
  induction l with
  | zero => exact ⟨X, fun j => by simpa using isHomogeneous_X ArtinGaloisStruct462 j, funext fun _ => funext fun j => eval_X j,
      fun p => Ideal.ext fun P => by simp⟩
  | succ l ih =>
    obtain ⟨g, a, b, c⟩ := ih
    refine ⟨fun j => bind₁ g (A.g j), fun j => (A.hom j).aeval g a, funext fun y => ?_, fun p => Ideal.ext fun P => ?_⟩
    · rw [iterate_succ_apply', ← b]
      exact funext fun j => mvpoly_poly_tot_deg_ne_zero_lem_12 g y (A.g j)
    · rw [iterate_succ_apply', c]
      exact Iff.of_eq (congrArg (· ∈ p) (bind₁_bind₁ A.g g P))

theorem matrix_linear_ne_zero_lem_22 (cut : PolynomialRingsNs1500) (two : 2 ≤ δ) (l : M + δ + e ≤ x) {G : ℕ} (hG : T 40 x ≤ G) (h : LinearRecurrenceNatNs8 A x (r + 2 + 1) = ∅)
    (ne : (LinearRecurrenceNatNs8 A (T 12 G) (r + 2)).Nonempty) : ∃ (κ δ' : ℕ) (D : PolynomialRingsNs2078 M κ δ'), D.ConvexMeasureSitesNs2 (T 40 x) G := by
  have x1 := core_arithmetic_le_lem_3080 40 x
  have CoreArithmeticNs3954 := hG.trans (core_arithmetic_le_lem_3080 9 G)
  have up : ∀ i, T 9 G ≤ δ ^ i * T 9 G := fun i => Nat.le_mul_of_pos_left _ (by positivity)
  have it : ∀ i j, ∀ p ∈ LinearRecurrenceNatNs8 A (δ ^ (j + i) * T 9 G) (r + 2), (Ideal.comap (bind₁ A.g))^[i] p ∈ LinearRecurrenceNatNs8 A (δ ^ j * T 9 G) (r + 2) ∧
      ∀ a : MatrixLinearNs2554.MatrixLinearStruct196 M, p ≤ polyIdealPrimeDef ArtinGaloisStruct462 a → (MatrixLinearNs98 A.g)^[i] a = 0 → a = 0 := fun i j => by
    induction i with
    | zero => exact fun _ m => ⟨m, fun _ _ => id⟩
    | succ i ih =>
      intro p m
      have := up (j + i)
      have := up (j + (i + 1))
      have k := ih _ (push A two (by omega) (Set.subset_eq_empty (LinearRecurrenceNatNs8.norm_sum_le_lem (by omega)) h) (by rwa [← mul_assoc, ← pow_succ']))
      exact ⟨k.1, fun a o v => polynomial_rings_dvd_of_mvpoly_poly_lem A (by omega) (fun q w => o (m.2.1 w)) (k.2 _ (fun P w => (mvpoly_poly_tot_deg_ne_zero_lem_12 A.g a P).symm.trans (o w)) v)⟩
  obtain ⟨p, k, st, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, combinatorics_graph_eq_lem_5482⟩ : ∃ p k, p ∈ LinearRecurrenceNatNs8 A (δ ^ (0 + k) * T 9 G) (r + 2) ∧ 0 < k ∧ k ≤ T 6 x ∧
      (Ideal.comap (bind₁ A.g))^[k] p = p := by
    obtain ⟨p, m⟩ := ne
    replace m : ∀ i j, j + i ≤ T 6 x → _ := fun i j a => (it i j p (LinearRecurrenceNatNs8.norm_sum_le_lem (tensorLiouvilleDef_134 3 9 (((Le.coreArithmeticDef_56 (by omega)).pow
      (Le.coreArithmeticDef_56 ((core_arithmetic_le_lem_1264 a).trans CoreArithmeticNs3954))).mul (Le.coreArithmeticDef_56 le_rfl))) m)).1
    by_contra! c
    have q : ∀ a b : Fin (T 6 x + 1), (Ideal.comap (bind₁ A.g))^[a] p = (Ideal.comap (bind₁ A.g))^[b] p → a ≤ b := fun a b u =>
      not_lt.1 fun v => c _ (a - b) (m b _ (by omega)) (by omega) (by omega) (by
        rw [← iterate_add_apply, Nat.sub_add_cancel (by omega), u])
    have := (Set.encard_le_encard_of_injOn (s := Set.univ) (fun (a : Fin (T 6 x + 1)) _ => LinearRecurrenceNatNs8.norm_sum_le_lem ((x1.trans CoreArithmeticNs3954).trans (up 0))
      (m a 0 (by omega))) fun a _ b _ u => (q a b u).antisymm (q b a u.symm)).trans (card_le_of_mvpoly_poly_lem_20 (by omega) h)
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
    omega
  have nz := (it k 0 p st).2
  replace st := LinearRecurrenceNatNs8.norm_sum_le_lem (up _) st
  have m := LinearRecurrenceNatNs8.norm_sum_le_lem (x1.trans CoreArithmeticNs3954) st
  obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := abs_le_lem_10 A k
  obtain ⟨L, _, _, z, rfl, -⟩ := mvpoly_poly_eq_zero_lem_108 p m.1
  have t := top h m
  have IsHasSumEqPred : M + δ ^ k ≤ T 40 x := tensorLiouvilleDef_134 3 6 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 6)).add ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 6)).pow (Le.coreArithmeticDef_56 linear_recurrence_eq_lem_486)))
  obtain ⟨u, hu⟩ := m.2.2
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (show Algebra.trdeg ArtinGaloisStruct462 (ArtinGaloisNs1316 M ArtinGaloisStruct462 ⧸ polyIdealPrimeDef ArtinGaloisStruct462 z) < _ from trdeg_lt_aleph0_of_finiteType)
  have d2 := AlgebraicIndependent.cardinalMk_le_trdeg (x := fun i => Ideal.Quotient.mkₐ ArtinGaloisStruct462 (polyIdealPrimeDef ArtinGaloisStruct462 z) (X (u i)))
    (algebraicIndependent_iff.2 fun P a => hu P (Ideal.Quotient.eq_zero_iff_mem.1 (by
      rw [← comp_aeval_apply] at a; rw [rename_eq_aeval]; exact a)))
  rw [hd, Cardinal.mk_fin, Nat.cast_le] at d2
  have mp : ∀ P ∈ polyIdealPrimeDef ArtinGaloisStruct462 z, bind₁ g P ∈ polyIdealPrimeDef ArtinGaloisStruct462 z := fun P a => ((coreArithmeticDef_2204 _).symm.trans combinatorics_graph_eq_lem_5482).ge a
  rw [← g2] at nz
  refine ⟨d - 1, _, ⟨two.trans (Nat.le_self_pow linear_recurrence_eq_lem_476.ne' δ), by omega, _, m.1, hom (by omega) t, by rw [hd, Nat.sub_add_cancel (by omega)],
    g, g1, mp, nz⟩, IsHasSumEqPred, fun a v => ?_, fun a ⟨a0, a1, a2, _⟩ => ⟨1, ?_⟩, fun H ⟨h1, j, mvpolyPolyDef_950, h2⟩ => by_contra fun c => ?_⟩
  · obtain ⟨c, b, q⟩ := ArtinGaloisNs2890.K.CombinatoricsGraphNs6.combinatorics_graph_eq_lem_2558 (Fin (M + 1)) (Option (Fin (r + 2)))
    have r1 : r + 2 ≤ M + 1 := by simpa using Nat.cast_le.1 ((prime_iff_lem_16.1 m).2.trans (ArtinGaloisNs2890.K.card_ncard_iff_lem z))
    refine cut ArtinGaloisStruct462 L _ _ (T 6 x) (z ∘ u) z ⟨ideal_iff_of_mvpoly_poly_lem_4.2 hu, by
      rw [Fintype.card_fin, Fintype.card_fin]; exact tensorLiouvilleDef_134 1 0 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0)).add (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0))), fun i => ?_⟩ ArtinGaloisStruct462 a
      fun P w y => v P w (y.trans (core_arithmetic_le_lem_1384 40 le_rfl))
    obtain ⟨χ, c1, c2, matrix_linear_eq_lem_12938⟩ := q x _ L z (fun o => X (o.elim i u)) (by omega) tot_deg_iff_lem_2 t (fun _ => by rw [totalDegree_X]; omega) fun w =>
      h.le ⟨m.1, m.2.1, (fun o => o.elim i u) ∘ _root_.finSuccEquiv (r + 2), ideal_iff_of_mvpoly_poly_lem_4.1 (by
        simp only [aeval_X] at w
        exact w.comp _ (_root_.finSuccEquiv (r + 2)).injective)⟩
    refine ⟨χ, c1, c2.trans (tensorPower b (by simp only [Fintype.card_option, Fintype.card_fin]; omega)), ?_⟩
    rw [← matrix_linear_eq_lem_12938]
    exact congrArg (aeval · χ) (funext fun o => by cases o <;> simp)
  · rw [one_smul]
    refine ⟨fun v => a0 (nz a a1 v), fun P w => (aeval_bind₁ a g P).symm.trans (a1 (mp P w)), fun j => ?_, PolynomialRingsNs1906.mvpoly_poly_eq_lem_20⟩
    obtain ⟨p', p1, p2⟩ := PolynomialRingsNs6.combinatorics_graph_exists_of_mvpoly_poly_lem_4 (g1 j)
    have := a1 (st.2.1 ⟨_, by omega, (g1 j).sub p1, fun y w _ => by
      rw [map_sub, (p2 y (A.mem y w).2.1).2 ((A.mem _ (g2 ▸ Set.MapsTo.iterate (fun y w => (A.mem y w).2.2) k w : MatrixLinearNs98 g y ∈ A.S)).2.1 j),
        sub_self]⟩)
    rw [prime_iff_lem_40, map_sub, sub_eq_zero] at this
    exact (p2 a a2).1.imp fun q v => this.trans v
  obtain ⟨ρ, r1, r2, matrix_linear_le_lem_238⟩ := sum_exists_lem_6 (by omega) t
  obtain ⟨i, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ : ∃ i ∈ Finset.range (ρ.totalDegree + 1), aeval z (homogeneousComponent i ρ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [← map_sum, sum_homogeneousComponent])
  refine (m.1.mem_or_mem (st.2.1 ⟨_, tensorLiouvilleDef_134 1 0 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 mvpolyPolyDef_950)).add (Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 0 ((Finset.mem_range_succ_iff.1 core_arithmetic_le_lem_4728).trans
    ((core_arithmetic_le_lem_1264 r1).trans hG))))), h2.mul (homogeneousComponent_isHomogeneous i ρ), fun a v v' => (map_mul _ _ _).trans
      (mul_eq_zero.2 (or_iff_not_imp_right.2 fun w => by_contra fun y => c ⟨a, ⟨(A.mem a v).1, fun P o => polynomial_rings_eq_zero_lem_506 (matrix_linear_le_lem_238 ArtinGaloisStruct462 a
        (fun _ ⟨_, _, _, s⟩ => s a v (v'.mono (x1.trans CoreArithmeticNs3954))) (fun s => w ((mvpoly_poly_coeff_mem_lem_20 ρ i).symm.trans (by rw [s, Polynomial.coeff_zero]))) P o), (A.mem a v).2.1,
        ?_⟩, y⟩))⟩)).elim h1 core_arithmetic_le_lem_2850
  show PolynomialRingsNs1906 (MatrixLinearNs98 g) _ G a
  rw [g2]
  exact (v'.mono (core_arithmetic_le_lem_3080 9 G)).abs_le_lem_10 k

theorem zmodZmodDef (cut : PolynomialRingsNs1500) : IsArtinGaloisExistsPred504 := fun G _ le M δ e n k₀ two l matrix_linear_mem_of_mvpoly_poly_lem_134 A => by_contra fun no => by
  have s2 : ∀ i x, x ≤ (wittSubspaceDef_28 G)^[i] x := fun i =>
    id_le_iterate_of_id_le (f := wittSubspaceDef_28 G) (fun x => (core_arithmetic_le_lem_3080 40 x).trans ((le _).trans (core_arithmetic_le_lem_3080 12 _))) i
  have step : ∀ x r, k₀ ≤ x → LinearRecurrenceNatNs8 A x (r + 2 + 1) = ∅ → LinearRecurrenceNatNs8 A (wittSubspaceDef_28 G x) (r + 2) = ∅ := fun x r a h =>
    Set.not_nonempty_iff_eq_empty.1 fun ne =>
      let ⟨κ, δ', D, o⟩ := matrix_linear_ne_zero_lem_22 A cut two (l.trans a) (le _) h ne
      no ⟨κ, δ', _, D, o⟩
  have : ∀ i r, i + r = M → LinearRecurrenceNatNs8 A ((wittSubspaceDef_28 G)^[i] k₀) (r + 2) = ∅ := fun i => by
    induction i with
    | zero =>
      refine fun r a => Set.eq_empty_of_forall_notMem fun p m => ?_
      obtain ⟨L, _, _, z, rfl, -⟩ := mvpoly_poly_eq_zero_lem_108 p m.1
      have := Nat.cast_le.1 ((prime_iff_lem_16.1 m).2.trans (ArtinGaloisNs2890.K.card_ncard_iff_lem z))
      rw [Fintype.card_fin] at this
      omega
    | succ i ih => exact fun r a => by rw [iterate_succ_apply']; exact step _ r (s2 _ _) (ih (r + 1) (by omega))
  have b := s2 M k₀
  have c : (wittSubspaceDef_28 G)^[M] k₀ ≤ (wittSubspaceDef_28 G)^[M + 2] k₀ := by rw [add_comm, iterate_add_apply]; exact s2 _ _
  exact (abs_sum_le_of_matrix_det_lem A (by omega) ((c.trans ((core_arithmetic_le_lem_3080 9 _).trans matrix_linear_mem_of_mvpoly_poly_lem_134)).trans n.le_succ) (this M 0 rfl)).not_ge ((core_arithmetic_le_lem_3260 (by omega) c).trans matrix_linear_mem_of_mvpoly_poly_lem_134)

end MatrixLinearNs2554.G
