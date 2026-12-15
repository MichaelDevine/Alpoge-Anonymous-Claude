import Proofs.ArtinGalois.PolynomialRingsNs1370ConvexMeasureNs2114
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs1370.PolynomialRingsNs1000
open MvPolynomial Filter PolynomialRingsNs
noncomputable section
variable {L τ τ' : Type} [Field L]

abbrev IsSumExistsPred8 : Filter ℕ := hyperfilter ℕ
abbrev ArtinGaloisLocNs (L : Type) : Type := Germ IsSumExistsPred8 L
def π : (ℕ → L) →+* ArtinGaloisLocNs L := Germ.coeRingHom IsSumExistsPred8
abbrev ev (L : Type) [Field L] (n : ℕ) : (ℕ → L) →+* L := Pi.evalRingHom (fun _ => L) n
theorem polynomial_rings_iff_lem_546 {a b : ℕ → L} : π a = π b ↔ ∀ᶠ n in IsSumExistsPred8, a n = b n := Germ.coe_eq
theorem polynomial_rings_iff_lem_90 {a : ℕ → L} : π a = 0 ↔ ∀ᶠ n in IsSumExistsPred8, a n = 0 := by rw [← map_zero π, polynomial_rings_iff_lem_546]; rfl
theorem polynomial_rings_iff_lem_122 {a : ℕ → L} : π a ≠ 0 ↔ ∀ᶠ n in IsSumExistsPred8, a n ≠ 0 := polynomial_rings_iff_lem_90.not.trans Ultrafilter.eventually_not.symm
theorem surj_iff_lem_20 (a : ℕ → L) : ∀ᶠ n in IsSumExistsPred8, a n = 0 ↔ π a = 0 := by
  by_cases h : π a = 0
  · exact (polynomial_rings_iff_lem_90.1 h).mono fun _ e => iff_of_true e h
  · exact (polynomial_rings_iff_lem_122.1 h).mono fun _ e => iff_of_false e h
theorem surj_exists_lem : Function.Surjective (π (L := L)) := Quot.mk_surjective
theorem polynomial_rings_iff_lem_300 (z : τ → ArtinGaloisLocNs L) : ∃ y : ℕ → τ → L, z = fun i => π fun n => y n i := by
  choose y hy using fun i => surj_exists_lem (z i)
  exact ⟨fun n i => y i n, funext fun i => (hy i).symm⟩
theorem matrix_linear_iff_lem_12 [Finite τ] {y : ℕ → τ → L} : (fun i => π fun n => y n i) = 0 ↔ ∀ᶠ n in IsSumExistsPred8, y n = 0 := by
  simp only [funext_iff, Pi.zero_apply, polynomial_rings_iff_lem_90, eventually_all]
theorem tensor_liouville_eq_of_fin_place_lem {X : Type} {Φ : ℕ → X → Prop} (h : ∀ x : ℕ → X, ∀ᶠ n in IsSumExistsPred8, Φ n (x n)) : ∀ᶠ n in IsSumExistsPred8, ∀ x, Φ n x := by
  by_contra c
  replace c := (Ultrafilter.eventually_not.2 c).mono fun _ => not_forall.1
  obtain ⟨_, x₀, -⟩ := c.exists
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨x, hx⟩ := c.choice
  obtain ⟨_, a, b⟩ := (hx.and (h x)).exists
  exact a b
theorem artin_galois_eventually_lem_20 {m : ℕ → ℕ} {b : ℕ} (h : ∀ᶠ n in IsSumExistsPred8, m n ≤ b) : ∃ k ≤ b, ∀ᶠ n in IsSumExistsPred8, m n = k :=
  (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic b)).1 (h.mono fun n e => ⟨m n, e, rfl⟩)
theorem submodule_mem_lem_6 [IsAlgClosed L] : IsAlgClosed (ArtinGaloisLocNs L) := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts_of_surjective surj_exists_lem p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (ev L i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨π x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from funext fun i =>
    (Polynomial.eval₂_at_apply (ev L i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)), map_zero]

def MatrixLinearNs2860 (A : ℕ → MvPolynomial τ L) (B : MvPolynomial τ (ArtinGaloisLocNs L)) : Prop :=
  ∃ P : MvPolynomial τ (ℕ → L), map π P = B ∧ ∀ᶠ n in IsSumExistsPred8, map (ev L n) P = A n
theorem tendsto_eq_lem_416 [Finite τ] {A : ℕ → MvPolynomial τ L} {b : ℕ} (h : ∀ᶠ n in IsSumExistsPred8, (A n).totalDegree ≤ b) : ∃ B, MatrixLinearNs2860 A B := by
  classical
  refine ⟨_, ∑ α ∈ (Finsupp.finite_of_degree_le (σ := τ) b).toFinset, monomial α fun n => (A n).coeff α, rfl,
    h.mono fun n e => MvPolynomial.ext _ _ fun α => ?_⟩
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split_ifs with c
  · rfl
  · exact (coeff_eq_zero_of_totalDegree_lt (e.trans_lt (not_le.1 c))).symm
theorem tendsto_exists_lem_36 (B : MvPolynomial τ (ArtinGaloisLocNs L)) : ∃ A, MatrixLinearNs2860 A B := by
  obtain ⟨P, rfl⟩ := map_surjective π surj_exists_lem B
  exact ⟨_, P, rfl, .of_forall fun _ => rfl⟩
theorem mvpoly_poly_tot_deg_iff_lem_10 {K : Type} [Field K] {P : MvPolynomial τ K} : IsUnit P ↔ P ≠ 0 ∧ P.totalDegree = 0 :=
  ⟨fun h => ⟨h.ne_zero, (isUnit_iff_totalDegree_of_isReduced.1 h).2⟩, fun h => isUnit_iff_totalDegree_of_isReduced.2
    ⟨Ne.isUnit fun e => h.1 (by rw [totalDegree_eq_zero_iff_eq_C.1 h.2, e, map_zero]), h.2⟩⟩
namespace MatrixLinearNs2860
variable {A A' : ℕ → MvPolynomial τ L} {B B' : MvPolynomial τ (ArtinGaloisLocNs L)}
theorem congr (h : MatrixLinearNs2860 A B) (e : ∀ᶠ n in IsSumExistsPred8, A n = A' n) : MatrixLinearNs2860 A' B :=
  h.imp fun _ p => ⟨p.1, (p.2.and e).mono fun _ a => a.1.trans a.2⟩
theorem coeff (h : MatrixLinearNs2860 A B) (α) : B.coeff α = π fun n => (A n).coeff α := by
  obtain ⟨P, rfl, e⟩ := h
  rw [coeff_map, polynomial_rings_iff_lem_546]
  exact e.mono fun n e => by rw [← e, coeff_map]; rfl
theorem supp_eventually_lem (h : MatrixLinearNs2860 A B) : ∀ᶠ n in IsSumExistsPred8, (A n).support = B.support := by
  obtain ⟨P, rfl, e⟩ := h
  filter_upwards [e, (eventually_all_finset P.support).2 fun α _ => surj_iff_lem_20 (P.coeff α)] with n e u
  ext α
  rw [← e, mem_support_iff, mem_support_iff, coeff_map, coeff_map]
  by_cases c : P.coeff α = 0
  · rw [c, map_zero, map_zero]; exact iff_of_false (fun e => e rfl) fun e => e rfl
  · exact (u α (mem_support_iff.2 c)).not
theorem iff (h : MatrixLinearNs2860 A B) (p : Finset (τ →₀ ℕ) → Prop) : p B.support ↔ ∀ᶠ n in IsSumExistsPred8, p (A n).support :=
  ⟨fun a => h.supp_eventually_lem.mono fun _ e => e ▸ a, fun a => let ⟨_, u, v⟩ := (a.and h.supp_eventually_lem).exists; v ▸ u⟩
theorem mvpoly_poly_eq_lem_20 (h : MatrixLinearNs2860 A B) : B = 0 ↔ ∀ᶠ n in IsSumExistsPred8, A n = 0 := by simpa only [support_eq_empty] using h.iff (· = ∅)
theorem mvpoly_poly_weighted_homog_le_lem_2 (h : MatrixLinearNs2860 A B) {M : Type} [AddCommMonoid M] (w : τ → M) (e : M) :
    B.IsWeightedHomogeneous w e ↔ ∀ᶠ n in IsSumExistsPred8, (A n).IsWeightedHomogeneous w e := by
  simpa only [mem_support_iff, IsWeightedHomogeneous] using h.iff fun s => ∀ ⦃d⦄, d ∈ s → Finsupp.weight w d = e
theorem hom (h : MatrixLinearNs2860 A B) (e : ℕ) : B.IsHomogeneous e ↔ ∀ᶠ n in IsSumExistsPred8, (A n).IsHomogeneous e := h.mvpoly_poly_weighted_homog_le_lem_2 1 e
theorem deg_ne_lem (h : MatrixLinearNs2860 A B) : ∀ᶠ n in IsSumExistsPred8, (A n).totalDegree = B.totalDegree :=
  h.supp_eventually_lem.mono fun _ e => by rw [totalDegree, totalDegree, e]
theorem tensor_liouville_prop_lem_2 (h : MatrixLinearNs2860 A B) : IsUnit B ↔ ∀ᶠ n in IsSumExistsPred8, IsUnit (A n) := by
  simpa only [mvpoly_poly_tot_deg_iff_lem_10, totalDegree, ne_eq, support_eq_empty] using
    h.iff fun s => s ≠ ∅ ∧ (s.sup fun d => d.sum fun _ e => e) = 0
theorem mul (h : MatrixLinearNs2860 A B) (h' : MatrixLinearNs2860 A' B') : MatrixLinearNs2860 (fun n => A n * A' n) (B * B') := by
  obtain ⟨P, rfl, e⟩ := h
  obtain ⟨P', rfl, e'⟩ := h'
  exact ⟨P * P', map_mul _ _ _, (e.and e').mono fun n a => by rw [map_mul, a.1, a.2]⟩
theorem core_arithmetic_prop_lem_12 (h : MatrixLinearNs2860 A B) (h' : MatrixLinearNs2860 A' B') : MatrixLinearNs2860 (fun n => A n - A' n) (B - B') := by
  obtain ⟨P, rfl, e⟩ := h
  obtain ⟨P', rfl, e'⟩ := h'
  exact ⟨P - P', map_sub _ _ _, (e.and e').mono fun n a => by rw [map_sub, a.1, a.2]⟩
theorem eq (h : MatrixLinearNs2860 A B) (h' : MatrixLinearNs2860 A' B') : B = B' ↔ ∀ᶠ n in IsSumExistsPred8, A n = A' n := by
  simpa only [sub_eq_zero] using (h.core_arithmetic_prop_lem_12 h').mvpoly_poly_eq_lem_20
theorem C (c : ℕ → L) : MatrixLinearNs2860 (fun n => (C (c n) : MvPolynomial τ L)) (C (π c)) :=
  ⟨MvPolynomial.C c, map_C _ _, .of_forall fun _ => map_C _ _⟩
theorem const (G : MvPolynomial τ L) : MatrixLinearNs2860 (fun _ => G) (map (π.comp (Pi.constRingHom ℕ L)) G) :=
  ⟨map (Pi.constRingHom ℕ L) G, map_map _ _ _, .of_forall fun _ => (map_map _ _ _).trans (map_id G)⟩
theorem polynomial_rings_eq_lem_4 [Finite τ] {g : ℕ → τ → MvPolynomial τ' L} {g' : τ → MvPolynomial τ' (ArtinGaloisLocNs L)} (hg : ∀ i, MatrixLinearNs2860 (fun n => g n i) (g' i))
    (h : MatrixLinearNs2860 A B) : MatrixLinearNs2860 (fun n => bind₁ (g n) (A n)) (bind₁ g' B) := by
  obtain ⟨P, rfl, e⟩ := h
  choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using hg
  exact ⟨bind₁ Q P, by rw [map_bind₁, funext witt_subspace_eq_lem_336], (e.and (eventually_all.2 core_arithmetic_exists_lem_182)).mono fun n a => by
    rw [map_bind₁, funext a.2, a.1]⟩
theorem eval (h : MatrixLinearNs2860 A B) (y : ℕ → τ → L) : eval (fun i => π fun n => y n i) B = π fun n => eval (y n) (A n) := by
  obtain ⟨P, rfl, e⟩ := h
  rw [show (fun i => π fun n => y n i) = π ∘ fun i n => y n i from rfl, ← map_eval, polynomial_rings_iff_lem_546]
  refine e.mono fun n e => ?_
  rw [← e, show y n = ev L n ∘ fun i n => y n i from rfl, ← map_eval, Pi.evalRingHom_apply]
theorem discr_finrank_dvd_lem (h : MatrixLinearNs2860 A B) (h' : MatrixLinearNs2860 A' B') (d : B ∣ B') : ∀ᶠ n in IsSumExistsPred8, A n ∣ A' n := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨c', hc⟩ := tendsto_exists_lem_36 c
  exact ((h'.eq (h.mul hc)).1 rfl).mono fun n e => ⟨_, e⟩
theorem prime_eventually_lem [Finite τ] (h : MatrixLinearNs2860 A B) (p : ∀ᶠ n in IsSumExistsPred8, Prime (A n)) : Prime B := by
  refine Irreducible.prime ⟨fun u => ?_, fun a b e => ?_⟩
  · obtain ⟨_, x, y⟩ := (p.and (h.tensor_liouville_prop_lem_2.1 u)).exists
    exact x.not_unit y
  · obtain ⟨a', ha⟩ := tendsto_exists_lem_36 a
    obtain ⟨b', hb⟩ := tendsto_exists_lem_36 b
    rw [ha.tensor_liouville_prop_lem_2, hb.tensor_liouville_prop_lem_2, ← Ultrafilter.eventually_or]
    exact (p.and ((h.eq (ha.mul hb)).1 e)).mono fun n x => x.1.irreducible.isUnit_or_isUnit x.2
end MatrixLinearNs2860
theorem polynomial_rings_iff_of_mvpoly_poly_lem_110 [Finite τ] [Finite τ'] {g : ℕ → τ → MvPolynomial τ' L} {g' : τ → MvPolynomial τ' (ArtinGaloisLocNs L)}
    (hg : ∀ i, MatrixLinearNs2860 (fun n => g n i) (g' i)) :
    (∀ t, (∀ i, eval t (g' i) = 0) → t = 0) ↔ ∀ᶠ n in IsSumExistsPred8, ∀ t, (∀ i, eval t (g n i) = 0) → t = 0 := by
  have k : ∀ y : ℕ → τ' → L, (∀ i, eval (fun i => π fun n => y n i) (g' i) = 0) ↔ ∀ᶠ n in IsSumExistsPred8, ∀ i, eval (y n) (g n i) = 0 :=
    fun y => by simp only [fun i => (hg i).eval y, polynomial_rings_iff_lem_90, eventually_all]
  refine ⟨fun h => tensor_liouville_eq_of_fin_place_lem fun y => Ultrafilter.eventually_imp.2 fun a => matrix_linear_iff_lem_12.1 (h _ ((k y).2 a)), fun h t a => ?_⟩
  obtain ⟨y, rfl⟩ := polynomial_rings_iff_lem_300 t
  exact matrix_linear_iff_lem_12.2 ((h.and ((k y).1 a)).mono fun n e => e.1 _ e.2)
theorem mvpoly_poly_coeff_eventually_lem_2 {m : ℕ} {ι : ℕ → Fin 3 → MatrixLinearNs2040 L 1} {q : ℕ → MatrixLinearNs2040 L 2} (h : ∀ᶠ n in IsSumExistsPred8, CoreArithmeticInjNs2 m (ι n) (q n)) :
    ∃ ι' q', CoreArithmeticInjNs2 m ι' q' ∧ (∀ i, MatrixLinearNs2860 (fun n => ι n i) (ι' i)) ∧ MatrixLinearNs2860 q q' := by
  choose ι' a using fun i => tendsto_eq_lem_416 (h.mono fun n e => (e.hom.1 i).totalDegree_le)
  obtain ⟨q', b⟩ := tendsto_eq_lem_416 (h.mono fun n e => e.hom.2.totalDegree_le)
  exact ⟨ι', q', ⟨⟨fun i => ((a i).hom m).2 (h.mono fun n e => e.hom.1 i), (b.hom m).2 (h.mono fun n e => e.hom.2)⟩,
    (polynomial_rings_iff_of_mvpoly_poly_lem_110 a).2 (h.mono fun n e => e.nz), b.prime_eventually_lem (h.mono fun n e => e.prime),
    (MatrixLinearNs2860.polynomial_rings_eq_lem_4 a b).mvpoly_poly_eq_lem_20.2 (h.mono fun n e => e.on)⟩, a, b⟩
theorem abs_dvd_of_prime_lem {R I : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {q : I → R} (p : ∀ n, Prime (q n))
    (ne : ∀ i j, q i ∣ q j → i = j) {G : R} (h : G ≠ 0) : {n | q n ∣ G}.Finite := by
  classical
  refine ((UniqueFactorizationMonoid.factors G).toFinset.finite_toSet.biUnion (t := fun r => {n | Associated (q n) r})
    fun r _ => Set.Subsingleton.finite fun i a j b => ne i j (a.trans b.symm).dvd).subset fun n d => ?_
  obtain ⟨r, a, b⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h (p n).irreducible d
  exact Set.mem_biUnion (Finset.mem_coe.2 (Multiset.mem_toFinset.2 a)) b
theorem polynomial_rings_prop_of_mvpoly_poly_lem_840 {K M : Type} [CommRing K] [AddCommMonoid M] {w : τ → M} {e : M} {R : MvPolynomial τ K}
    (h : R.IsWeightedHomogeneous w e) (l : M →+ ℕ) {g : τ → MvPolynomial τ' K} (hg : ∀ i, (g i).IsHomogeneous (l (w i))) :
    (bind₁ g R).IsHomogeneous (l e) := by
  rw [R.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [bind₁_monomial, ← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, map_sum]
  refine (IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
  rw [map_nsmul, smul_eq_mul, mul_comm]
  exact (hg i).pow _
theorem matrix_linear_eq_lem_13820 {K : Type} [CommRing K] (y : τ' → K) (g : τ → MvPolynomial τ' K) (R : MvPolynomial τ K) :
    eval y (bind₁ g R) = eval (fun i => eval y (g i)) R := aeval_bind₁ y g R

end
end ArtinGaloisNs2890.PolynomialRingsNs1370.PolynomialRingsNs1000
