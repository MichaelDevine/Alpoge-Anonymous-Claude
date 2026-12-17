import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix24
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.AuxNs3998.aux_sym_4567
open MvPolynomial Filter AuxNs
noncomputable section
variable {L τ τ' : Type} [Field L]

abbrev aux_decl_312 : Filter ℕ := hyperfilter ℕ
abbrev AuxNs4682 (L : Type) : Type := Germ aux_decl_312 L
def π : (ℕ → L) →+* AuxNs4682 L := Germ.coeRingHom aux_decl_312
abbrev ev (L : Type) [Field L] (n : ℕ) : (ℕ → L) →+* L := Pi.evalRingHom (fun _ => L) n
theorem aux_sym_10723 {a b : ℕ → L} : π a = π b ↔ ∀ᶠ n in aux_decl_312, a n = b n := Germ.coe_eq
theorem eventually_iff_lem_6 {a : ℕ → L} : π a = 0 ↔ ∀ᶠ n in aux_decl_312, a n = 0 := by rw [← map_zero π, aux_sym_10723]; rfl
theorem aux_sym_2549 {a : ℕ → L} : π a ≠ 0 ↔ ∀ᶠ n in aux_decl_312, a n ≠ 0 := eventually_iff_lem_6.not.trans Ultrafilter.eventually_not.symm
theorem eventually_iff_lem_17 (a : ℕ → L) : ∀ᶠ n in aux_decl_312, a n = 0 ↔ π a = 0 := by
  by_cases h : π a = 0
  · exact (eventually_iff_lem_6.1 h).mono fun _ e => iff_of_true e h
  · exact (aux_sym_2549.1 h).mono fun _ e => iff_of_false e h
theorem aux_surjective_lem_5 : Function.Surjective (π (L := L)) := Quot.mk_surjective
theorem aux_eq_lem_9021 (z : τ → AuxNs4682 L) : ∃ y : ℕ → τ → L, z = fun i => π fun n => y n i := by
  choose y hy using fun i => aux_surjective_lem_5 (z i)
  exact ⟨fun n i => y i n, funext fun i => (hy i).symm⟩
theorem aux_lem_211 [Finite τ] {y : ℕ → τ → L} : (fun i => π fun n => y n i) = 0 ↔ ∀ᶠ n in aux_decl_312, y n = 0 := by
  simp only [funext_iff, Pi.zero_apply, eventually_iff_lem_6, eventually_all]
theorem aux_lem_31266 {X : Type} {Φ : ℕ → X → Prop} (h : ∀ x : ℕ → X, ∀ᶠ n in aux_decl_312, Φ n (x n)) : ∀ᶠ n in aux_decl_312, ∀ x, Φ n x := by
  by_contra c
  replace c := (Ultrafilter.eventually_not.2 c).mono fun _ => not_forall.1
  obtain ⟨_, x₀, -⟩ := c.exists
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨x, hx⟩ := c.choice
  obtain ⟨_, a, b⟩ := (hx.and (h x)).exists
  exact a b
theorem aux_sym_904 {m : ℕ → ℕ} {b : ℕ} (h : ∀ᶠ n in aux_decl_312, m n ≤ b) : ∃ k ≤ b, ∀ᶠ n in aux_decl_312, m n = k :=
  (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic b)).1 (h.mono fun n e => ⟨m n, e, rfl⟩)
theorem aux_decl_184 [IsAlgClosed L] : IsAlgClosed (AuxNs4682 L) := .of_exists_root _ fun p hm hi => by
  obtain ⟨P, rfl, h1, h2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (Polynomial.mem_lifts_of_surjective aux_surjective_lem_5 p) hm
  choose x hx using fun i => IsAlgClosed.exists_root (P.map (ev L i))
    (Polynomial.natDegree_pos_iff_degree_pos.1 (by rw [h2.natDegree_map, h1]; exact hi.natDegree_pos)).ne'
  refine ⟨π x, ?_⟩
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, show P.eval x = 0 from funext fun i =>
    (Polynomial.eval₂_at_apply (ev L i) x).symm.trans ((Polynomial.eval_map _ _).symm.trans (hx i)), map_zero]

def AuxNs6770 (A : ℕ → MvPolynomial τ L) (B : MvPolynomial τ (AuxNs4682 L)) : Prop :=
  ∃ P : MvPolynomial τ (ℕ → L), map π P = B ∧ ∀ᶠ n in aux_decl_312, map (ev L n) P = A n
theorem aux_lem_21994 [Finite τ] {A : ℕ → MvPolynomial τ L} {b : ℕ} (h : ∀ᶠ n in aux_decl_312, (A n).totalDegree ≤ b) : ∃ B, AuxNs6770 A B := by
  classical
  refine ⟨_, ∑ α ∈ (Finsupp.finite_of_degree_le (σ := τ) b).toFinset, monomial α fun n => (A n).coeff α, rfl,
    h.mono fun n e => MvPolynomial.ext _ _ fun α => ?_⟩
  simp only [coeff_map, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  split_ifs with c
  · rfl
  · exact (coeff_eq_zero_of_totalDegree_lt (e.trans_lt (not_le.1 c))).symm
theorem aux_lem_15894 (B : MvPolynomial τ (AuxNs4682 L)) : ∃ A, AuxNs6770 A B := by
  obtain ⟨P, rfl⟩ := map_surjective π aux_surjective_lem_5 B
  exact ⟨_, P, rfl, .of_forall fun _ => rfl⟩
theorem aux_iff_lem_1376 {K : Type} [Field K] {P : MvPolynomial τ K} : IsUnit P ↔ P ≠ 0 ∧ P.totalDegree = 0 :=
  ⟨fun h => ⟨h.ne_zero, (isUnit_iff_totalDegree_of_isReduced.1 h).2⟩, fun h => isUnit_iff_totalDegree_of_isReduced.2
    ⟨Ne.isUnit fun e => h.1 (by rw [totalDegree_eq_zero_iff_eq_C.1 h.2, e, map_zero]), h.2⟩⟩
namespace AuxNs6770
variable {A A' : ℕ → MvPolynomial τ L} {B B' : MvPolynomial τ (AuxNs4682 L)}
theorem congr (h : AuxNs6770 A B) (e : ∀ᶠ n in aux_decl_312, A n = A' n) : AuxNs6770 A' B :=
  h.imp fun _ p => ⟨p.1, (p.2.and e).mono fun _ a => a.1.trans a.2⟩
theorem coeff (h : AuxNs6770 A B) (α) : B.coeff α = π fun n => (A n).coeff α := by
  obtain ⟨P, rfl, e⟩ := h
  rw [coeff_map, aux_sym_10723]
  exact e.mono fun n e => by rw [← e, coeff_map]; rfl
theorem aux_decl_382 (h : AuxNs6770 A B) : ∀ᶠ n in aux_decl_312, (A n).support = B.support := by
  obtain ⟨P, rfl, e⟩ := h
  filter_upwards [e, (eventually_all_finset P.support).2 fun α _ => eventually_iff_lem_17 (P.coeff α)] with n e u
  ext α
  rw [← e, mem_support_iff, mem_support_iff, coeff_map, coeff_map]
  by_cases c : P.coeff α = 0
  · rw [c, map_zero, map_zero]; exact iff_of_false (fun e => e rfl) fun e => e rfl
  · exact (u α (mem_support_iff.2 c)).not
theorem iff (h : AuxNs6770 A B) (p : Finset (τ →₀ ℕ) → Prop) : p B.support ↔ ∀ᶠ n in aux_decl_312, p (A n).support :=
  ⟨fun a => h.aux_decl_382.mono fun _ e => e ▸ a, fun a => let ⟨_, u, v⟩ := (a.and h.aux_decl_382).exists; v ▸ u⟩
theorem aux_sym_256 (h : AuxNs6770 A B) : B = 0 ↔ ∀ᶠ n in aux_decl_312, A n = 0 := by simpa only [support_eq_empty] using h.iff (· = ∅)
theorem aux_sym_1808 (h : AuxNs6770 A B) {M : Type} [AddCommMonoid M] (w : τ → M) (e : M) :
    B.IsWeightedHomogeneous w e ↔ ∀ᶠ n in aux_decl_312, (A n).IsWeightedHomogeneous w e := by
  simpa only [mem_support_iff, IsWeightedHomogeneous] using h.iff fun s => ∀ ⦃d⦄, d ∈ s → Finsupp.weight w d = e
theorem hom (h : AuxNs6770 A B) (e : ℕ) : B.IsHomogeneous e ↔ ∀ᶠ n in aux_decl_312, (A n).IsHomogeneous e := h.aux_sym_1808 1 e
theorem aux_sym_377 (h : AuxNs6770 A B) : ∀ᶠ n in aux_decl_312, (A n).totalDegree = B.totalDegree :=
  h.aux_decl_382.mono fun _ e => by rw [totalDegree, totalDegree, e]
theorem aux_sym_303 (h : AuxNs6770 A B) : IsUnit B ↔ ∀ᶠ n in aux_decl_312, IsUnit (A n) := by
  simpa only [aux_iff_lem_1376, totalDegree, ne_eq, support_eq_empty] using
    h.iff fun s => s ≠ ∅ ∧ (s.sup fun d => d.sum fun _ e => e) = 0
theorem mul (h : AuxNs6770 A B) (h' : AuxNs6770 A' B') : AuxNs6770 (fun n => A n * A' n) (B * B') := by
  obtain ⟨P, rfl, e⟩ := h
  obtain ⟨P', rfl, e'⟩ := h'
  exact ⟨P * P', map_mul _ _ _, (e.and e').mono fun n a => by rw [map_mul, a.1, a.2]⟩
theorem aux_sym_60 (h : AuxNs6770 A B) (h' : AuxNs6770 A' B') : AuxNs6770 (fun n => A n - A' n) (B - B') := by
  obtain ⟨P, rfl, e⟩ := h
  obtain ⟨P', rfl, e'⟩ := h'
  exact ⟨P - P', map_sub _ _ _, (e.and e').mono fun n a => by rw [map_sub, a.1, a.2]⟩
theorem eq (h : AuxNs6770 A B) (h' : AuxNs6770 A' B') : B = B' ↔ ∀ᶠ n in aux_decl_312, A n = A' n := by
  simpa only [sub_eq_zero] using (h.aux_sym_60 h').aux_sym_256
theorem C (c : ℕ → L) : AuxNs6770 (fun n => (C (c n) : MvPolynomial τ L)) (C (π c)) :=
  ⟨MvPolynomial.C c, map_C _ _, .of_forall fun _ => map_C _ _⟩
theorem const (G : MvPolynomial τ L) : AuxNs6770 (fun _ => G) (map (π.comp (Pi.constRingHom ℕ L)) G) :=
  ⟨map (Pi.constRingHom ℕ L) G, map_map _ _ _, .of_forall fun _ => (map_map _ _ _).trans (map_id G)⟩
theorem aux_decl_5 [Finite τ] {g : ℕ → τ → MvPolynomial τ' L} {g' : τ → MvPolynomial τ' (AuxNs4682 L)} (hg : ∀ i, AuxNs6770 (fun n => g n i) (g' i))
    (h : AuxNs6770 A B) : AuxNs6770 (fun n => bind₁ (g n) (A n)) (bind₁ g' B) := by
  obtain ⟨P, rfl, e⟩ := h
  choose Q aux_sym_1323 aux_sym_1492 using hg
  exact ⟨bind₁ Q P, by rw [map_bind₁, funext aux_sym_1323], (e.and (eventually_all.2 aux_sym_1492)).mono fun n a => by
    rw [map_bind₁, funext a.2, a.1]⟩
theorem eval (h : AuxNs6770 A B) (y : ℕ → τ → L) : eval (fun i => π fun n => y n i) B = π fun n => eval (y n) (A n) := by
  obtain ⟨P, rfl, e⟩ := h
  rw [show (fun i => π fun n => y n i) = π ∘ fun i n => y n i from rfl, ← map_eval, aux_sym_10723]
  refine e.mono fun n e => ?_
  rw [← e, show y n = ev L n ∘ fun i n => y n i from rfl, ← map_eval, Pi.evalRingHom_apply]
theorem aux_sym_148 (h : AuxNs6770 A B) (h' : AuxNs6770 A' B') (d : B ∣ B') : ∀ᶠ n in aux_decl_312, A n ∣ A' n := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨c', hc⟩ := aux_lem_15894 c
  exact ((h'.eq (h.mul hc)).1 rfl).mono fun n e => ⟨_, e⟩
theorem aux_decl_50 [Finite τ] (h : AuxNs6770 A B) (p : ∀ᶠ n in aux_decl_312, Prime (A n)) : Prime B := by
  refine Irreducible.prime ⟨fun u => ?_, fun a b e => ?_⟩
  · obtain ⟨_, x, y⟩ := (p.and (h.aux_sym_303.1 u)).exists
    exact x.not_unit y
  · obtain ⟨a', ha⟩ := aux_lem_15894 a
    obtain ⟨b', hb⟩ := aux_lem_15894 b
    rw [ha.aux_sym_303, hb.aux_sym_303, ← Ultrafilter.eventually_or]
    exact (p.and ((h.eq (ha.mul hb)).1 e)).mono fun n x => x.1.irreducible.isUnit_or_isUnit x.2
end AuxNs6770
theorem eventually_eval_iff_of_mvpoly_lem_2 [Finite τ] [Finite τ'] {g : ℕ → τ → MvPolynomial τ' L} {g' : τ → MvPolynomial τ' (AuxNs4682 L)}
    (hg : ∀ i, AuxNs6770 (fun n => g n i) (g' i)) :
    (∀ t, (∀ i, eval t (g' i) = 0) → t = 0) ↔ ∀ᶠ n in aux_decl_312, ∀ t, (∀ i, eval t (g n i) = 0) → t = 0 := by
  have k : ∀ y : ℕ → τ' → L, (∀ i, eval (fun i => π fun n => y n i) (g' i) = 0) ↔ ∀ᶠ n in aux_decl_312, ∀ i, eval (y n) (g n i) = 0 :=
    fun y => by simp only [fun i => (hg i).eval y, eventually_iff_lem_6, eventually_all]
  refine ⟨fun h => aux_lem_31266 fun y => Ultrafilter.eventually_imp.2 fun a => aux_lem_211.1 (h _ ((k y).2 a)), fun h t a => ?_⟩
  obtain ⟨y, rfl⟩ := aux_eq_lem_9021 t
  exact aux_lem_211.2 ((h.and ((k y).1 a)).mono fun n e => e.1 _ e.2)
theorem aux_lem_15200 {m : ℕ} {ι : ℕ → Fin 3 → aux_sym_7951 L 1} {q : ℕ → aux_sym_7951 L 2} (h : ∀ᶠ n in aux_decl_312, aux_sym_7730 m (ι n) (q n)) :
    ∃ ι' q', aux_sym_7730 m ι' q' ∧ (∀ i, AuxNs6770 (fun n => ι n i) (ι' i)) ∧ AuxNs6770 q q' := by
  choose ι' a using fun i => aux_lem_21994 (h.mono fun n e => (e.hom.1 i).totalDegree_le)
  obtain ⟨q', b⟩ := aux_lem_21994 (h.mono fun n e => e.hom.2.totalDegree_le)
  exact ⟨ι', q', ⟨⟨fun i => ((a i).hom m).2 (h.mono fun n e => e.hom.1 i), (b.hom m).2 (h.mono fun n e => e.hom.2)⟩,
    (eventually_eval_iff_of_mvpoly_lem_2 a).2 (h.mono fun n e => e.nz), b.aux_decl_50 (h.mono fun n e => e.prime),
    (AuxNs6770.aux_decl_5 a b).aux_sym_256.2 (h.mono fun n e => e.on)⟩, a, b⟩
theorem aux_lem_12998 {R I : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] {q : I → R} (p : ∀ n, Prime (q n))
    (ne : ∀ i j, q i ∣ q j → i = j) {G : R} (h : G ≠ 0) : {n | q n ∣ G}.Finite := by
  classical
  refine ((UniqueFactorizationMonoid.factors G).toFinset.finite_toSet.biUnion (t := fun r => {n | Associated (q n) r})
    fun r _ => Set.Subsingleton.finite fun i a j b => ne i j (a.trans b.symm).dvd).subset fun n d => ?_
  obtain ⟨r, a, b⟩ := UniqueFactorizationMonoid.exists_mem_factors_of_dvd h (p n).irreducible d
  exact Set.mem_biUnion (Finset.mem_coe.2 (Multiset.mem_toFinset.2 a)) b
theorem of_mvpoly_lem_340 {K M : Type} [CommRing K] [AddCommMonoid M] {w : τ → M} {e : M} {R : MvPolynomial τ K}
    (h : R.IsWeightedHomogeneous w e) (l : M →+ ℕ) {g : τ → MvPolynomial τ' K} (hg : ∀ i, (g i).IsHomogeneous (l (w i))) :
    (bind₁ g R).IsHomogeneous (l e) := by
  rw [R.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [bind₁_monomial, ← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, map_sum]
  refine (IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
  rw [map_nsmul, smul_eq_mul, mul_comm]
  exact (hg i).pow _
theorem eval_eq_lem_132 {K : Type} [CommRing K] (y : τ' → K) (g : τ → MvPolynomial τ' K) (R : MvPolynomial τ K) :
    eval y (bind₁ g R) = eval (fun i => eval y (g i)) R := aeval_bind₁ y g R

end
end aux_sym_10004.AuxNs3998.aux_sym_4567
