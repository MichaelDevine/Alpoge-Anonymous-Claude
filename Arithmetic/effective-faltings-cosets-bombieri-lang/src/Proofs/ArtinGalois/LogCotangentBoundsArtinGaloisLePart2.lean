module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.WittSubspace.WittSubspaceNs418WittSubspaceLe
public import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
public import Proofs.CoreArithmetic.PolynomialRingsNs10CoreArithmeticEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField MvPolynomial Arithmetic2.V.EffectiveForm

namespace ArtinGaloisBoundsNs4

section Bounds
variable {G G' : ℕ → ℕ}

theorem artin_galois_le_lem_1256 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem combinatorics_graph_le_lem_1586 (hG : CoreArithmeticNs3170 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (artin_galois_le_lem_1256 hG _).le

theorem artin_galois_le_lem_3310 (hG : CoreArithmeticNs3170 G) (b n : ℕ) : b + n ≤ G^[n] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have := artin_galois_le_lem_1256 hG (G^[n] b)
    omega

theorem core_arithmetic_le_lem_770 (hG : CoreArithmeticNs3170 G) (b : ℕ) : 2 ^ b ≤ G b :=
  calc 2 ^ b ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem core_arithmetic_le_lem_62 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b.factorial ≤ G b :=
  calc b.factorial ≤ b ^ b := Nat.factorial_le_pow b
    _ ≤ (b + 2) ^ b := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem abelian_heights_le_lem_1150 (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (g : ℕ) {n : ℕ} (hn : n ≤ 99) : G^[n] g ≤ G' g := by
  have h2 : G^[n] g ≤ G^[G^[99] g] g :=
    combinatorics_graph_le_lem_1586 matrix_eq_zero_lem_168.1 g (by have := artin_galois_le_lem_3310 matrix_eq_zero_lem_168.1 g 99; omega)
  have h3 : jump G g ≤ G' g := by simpa using matrix_eq_zero_lem_168.2 g
  exact h2.trans h3

def artinGaloisDef_1110 (G : ℕ → ℕ) (g : ℕ) : ℕ := (2 ^ G^[5] g).factorial

theorem artin_galois_le_lem_3154 (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (g : ℕ) : artinGaloisDef_1110 G g ≤ G' g := by
  have hG := matrix_eq_zero_lem_168.1
  calc artinGaloisDef_1110 G g ≤ G (2 ^ G^[5] g) := core_arithmetic_le_lem_62 hG _
    _ ≤ G (G (G^[5] g)) := hG.1 (core_arithmetic_le_lem_770 hG _)
    _ = G^[7] g := by simp only [Function.iterate_succ_apply']
    _ ≤ G' g := abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 g (by norm_num)

end Bounds

section ArtinGaloisNs1770
variable {α K L : Type} [Field K] [Field L]

lemma mvpoly_poly_prod_iff_lem_2 (S : Finset α) (q : MvPolynomial (α ⊕ α) ℤ) :
    ∃ (n : ℕ) (q' : MvPolynomial α ℤ), ∀ (M : Type) [Field M] (v : α → M),
      (∀ i, i ∈ S ↔ v i ≠ 0) →
        aeval (Sum.elim v fun i => (v i)⁻¹) q * (∏ i ∈ S, v i) ^ n = aeval v q' := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun M _ v _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨n₁, p', hp'⟩ := hp
    obtain ⟨n₂, q', hq'⟩ := hq
    refine ⟨n₁ + n₂, p' * (∏ i ∈ S, X i) ^ n₂ + q' * (∏ i ∈ S, X i) ^ n₁, fun M _ v core_arithmetic_eq_lem_15176 => ?_⟩
    simp only [map_add, map_mul, map_pow, map_prod, aeval_X, ← hp' M v core_arithmetic_eq_lem_15176, ← hq' M v core_arithmetic_eq_lem_15176]
    ring
  | mul_X p a hp =>
    obtain ⟨n, p', hp'⟩ := hp
    cases a with
    | inl i =>
      exact ⟨n, p' * X i, fun M _ v core_arithmetic_eq_lem_15176 => by
        simp only [map_mul, aeval_X, Sum.elim_inl, ← hp' M v core_arithmetic_eq_lem_15176]; ring⟩
    | inr i =>
      by_cases hi : i ∈ S
      · refine ⟨n + 1, p' * ∏ j ∈ S.erase i, X j, fun M _ v core_arithmetic_eq_lem_15176 => ?_⟩
        have h0 : v i ≠ 0 := (core_arithmetic_eq_lem_15176 i).1 hi
        simp only [map_mul, map_prod, aeval_X, Sum.elim_inr, ← hp' M v core_arithmetic_eq_lem_15176, ← Finset.mul_prod_erase S v hi]
        field_simp
        ring
      · refine ⟨0, 0, fun M _ v core_arithmetic_eq_lem_15176 => ?_⟩
        have h0 : v i = 0 := by
          by_contra h
          exact hi ((core_arithmetic_eq_lem_15176 i).2 h)
        simp [h0]

def IsArtinGaloisIffPred78 (v : α → L) : α ⊕ α → L := Sum.elim v fun a => (v a)⁻¹

lemma artin_galois_prop_lem_2848 [Finite α] {ξ : α → K} {x : α → L} (h : Specialises ξ x)
    (hx : ∀ i, ξ i ≠ 0 ↔ x i ≠ 0) : Specialises (IsArtinGaloisIffPred78 ξ) (IsArtinGaloisIffPred78 x) := by
  classical
  have := Fintype.ofFinite α
  intro q hq
  obtain ⟨n, q', hq'⟩ := mvpoly_poly_prod_iff_lem_2 (Finset.univ.filter fun i => ξ i ≠ 0) q
  have h1 := hq' K ξ fun i => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h2 := hq' L x fun i => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hx i
  rw [IsArtinGaloisIffPred78] at hq
  rw [hq, zero_mul] at h1
  have h3 := h q' h1.symm
  rw [← h2] at h3
  rw [IsArtinGaloisIffPred78]
  refine (mul_eq_zero.mp h3).resolve_right (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i hi => ?_))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact (hx i).1 hi

end ArtinGaloisNs1770

variable {r N : ℕ}

abbrev SchemesCurvesNs6 (r N : ℕ) := Option (Fin N) × Fin (r + 1)

abbrev mvpolyPolyDef_424 (r N : ℕ) := Option (Fin (r + 1) ⊕ (Fin N × Fin (r + 1)))

def artin_galois_eq_lem_56 (a b : SchemesCurvesNs6 r N) : MvPolynomial (SchemesCurvesNs6 r N ⊕ SchemesCurvesNs6 r N) ℤ := X (.inl a) * X (.inr b)

@[simp] lemma artin_galois_eq_lem_294 {M : Type} [Field M] (v : SchemesCurvesNs6 r N → M) (a b : SchemesCurvesNs6 r N) :
    aeval (IsArtinGaloisIffPred78 v) (artin_galois_eq_lem_56 a b) = v a * (v b)⁻¹ := by
  simp [artin_galois_eq_lem_56, IsArtinGaloisIffPred78]

def polynomial_rings_eq_lem_1288 {K : Type} [Field K] (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : SchemesCurvesNs6 r N → K) :
    Set (Fin N × Fin (r + 1)) :=
  {k | Λ k.2 = ∅ ∧ ξ (some k.1, k.2) ≠ 0}

open Classical in
def artinGaloisDef_22 (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1)) (ch : Fin N × Fin (r + 1) → Fin (r + 1))
    (i : Fin N × Fin (r + 1)) : mvpolyPolyDef_424 r N → MvPolynomial (SchemesCurvesNs6 r N ⊕ SchemesCurvesNs6 r N) ℤ
  | none => artin_galois_eq_lem_56 (some i.1, i.2) (some i.1, ch i)
  | some (.inl l) => artin_galois_eq_lem_56 (none, l) (none, o)
  | some (.inr k) =>
    if k ∈ S then artin_galois_eq_lem_56 (some k.1, k.2) (some k.1, ch k) * artin_galois_eq_lem_56 (some i.1, ch i) (some i.1, i.2) else 1

theorem artin_galois_prop_lem {K : Type} [Field K] [CharZero K] (Λ : Fin (r + 1) → Finset (Fin (r + 1)))
    (ξ : SchemesCurvesNs6 r N → K)
    (H : ∀ O : ValuationSubring K, (∀ c : ℚ, (c : K) ∈ O) → IntegralAt Λ O (fun l => ξ (none, l)) →
      ∃ j, IntegralAt Λ O fun l => ξ (some j, l))
    {o : Fin (r + 1)} {ch : Fin N × Fin (r + 1) → Fin (r + 1)} {i : Fin N × Fin (r + 1)} (ho : Λ o = ∅)
    (h_step_hyp_59752 : ξ (none, o) ≠ 0) (hi : i ∈ polynomial_rings_eq_lem_1288 Λ ξ) (hch : ∀ k ∈ polynomial_rings_eq_lem_1288 Λ ξ, ξ (some k.1, ch k) ≠ 0) :
    (aeval (IsArtinGaloisIffPred78 ξ) (artinGaloisDef_22 (polynomial_rings_eq_lem_1288 Λ ξ) o ch i none))⁻¹ ∈
      Algebra.adjoin ℚ (Set.range fun b => aeval (IsArtinGaloisIffPred78 ξ) (artinGaloisDef_22 (polynomial_rings_eq_lem_1288 Λ ξ) o ch i b)) := by
  classical
  set S := polynomial_rings_eq_lem_1288 Λ ξ
  set z : mvpolyPolyDef_424 r N → K := fun b => aeval (IsArtinGaloisIffPred78 ξ) (artinGaloisDef_22 S o ch i b)
  set A := Algebra.adjoin ℚ (Set.range z)
  have h_mem_hyp_1534 : ∀ b, z b ∈ A := fun b => Algebra.subset_adjoin ⟨b, rfl⟩
  have hu : z none = ξ (some i.1, i.2) * (ξ (some i.1, ch i))⁻¹ := by simp [z, artinGaloisDef_22]
  have matrix_linear_eq_zero_lem_1390 : ξ (some i.1, i.2) ≠ 0 := hi.2
  have hc0 : ξ (some i.1, ch i) ≠ 0 := hch i hi
  have hu0 : z none ≠ 0 := by rw [hu]; exact mul_ne_zero matrix_linear_eq_zero_lem_1390 (inv_ne_zero hc0)
  by_contra hnot
  let f : A.toSubring := ⟨z none, h_mem_hyp_1534 none⟩
  have hI : Ideal.span {f} ≠ ⊤ := by
    intro htop
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := (Ideal.span_singleton_eq_top.mp htop).exists_right_inv
    apply hnot
    have h1 : z none * (v : K) = 1 := congrArg Subtype.val core_arithmetic_eq_lem_15176
    rw [inv_eq_of_mul_eq_one_right h1]
    exact v.2
  obtain ⟨V, h_step_hyp_1986, hV⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hQ : ∀ c : ℚ, (c : K) ∈ V := fun c => by
    have := h_step_hyp_1986 (Subalgebra.algebraMap_mem A c)
    simpa using this
  have hint : IntegralAt Λ V (fun l => ξ (none, l)) := by
    refine ⟨o, ho, h_step_hyp_59752, fun l => ?_⟩
    have := h_step_hyp_1986 (h_mem_hyp_1534 (some (.inl l)))
    simpa [z, artinGaloisDef_22, div_eq_mul_inv] using this
  obtain ⟨j, o', ho', coeff_ne_zero_of_val_lem, core_arithmetic_eq_lem_7230⟩ := H V hQ hint
  have hk : (j, o') ∈ S := ⟨ho', coeff_ne_zero_of_val_lem⟩
  have h_eq_hyp_9468 : ξ (some j, ch (j, o')) ≠ 0 := hch _ hk
  have h1 : z (some (.inr (j, o'))) ∈ V := h_step_hyp_1986 (h_mem_hyp_1534 _)
  have h2 : ξ (some j, ch (j, o')) / ξ (some j, o') ∈ V := core_arithmetic_eq_lem_7230 _
  have h3 : (z none)⁻¹ ∈ V := by
    have e : (z none)⁻¹ = z (some (.inr (j, o'))) * (ξ (some j, ch (j, o')) / ξ (some j, o')) := by
      rw [hu]
      simp only [z, artinGaloisDef_22, if_pos hk, map_mul, artin_galois_eq_lem_294]
      field_simp
    rw [e]
    exact mul_mem h1 h2
  have hlt : V.valuation (z none) < 1 := (V.mem_nonunits_iff).1 (hV ⟨f, Ideal.subset_span rfl, rfl⟩)
  have hle := (V.valuation_le_one_iff _).mpr h3
  have h5 := congrArg V.valuation (mul_inv_cancel₀ hu0)
  rw [map_mul, map_one] at h5
  exact lt_irrefl _ (h5 ▸ (mul_le_of_le_one_right' hle).trans_lt hlt)

theorem mvpoly_poly_eq_lem_1260 {G : ℕ → ℕ} (h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G) {E : ArtinGaloisNs758} {g : ℕ} (hτ : Fintype.card E.τ ≤ g)
    (hy : ∀ l, AlgOfSize g E.y (E.y l)) {q : E.K} (hq : q ∈ (⊥ : IntermediateField ℚ E.K))
    (hs : AlgOfSize g E.y q) : ∃ n : ℤ, (((2 ^ G g).factorial : ℕ) : E.K) * q = n := by
  classical
  obtain ⟨a, b, -, hb, polynomial_rings_eq_lem_496, hab⟩ := h_eq_hyp_9320.2.2.2.2.1 E g E.τ E.y q ⟨hτ, hτ, hy⟩ hs ((bot_le : (⊥ : IntermediateField ℚ E.K) ≤ gen E.y) hq)
  obtain ⟨q₀, rfl⟩ := IntermediateField.mem_bot.mp hq
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : C q₀ * map (algebraMap ℤ ℚ) b - map (algebraMap ℤ ℚ) a = 0 := by
    apply E.indep
    simp only [map_sub, map_mul, aeval_C, aeval_map_algebraMap, map_zero]
    rw [mul_comm, hab, sub_self]
  have hb' : b ≠ 0 := fun h => polynomial_rings_eq_lem_496 (by simp [h])
  obtain ⟨β, hβ⟩ := (MvPolynomial.ne_zero_iff).mp hb'
  have hcoeff : (b.coeff β : ℚ) * q₀ = a.coeff β := by
    have := MvPolynomial.eq_zero_iff.mp matrix_linear_eq_of_mvpoly_poly_lem_444 β
    simp only [coeff_sub, coeff_C_mul, coeff_map, algebraMap_int_eq, eq_intCast] at this
    linear_combination this
  have hle : (b.coeff β).natAbs ≤ 2 ^ G g :=
    (Finset.single_le_sum (f := fun a => (b.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
      (mem_support_iff.mpr hβ)).trans hb.2
  have hdvd : (b.coeff β).natAbs ∣ (2 ^ G g).factorial :=
    Nat.dvd_factorial (Int.natAbs_pos.mpr hβ) hle
  obtain ⟨e, he⟩ := Int.natAbs_dvd.mp (Int.natCast_dvd_natCast.mpr hdvd)
  refine ⟨e * a.coeff β, ?_⟩
  have matrix_linear_eq_zero_lem_1192 : (((2 ^ G g).factorial : ℕ) : E.K) = ((b.coeff β * e : ℤ) : E.K) := by exact_mod_cast he
  rw [matrix_linear_eq_zero_lem_1192]
  have hc : ((b.coeff β : ℤ) : E.K) * ((q₀ : ℚ) : E.K) = ((a.coeff β : ℤ) : E.K) := by
    have := congrArg (algebraMap ℚ E.K) hcoeff
    simpa using this
  simp only [Int.cast_mul, eq_ratCast] at hc ⊢
  calc (b.coeff β : E.K) * e * q₀ = e * ((b.coeff β : E.K) * q₀) := by ring
    _ = e * a.coeff β := by rw [hc]

theorem artin_galois_eq_of_mvpoly_poly_lem_336 {ι K : Type} [Field K] [CharZero K] {L : IntermediateField ℚ K} (p : MvPolynomial ι L)
    (D : ℕ) (hp : ∀ a, ∃ n : ℤ, (D : K) * (p.coeff a : K) = n) :
    ∃ p' : MvPolynomial ι ℤ, ∀ z : ι → K, aeval z p' = D * aeval z p := by
  classical
  choose n hn using hp
  refine ⟨∑ a ∈ p.support, monomial a (n a), fun z => ?_⟩
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum, algebraMap_int_eq, eq_intCast, ← hn]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [IntermediateField.algebraMap_apply]
  ring

variable {G : ℕ → ℕ}

theorem artin_galois_prop_lem_1630 (hA : PolynomialRingsNs10.CoreArithmeticNs1630 G) (hG : CoreArithmeticNs3170 G) {E : ArtinGaloisNs758} {g : ℕ} {ξ : SchemesCurvesNs6 r N → E.K}
    (hF : ∀ v, AlgOfSize g E.y (ξ v)) (a b : SchemesCurvesNs6 r N) : AlgOfSize (G (G g)) E.y (ξ a * (ξ b)⁻¹) :=
  (hA E (G g) _ _ ((hF a).mono (artin_galois_le_lem_1256 hG g).le) (PolynomialRingsNs10.CoreArithmeticNs1630.core_arithmetic_eq_lem_90 hA (hF b))).2.1

theorem artin_galois_prop_lem_1246 (hA : PolynomialRingsNs10.CoreArithmeticNs1630 G) (hG : CoreArithmeticNs3170 G) {E : ArtinGaloisNs758} {g : ℕ} {ξ : SchemesCurvesNs6 r N → E.K}
    (hF : ∀ v, AlgOfSize g E.y (ξ v)) (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1))
    (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (i : Fin N × Fin (r + 1)) (b : mvpolyPolyDef_424 r N) :
    AlgOfSize (G (G (G g))) E.y (aeval (IsArtinGaloisIffPred78 ξ) (artinGaloisDef_22 S o ch i b)) := by
  classical
  rcases b with _ | (l | k)
  · simpa [artinGaloisDef_22] using (artin_galois_prop_lem_1630 hA hG hF _ _).mono (artin_galois_le_lem_1256 hG _).le
  · simpa [artinGaloisDef_22] using (artin_galois_prop_lem_1630 hA hG hF _ _).mono (artin_galois_le_lem_1256 hG _).le
  · by_cases hk : k ∈ S
    · simpa [artinGaloisDef_22, hk] using (hA E _ _ _ (artin_galois_prop_lem_1630 hA hG hF (some k.1, k.2) (some k.1, ch k))
        (artin_galois_prop_lem_1630 hA hG hF (some i.1, ch i) (some i.1, i.2))).2.1
    · have h1 := PolynomialRingsNs10.CoreArithmeticNs1630.combinatorics_graph_eq_lem_22 hA (hF (none, 0)) 1 (by simp [Nat.one_le_two_pow])
      have h2 : AlgOfSize (G (G (G g))) E.y ((1 : ℤ) : E.K) :=
        h1.mono ((artin_galois_le_lem_1256 hG _).le.trans (artin_galois_le_lem_1256 hG _).le)
      simpa [artinGaloisDef_22, hk] using h2

theorem mvpoly_poly_sum_exists_lem_16 (h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G) (hG : CoreArithmeticNs3170 G) {E : ArtinGaloisNs758} {g : ℕ}
    {ξ : SchemesCurvesNs6 r N → E.K} (hF : E.ConvexMeasureNs1988 g ξ) (S : Set (Fin N × Fin (r + 1))) (o : Fin (r + 1))
    (ch : Fin N × Fin (r + 1) → Fin (r + 1)) (i : Fin N × Fin (r + 1))
    (hu0 : aeval (IsArtinGaloisIffPred78 ξ) (artinGaloisDef_22 S o ch i none) ≠ 0)
    (hmem : (aeval (IsArtinGaloisIffPred78 ξ) (artinGaloisDef_22 S o ch i none))⁻¹ ∈
      Algebra.adjoin ℚ (Set.range fun b => aeval (IsArtinGaloisIffPred78 ξ) (artinGaloisDef_22 S o ch i b))) :
    ∃ P : MvPolynomial (mvpolyPolyDef_424 r N) ℤ, (artinGaloisDef_1110 G g : E.K) =
      aeval (IsArtinGaloisIffPred78 ξ) (artinGaloisDef_22 S o ch i none) *
        aeval (fun b => aeval (IsArtinGaloisIffPred78 ξ) (artinGaloisDef_22 S o ch i b)) P := by
  classical
  set z : mvpolyPolyDef_424 r N → E.K := fun b => aeval (IsArtinGaloisIffPred78 ξ) (artinGaloisDef_22 S o ch i b)
  set u := z none
  have hA := h_eq_hyp_9320.core_arithmetic_eq_lem_13166
  set g₁ := G (G (G g))
  have hgg : g < G g := artin_galois_le_lem_1256 hG g
  have hg₁ : G g ≤ g₁ := (artin_galois_le_lem_1256 hG _).le.trans (artin_galois_le_lem_1256 hG _).le
  have hsize : ∀ b, AlgOfSize g₁ E.y (z b) := artin_galois_prop_lem_1246 hA hG hF.2.2 S o ch i
  have hρ : AlgOfSize g₁ E.y u⁻¹ := by
    have := (artin_galois_prop_lem_1630 hA hG hF.2.2 (some i.1, ch i) (some i.1, i.2)).mono (artin_galois_le_lem_1256 hG (G (G g))).le
    convert this using 1
    simp [u, z, artinGaloisDef_22]
  let c : Empty → E.K := fun e => e.elim
  have hc : E.ConvexMeasureNs1988 g₁ c := ⟨hF.1.trans (hgg.le.trans hg₁), by simp, fun e => e.elim⟩
  have hcard : Fintype.card (mvpolyPolyDef_424 r N) ≤ g₁ := by
    have h1 : Fintype.card (mvpolyPolyDef_424 r N) = Fintype.card (SchemesCurvesNs6 r N) + 1 := by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
    have := hF.2.1
    omega
  have h_step_hyp_12176 : E.ConvexMeasureNs1988 g₁ z := ⟨hF.1.trans (hgg.le.trans hg₁), hcard, hsize⟩
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) u⁻¹ := by
    have hle : Algebra.adjoin ℚ (Set.range z) ≤
        (Algebra.adjoin (gen c) (Set.range z)).restrictScalars ℚ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    have h2 := isIntegral_algebraMap (R := Algebra.adjoin (gen c) (Set.range z)) (A := E.K)
      (x := ⟨u⁻¹, hle hmem⟩)
    exact h2
  obtain ⟨W, h_step_hyp_18768, -, h_cont_hyp_88, hW⟩ := h_eq_hyp_9320.witt_subspace_eq_lem_48 E g₁ Empty (mvpolyPolyDef_424 r N) c z u⁻¹ hc h_step_hyp_12176 hρ hint
  have hbot : gen c = ⊥ := by rw [gen, Set.range_eq_empty, IntermediateField.adjoin_empty]
  have hy : ∀ l, AlgOfSize (G g₁) E.y (E.y l) := fun l =>
    ((hA E g (ξ (none, 0)) (ξ (none, 0)) (hF.2.2 _) (hF.2.2 _)).2.2.2.2.1 l).mono (hG.1 (hgg.le.trans hg₁))
  have hτ : Fintype.card E.τ ≤ G g₁ := hF.1.trans (hgg.le.trans (hg₁.trans (artin_galois_le_lem_1256 hG _).le))
  have polynomial_rings_eq_lem_148 : ∀ k a, ∃ n : ℤ, (artinGaloisDef_1110 G g : E.K) * ((W.coeff k).coeff a : E.K) = n := by
    intro k a
    have h_mem_hyp_2002 : ((W.coeff k).coeff a : E.K) ∈ (⊥ : IntermediateField ℚ E.K) := hbot ▸ ((W.coeff k).coeff a).2
    exact mvpoly_poly_eq_lem_1260 h_eq_hyp_9320 hτ hy h_mem_hyp_2002 ((h_cont_hyp_88 k).2 a)
  choose CoreArithmeticNs1482 h_mem_hyp_1110 using fun k => artin_galois_eq_of_mvpoly_poly_lem_336 (W.coeff k) (artinGaloisDef_1110 G g) (polynomial_rings_eq_lem_148 k)
  set m := W.natDegree
  refine ⟨-(∑ k ∈ Finset.range m, CoreArithmeticNs1482 k * X none ^ (m - 1 - k)), ?_⟩
  have hsum : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u⁻¹ ^ k = 0 := by
    rw [Polynomial.eval₂_eq_sum_range] at hW
    simpa using hW
  have hmul : ∑ k ∈ Finset.range (m + 1), aeval z (W.coeff k) * u ^ (m - k) = 0 := by
    have := congrArg (· * u ^ m) hsum
    simp only [Finset.sum_mul, zero_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k hk => ?_
    have artin_galois_eq_lem_8704 : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have e : u ^ m = u ^ (m - k) * u ^ k := by rw [← pow_add, Nat.sub_add_cancel artin_galois_eq_lem_8704]
    have h_ne_zero_hyp_1544 : u ≠ 0 := hu0
    rw [e, inv_pow]
    field_simp
  have hlast : aeval z (W.coeff m) = 1 := by
    rw [show W.coeff m = 1 from h_step_hyp_18768.coeff_natDegree, map_one]
  rw [Finset.sum_range_succ, hlast, Nat.sub_self, pow_zero, mul_one] at hmul
  simp only [map_neg, map_sum, map_mul, map_pow, aeval_X, h_mem_hyp_1110]
  have h_abs_hyp_36 : ∀ k ∈ Finset.range m, u * ((artinGaloisDef_1110 G g : E.K) * aeval z (W.coeff k) * z none ^ (m - 1 - k)) =
      (artinGaloisDef_1110 G g : E.K) * (aeval z (W.coeff k) * u ^ (m - k)) := by
    intro k hk
    have artin_galois_eq_lem_8704 : m - k = (m - 1 - k) + 1 := by have := Finset.mem_range.mp hk; omega
    rw [artin_galois_eq_lem_8704, pow_succ]
    ring
  rw [mul_neg, Finset.mul_sum, Finset.sum_congr rfl h_abs_hyp_36, ← Finset.mul_sum]
  have h1 : ∑ k ∈ Finset.range m, aeval z (W.coeff k) * u ^ (m - k) = -1 := by linear_combination hmul
  rw [h1]
  ring

theorem witt_subspace_le_of_mvpoly_poly_lem_2 {F ι : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (P : MvPolynomial ι ℤ) (v : ι → F) (core_arithmetic_eq_lem_15176 : ∀ b, w (v b) ≤ 1) : w (aeval v P) ≤ 1 := by
  have := MvPolynomial.eval₂_mem (s := (WittSubspaceNs418.WittSubspaceNs62.finPlaceDef w).toSubring)
    (f := algebraMap ℤ F) (p := P) (v := v) (fun a _ => by rw [eq_intCast]; exact intCast_mem _ _) core_arithmetic_eq_lem_15176
  exact this

end ArtinGaloisBoundsNs4

open ArtinGaloisBoundsNs4 in
theorem artin_galois_eq_lem_4750 : IsPolynomialRingsEqPred332 := by
  classical
  intro G G' matrix_eq_zero_lem_168 hT E g r N Λ ξ hF H
  have hG := matrix_eq_zero_lem_168.1
  have h_eq_hyp_9320 : PolynomialRingsNs10.CoreArithmeticNs134 G := hT.1
  set Z := Finset.univ.filter fun v : SchemesCurvesNs6 r N => ξ v ≠ 0 with IsConvexMeasureExistsPred82
  have h_le_hyp_13138 : g ≤ G' g := by simpa using abelian_heights_le_lem_1150 matrix_eq_zero_lem_168 g (n := 0) (by norm_num)
  refine ⟨∏ v ∈ Z, X v, artinGaloisDef_1110 G g, ?_, ?_, Nat.factorial_pos _, artin_galois_le_lem_3154 matrix_eq_zero_lem_168 g, ?_⟩
  · have hb := Bounded2.sum_prod_mem_of_mvpoly_poly_lem Z (fun v => (X v : MvPolynomial (SchemesCurvesNs6 r N) ℤ)) (g := 1) (fun v _ => mvpoly_poly_inj_le_lem_8 v)
    refine hb.mono ?_
    have : Z.card ≤ g := (Finset.card_filter_le _ _).trans (by simpa using hF.2.1)
    omega
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun v core_arithmetic_eq_lem_15176 => by simpa [IsConvexMeasureExistsPred82] using core_arithmetic_eq_lem_15176
  · intro F _ _ x hs hxh w hw hint
    have hxv : ∀ v, ξ v ≠ 0 ↔ x v ≠ 0 := by
      intro v
      constructor
      · intro core_arithmetic_eq_lem_15176
        rw [map_prod] at hxh
        simpa using Finset.prod_ne_zero_iff.mp hxh v (by simp [IsConvexMeasureExistsPred82, core_arithmetic_eq_lem_15176])
      · intro hxv core_arithmetic_eq_lem_15176
        exact hxv (by simpa using hs (X v) (by simpa using core_arithmetic_eq_lem_15176))
    obtain ⟨o, ho, hxo, hl⟩ := hint
    by_contra hno
    push_neg at hno
    have h_step_hyp_39952 : ∀ k : Fin N × Fin (r + 1), Λ k.2 = ∅ → x (some k.1, k.2) ≠ 0 →
        ∃ l, w (x (some k.1, k.2)) < w (x (some k.1, l)) := by
      intro k hk coeff_ne_zero_of_val_lem
      by_contra h
      push_neg at h
      exact hno k.1 ⟨k.2, hk, coeff_ne_zero_of_val_lem, h⟩
    choose! ch hch using h_step_hyp_39952
    have h_step_hyp_59752 : ξ (none, o) ≠ 0 := (hxv _).2 hxo
    set S := polynomial_rings_eq_lem_1288 Λ ξ with hS
    have h_sum_hyp_82 : ∀ k ∈ S, Λ k.2 = ∅ ∧ x (some k.1, k.2) ≠ 0 := fun k hk => ⟨hk.1, (hxv _).1 hk.2⟩
    have hpos : ∀ a : F, a ≠ 0 → 0 < w a := fun a ha =>
      lt_of_le_of_ne (apply_nonneg w _) (Ne.symm ((map_ne_zero w).mpr ha))
    have h_step_hyp_62330 : ∀ k ∈ S, x (some k.1, ch k) ≠ 0 := by
      intro k hk h0
      have := hch k (h_sum_hyp_82 k hk).1 (h_sum_hyp_82 k hk).2
      rw [h0, map_zero] at this
      exact absurd this (not_lt.mpr (apply_nonneg w _))
    have h_mem_hyp_4310 : ∀ k ∈ S, ξ (some k.1, ch k) ≠ 0 := fun k hk => (hxv _).2 (h_step_hyp_62330 k hk)
    obtain ⟨j₀, h_eq_hyp_7248, h_step_hyp_55278, h_nonempty_hyp_30, -⟩ := H ⊤ (fun _ => trivial) ⟨o, ho, h_step_hyp_59752, fun _ => trivial⟩
    set T := Finset.univ.filter fun k => k ∈ S with hT
    have h_ne_zero_hyp_318 : T.Nonempty := ⟨(j₀, h_eq_hyp_7248), by simp [hT, hS, polynomial_rings_eq_lem_1288, h_step_hyp_55278, h_nonempty_hyp_30]⟩
    obtain ⟨i, h_mem_hyp_4128, hmax⟩ :=
      T.exists_max_image (fun k => w (x (some k.1, k.2) / x (some k.1, ch k))) h_ne_zero_hyp_318
    have hi : i ∈ S := by simpa [hT] using h_mem_hyp_4128
    have hmem := artin_galois_prop_lem Λ ξ H ho h_step_hyp_59752 hi h_mem_hyp_4310
    have hu0 : aeval (IsArtinGaloisIffPred78 ξ) (artinGaloisDef_22 S o ch i none) ≠ 0 := by
      simpa [artinGaloisDef_22] using ⟨hi.2, h_mem_hyp_4310 i hi⟩
    obtain ⟨P, hP⟩ := mvpoly_poly_sum_exists_lem_16 h_eq_hyp_9320 hG hF S o ch i hu0 hmem
    set Q : MvPolynomial (mvpolyPolyDef_424 r N) ℤ := C ((artinGaloisDef_1110 G g : ℕ) : ℤ) - X none * P with h_step_hyp_55996
    have hQ : aeval (IsArtinGaloisIffPred78 ξ) (bind₁ (artinGaloisDef_22 S o ch i) Q) = 0 := by
      rw [aeval_bind₁]
      simp only [h_step_hyp_55996, map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, Int.cast_natCast, map_natCast]
      rw [← hP, sub_self]
    have hQx := artin_galois_prop_lem_2848 hs hxv _ hQ
    rw [aeval_bind₁] at hQx
    simp only [h_step_hyp_55996, map_sub, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, Int.cast_natCast, map_natCast,
      sub_eq_zero] at hQx
    set z' : mvpolyPolyDef_424 r N → F := fun b => aeval (IsArtinGaloisIffPred78 x) (artinGaloisDef_22 S o ch i b) with hz'
    have hxi : x (some i.1, i.2) ≠ 0 := (h_sum_hyp_82 i hi).2
    have h_step_hyp_34840 : x (some i.1, ch i) ≠ 0 := h_step_hyp_62330 i hi
    have h_step_hyp_4992 : w (z' none) < 1 := by
      have e : z' none = x (some i.1, i.2) / x (some i.1, ch i) := by simp [hz', artinGaloisDef_22, div_eq_mul_inv]
      rw [e, map_div₀]
      exact (div_lt_one (hpos _ h_step_hyp_34840)).mpr (hch i (h_sum_hyp_82 i hi).1 hxi)
    have matrix_linear_eq_lem_13028 : ∀ b, w (z' b) ≤ 1 := by
      rintro (_ | (l | k))
      · exact h_step_hyp_4992.le
      · have e : z' (some (.inl l)) = x (none, l) / x (none, o) := by simp [hz', artinGaloisDef_22, div_eq_mul_inv]
        rw [e, map_div₀]
        exact div_le_one_of_le₀ (hl l) (apply_nonneg w _)
      · by_cases hk : k ∈ S
        · have e : z' (some (.inr k)) =
              (x (some k.1, k.2) / x (some k.1, ch k)) / (x (some i.1, i.2) / x (some i.1, ch i)) := by
            simp only [hz', artinGaloisDef_22, if_pos hk, map_mul, artin_galois_eq_lem_294]
            field_simp
          rw [e, map_div₀]
          exact div_le_one_of_le₀ (hmax k (by simpa [hT] using hk)) (apply_nonneg w _)
        · simp [hz', artinGaloisDef_22, hk]
    have h_abs_le_hyp_186 := witt_subspace_le_of_mvpoly_poly_lem_2 w P z' matrix_linear_eq_lem_13028
    have hlt : w (artinGaloisDef_1110 G g : F) < 1 := by
      rw [hQx, map_mul]
      exact (mul_le_of_le_one_right (apply_nonneg w _) h_abs_le_hyp_186).trans_lt h_step_hyp_4992
    rw [hw] at hlt
    exact lt_irrefl _ hlt

end Corollaries.LogCotangent
