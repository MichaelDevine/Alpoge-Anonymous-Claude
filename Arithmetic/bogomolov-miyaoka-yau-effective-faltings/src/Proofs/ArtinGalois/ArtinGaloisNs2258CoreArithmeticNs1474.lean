import Proofs.ArtinGalois.ArtinGaloisNs2258CoeffEqZero
import Proofs.ArtinGalois.ArtinGaloisNs2258SumNeZero
import Proofs.CoreArithmetic.ArtinGaloisNs2258PrimeSpectrumIdeal

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs2258
open ArtinGaloisNs1868.V IsLocalRing Polynomial IntermediateField Module Filter
open scoped Classical Polynomial.Bivariate

variable {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [IsAlgClosed K] [CharZero K] {g m N : ℕ}

variable (g N) in
def CoreArithmeticNs1474 (T : Set (SchemesCurvesNs10 m)) (G : k[X][Y]) (a b : Fin m → k) : Prop := ∀ (M : Type) [Field M] [Algebra k M] [CoreArithmeticNs2252 k M]
  (P : Fin m → CoreArithmeticNs226 k M) (x y : M), genus k M = g → Function.Injective P → IsModel N P x y G a b →
    ∃ σ ∈ T, σ.ConvexMeasureNs74 k (Set.range fun j => (P j).1.valuationSubring)

variable (h : CoreArithmeticStruct248)
include h

omit [IsAlgClosed K] [CharZero K] in
theorem extend_2 (A : Subring K) (ψ : A →+* k) : ∃ (W : ValuationSubring K) (e : A ≤ W.toSubring) (ψ' : W →+* k),
    (∀ a : A, ψ' ⟨a, e a.2⟩ = ψ a) ∧ (∀ q : ℚ, (q : K) ∈ W) ∧ ∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W := by
  obtain ⟨W, e, ψ', h1, h2⟩ := (h.val_fld_6454 K).1 A k ψ
  have u : ∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W := fun σ s => by
    rw [← h1, Ne, h2, not_lt] at s
    rw [← W.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ s
  refine ⟨W, e, ψ', h1, fun q => ?_, u⟩
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul_mem (intCast_mem W _) (by simpa using u q.den (by simp))

variable {L M : Type} [Field L] [Algebra K L] [CoreArithmeticNs2252 K L] [Field M] [Algebra k M] [CoreArithmeticNs2252 k M] {x y : L} {x' y' : M}
  {P : Fin m → CoreArithmeticNs226 k M}

theorem reduce {A : Subring K} {ψ : A →+* k} (hψ : Function.Surjective ψ) {G : A[X][Y]} (mvpolyPolyDef_182 : G.Monic)
    (tr : Transcendental K x) (top : K⟮x, y⟯ = ⊤) (root : aevalAeval x y (G.map (mapRingHom A.subtype)) = 0)
    {a b : Fin m → k} (μ : IsModel N P x' y' (G.map (mapRingHom ψ)) a b) : genus k M ≤ genus K L ∧
    G.natDegree = finrank K⟮x⟯ L ∧ ∃ (W : ValuationSubring K) (V : Comp2 L W) (e : ResidueField W ≃+* k)
    (e' : V.PolynomialRingsStruct14 ≃+* M),
    A ≤ W.toSubring ∧ (∀ q : ℚ, (q : K) ∈ W) ∧ (∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W) ∧ tot_deg_sum_prod_exists_lem W x = {V} ∧
    (∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) ∧ ∀ c : A,
      e' (V.zmodZmodDef (x - algebraMap K L c)) = x' - algebraMap k M (ψ c) ∧
      e' (V.zmodZmodDef (y - algebraMap K L c)) = y' - algebraMap k M (ψ c) := by
  obtain ⟨W, le, ψ', h1, hq, u⟩ := extend_2 h A ψ
  let i : A →+* W := A.subtype.codRestrict W fun a => le a.2
  have c : ψ'.comp i = ψ := RingHom.ext h1
  have dg : (G.map (mapRingHom i)).natDegree = G.natDegree := mvpolyPolyDef_182.natDegree_map _
  obtain ⟨r, V, e, e', hV, hy, ex, mvpolyPolyMvpolyDef_202, he, matrix_linear_eq_zero_lem_1192, hd⟩ := h.reduce K L W hq k M ψ' x y (G.map (mapRingHom i)) x' y'
    (.of_comp (g := i) (by rw [← c] at hψ; exact hψ)) tr (mvpolyPolyDef_182.map _) top
    (by rw [artin_galois_eq_lem_2608, artin_galois_eq_lem_6408]; rw [artin_galois_eq_lem_2608] at root; exact root) μ.tr μ.top
    (by rw [dg, ← μ.degree, mvpolyPolyDef_182.natDegree_map])
    (by rw [artin_galois_eq_lem_2608, artin_galois_eq_lem_6408, RingHom.comp_assoc, c, ← artin_galois_eq_lem_2608]; exact μ.root)
  have hx : x ∈ V.V := (show V ∈ tot_deg_sum_prod_exists_lem W x by simp [hV]).1
  refine ⟨r, dg ▸ hd, W, V, e, e', le, hq, u, hV, matrix_linear_eq_zero_lem_1192, fun t => ?_⟩
  have m : algebraMap K L t ∈ V.V := (V.above _).2 (le t.2)
  have : e' (V.zmodZmodDef (algebraMap K L t)) = algebraMap k M (ψ t) := by
    rw [← h1, ← he, ← matrix_linear_eq_zero_lem_1192, ← V.val_iff_lem_208]
  rw [V.core_arithmetic_eq_lem_7778 hx m, V.core_arithmetic_eq_lem_7778 hy m, map_sub, map_sub, ex, mvpolyPolyMvpolyDef_202, this]
  exact ⟨rfl, rfl⟩

omit [IsAlgClosed k] [CharZero k] [CoreArithmeticNs2252 k M] in
theorem absDef_24 {W : ValuationSubring K} (hq : ∀ q : ℚ, (q : K) ∈ W) {f : L} (tr : Transcendental K f) {V : Comp2 L W}
    (hV : tot_deg_sum_prod_exists_lem W f = {V}) (e : ResidueField W ≃+* k) (e' : V.PolynomialRingsStruct14 ≃+* M)
    (he : ∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) (Q : Fin m → CoreArithmeticNs226 K L) (u v : Fin m → L)
    (hu : ∀ j, u j ∈ core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W (Q j)) ∧ (Q j).1 (u j) < 1)
    (core_arithmetic_eq_lem_15176 : ∀ j, v j ∈ core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W (Q j)) ∧ (Q j).1 (v j) < 1)
    (hP : ∀ j (P' : CoreArithmeticNs226 k M), P'.1 (e' (V.zmodZmodDef (u j))) < 1 → P'.1 (e' (V.zmodZmodDef (v j))) < 1 → P' = P j)
    (O : ValuationSubring M) : O ∈ Set.range (fun j => (P j).1.valuationSubring) ↔ O.comap e'.toRingHom ∈
      {O | ∃ j P, O = P.1.valuationSubring ∧ MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, P⟩ f = core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W (Q j))} := by
  obtain ⟨-, -, -, b, s⟩ := h.basic K L W hq
  have small : ∀ j p z, MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, p⟩ f = core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W (Q j)) → z ∈ core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W (Q j)) ∧ (Q j).1 z < 1 →
      (coreArithmeticDef_694 e e' he p).1 (e' (V.zmodZmodDef z)) < 1 := fun j p z l hz => by
    rw [core_arithmetic_iff_lem_280]
    refine (((b ⟨V, p⟩).2 z).2.2.1 ((((h.val_fld_5898 K L W hq f tr _ (s (Q j)).1).2.2.2.2.2.2.2.1 _ (b _).1).1 l.symm z
      hz.1).2 (((s (Q j)).2 z).2.2.2 ⟨hz.2.le, ?_⟩))).2
    rw [((Q j).artin_galois_iff_lem_356 hz.2.le).2 hz.2]; simp
  have key : ∀ j p, MatrixLinearNs118.core_arithmetic_eq_lem_236 ⟨V, p⟩ f = core_arithmetic_eq_lem_236 W f (SchemesCurvesStruct118 W (Q j)) → ∀ z, (P j).1 (e' z) = p.1 z := fun j p l z => by
    rw [← hP j _ (small j p _ l (hu j)) (small j p _ l (core_arithmetic_eq_lem_15176 j)), core_arithmetic_iff_lem_280]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨⟨V', p⟩, m, l⟩ := (h.val_fld_2490 K L W hq f tr _ (s (Q j)).1 ((s (Q j)).2 f).1).1
    obtain rfl : V' = V := by simpa [hV] using m
    exact ⟨j, p, SetLike.ext fun z => by rw [Valuation.mem_valuationSubring_iff, ← key j p l]; rfl, l⟩
  · rintro ⟨j, p, eq, l⟩
    refine ⟨j, SetLike.ext fun z => ?_⟩
    obtain ⟨z, rfl⟩ := e'.surjective z
    rw [Valuation.mem_valuationSubring_iff, key j p l, ← Valuation.mem_valuationSubring_iff, ← eq]; rfl

theorem matrix_linear_prop_lem_10 (Δ : SchemesCurvesNs262 K L m) (hΔ : ∀ b, ∀ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, c.IsSmooth ⊤) :
    ∃ s : Finset K, ∀ R : Subring K, ↑s ⊆ (R : Set K) → ∀ b, ∀ c ∈ Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b, c.IsSmooth R := by
  have : ∀ c : ComplexAnalyticNs64 K L m, ∃ s : Finset K, c.IsSmooth ⊤ → ∀ R : Subring K, ↑s ⊆ (R : Set K) → c.IsSmooth R := by
    intro c
    by_cases hc : c.IsSmooth ⊤
    · obtain ⟨α, hα, β, hβ, e⟩ := hc
      obtain ⟨s, -, hs⟩ := (h.MatrixLinearNs2798 K L).1 _ α ⊤ hα
      obtain ⟨t, -, ht⟩ := (h.MatrixLinearNs2798 K L).1 _ β ⊤ hβ
      exact ⟨s ∪ t, fun _ R hR => ⟨α, hs R (.trans (by simp) hR), β, ht R (.trans (by simp) hR), e⟩⟩
    · exact ⟨∅, fun a => (hc a).elim⟩
  choose s hs using this
  refine ⟨Finset.univ.biUnion fun b => (Δ.artin_galois_iff_of_mvpoly_poly_lem_72 b).biUnion s, fun R hR b c hc =>
    hs c (hΔ b c hc) R fun t ht => hR ?_⟩
  simpa only [Finset.mem_coe, Finset.mem_biUnion] using ⟨b, Finset.mem_univ _, c, hc, ht⟩

theorem surj_ne_zero_lem (hg : 2 < 2 * g + m) (A : Subring K) [Algebra.IsAlgebraic A K] {G : A[X][Y]} (mvpolyPolyDef_182 : G.Monic)
    {a b : Fin m → A} (hab : ∀ j, G.evalEval (a j) (b j) = 0) : ∃ (σ : A) (T : Set (SchemesCurvesNs10 m)), σ ≠ 0 ∧ T.Finite ∧
    ∀ ψ : A →+* k, Function.Surjective ψ → ψ σ ≠ 0 → CoreArithmeticNs1474 g N T (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b) := by
  by_cases z : ∀ ψ : A →+* k, Function.Surjective ψ → CoreArithmeticNs1474 g N ∅ (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b)
  · exact ⟨1, ∅, one_ne_zero, Set.finite_empty, fun ψ s _ => z ψ s⟩
  simp only [CoreArithmeticNs1474, not_forall] at z
  obtain ⟨h_eq_hyp_6376, s₀, M₀, _, _, _, P₀, x₀, y₀, rfl, i₀, μ₀, -⟩ := z
  have := separable_exists_lem_6 μ₀.tr
  obtain ⟨L, _, _, _, x, y, tr, top, root⟩ := coeff_eq_zero_of_mvpoly_poly_lem_50 (G.map (mapRingHom A.subtype))
    (by rw [mvpolyPolyDef_182.natDegree_map, ← mvpolyPolyDef_182.natDegree_map (mapRingHom h_eq_hyp_6376), μ₀.degree]; exact finrank_pos)
  obtain ⟨le, hd, -⟩ := reduce h s₀ mvpolyPolyDef_182 tr top root μ₀
  choose Q hx hy using fun j => mvpoly_poly_ne_zero_lem_8 (a := (a j : K)) (b := (b j : K)) top tr (mvpolyPolyDef_182.map _)
    (by rw [mvpolyPolyDef_182.natDegree_map, hd]) root
    ((map_mapRingHom_evalEval A.subtype G _ _).trans (by rw [hab j, map_zero]))
  have inj : Function.Injective Q := fun j j' e => i₀ <| (μ₀.point j' _).2 <| by
    have e1 : a j' = a j := Subtype.ext (artin_galois_eq_lem_8752 (Q j') (hx j') (e ▸ hx j))
    have e2 : b j' = b j := Subtype.ext (artin_galois_eq_lem_8752 (Q j') (hy j') (e ▸ hy j))
    simpa only [Function.comp, e1, e2] using (μ₀.point j _).1 rfl
  have := separable_exists_lem_6 tr
  obtain ⟨d, d1⟩ := polynomial_rings_eq_lem_6832 tr
  have d0 : d ≠ 0 := fun e => by simp [e] at d1
  obtain ⟨Δ, good⟩ := h.matrix_linear_eq_lem_9562 K L ⊤ (fun _ => trivial) m Q d inj (by omega) d0
  obtain ⟨s, hs⟩ := matrix_linear_prop_lem_10 h Δ (h.specialise K L ⊤ (fun _ => trivial) m Q d 16 Δ _ d0 good).1
  obtain ⟨B, j, hj, rfl, sub⟩ := h.core_arithmetic_eq_lem_6388 K L m Q d Δ s inj (by omega) d0 good
  have F := artin_galois_eq_lem_650 A
  obtain ⟨σ, h_mem_hyp_2170, h_step_hyp_7516, H⟩ := (F.mvpoly_poly_finrank_eq_zero_lem B.ρ j).and <| (F.artin_galois_eventually_lem_78 h good.tr tr).and <|
    (eventually_all.2 fun i => F.core_arithmetic_eq_lem_236 h good.tr (Q i) (hx i).le).and
      (eventually_all.2 fun i => F.core_arithmetic_eq_lem_236 h good.tr (Q i) (hy i).le)
  refine ⟨⟨σ, h_mem_hyp_2170⟩, {⟨K, L, Q, d, d0, B, j, hj⟩}, fun e => h_step_hyp_7516 (congrArg Subtype.val e), Set.finite_singleton _,
    fun ψ h_step_hyp_9598 h_ne_hyp_80 M _ _ _ P x' y' _ _ μ => ⟨_, rfl, ?_⟩⟩
  obtain ⟨-, -, W, V, e, e', le, hq, u, hV, he, r⟩ := reduce h h_step_hyp_9598 mvpolyPolyDef_182 tr top root μ
  obtain ⟨h1, h2, h3, h4⟩ := H W le hq (u _ h_ne_hyp_80)
  have hf : tot_deg_sum_prod_exists_lem W (B.Δ j).f = {V} :=
    (Set.Nonempty.subset_singleton_iff (h.closure K L W hq _ good.tr).2.1).1 (hV ▸ h2)
  obtain ⟨Φ⟩ := (h.specialise K L W hq m Q d 16 _ _ d0 (B.good j hj)).2 h1 (hs _ sub) V hf
  refine convex_measure_le_lem_14 e e' he Φ (absDef_24 h hq good.tr hf e e' he Q _ _ (fun i => ⟨h3 i, hx i⟩) (fun i => ⟨h4 i, hy i⟩)
    fun i P' p q => (μ.point i P').2 ?_)
  rw [(r _).1] at p
  rw [(r _).2] at q
  exact ⟨p, q⟩

end Arithmetic2.CoreArithmeticNs50.ArtinGaloisNs2258
