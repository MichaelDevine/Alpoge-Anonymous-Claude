import Proofs.IntermediateField.IntermediateFieldPolyFinrankEqZero2
import Proofs.IntermediateField.IntermediateFieldValuationPoly10
import Proofs.Polynomial.PolyRingHomAlgHomIff3

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4943
open aux_sym_6463.V IsLocalRing Polynomial IntermediateField Module Filter
open scoped Classical Polynomial.Bivariate

variable {k K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field K] [IsAlgClosed K] [CharZero K] {g m N : ℕ}

variable (g N) in
def AuxNs2555 (T : Set (AuxNs86 m)) (G : k[X][Y]) (a b : Fin m → k) : Prop := ∀ (M : Type) [Field M] [Algebra k M] [aux_sym_6047 k M]
  (P : Fin m → aux_sym_360 k M) (x y : M), aux_sym_2928 k M = g → Function.Injective P → AuxNs6188 N P x y G a b →
    ∃ σ ∈ T, σ.AuxNs346 k (Set.range fun j => (P j).1.valuationSubring)

variable (h : AuxStruct172)
include h

omit [IsAlgClosed K] [CharZero K] in
theorem aux_sym_383 (A : Subring K) (ψ : A →+* k) : ∃ (W : ValuationSubring K) (e : A ≤ W.toSubring) (ψ' : W →+* k),
    (∀ a : A, ψ' ⟨a, e a.2⟩ = ψ a) ∧ (∀ q : ℚ, (q : K) ∈ W) ∧ ∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W := by
  obtain ⟨W, e, ψ', h1, h2⟩ := (h.fld_2861 K).1 A k ψ
  have u : ∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W := fun σ s => by
    rw [← h1, Ne, h2, not_lt] at s
    rw [← W.valuation_le_one_iff, map_inv₀]
    exact inv_le_one_of_one_le₀ s
  refine ⟨W, e, ψ', h1, fun q => ?_, u⟩
  rw [Rat.cast_def, div_eq_mul_inv]
  exact mul_mem (intCast_mem W _) (by simpa using u q.den (by simp))

variable {L M : Type} [Field L] [Algebra K L] [aux_sym_6047 K L] [Field M] [Algebra k M] [aux_sym_6047 k M] {x y : L} {x' y' : M}
  {P : Fin m → aux_sym_360 k M}

theorem reduce {A : Subring K} {ψ : A →+* k} (hψ : Function.Surjective ψ) {G : A[X][Y]} (aux_sym_1403 : G.Monic)
    (tr : Transcendental K x) (top : K⟮x, y⟯ = ⊤) (root : aevalAeval x y (G.map (mapRingHom A.subtype)) = 0)
    {a b : Fin m → k} (μ : AuxNs6188 N P x' y' (G.map (mapRingHom ψ)) a b) : aux_sym_2928 k M ≤ aux_sym_2928 K L ∧
    G.natDegree = finrank K⟮x⟯ L ∧ ∃ (W : ValuationSubring K) (V : AuxNs5 L W) (e : ResidueField W ≃+* k)
    (e' : V.auxDef_206 ≃+* M),
    A ≤ W.toSubring ∧ (∀ q : ℚ, (q : K) ∈ W) ∧ (∀ σ : A, ψ σ ≠ 0 → (σ : K)⁻¹ ∈ W) ∧ aux_decl_481 W x = {V} ∧
    (∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) ∧ ∀ c : A,
      e' (V.aux_sym_27 (x - algebraMap K L c)) = x' - algebraMap k M (ψ c) ∧
      e' (V.aux_sym_27 (y - algebraMap K L c)) = y' - algebraMap k M (ψ c) := by
  obtain ⟨W, le, ψ', h1, hq, u⟩ := aux_sym_383 h A ψ
  let i : A →+* W := A.subtype.codRestrict W fun a => le a.2
  have c : ψ'.comp i = ψ := RingHom.ext h1
  have dg : (G.map (mapRingHom i)).natDegree = G.natDegree := aux_sym_1403.natDegree_map _
  obtain ⟨r, V, e, e', hV, hy, ex, aux_sym_5223, he, aux_sym_7719, hd⟩ := h.reduce K L W hq k M ψ' x y (G.map (mapRingHom i)) x' y'
    (.of_comp (g := i) (by rw [← c] at hψ; exact hψ)) tr (aux_sym_1403.map _) top
    (by rw [alg_hom_eq_of_poly_ring_hom_lem, eq_of_poly_ring_hom_lem_34]; rw [alg_hom_eq_of_poly_ring_hom_lem] at root; exact root) μ.tr μ.top
    (by rw [dg, ← μ.degree, aux_sym_1403.natDegree_map])
    (by rw [alg_hom_eq_of_poly_ring_hom_lem, eq_of_poly_ring_hom_lem_34, RingHom.comp_assoc, c, ← alg_hom_eq_of_poly_ring_hom_lem]; exact μ.root)
  have hx : x ∈ V.V := (show V ∈ aux_decl_481 W x by simp [hV]).1
  refine ⟨r, dg ▸ hd, W, V, e, e', le, hq, u, hV, aux_sym_7719, fun t => ?_⟩
  have m : algebraMap K L t ∈ V.V := (V.above _).2 (le t.2)
  have : e' (V.aux_sym_27 (algebraMap K L t)) = algebraMap k M (ψ t) := by
    rw [← h1, ← he, ← aux_sym_7719, ← V.aux_sym_4371]
  rw [V.aux_eq_lem_5028 hx m, V.aux_eq_lem_5028 hy m, map_sub, map_sub, ex, aux_sym_5223, this]
  exact ⟨rfl, rfl⟩

omit [IsAlgClosed k] [CharZero k] [aux_sym_6047 k M] in
theorem aux_decl_288 {W : ValuationSubring K} (hq : ∀ q : ℚ, (q : K) ∈ W) {f : L} (tr : Transcendental K f) {V : AuxNs5 L W}
    (hV : aux_decl_481 W f = {V}) (e : ResidueField W ≃+* k) (e' : V.auxDef_206 ≃+* M)
    (he : ∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) (Q : Fin m → aux_sym_360 K L) (u v : Fin m → L)
    (hu : ∀ j, u j ∈ aux_decl_367 W f (aux_sym_4787 W (Q j)) ∧ (Q j).1 (u j) < 1)
    (aux_sym_6589 : ∀ j, v j ∈ aux_decl_367 W f (aux_sym_4787 W (Q j)) ∧ (Q j).1 (v j) < 1)
    (hP : ∀ j (P' : aux_sym_360 k M), P'.1 (e' (V.aux_sym_27 (u j))) < 1 → P'.1 (e' (V.aux_sym_27 (v j))) < 1 → P' = P j)
    (O : ValuationSubring M) : O ∈ Set.range (fun j => (P j).1.valuationSubring) ↔ O.comap e'.toRingHom ∈
      {O | ∃ j P, O = P.1.valuationSubring ∧ AuxNs364.aux_decl_367 ⟨V, P⟩ f = aux_decl_367 W f (aux_sym_4787 W (Q j))} := by
  obtain ⟨-, -, -, b, s⟩ := h.basic K L W hq
  have small : ∀ j p z, AuxNs364.aux_decl_367 ⟨V, p⟩ f = aux_decl_367 W f (aux_sym_4787 W (Q j)) → z ∈ aux_decl_367 W f (aux_sym_4787 W (Q j)) ∧ (Q j).1 z < 1 →
      (comapDef_5 e e' he p).1 (e' (V.aux_sym_27 z)) < 1 := fun j p z l hz => by
    rw [aux_eq_lem_3805]
    refine (((b ⟨V, p⟩).2 z).2.2.1 ((((h.fld_2605 K L W hq f tr _ (s (Q j)).1).2.2.2.2.2.2.2.1 _ (b _).1).1 l.symm z
      hz.1).2 (((s (Q j)).2 z).2.2.2 ⟨hz.2.le, ?_⟩))).2
    rw [((Q j).aux_iff_lem_914 hz.2.le).2 hz.2]; simp
  have key : ∀ j p, AuxNs364.aux_decl_367 ⟨V, p⟩ f = aux_decl_367 W f (aux_sym_4787 W (Q j)) → ∀ z, (P j).1 (e' z) = p.1 z := fun j p l z => by
    rw [← hP j _ (small j p _ l (hu j)) (small j p _ l (aux_sym_6589 j)), aux_eq_lem_3805]
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨⟨V', p⟩, m, l⟩ := (h.fld_1107 K L W hq f tr _ (s (Q j)).1 ((s (Q j)).2 f).1).1
    obtain rfl : V' = V := by simpa [hV] using m
    exact ⟨j, p, SetLike.ext fun z => by rw [Valuation.mem_valuationSubring_iff, ← key j p l]; rfl, l⟩
  · rintro ⟨j, p, eq, l⟩
    refine ⟨j, SetLike.ext fun z => ?_⟩
    obtain ⟨z, rfl⟩ := e'.surjective z
    rw [Valuation.mem_valuationSubring_iff, key j p l, ← Valuation.mem_valuationSubring_iff, ← eq]; rfl

theorem aux_lem_163 (Δ : aux_sym_2482 K L m) (hΔ : ∀ b, ∀ c ∈ Δ.aux_sym_10633 b, c.aux_decl_873 ⊤) :
    ∃ s : Finset K, ∀ R : Subring K, ↑s ⊆ (R : Set K) → ∀ b, ∀ c ∈ Δ.aux_sym_10633 b, c.aux_decl_873 R := by
  have : ∀ c : AuxStruct121 K L m, ∃ s : Finset K, c.aux_decl_873 ⊤ → ∀ R : Subring K, ↑s ⊆ (R : Set K) → c.aux_decl_873 R := by
    intro c
    by_cases hc : c.aux_decl_873 ⊤
    · obtain ⟨α, hα, β, hβ, e⟩ := hc
      obtain ⟨s, -, hs⟩ := (h.aux_sym_10485 K L).1 _ α ⊤ hα
      obtain ⟨t, -, ht⟩ := (h.aux_sym_10485 K L).1 _ β ⊤ hβ
      exact ⟨s ∪ t, fun _ R hR => ⟨α, hs R (.trans (by simp) hR), β, ht R (.trans (by simp) hR), e⟩⟩
    · exact ⟨∅, fun a => (hc a).elim⟩
  choose s hs using this
  refine ⟨Finset.univ.biUnion fun b => (Δ.aux_sym_10633 b).biUnion s, fun R hR b c hc =>
    hs c (hΔ b c hc) R fun t ht => hR ?_⟩
  simpa only [Finset.mem_coe, Finset.mem_biUnion] using ⟨b, Finset.mem_univ _, c, hc, ht⟩

theorem ring_hom_ne_zero_of_poly_subring_lem (hg : 2 < 2 * g + m) (A : Subring K) [Algebra.IsAlgebraic A K] {G : A[X][Y]} (aux_sym_1403 : G.Monic)
    {a b : Fin m → A} (hab : ∀ j, G.evalEval (a j) (b j) = 0) : ∃ (σ : A) (T : Set (AuxNs86 m)), σ ≠ 0 ∧ T.Finite ∧
    ∀ ψ : A →+* k, Function.Surjective ψ → ψ σ ≠ 0 → AuxNs2555 g N T (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b) := by
  by_cases z : ∀ ψ : A →+* k, Function.Surjective ψ → AuxNs2555 g N ∅ (G.map (mapRingHom ψ)) (ψ ∘ a) (ψ ∘ b)
  · exact ⟨1, ∅, one_ne_zero, Set.finite_empty, fun ψ s _ => z ψ s⟩
  simp only [AuxNs2555, not_forall] at z
  obtain ⟨h_step_36782, s₀, M₀, _, _, _, P₀, x₀, y₀, rfl, i₀, μ₀, -⟩ := z
  have := aux_lem_9664 μ₀.tr
  obtain ⟨L, _, _, _, x, y, tr, top, root⟩ := aux_lem_23551 (G.map (mapRingHom A.subtype))
    (by rw [aux_sym_1403.natDegree_map, ← aux_sym_1403.natDegree_map (mapRingHom h_step_36782), μ₀.degree]; exact finrank_pos)
  obtain ⟨le, hd, -⟩ := reduce h s₀ aux_sym_1403 tr top root μ₀
  choose Q hx hy using fun j => aux_lem_593 (a := (a j : K)) (b := (b j : K)) top tr (aux_sym_1403.map _)
    (by rw [aux_sym_1403.natDegree_map, hd]) root
    ((map_mapRingHom_evalEval A.subtype G _ _).trans (by rw [hab j, map_zero]))
  have inj : Function.Injective Q := fun j j' e => i₀ <| (μ₀.point j' _).2 <| by
    have e1 : a j' = a j := Subtype.ext (eq_of_alg_hom_lem_251 (Q j') (hx j') (e ▸ hx j))
    have e2 : b j' = b j := Subtype.ext (eq_of_alg_hom_lem_251 (Q j') (hy j') (e ▸ hy j))
    simpa only [Function.comp, e1, e2] using (μ₀.point j _).1 rfl
  have := aux_lem_9664 tr
  obtain ⟨d, d1⟩ := derivation_eq_lem_39 tr
  have d0 : d ≠ 0 := fun e => by simp [e] at d1
  obtain ⟨Δ, good⟩ := h.aux_sym_7529 K L ⊤ (fun _ => trivial) m Q d inj (by omega) d0
  obtain ⟨s, hs⟩ := aux_lem_163 h Δ (h.aux_sym_9076 K L ⊤ (fun _ => trivial) m Q d 16 Δ _ d0 good).1
  obtain ⟨B, j, hj, rfl, sub⟩ := h.aux_sym_2898 K L m Q d Δ s inj (by omega) d0 good
  have F := of_subring_lem_2 A
  obtain ⟨σ, h_step_28114, h_step_6593, H⟩ := (F.aux_sym_172 B.ρ j).and <| (F.eventually_subset_lem h good.tr tr).and <|
    (eventually_all.2 fun i => F.aux_decl_367 h good.tr (Q i) (hx i).le).and
      (eventually_all.2 fun i => F.aux_decl_367 h good.tr (Q i) (hy i).le)
  refine ⟨⟨σ, h_step_28114⟩, {⟨K, L, Q, d, d0, B, j, hj⟩}, fun e => h_step_6593 (congrArg Subtype.val e), Set.finite_singleton _,
    fun ψ h_step_8442 h_step_10489 M _ _ _ P x' y' _ _ μ => ⟨_, rfl, ?_⟩⟩
  obtain ⟨-, -, W, V, e, e', le, hq, u, hV, he, r⟩ := reduce h h_step_8442 aux_sym_1403 tr top root μ
  obtain ⟨h1, h2, h3, h4⟩ := H W le hq (u _ h_step_10489)
  have hf : aux_decl_481 W (B.Δ j).f = {V} :=
    (Set.Nonempty.subset_singleton_iff (h.closure K L W hq _ good.tr).2.1).1 (hV ▸ h2)
  obtain ⟨Φ⟩ := (h.aux_sym_9076 K L W hq m Q d 16 _ _ d0 (B.good j hj)).2 h1 (hs _ sub) V hf
  refine aux_sym_166 e e' he Φ (aux_decl_288 h hq good.tr hf e e' he Q _ _ (fun i => ⟨h3 i, hx i⟩) (fun i => ⟨h4 i, hy i⟩)
    fun i P' p q => (μ.point i P').2 ?_)
  rw [(r _).1] at p
  rw [(r _).2] at q
  exact ⟨p, q⟩

end aux_sym_5167.AuxNs99.AuxNs4943
