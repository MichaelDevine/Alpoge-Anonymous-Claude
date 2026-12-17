import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldValuationDerivation54
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs2964.C
open IntermediateField Set Module Submodule AuxNs2186.C
open aux_sym_9017 (AuxStruct153 AuxNs15 aux_sym_6738 derivationDef_50 aux_sym_10287 aux_sym_2744 AuxNs2909 auxDef_3098 ht aux_sym_251 aux_sym_81)
open AuxNs5946 (aux_sym_7787)
theorem aux_sym_216 (aux_sym_5709 : submoduleAlgHomDef_3) (aux_sym_1171 : auxDef_14011) (aux_sym_6458 : auxDef_11313) (aux_sym_3328 : auxDef_10035) (aux_sym_7077 : algHomDef_21) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1168 : aux_sym_9017.auxDef_3761) {k L S M S' σ τ : Type} [Field k] [Algebra aux_sym_7787 k]
    [Field L] [Field S] [Field M] [Field S'] [Algebra k L] [Algebra L M] [Algebra k M] [IsScalarTower k L M] [Algebra k S] [Algebra S S'] [Algebra k S']
    [IsScalarTower k S S'] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {O : ValuationSubring L} {φ : O →+* S} {O' : ValuationSubring M}
    {φ' : O' →+* S'} {X : M} {X' : S'} (c : ∀ c, rel φ (algebraMap k L c) (algebraMap k S c))
    (up : ∀ f r, rel φ f r → rel φ' (algebraMap L M f) (algebraMap S S' r)) (x : rel φ' X X') (aux_sym_6786 : Function.Surjective φ') (l : IsLocalHom φ')
    (t : Transcendental L X) (a : adjoin L {X} = ⊤) (t' : Transcendental S X') (a' : adjoin S {X'} = ⊤) {u : σ → L} {i : σ}
    {E : σ → Derivation k L L} (ε : {j // j ≠ i} ≃ τ) {v : τ → S} {Δ : τ → Derivation k S S} (f : AuxStruct153 (k := k) u E) (f' : AuxStruct153 (k := k) v Δ)
    (p : AuxNs2909 O' (algebraMap L M (u i))) (h : ∀ j, rel φ (u j.1) (v (ε j))) {R : ℕ → Submodule k L} (hR : ∀ a, ∀ g ∈ R a, u i ^ a * g ∈ O)
    (cn : ∀ (y : M) D, adjoin L {y} = ⊤ → AuxStruct153 (k := k) (Option.elim · y (algebraMap L M ∘ u)) D → ∃ 𝒱 I, (∀ U ∈ insert I 𝒱, aux_sym_4506 D (y ^ 2)⁻¹ U) ∧
      AuxNs2909 I y⁻¹ ∧ ∀ c f, f ∈ span k {f | ∃ a ≤ c, ∃ g ∈ R a, f = algebraMap L M g * y ^ a} ↔ Le 𝒱 I y c f)
    {ι κ : Type} [Finite ι] [Finite κ] {b : ι → S} {g : κ → S} {w m : ℕ} (aux_sym_6643 : 0 < w) (m0 : 0 < m) (fg : AuxNs15 aux_sym_7787 k) (aux_sym_3389 : b ≠ 0)
    (hb : ∀ j, b j ∈ aux_sym_81 φ ((u i ^ w * ·) '' R w) ∧ derivationDef_50 Δ w (b j)) (g1 : auxDef_3098 k (range b))
    (hc : ∃ c ≠ 0, c ∈ aux_sym_81 φ ((u i ^ (w + 1) * ·) '' R (w + 1))) (hg : ∀ j, g j ∈ aux_sym_6930 Δ (aux_sym_9404 Δ w b) m) :
    ∃ c ≠ 0, ∃ a, ∀ J, ∀ p ∈ aux_sym_251 k g ^ J, c * p ∈ aux_sym_81 φ ((u i ^ (a + m * J) * ·) '' R (a + m * J)) := by
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 k).injective
  let _ : Algebra aux_sym_7787 M := ((algebraMap k M).comp (algebraMap aux_sym_7787 k)).toAlgebra
  let _ : Algebra aux_sym_7787 S' := ((algebraMap k S').comp (algebraMap aux_sym_7787 k)).toAlgebra
  have : IsScalarTower aux_sym_7787 k M := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower aux_sym_7787 k S' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s, hs⟩ := aux_sym_304 fg
  obtain ⟨D, D', u', E', Δ', ε', d, d', e', δ', aux_sym_3308, hu, r, aux_sym_6568⟩ := aux_sym_3431 c up x aux_sym_7649 aux_sym_1168 fg hs l t a t' a' ε f f' p h
  obtain ⟨𝒱, I, n1, aux_sym_6544, aux_sym_1186⟩ := cn _ D (aux_sym_43 t a ((map_ne_zero _).1 p.1)).2 d
  have aux_sym_2679 : X' ≠ 0 := fun e => t' (e ▸ isAlgebraic_zero)
  have aux_sym_8380 := inv_ne_zero (pow_ne_zero 2 aux_sym_2679)
  have o : 1 ≤ I.valuation (algebraMap L M (u i) * X) := by
    have := aux_sym_6544.2.1.le
    rwa [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 fun e => aux_sym_6544.1 (by rw [e, inv_zero]))] at this
  have lv : ∀ a, ∀ r ∈ aux_sym_81 φ ((u i ^ a * ·) '' R a), ∃ f, Le 𝒱 I (algebraMap L M (u i) * X) a f ∧ rel φ' f (algebraMap S S' r * X' ^ a) := fun a r q => by
    obtain ⟨_, ⟨g, q, rfl⟩, q'⟩ := aux_iff_lem_2002.1 q
    exact ⟨_, (aux_sym_1186 a _).1 (subset_span ⟨a, le_rfl, g, q, rfl⟩), aux_sym_176 up x q'⟩
  have aux_sym_3549 : ∀ a, ∀ U ∈ insert I 𝒱, algebraMap k M a ∈ U := fun a U q => (n1 U q).1.2 a
  obtain ⟨c₀, c0, hc⟩ := hc
  obtain ⟨N, y, aux_sym_2072⟩ := aux_sym_3328 k S' d'.fg _ _ D' d' ι κ _ _ _ m (aux_sym_6458 k S' d'.fg _ _ D' d' ι κ _ _ _ m m0 aux_sym_8380
    ((aux_sym_7077 k S S' τ v Δ X' D' f' a' d' w aux_sym_6643).2 ι κ b g m m0 aux_sym_3389 (fun j => (hb j).2) hg))
  have aux_sym_6682 : ∀ c r, (∃ f, Le 𝒱 I (algebraMap L M (u i) * X) c f ∧ rel φ' f r) →
      r ∈ Subfield.closure {r | ∃ c f, Le 𝒱 I (algebraMap L M (u i) * X) c f ∧ rel φ' f r} := fun c r h => Subfield.subset_closure (by exact ⟨c, h⟩)
  have aux_sym_10862 := gen t' a' aux_sym_3389 g1 c0 (fun a => aux_sym_6682 0 _ ⟨_, ⟨fun U q => aux_sym_3549 a U (Or.inr q), by
    rw [pow_zero]; exact (I.valuation_le_one_iff _).2 (aux_sym_3549 a I (Or.inl rfl))⟩, aux_sym_13 c up a⟩) (fun j => aux_sym_6682 w _ (lv w _ (hb j).1)) (aux_sym_6682 _ _ (lv _ _ hc))
  obtain ⟨e, q, ρ, z, rfl, aux_sym_9724, aux_sym_1323, aux_sym_1492⟩ := den (x := y) l o fun j => aux_sym_10862 _
  have θ : rel φ' (u' (.inr (some i)) * (algebraMap L M (u i) * ((algebraMap L M (u i) * X) ^ 2)⁻¹)) (X' ^ 2)⁻¹ := by
    have := p.1
    have := x.aux_sym_82 aux_sym_2679
    convert (x.pow 2).aux_decl_130 l (pow_ne_zero 2 aux_sym_2679) using 1
    rw [hu]
    field_simp
  obtain ⟨Ψ, ac, ψ⟩ := aux_sym_5709 M S' _ _ O' φ' u' _ E' ε' _ Δ' aux_sym_6786 l (fun a => aux_sym_13 c up (algebraMap aux_sym_7787 k a)) e' aux_sym_3308 (by rw [hu]; exact p) r δ' 𝒱 I _ _ θ.1
    k (Fin N) z (fun U q => aux_sym_6568 U _ (n1 U q).1 (n1 U q).2) aux_sym_6544 (θ.2.trans_ne aux_sym_8380) (range_subset_iff.2 fun a => aux_iff_lem_2002.2 ⟨_, aux_sym_3549 a, aux_sym_13 c up a⟩)
  rw [θ.2] at ac
  obtain ⟨δ, aux_sym_8248⟩ := aux_sym_1171 k S' S' _ Empty _ _ Empty.elim _ D' Δ' hs d' δ' N (φ' ∘ z) Ψ ι κ _ 1 _ _ m w 0 1 ac aux_sym_8380 aux_sym_2072 (fun j => by
    obtain ⟨f, q, q'⟩ := lv w _ (hb j).1
    refine (ψ w 0).ge (aux_iff_lem_2002.2 ⟨f, And.intro (fun U n => ?_) ?_, q'⟩)
    · rw [pow_zero]; exact (U.valuation_le_one_iff _).2 (q.1 U n)
    · rw [pow_zero, mul_one]; exact q.2) ⟨by simp, fun γ _ => by simpa using ac.one.1⟩
  have h1 : ∀ U : ValuationSubring M, U.valuation 1 ≤ ht (fun i => (z i : M)) U ^ δ := fun U => by
    rw [map_one]
    exact one_le_pow_of_one_le' (le_max_left _ _) δ
  obtain ⟨Q, aux_sym_5336, -⟩ := aux_sym_5331 c up x hR ((aux_sym_1186 _ _).2 (aux_sym_1492 0 δ 1 (fun U _ => h1 U) (by rw [pow_zero, one_mul]; exact h1 I)))
  rw [mul_one] at aux_sym_5336
  refine ⟨Q.leadingCoeff, Polynomial.leadingCoeff_ne_zero.2 fun n => pow_ne_zero δ aux_sym_9724 (((aux_sym_1323.pow δ).aux_sym_1952 aux_sym_5336).trans (by rw [n, map_zero])),
    Q.natDegree, fun J π n => ?_⟩
  have aux_sym_5555 := aux_sym_8248 J (algebraMap S S' π * (X' ^ m) ^ J) (by rw [one_mul J]; exact aux_sym_9569 (X' ^ m) n)
  simp only [one_pow, one_mul] at aux_sym_5555
  obtain ⟨F, aux_sym_3657, aux_sym_9236⟩ := aux_iff_lem_2002.1 ((ψ _ δ).le aux_sym_5555)
  obtain ⟨P, aux_sym_4183, aux_sym_7150⟩ := aux_sym_5331 c up x hR ((aux_sym_1186 _ _).2 (aux_sym_1492 _ δ F aux_sym_3657.1 aux_sym_3657.2))
  obtain ⟨G, aux_sym_9378, aux_sym_7587⟩ := aux_sym_7150 (Q.natDegree + m * J)
  rw [top t' (p := π) (m := m) (J := J) (aux_sym_4183.aux_sym_1952 (aux_sym_5336.mul aux_sym_9236))]
  exact aux_iff_lem_2002.2 ⟨_, ⟨G, aux_sym_9378, rfl⟩, aux_sym_7587⟩

theorem ext (aux_sym_6563 : AuxNs2186.C.ringHomAlgHomDef_69) (aux_sym_10958 : AuxNs2186.C.auxDef_12463) (aux_sym_5709 : AuxNs2186.C.submoduleAlgHomDef_3) (aux_sym_1171 : AuxNs2186.C.auxDef_14011) (aux_sym_6458 : AuxNs2186.C.auxDef_11313) (aux_sym_3328 : AuxNs2186.C.auxDef_10035) (aux_sym_7077 : AuxNs2186.C.algHomDef_21)
    (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1168 : aux_sym_9017.auxDef_3761) (aux_sym_3308 : aux_sym_9017.ringHomAlgHomProdDef) : AuxNs2186.C.auxDef_10730 := by
  intro k _ _ L S σ τ _ _ _ _ _ _ _ _ O φ u i E ε v Δ aux_sym_6786 l c f d p h f' μ ι κ _ _ b g w aux_sym_6643 m m0 fg z aux_sym_3389 hb g1 hc hg
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 k).injective
  obtain ⟨O', φ', h_step_52094, l', -, un, x, up⟩ := aux_sym_6563 L S O φ aux_sym_6786 l
  obtain ⟨_, t, a⟩ := aux_sym_8801 k L
  obtain ⟨_, t', a'⟩ := aux_sym_8801 k S
  exact aux_sym_216 aux_sym_5709 aux_sym_1171 aux_sym_6458 aux_sym_3328 aux_sym_7077 aux_sym_7649 aux_sym_1168 c (fun f r q => by obtain ⟨h, rfl⟩ := q; exact up ⟨f, h⟩) x h_step_52094 l' t a t' a' ε f f' (un _ p) h (R := aux_sym_6930 E μ)
    (fun a g q => aux_decl_305 aux_sym_3308 f d p z (fun g n r _ => by exact n O r _ p) q) (fun y D s s' => aux_sym_10958 k L (RatFunc L) σ u E y D f s s' μ) aux_sym_6643 m0 fg aux_sym_3389 hb g1 hc hg
end AuxNs2186.AuxNs2964.C
