module
public import Proofs.Polynomial.PolyFinsetCardLe
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.Polynomial.PolyTraceRingHom4

@[expose] public section

noncomputable section

open aux_sym_5167.V.aux_sym_7037 Polynomial
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {R S : Type} [CommRing R] [CommRing S]

def AuxStruct2.aux_sym_54 (ν : AuxStruct2 R) (ρ : R →+* S) (Z : Set S) : Prop := ∀ z ∈ Z, ∃ r, ν.size r ≤ 1 ∧ ρ r = z

private theorem poly_le_of_ring_hom_coeff_lem (ν : AuxStruct2 R) (ρ : R →+* S) {q : S[X]} {c : ℕ}
    (h : ∀ k, ∃ r, ν.size r ≤ c ∧ ρ r = q.coeff k) :
    ∃ q₀ : R[X], q₀.map ρ = q ∧ ν.aux_decl_80.size q₀ ≤ q.natDegree + c := by
  choose r hr hρ using h
  refine ⟨∑ k ∈ Finset.range (q.natDegree + 1), monomial k (r k), ?_, ?_⟩
  · rw [Polynomial.map_sum]
    simp only [map_monomial, hρ]
    exact (q.as_sum_range' _ (Nat.lt_succ_self _)).symm
  · refine ν.le_of_poly_coeff_lem_13 ?_ fun k => ?_
    · refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
      exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    · simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs
      · exact hr k
      · rw [ν.size_zero]
        exact Nat.zero_le _

namespace AuxStruct2.aux_sym_54

variable {ν : AuxStruct2 R} {ρ : R →+* S} {Z W : Set S}

theorem mono (h : ν.aux_sym_54 ρ Z) (hW : W ⊆ Z) : ν.aux_sym_54 ρ W :=
  fun z hz => h z (hW hz)

variable {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ}
include hG

theorem aux_lem_426 (h : ν.aux_sym_54 ρ Z) {z : S} (hz : z ∈ Z) : ∃ r, ρ r = z ∧ ν.size r ≤ G^[i + 5] b := by
  obtain ⟨r, hr, e⟩ := h z hz
  exact ⟨r, e, hr.trans (hG.aux_sym_95 (i := i + 4))⟩

theorem aux_lem_30607 {q : S[X]} (h : ν.aux_sym_54 ρ (coeffDef_19 q)) (hq : (auxDef_12916 S).aux_decl_80.size q ≤ G^[i] b) :
    ∃ q₀ : R[X], q₀.map ρ = q ∧ ν.aux_decl_80.size q₀ ≤ G^[i + 5] b := by
  obtain ⟨q₀, e, hs⟩ := poly_le_of_ring_hom_coeff_lem ν ρ fun k => h _ (Set.mem_range_self k)
  rw [poly_eq_lem_38] at hq
  exact ⟨q₀, e, hs.trans (hG.up (hG.aux_le_lem_105 hq) (by omega))⟩

theorem aux_lem_4759 {q : S[X][Y]} (h : ν.aux_sym_54 ρ (polyCoeffDef_23 q)) (hq : (auxDef_12916 S).aux_sym_3472.size q ≤ G^[i] b) :
    ∃ q₀ : R[X][Y], q₀.map (mapRingHom ρ) = q ∧ ν.aux_sym_3472.size q₀ ≤ G^[i + 5] b := by
  have hc : ∀ j, ∃ p : R[X], ν.aux_decl_80.size p ≤ G^[i + 2] b ∧ mapRingHom ρ p = q.coeff j := by
    intro j
    obtain ⟨p, e, hp⟩ := poly_le_of_ring_hom_coeff_lem ν ρ (q := q.coeff j) fun k => h _ ⟨(k, j), rfl⟩
    refine ⟨p, hp.trans ?_, by rw [coe_mapRingHom, e]⟩
    have h₁ := (auxDef_12916 S).aux_decl_80.aux_le_lem_10105 hG hq j
    rw [poly_eq_lem_38] at h₁
    exact hG.aux_le_lem_105 h₁
  obtain ⟨q₀, e, hs⟩ := poly_le_of_ring_hom_coeff_lem ν.aux_decl_80 (mapRingHom ρ) hc
  refine ⟨q₀, e, hs.trans ?_⟩
  have h₂ : q.natDegree ≤ G^[i] b := (auxDef_12916 S).aux_decl_80.poly_le_lem_3 hG hq
  exact hG.up (hG.aux_sym_266 (hG.up h₂ (by omega)) le_rfl) (by omega)

end AuxStruct2.aux_sym_54

variable {G : ℕ → ℕ} (hG : aux_sym_8606 G) {i b : ℕ} {s : AuxNs1294}
include hG

theorem AuxNs1848.AuxNs5898.aux_lem_4385 {t : AuxNs1848 s S} (ht : t.AuxNs5898 (auxDef_12916 S) (G^[i] b))
    (hs : s.AuxNs5898 (G^[i] b)) : ∃ Z : Set S, Z.encard ≤ (G^[i + 30] b : ℕ) ∧
      ∀ (R : Type) [CommRing R] (ν : AuxStruct2 R) (ρ : R →+* S), ν.aux_sym_54 ρ Z →
        ∃ t₀ : AuxNs1848 s R, t₀.ringHomDef_94 ρ = t ∧ t₀.AuxNs5898 ν (G^[i + 5] b) := by
  refine ⟨Set.range t.core ∪ Set.range t.branch ∪
      Set.range (fun p : Σ k : AuxNs175 s.σ.g, Fin (auxDef_6044 s.σ.g k.1) × auxDef_43 (k.1 * s.σ.auxDef_1669 ^ 2) =>
        t.left p.1 p.2.1 p.2.2) ∪ {t.U, t.aux_sym_7085, t.q, t.aux_sym_4614} ∪
      ⋃ η, polyCoeffDef_23 (t.aux_sym_9082 η) ∪ coeffDef_19 (t.denom η) ∪ coeffDef_19 (t.fld_1956 η), ?_, ?_⟩
  · have hA := hG.aux_le_lem_8561 (hs.model.card_le_lem_435 hG) t.core
    have hB := hG.aux_le_lem_8561 (hG.up (hs.branch.card_le_lem_408 hG) (by omega : i + 3 ≤ i + 16)) t.branch
    have hg := hs.model.aux_sym_2928
    have hp := hs.model.aux_le_lem_3215 hG
    have hL : Nat.card (Σ k : AuxNs175 s.σ.g, Fin (auxDef_6044 s.σ.g k.1) × auxDef_43 (k.1 * s.σ.auxDef_1669 ^ 2)) ≤
        G^[i + 16] b := by
      refine hG.up (hG.card_le_lem_420 (hG.up (card_le_lem_200 hG hg) (by omega : i + 6 ≤ i + 10)) fun k => ?_)
        (by omega)
      have hk := aux_le_lem_1310 hG hg k
      have hd : k.1 * s.σ.auxDef_1669 ^ 2 ≤ G^[i + 6] b :=
        hG.aux_sym_351 (hG.up hk (by omega))
          (hG.aux_sym_32 (hG.up hp (by omega)) (show 2 ≤ G^[i + 4] b from hG.aux_le_lem_107 (by norm_num)))
      exact hG.card_le_lem_177 (hG.card_le_lem_283 (hG.up (aux_le_lem_10246 hG (i := i + 5) (hG.up hg (by omega)) hk)
        (by omega))) (hG.up (hG.card_le_lem_87 hd) (by omega))
    have hC := hG.aux_le_lem_8561 hL fun p => t.left p.1 p.2.1 p.2.2
    have hD : ({t.U, t.aux_sym_7085, t.q, t.aux_sym_4614} : Set S).encard ≤ (G^[i + 4] b : ℕ) :=
      hG.aux_le_lem_2 _ (hG.aux_le_lem_2 _ (hG.aux_le_lem_2 _ (hG.aux_le_lem_6894 (i := i) _)))
    have hE : (⋃ η, polyCoeffDef_23 (t.aux_sym_9082 η) ∪ coeffDef_19 (t.denom η) ∪ coeffDef_19 (t.fld_1956 η)).encard ≤
        (G^[i + 8] b : ℕ) := by
      refine hG.i_union_le_lem_6 (hG.up (hs.card_le_lem_383 hG) (by omega)) fun η => ?_
      refine hG.aux_le_lem_98 (hG.aux_le_lem_98 ((auxDef_12916 S).le_of_poly_lem_10 hG (ht.aux_sym_9082 η))
        (hG.aux_le_lem_5803 ((auxDef_12916 S).le_of_poly_lem_136 hG (ht.denom η)) (by omega))) ?_
      exact hG.aux_le_lem_5803 ((auxDef_12916 S).le_of_poly_lem_136 hG (ht.fld_1956 η)) (by omega)
    have h₁ := hG.aux_le_lem_98 hA hB
    have h₂ := hG.aux_le_lem_98 h₁ (hG.aux_le_lem_5803 hC (by omega))
    have h₃ := hG.aux_le_lem_98 h₂ (hG.aux_le_lem_5803 hD (by omega))
    exact hG.aux_le_lem_5803 (hG.aux_le_lem_98 h₃ (hG.aux_le_lem_5803 hE (by omega))) (by omega)
  intro R _ ν ρ hρ
  choose core h_step_20283 h_step_39122 using fun l => hρ (t.core l) (Or.inl (Or.inl (Or.inl (Or.inl ⟨l, rfl⟩))))
  choose branch h_step_3386 h_step_22202 using fun l => hρ (t.branch l) (Or.inl (Or.inl (Or.inl (Or.inr ⟨l, rfl⟩))))
  choose left hleft h_step_36363 using fun k a c => hρ (t.left k a c) (Or.inl (Or.inl (Or.inr ⟨⟨k, a, c⟩, rfl⟩)))
  obtain ⟨U, hU, aux_sym_1384⟩ := hρ t.U (Or.inl (Or.inr (Or.inl rfl)))
  obtain ⟨aux_sym_7085, hUinv, h_step_22271⟩ := hρ t.aux_sym_7085 (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨q, hq, eq⟩ := hρ t.q (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  obtain ⟨aux_sym_4614, h_step_44071, h_step_2872⟩ := hρ t.aux_sym_4614 (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  choose cof h_step_5861 h_step_26664 using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inl hx)⟩)).aux_lem_4759 hG (ht.aux_sym_9082 η)
  choose den h_step_44288 hden using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inl (Or.inr hx)⟩)).aux_lem_30607 hG (ht.denom η)
  choose aux_sym_7314 h_step_12714 hwit using fun η =>
    (hρ.mono fun x hx => Or.inr (Set.mem_iUnion.2 ⟨η, Or.inr hx⟩)).aux_lem_30607 hG (ht.fld_1956 η)
  have h₁ : 1 ≤ G^[i + 5] b := hG.aux_sym_95 (i := i + 4)
  refine ⟨⟨core, branch, left, U, aux_sym_7085, q, aux_sym_4614, cof, den, aux_sym_7314, t.fld_462⟩, ?_, ?_⟩
  · simp only [AuxNs1848.ringHomDef_94, h_step_39122, h_step_22202, h_step_36363, aux_sym_1384, h_step_22271, eq, h_step_2872, h_step_5861, h_step_44288, h_step_12714]
  · exact ⟨fun l => (h_step_20283 l).trans h₁, fun l => (h_step_3386 l).trans h₁, fun k a c => (hleft k a c).trans h₁,
      hU.trans h₁, hUinv.trans h₁, hq.trans h₁, h_step_44071.trans h₁, h_step_26664, hden, hwit,
      fun η => hG.up (ht.fld_462 η) (by omega)⟩

end aux_sym_5167.aux_sym_3096
