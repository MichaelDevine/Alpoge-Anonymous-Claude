import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleMem
set_option autoImplicit false

namespace AuxNs2186.AuxNs4195
open IntermediateField Set aux_sym_9017
open aux_sym_10583 (Over aux_sym_9734)
open Fintype (card)
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)

theorem aux_lem_2525 (aux_sym_6922 : AuxNs2186.auxDef_5028) (aux_sym_2234 : AuxNs2186.mvpolyAevalDef_88) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (fix : AuxNs2186.auxDef_10392) (s e B C : ℕ)
    (tb : (fun s B : ℕ => auxDef_2564 fun k K σ _ _ _ _ _ => IsAlgClosed k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → AuxNs297 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ aux_sym_9017.aux_sym_251 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, aux_sym_6279 k x σ O b → O.valuation φ * aux_sym_9734 O (U j) ^ J ≤ aux_sym_9734 O (U i) ^ J * ht x O ^ g) (B + s) C)
    (aux_sym_9676 : (fun s e : ℕ => auxDef_13530 s fun k _ σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, aux_sym_6279 k x σ O b → (aux_sym_4167 k O fun a => x (J a) / x b) → AuxNs2909 O π → aux_decl_973 D (l * (2 * s + 1)) O π ∨
  ∃ g, AuxStruct77 D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧ O.valuation (x b ^ (s + 4 * card σ * e) * (aux_sym_7980 D fun a => x (J a) / x b) ^ (m + 2 * e)) ≤ O.valuation g) s e)
    (emb : (fun s B : ℕ => auxDef_13530 s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, aux_sym_9017.aux_sym_251 k U = submoduleIInfDef_3 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ aux_sym_9017.aux_sym_251 k x ^ B) (s + 4 * s * e) B) :
    auxDef_13530 s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ C + 1 + 2 * e := by
  intro k K _ _ _ _ fg σ _ _ z D aux_sym_4243 cl ne M hM x l u x1 top aux_sym_10448 rel aux_sym_2231 aux_sym_8261
  have aux_sym_7426 := aux_sym_9676 k K fg σ z D aux_sym_4243 cl ne M hM x l u x1 top aux_sym_10448 rel aux_sym_2231 aux_sym_8261
  have fx := fix s k K fg σ z D aux_sym_4243 cl ne M hM x l u x1 top aux_sym_10448 rel aux_sym_2231 aux_sym_8261
  beta_reduce at aux_sym_7426 fx ⊢
  have aux_sym_1793 := (aux_sym_10746 aux_sym_4243.tb top).trans hM
  have r' : ∀ t, s ≤ t → AuxNs297 k t x := fun t h n a y b c => (rel n a y b c).imp fun A q => ⟨q.1, q.2.1.trans h, q.2.2⟩
  have n' : ∀ t, s ≤ t → aux_sym_4774 D t x := fun t h m a => (aux_sym_8261 m a).imp fun g q => ⟨q.1, fun O o => (q.2 O o).mono (pow_le_pow_right' (aux_le_lem_338 x O) h)⟩
  have em := emb k K fg σ z D aux_sym_4243 cl ne M (hM.trans le_self_add) x l u x1 top aux_sym_10448 (r' _ le_self_add)
    ⟨aux_sym_2231.1, aux_sym_2231.2.1, aux_sym_2231.2.2.1, fun b h => (aux_sym_2231.2.2.2 b h).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b le_self_add) _)⟩ (n' _ le_self_add)
  beta_reduce at em
  have t := tb k K fg σ cl M (hM.trans le_add_self) x x1 top (r' _ le_add_self)
  by_contra! lt
  choose ψ aux_sym_2052 U hU hψ using fun i : Fin (C + 1) => em (i + 1 + 2 * e) (by omega) (s + 4 * card σ * e) (by gcongr)
  obtain ⟨i, j, aux_sym_9412, g, hg⟩ := t (fun i => Fin.append (fun a => ψ i * U i a) 0) fun i => ⟨fun q => by
    obtain ⟨g, aux_sym_6713, hg⟩ := n' (s + 4 * card σ * e) le_self_add (i + 1 + 2 * e) (by omega)
    refine aux_sym_6713 ((Submodule.span_le (p := ⊥)).2 (range_subset_iff.2 fun a => ?_) ((hU i).ge (aux_iff_lem_279.2 hg)))
    exact (mul_eq_zero.1 ((Fin.append_left (fun a => ψ i * U i a) (0 : Fin s → K) a).symm.trans (congrFun q _))).resolve_left (aux_sym_2052 i), fun a => by
    refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · beta_reduce
      rw [Fin.append_left]
      exact aux_sym_9569 x1 B s (hψ i a)
    · beta_reduce
      rw [Fin.append_right]
      exact zero_mem _⟩
  obtain ⟨φ, aux_sym_5027, hφ⟩ := hg (l * (g + 1))
  obtain ⟨δ, hδ⟩ : ∃ δ, (j : ℕ) + 1 + 2 * e = i + 1 + 2 * e + (δ + 1) := ⟨j - i - 1, by omega⟩
  obtain ⟨a₀, e1⟩ := id x1
  have al : ∀ a, IsAlgebraic k (φ * (ψ j / ψ i) ^ (l * (g + 1)) * u ^ ((δ + 1) * (g + 1)) * x a) := fun a => fx (2 * s + 1) _ fun O b π pd un => by
    obtain ⟨J, aux_sym_2110⟩ := (aux_sym_6922 k K fg σ z D aux_sym_4243 _ x top cl x1 aux_sym_10448).1 O b pd
    refine (aux_sym_7426 (j + 1) j.1.succ_pos (by omega) O b J π pd aux_sym_2110 un).imp_right fun ⟨g', g1, g2⟩ => ?_
    have h := hφ O b pd
    obtain ⟨aux_sym_3389, aux_sym_2756, t, o, d, -⟩ := pd
    have aux_sym_8177 := (aux_sym_1466 k K fg σ O t o d).1
    obtain ⟨aux_sym_6643, a', -⟩ := aux_sym_2234 k K fg σ z D aux_sym_4243 O _ aux_sym_8177.2 aux_sym_2110
    have hx : ∀ a, O.valuation (x a) ≤ O.valuation (x b) := fun a => (O.valuation_le_iff _ _).2 ⟨⟨_, aux_sym_2756 a⟩, div_mul_cancel₀ _ aux_sym_3389⟩
    have X : ht x O = O.valuation (x b) := le_antisymm (aux_sym_2116 (by simpa only [e1, map_one] using hx a₀) hx) (aux_le_lem_7029 x O b)
    have hu := (a' _ _ _).1 (aux_sym_2231.2.2.1 O aux_sym_8177)
    beta_reduce at hu
    rw [X] at h hu
    rw [hδ] at g2
    refine aux_decl_340 (c := s + 4 * card σ * e) (m := i + 1 + 2 * e) aux_sym_3389 aux_sym_6643 (aux_sym_2052 i) (by rw [← e1]; exact aux_sym_2756 a₀) (aux_sym_2756 a) h (le_trans (by rw [map_mul, map_mul _ (ψ j)]; exact mul_le_mul' le_rfl g2)
      (aux_sym_4680 (p := ψ j) (U := U j) aux_sym_8177.2 (fun a => ?_) ((hU j).ge (aux_iff_lem_279.2 g1)))) (Finset.sup_le fun a _ => ?_) hu
    · exact (congrArg _ (Fin.append_left (fun a => ψ j * U j a) (0 : Fin s → K) a).symm).trans_le (aux_le_lem_10472 O _ _)
    · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
      · have := (a' _ _ _).1 (aux_iff_lem_279.1 ((hU i).le (Submodule.subset_span (mem_range_self a))) O aux_sym_8177)
        beta_reduce at this ⊢
        rw [Fin.append_left, map_mul, map_mul, map_mul, map_pow, map_pow, ← X]
        exact mul_le_mul' le_rfl this
      · beta_reduce
        rw [Fin.append_right, Pi.zero_apply, map_zero]
        exact zero_le
  have h0 := mul_ne_zero (mul_ne_zero aux_sym_5027 (pow_ne_zero (l * (g + 1)) (div_ne_zero (aux_sym_2052 j) (aux_sym_2052 i)))) (pow_ne_zero ((δ + 1) * (g + 1)) aux_sym_2231.2.1)
  exact aux_sym_4243.tb.1.transcendental ne.some (aux_sym_299 top x1 h0 al _)

theorem aux_sym_216 (aux_sym_6922 : AuxNs2186.auxDef_5028) (aux_sym_2234 : AuxNs2186.mvpolyAevalDef_88) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_3549 : aux_sym_4033.aux_sym_7037.computableDef_20) : AuxNs2186.auxDef_2713 := by
  rintro ⟨aux_sym_10075, aux_sym_5665, tb⟩ ⟨cG, aux_sym_1208, aux_sym_9676⟩ ⟨aux_sym_9789, pE, emb⟩ fix
  have ad := fun f g a b => ((aux_sym_3549 f g).2 a b).1
  have mu := fun f g a b => ((aux_sym_3549 f g).2 a b).2.1
  have i0 : Computable fun s : ℕ => s := Computable.id
  exact ⟨_, ad _ _ (ad _ _ (aux_sym_5665.comp (ad _ _ (pE.comp (ad _ _ i0 (mu _ _ (mu _ _ (.const 4) i0) aux_sym_1208))) i0)) (.const 1)) (mu _ _ (.const 2) aux_sym_1208), 
    fun s => aux_lem_2525 aux_sym_6922 aux_sym_2234 aux_sym_1466 fix s _ _ _ (tb _) (aux_sym_9676 s) (emb _)⟩

end AuxNs2186.AuxNs4195
