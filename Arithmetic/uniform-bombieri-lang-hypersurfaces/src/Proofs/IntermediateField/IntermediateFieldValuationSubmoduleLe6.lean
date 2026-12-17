import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldValuationSubmoduleMem
import Proofs.Derivation.DerivationFinsetCardSubset
set_option autoImplicit false

namespace AuxNs2186.AuxNs3213.W
open IntermediateField Set aux_sym_9017 AuxNs4195
open AuxNs2186.W (aux_sym_2508 aux_sym_5701)
open aux_sym_10583 (Over aux_sym_9734)
open Fintype (card)
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)

theorem aux_lem_2525 (aux_sym_1032 : AuxNs2186.W.auxDef_13518) (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (fix : AuxNs2186.W.auxDef_10392) (s e B C : ℕ)
    (tb : (fun s B : ℕ => auxDef_2564 fun k K σ _ _ _ _ _ => IsAlgClosed k → Uncountable k → ∀ M ≤ s, ∀ x : Fin M → K, 1 ∈ range x → adjoin k (range x) = ⊤ → AuxNs297 k s x → ∀ U : Fin (B + 1) → Fin s → K,
  (∀ i, U i ≠ 0 ∧ ∀ l, U i l ∈ aux_sym_9017.aux_sym_251 k x ^ s) → ∃ i j, i < j ∧ ∃ g, ∀ J, ∃ φ ≠ (0 : K), ∀ O b, aux_sym_6279 k x σ O b → O.valuation φ * aux_sym_9734 O (U j) ^ J ≤ aux_sym_9734 O (U i) ^ J * ht x O ^ g) (B + s) C)
    (aux_sym_9676 : (fun s e : ℕ => AuxNs2186.W.auxDef_13530 s fun k K σ _ _ _ _ _ D M x l => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, aux_sym_2508 k x O b J → AuxNs2909 O π → aux_decl_973 D (l * (2 * s + 1)) O π ∨
  ∃ r ≤ e * (2 * s + 1), ((aux_sym_4167 k O fun a => x (J a) / x b) → r = 0) ∧ ∃ g, AuxStruct77 D (m + 2 * e) (fun O => ht x O ^ (s + 4 * card σ * e)) g ∧
    ∀ u : σ → K, (∀ j, u j ∈ O) → O.valuation (π ^ r * x b ^ (s + 4 * card σ * e) * aux_sym_7980 D u ^ (m + 2 * e)) ≤ O.valuation g) s e)
    (emb : (fun s B : ℕ => AuxNs2186.W.auxDef_13530 s fun k K _ _ _ _ _ _ D _ x l => ∀ m < l, ∀ c ≤ s, ∃ ψ ≠ (0 : K), ∃ U : Fin B → K, aux_sym_9017.aux_sym_251 k U = submoduleIInfDef_3 D m (fun O => ht x O ^ c) ∧ ∀ i, ψ * U i ∈ aux_sym_9017.aux_sym_251 k x ^ B) (s + 4 * s * e) B)
    {N : ℕ} (hN : N = s ^ s * (s * (s * (e * (2 * s + 1))))) : AuxNs2186.W.auxDef_13530 s fun _ _ _ _ _ _ _ _ _ _ _ l => l ≤ 2 ^ N * C + 1 + 2 * e := by
  intro k K _ _ _ _ fg σ _ _ z D aux_sym_4243 cl aux_sym_10152 ne M hM x l u x1 top aux_sym_10448 rel aux_sym_2231 aux_sym_8261
  have aux_sym_7426 := aux_sym_9676 k K fg σ z D aux_sym_4243 cl aux_sym_10152 ne M hM x l u x1 top aux_sym_10448 rel aux_sym_2231 aux_sym_8261
  have fx := fix s k K fg σ z D aux_sym_4243 cl aux_sym_10152 ne M hM x l u x1 top aux_sym_10448 rel aux_sym_2231 aux_sym_8261
  beta_reduce at aux_sym_7426 fx ⊢
  have aux_sym_1793 := (aux_sym_10746 aux_sym_4243.tb top).trans hM
  have r' : ∀ t, s ≤ t → AuxNs297 k t x := fun t h n a y b c => (rel n a y b c).imp fun A q => ⟨q.1, q.2.1.trans h, q.2.2⟩
  have n' : ∀ t, s ≤ t → aux_sym_4774 D t x := fun t h m a => (aux_sym_8261 m a).imp fun g q => ⟨q.1, fun O o => (q.2 O o).mono (pow_le_pow_right' (aux_le_lem_338 x O) h)⟩
  have em := emb k K fg σ z D aux_sym_4243 cl aux_sym_10152 ne M (hM.trans le_self_add) x l u x1 top aux_sym_10448 (r' _ le_self_add)
    ⟨aux_sym_2231.1, aux_sym_2231.2.1, aux_sym_2231.2.2.1, fun b h => (aux_sym_2231.2.2.2 b h).trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right b le_self_add) _)⟩ (n' _ le_self_add)
  beta_reduce at em
  have t := tb k K fg σ cl aux_sym_10152 M (hM.trans le_add_self) x x1 top (r' _ le_add_self)
  by_contra! lt
  obtain ⟨a₀, e1⟩ := id x1
  choose ψ aux_sym_2052 U hU hψ using fun i : Fin (2 ^ N * C + 1) => em (i + 1 + 2 * e) (by omega) (s + 4 * card σ * e) (by gcongr)
  have : Nonempty (ValuationSubring K) := ⟨⊤⟩
  choose E hE using fun (J : σ → Fin M) i => aux_sym_261 (aux_sym_1032 k K fg σ z D aux_sym_4243 _ x top s (x ∘ J) i x1 rel (range_comp_subset_range J x)).1
  obtain ⟨f, hf⟩ := aux_sym_6291 (N := N) C (κ := (σ → Fin M) × σ × Fin s × Fin (e * (2 * s + 1))) (by
    have := a₀.pos
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hN]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left hM _).trans (Nat.pow_le_pow_right (by omega) aux_sym_1793)) (Nat.mul_le_mul_right _ aux_sym_1793))
    fun i q => aux_sym_9554 D x (s + 4 * card σ * e) (i + 1 + 2 * e) (ψ i) (Fin.append (fun a => ψ i * U i a) (0 : Fin s → K)) (E q.1 q.2.1 q.2.2.1) q.2.2.2
  have hV : ∀ i, Fin.append (fun a => ψ i * U i a) (0 : Fin s → K) ≠ 0 ∧ ∀ a, Fin.append (fun a => ψ i * U i a) (0 : Fin s → K) a ∈ aux_sym_9017.aux_sym_251 k x ^ (B + s) := fun i => ⟨fun q => by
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
  obtain ⟨i, j, aux_sym_9412, g, hg⟩ := t (fun i => Fin.append (fun a => ψ (f i) * U (f i) a) 0) fun i => hV (f i)
  replace hf := hf i j
  replace aux_sym_9412 := f.strictMono aux_sym_9412
  beta_reduce at hf hg
  generalize f i = i, f j = j at hf aux_sym_9412 hg
  obtain ⟨φ, aux_sym_5027, hφ⟩ := hg (l * (g + 1))
  obtain ⟨δ, hδ⟩ : ∃ δ, (j : ℕ) + 1 + 2 * e = i + 1 + 2 * e + (δ + 1) := ⟨j - i - 1, by omega⟩
  have al : ∀ a, IsAlgebraic k (φ * (ψ j / ψ i) ^ (l * (g + 1)) * u ^ ((δ + 1) * (g + 1)) * x a) := fun a => fx (2 * s + 1) _ fun O b J π go un => by
    refine (aux_sym_7426 (j + 1) j.1.succ_pos (by omega) O b J π go un).imp_right fun ⟨r, rR, aux_sym_6612, g', g1, g2⟩ => ?_
    obtain ⟨pd, go⟩ := go
    have h := hφ O b pd
    obtain ⟨aux_sym_3389, aux_sym_2756, t, o, d, -⟩ := pd
    obtain ⟨aux_sym_8177, -, -, up, -⟩ := aux_sym_1466 k K fg σ O t o d
    have a' := fun m g γ => (aux_sym_9394 k K fg σ z D aux_sym_4243 O aux_sym_8177).2.1 _ o m g γ (up π un) (by rwa [Function.update_self])
    have aux_sym_4387 := (aux_sym_1466 k K fg σ O _ o (up π un)).2.1
    generalize Function.update t o π = v at a' aux_sym_4387
    have hx : ∀ a, O.valuation (x a) ≤ O.valuation (x b) := fun a => (O.valuation_le_iff _ _).2 ⟨⟨_, aux_sym_2756 a⟩, div_mul_cancel₀ _ aux_sym_3389⟩
    have X : ht x O = O.valuation (x b) := le_antisymm (aux_sym_2116 (by simpa only [e1, map_one] using hx a₀) hx) (aux_le_lem_7029 x O b)
    have hu := (a' _ _ _).1 (aux_sym_2231.2.2.1 O aux_sym_8177)
    beta_reduce at hu
    have aux_sym_6643 : aux_sym_7980 D v ≠ 0 := fun q => by
      rw [q, map_zero, zero_pow aux_sym_2231.1.ne', mul_zero] at hu
      exact aux_sym_2231.2.1 ((Valuation.zero_iff _).1 (le_zero_iff.1 hu))
    obtain ⟨ρ, lo, hi⟩ := aux_sym_105 (c := s + 4 * card σ * e) (m := i + 1 + 2 * e) (m' := j + 1 + 2 * e) (p := ψ i) (p' := ψ j) (U := Fin.append (fun a => ψ i * U i a) (0 : Fin s → K))
      (U' := Fin.append (fun a => ψ j * U j a) (0 : Fin s → K)) un aux_sym_4387
      (fun w q => by simpa only [one_mul, pow_one] using (a' 1 (aux_sym_7980 D w) 1).1 ⟨w, q, by rw [one_mul, pow_one]⟩) X (Finset.sup_le fun a _ => by
        refine Fin.addCases (fun a => ?_) (fun a => ?_) a
        · have := (a' _ _ _).1 (aux_iff_lem_279.1 ((hU i).le (Submodule.subset_span (mem_range_self a))) O aux_sym_8177)
          beta_reduce at this ⊢
          rw [Fin.append_left, map_mul, map_mul, map_mul, map_pow, map_pow, ← X]
          exact mul_le_mul' le_rfl this
        · beta_reduce
          rw [Fin.append_right, Pi.zero_apply, map_zero]
          exact zero_le) r
      ⟨π, un, fun w q => le_trans (by
        have := mul_le_mul' (le_refl (O.valuation (ψ j))) (g2 w q)
        simpa only [X, map_mul, map_pow, mul_assoc] using this) (aux_sym_4680 (p := ψ j) (U := U j) aux_sym_8177.2
          (fun a => (congrArg _ (Fin.append_left (fun a => ψ j * U j a) (0 : Fin s → K) a).symm).trans_le (aux_le_lem_10472 O _ _)) ((hU j).ge (aux_iff_lem_279.2 g1)))⟩ fun ρ p => by
      rcases go with aux_sym_2110 | ⟨sub, o', aux_sym_4684⟩
      · exact absurd (p.trans_eq (aux_sym_6612 aux_sym_2110)) ρ.not_lt_zero
      · choose J' aux_sym_5952 using fun a => sub (mem_range_self a)
        obtain ⟨n, q⟩ := hE J' o' (show aux_sym_2744 k O (x ∘ J') o' from (funext aux_sym_5952 : x ∘ J' = _) ▸ aux_sym_4684)
        have := congrFun hf (J', o', n, ⟨ρ, p.trans_le rR⟩)
        dsimp only at this
        rw [q] at this
        exact this.mp
    rw [X] at h hu
    rw [hδ] at lo
    rw [← mul_div_mul_right (ψ j) (ψ i) (pow_ne_zero ρ un.1)]
    exact aux_decl_340 aux_sym_3389 aux_sym_6643 (mul_ne_zero (aux_sym_2052 i) (pow_ne_zero ρ un.1)) (by rw [← e1]; exact aux_sym_2756 a₀) (aux_sym_2756 a) h lo hi hu
  have h0 := mul_ne_zero (mul_ne_zero aux_sym_5027 (pow_ne_zero (l * (g + 1)) (div_ne_zero (aux_sym_2052 j) (aux_sym_2052 i)))) (pow_ne_zero ((δ + 1) * (g + 1)) aux_sym_2231.2.1)
  exact aux_sym_4243.tb.1.transcendental ne.some (aux_sym_299 top x1 h0 al _)

theorem aux_sym_216 (tb : AuxNs2186.W.aux_sym_5197) (aux_sym_9676 : AuxNs2186.W.auxDef_424) (emb : AuxNs2186.W.auxDef_4593) (fix : AuxNs2186.W.auxDef_10392) (aux_sym_1032 : AuxNs2186.W.auxDef_13518) (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) : AuxNs2186.W.auxDef_11668 := by
  obtain ⟨aux_sym_10075, aux_sym_5665, tb⟩ := tb
  obtain ⟨cG, aux_sym_1208, aux_sym_9676⟩ := aux_sym_9676
  obtain ⟨aux_sym_9789, pE, emb⟩ := emb
  refine ⟨_, fun s => ?_, fun s => aux_lem_2525 aux_sym_1032 aux_sym_9394 aux_sym_1466 fix s _ _ _ (tb _) (aux_sym_9676 s) (emb _) rfl⟩
  have e : aux_sym_5701 7 10000 s (cG s) := aux_sym_5701.mono (aux_sym_1208 s)
  have a : aux_sym_5701 7 10010 s (s + 4 * s * cG s) := .add .aux_decl_256 (.mul (.mul .aux_sym_373 .aux_decl_256) e.mono)
  have b : aux_sym_5701 7 20020 s (aux_sym_9789 (s + 4 * s * cG s) + s) := .add (aux_sym_5701.aux_sym_387 (pE _) a).mono .aux_decl_256
  have c : aux_sym_5701 7 100020020 s (aux_sym_10075 (aux_sym_9789 (s + 4 * s * cG s) + s)) := (aux_sym_5701.aux_sym_387 (aux_sym_5665 _) b).mono
  have n : aux_sym_5701 7 10010 s (2 ^ (s ^ s * (s * (s * (cG s * (2 * s + 1)))))) :=
    .pow .aux_sym_373 (.mul (.pow .aux_decl_256 .aux_decl_256) (.mul .aux_decl_256 (.mul .aux_decl_256 (.mul e.mono (.aux_decl_289 (.mul .aux_sym_373 .aux_decl_256))))))
  exact aux_sym_5701.mono (j := 100020030) (.add (.aux_decl_289 (.mul n.mono c.mono)) (.mul .aux_sym_373 e.mono))

end AuxNs2186.AuxNs3213.W
