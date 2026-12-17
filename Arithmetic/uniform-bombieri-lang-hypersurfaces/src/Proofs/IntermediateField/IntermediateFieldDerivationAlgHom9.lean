import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly114
import Proofs.IntermediateField.IntermediateFieldValuationDerivationLe12
import Proofs.IntermediateField.IntermediateFieldDerivationPolyDefs

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs987.V
open IntermediateField GT aux_sym_10583 Set aux_sym_9017 aux_sym_9017.AuxNs3602
open Fintype (card)
theorem aux_decl_416 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (pow : aux_sym_9017.auxDef_12860) (vec : aux_sym_9017.derivationMatrixLinIndepDef) (aux_sym_2442 : aux_sym_9017.auxDef_3520) : aux_sym_9017.auxDef_3007 fun k Ω R _ _ _ _ _ r ψ => auxDef_13048 Ω R → ∀ s ≥ r + 4, auxDef_3532 k Ω R (Fin s × Fin r) fun L _ _ _ _ ι =>
    Algebra.IsAlgebraic (adjoin Ω (Φ k ψ ι : Set L)) L := by
  classical
  intro k Ω R _ _ _ _ _ _ _ _ fg ge r ψ aux_sym_5256 gt s hs L _ _ _ _ ι aux_sym_9569
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  obtain ⟨aux_sym_6612, li, top⟩ := aux_sym_5256
  obtain ⟨fL, -, -, -, ind, -⟩ := pow.2 Ω R fg ge L (Fin s × Fin r) ι aux_sym_9569
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    nlinarith)
  obtain ⟨A, dA, -, hA⟩ := (aux_sym_2442 k Ω R fg ge r ψ ⟨aux_sym_6612, li, top⟩ (Fin s) L ι aux_sym_9569).2.2 (by rw [Fintype.card_fin]; omega) e
  choose c ν hν hc using hA
  obtain ⟨t, aux_sym_7758, tb⟩ := aux_sym_6664 _ top
  have aux_sym_8806 : t.Finite := (Set.finite_range fun p : Fin r × Fin r => ψ p.1 / ψ p.2).subset fun a h => let ⟨i, j, q⟩ := aux_sym_7758 h; ⟨(i, j), q.symm⟩
  have := aux_sym_8806.fintype
  choose u u' hu using fun a : t => aux_sym_7758 a.2
  obtain ⟨D, hD, -⟩ := (aux_sym_7649 Ω R fg t _ tb).1
  have aux_sym_538 : ((↑) : t → R) = fun a => ψ (u a) / ψ (u' a) := funext hu
  have n0 : ∀ i, ψ i ≠ 0 := li.ne_zero
  have key : ∀ δ : Derivation Ω L L, (∀ a ∈ Φ k ψ ι, δ a = 0) → ∀ a, δ a = 0 := fun δ h a => by
    have z := aux_sym_216 ψ ⟨0, aux_sym_6612⟩ n0 ι ((Fin.castLEEmb (by omega)).prodMap (Function.Embedding.refl _)) ind u u' D (aux_sym_538 ▸ tb) (fun a b => by rw [← hu]; exact hD.dual a b)
      (fun B μ δ' h' => vec Ω R r ψ B μ δ' gt ge li top h') δ (A.map δ * A⁻¹ :) (fun z => δ (c z) / c z)
      fun z => aux_sym_378 δ A dA (ι z ∘ ψ) (c z) (ν z) (fun a => h _ (hν z a)) (hc z) fun q => by
        have := congrFun (hc z) ⟨0, aux_sym_6612⟩
        rw [q, zero_smul] at this
        exact (map_ne_zero (ι z)).2 (n0 _) this
    have le : ⨆ i, (ι i).fieldRange ≤ (aux_sym_8253 (AlgHom.id Ω L) δ).aux_sym_6806 := iSup_le fun i _ ⟨b, hb⟩ => hb ▸ z i b
    exact le (aux_sym_9569.1.ge trivial)
  generalize hE : adjoin Ω (Φ k ψ ι : Set L) = E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Ω E).injective
  obtain ⟨S, hS⟩ := fL
  have hS' : adjoin E (S : Set L) = ⊤ := top_unique fun a _ =>
    (adjoin_le_iff (T := (adjoin E (S : Set L)).restrictScalars Ω)).2 (subset_adjoin E (S : Set L)) (hS.ge trivial)
  obtain ⟨w, ws, aux_sym_9191⟩ := aux_sym_6664 _ hS'
  have := (S.finite_toSet.subset ws).fintype
  obtain ⟨D', hD', -⟩ := (aux_sym_7649 E L ⟨S, hS'⟩ w _ aux_sym_9191).1
  refine aux_sym_9191.isEmpty_iff_isAlgebraic.1 ⟨fun a => ?_⟩
  have z := key ((D' a).restrictScalars Ω) (fun b hb => (D' a).map_algebraMap ⟨b, hE.le (subset_adjoin Ω _ hb)⟩) a
  have o := hD'.dual a a
  rw [if_pos rfl] at o
  exact one_ne_zero (o.symm.trans z)
theorem aux_lem_2726 (aux_sym_10414 : AuxNs2186.W.finsetCardProdDef) {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] {s s' : ℕ} {z : σ → K} (h : AuxNs2186.V.aux_sym_1601 k s z) (l : s ≤ s') : AuxNs2186.V.aux_sym_1601 k s' z :=
  let ⟨a, b, c, θ, d, e⟩ := h; ⟨a.trans l, b, c.trans l, θ, d, ((aux_sym_10414 k K _ _ z ![θ] s s').2.1 e).1 l⟩
theorem aux_lem_31055 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (rel : aux_sym_9017.auxDef_3761) (pow : aux_sym_9017.auxDef_12860) (aux_sym_6495 : aux_sym_9017.auxDef_2625) (aux_sym_4972 : aux_sym_9017.auxDef_13854) (aux_sym_2442 : aux_sym_9017.auxDef_3520) (vec : aux_sym_9017.derivationMatrixLinIndepDef) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (aux_sym_10414 : AuxNs2186.W.finsetCardProdDef) (aux_sym_3635 : AuxNs2186.V.auxDef_11659) (rev : AuxNs2186.V.mvpolyPolyAevalDef_11)
    (aux_sym_5460 : AuxNs2186.V.cardDef_30) : AuxNs2186.V.auxDef_11421 := by
  obtain ⟨aux_sym_4261, d1, d2⟩ := aux_sym_3635
  obtain ⟨aux_sym_1874, v1, v2⟩ := rev
  obtain ⟨CP, p1, p2⟩ := aux_sym_5460
  intro k _ _ s hb Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_24963 tb aux_sym_4243 ge gt sz
  obtain ⟨m, hm, m1, r, ψ, bi, hψ, hg⟩ := hb Ω R τ κ t y D h_step_24963 tb aux_sym_4243 ge gt
  have := aux_sym_9017.aux_sym_7755 k Ω
  have cd : card τ + card κ ≤ s := Fintype.card_sum.symm.trans_le sz.1
  have hr : r ≤ aux_sym_4261 (s + m) := (aux_sym_332 (aux_sym_8551 Ω R aux_sym_4243.fg κ y D aux_sym_4243 m).1 bi.2.1 hψ).trans
    (d2 _ Ω R aux_sym_4243.fg κ y D aux_sym_4243 (aux_lem_2726 aux_sym_10414 (p2 s k Ω R τ κ t y D h_step_24963 tb aux_sym_4243 ge gt sz).1 (Nat.le_add_right _ _)) m (Nat.le_add_left _ _)).1
  obtain ⟨i, hi, h⟩ := fin aux_sym_7649 rel pow aux_sym_6495 aux_sym_4972 aux_sym_2442 h_step_24963 tb aux_sym_4243.fg aux_sym_4243.tb ge hm (range_comp_subset_range _ _) bi hg (N₀ := s + m + (s + card τ + 1) * m + r + 4) (Nat.le_add_left _ _)
    (fun N => aux_sym_1874 (CP (N * N) + CP (N * N) * aux_sym_4261 (CP (N * N) + N))) fun N hN A _ F e B _ _ _ _ j pj => by
      have := aux_sym_9017.aux_sym_7755 k F
      refine ⟨aux_decl_416 aux_sym_7649 pow vec aux_sym_2442 F Ω R aux_sym_4243.fg ge r ψ bi gt N (by omega) B j pj, fun D' f' u aux_sym_8463 hu => ?_⟩
      have : Nonempty (Fin N × Fin r) := ⟨⟨0, by omega⟩, ⟨0, bi.1⟩⟩
      have s1 := (p2 (N * N) k Ω R τ κ t y D h_step_24963 tb aux_sym_4243 ge gt (aux_lem_2726 aux_sym_10414 sz (le_trans (by omega) (Nat.le_mul_self N)))).2 (Fin N × Fin r)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact Nat.mul_le_mul_left _ (by omega)) A
      rw [← e] at s1
      replace s1 : AuxNs2186.V.aux_sym_1601 F (CP (N * N)) (Z (fun i : ↥Aᶜ => t i) y j) := s1 B j pj
      generalize Z (fun i : ↥Aᶜ => t i) y j = z at s1 f' hu ⊢
      generalize CP (N * N) = P at s1 ⊢
      have s2 : ∀ i, AuxNs2186.W.aux_sym_9049 F z (aux_sym_4261 (P + N)) ![u i] := fun i => by
        obtain ⟨g, g', a, a', q⟩ := hu i
        have l : ∀ O : ValuationSubring B, ht z O ^ ((s + card τ + 1) * m) ≤ ht z O ^ (P + N) := fun O => pow_le_pow_right' (aux_le_lem_338 _ _) (by omega)
        exact q ▸ (d2 _ F B f'.fg _ z D' f' (aux_lem_2726 aux_sym_10414 s1 (Nat.le_add_right P N)) m (by omega)).2 g g' (fun O o => (a O o).mono (l O)) fun O o => (a' O o).mono (l O)
      obtain ⟨p, θ, χ, a1, a2, a3, ⟨φ, aux_sym_6438, aux_sym_6135⟩, aux_sym_1912⟩ := v2 (P + P * aux_sym_4261 (P + N)) F B _ z u (aux_lem_2726 aux_sym_10414 s1 (Nat.le_add_right _ _)) aux_sym_8463
        (((aux_sym_10414 F B _ _ z u _ _).2.1 ((aux_sym_10414 F B _ _ z u _ 0).2.2.1 s2).1).1 ((Nat.mul_le_mul_right _ s1.1).trans (Nat.le_add_left _ _)))
      exact ⟨p, θ, φ, χ, fun q => a1 (aux_sym_8463.1 (q.trans (map_zero _).symm)), a2, a3, aux_sym_6438, fun O o => ⟨aux_sym_6135 O o, aux_sym_1912 O o⟩⟩
  exact ⟨_, Nat.mul_pos (lt_of_lt_of_le (by omega) (aux_sym_2349 _ hm _ _ _)) bi.1, aux_sym_4440 p1 d1 v1 cd hm m1 hr hi, h⟩
end AuxNs2186.AuxNs987.V
