import Proofs.IntermediateField.IntermediateFieldSubmoduleLinIndep3
import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule
import Proofs.IntermediateField.IntermediateFieldIdealLocalRingMem
import Proofs.IntermediateField.IntermediateFieldValuationDerivationSubset
set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxNs5162
open GT aux_sym_10583 AuxNs5267.aux_sym_2504.J Set

theorem eq_of_derivation_lem_543 {k K σ τ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (ε : τ ≃ σ) (D : σ → Derivation k K K) (w : τ → K) :
    aux_sym_7980 D (w ∘ ε.symm) = aux_sym_7980 (D ∘ ε) w := by
  unfold aux_sym_7980
  rw [← Matrix.det_submatrix_equiv_self ε]
  congr 1
  ext a b
  simp

theorem aux_lem_29150 : aux_sym_9017.auxDef_1302 := by
  intro aux_sym_7649 fn aux_sym_2926 k K _ _ _ _ ac fg
  obtain ⟨N, ξ, hξ⟩ := aux_sym_1281 fg
  obtain ⟨n, y, hy⟩ := aux_sym_8565 fg
  obtain ⟨D, hD, -⟩ := (aux_sym_7649 k K fg (Fin n) y hy).1
  choose m₀ hm using aux_sym_2926
  obtain ⟨m, le⟩ : ∃ m, ∀ d ≤ n, m₀ d ≤ m := ⟨(Finset.range (n + 1)).sup m₀, fun d h => Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le h))⟩
  obtain ⟨δ, δ0, c₀, r, μ, hμ⟩ := fn k K fg (Fin n) y D hD (Fin N) ξ
  refine ⟨Submodule.span k {(δ ^ (m + 2 * n * m + 1))⁻¹} * (Submodule.span k (insert 1 (range y)) ^ (c₀ * (m + 2 * n * m + 1)) * aux_sym_251 k μ),
    (Submodule.fg_span_singleton _).mul (((Submodule.fg_span ((finite_range y).insert 1)).pow _).mul (aux_lem_12050 μ)), fun W gt => ?_⟩
  obtain ⟨h_step_11895, d, z, D₀, -, -, hz, du, -⟩ := id gt
  obtain ⟨l, s, sub, hs⟩ := aux_sym_6664 ξ hξ W
  have aux_sym_1990 := alg_hom_lem_93 hz hs
  have e := aux_sym_1184 hy aux_sym_1990
  obtain ⟨ε⟩ : Nonempty (Fin d ⊕ Fin l ≃ Fin n) := ⟨finSumFinEquiv.trans (finCongr e)⟩
  have aux_sym_1305 : AuxStruct153 z D₀ := ⟨h_step_11895, hz, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have f1 : AuxStruct153 (y ∘ ε) (D ∘ ε) := ⟨fg, hy.comp_equiv ε, fun a b => (hD.dual (ε a) (ε b)).trans (by simp)⟩
  obtain ⟨⟨D', f2, -⟩, aux_sym_8438⟩ := aux_sym_7649 k K fg _ _ aux_sym_1990
  obtain ⟨J, aux_sym_9461, ch⟩ : ∃ J : K, J ≠ 0 ∧ ∀ u, aux_sym_7980 (D ∘ ε) u = J * aux_sym_7980 D' u := ⟨_, (aux_sym_8438 _ _ f1).1, (aux_sym_8438 _ _ f1).2 D' f2⟩
  refine ⟨_, Submodule.span_le.2 ?_, aux_sym_138 W (AuxNs315 D₀ m) (hm d m (le d (by omega)) k W z D₀ aux_sym_3431 gt hz du) (pow_ne_zero m aux_sym_9461)⟩
  rintro _ ⟨g, hg, rfl⟩
  have G : AuxStruct77 D m (fun O => ht ξ O ^ (2 * n * m)) ((g : K) * J ^ m) := fun O o => by
    obtain ⟨a, ha, u, hu, eg⟩ : ∃ a : W, algebraMap W K a ∈ O ∧ ∃ u : Fin d → W, (∀ i, algebraMap W K (u i) ∈ O) ∧ g = a * aux_sym_7980 D₀ u ^ m := by
      rcases aux_sym_7871.aux_sym_3341 O o.1 (algebraMap W K) with h | h
      · exact ⟨g, h g, z, fun i => h _, by rw [aux_sym_7980, du, Matrix.det_one, one_pow, mul_one]⟩
      · obtain ⟨a, u, e⟩ := hg _ h fun c => o.2 c
        exact ⟨a, a.2, fun i => u i, fun i => (u i).2, e⟩
    have hb : ∀ j, O.valuation (s j) ≤ ht ξ O := fun j => (aux_le_lem_7029 s O j).trans (aux_lem_31587 sub)
    choose v aux_sym_6589 c hc hd using fun j => AuxNs5162.aux_decl_130 (k := k) O (s j) (aux_le_lem_338 ξ O) (hb j)
    have b : aux_sym_7980 D' (Sum.elim (algebraMap W K ∘ u) v) = algebraMap W K (aux_sym_7980 D₀ u) * ∏ j, c j :=
      aux_sym_7739 (algebraMap W K) _ _ c (fun i j => (aux_sym_1305.aux_sym_363 f2 (u j)).1 i) (fun i j => (aux_sym_1305.aux_sym_363 f2 (u j)).2 i) fun i j =>
        (hd j (D' (.inr i))).trans (congrArg (c j * ·) ((f2.dual (.inr i) (.inr j)).trans (by simp)))
    have m1 : ∀ o, Sum.elim (algebraMap W K ∘ u) v o ∈ O := Sum.forall.2 ⟨hu, aux_sym_6589⟩
    have e1 : (g : K) = algebraMap W K a * algebraMap W K (aux_sym_7980 D₀ u) ^ m := by
      rw [← map_pow, ← map_mul, ← eg]
      rfl
    refine ⟨Sum.elim (algebraMap W K ∘ u) v ∘ ε.symm, fun i => m1 _, ?_⟩
    rw [eq_of_derivation_lem_543, ch, b, e1]
    exact aux_sym_6827 O c (aux_le_lem_338 ξ O) hc (by omega) ha _ J
  have := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (R := k) (δ ^ (m + 2 * n * m + 1))⁻¹) (hμ m _ _ G)
  rwa [inv_mul_cancel_left₀ (pow_ne_zero _ δ0)] at this
end aux_sym_9017.AuxNs5162
