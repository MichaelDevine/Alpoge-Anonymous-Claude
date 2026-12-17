import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs3352
open IntermediateField Set
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)
theorem aux_eq_lem_4348 {k K ι : Type} [Field k] [Field K] [Algebra k K] {x : ι → K} (h : adjoin k (range x) = ⊤) (o : 1 ∈ range x) {b : ι} (n : x b ≠ 0) :
    adjoin k (range fun l => x l / x b) = ⊤ := by
  obtain ⟨c, e⟩ := o
  refine top_unique (h.ge.trans (adjoin_le_iff.2 ?_))
  rintro _ ⟨l, rfl⟩
  have : x l / x b / (x c / x b) ∈ _ := (adjoin k (range fun l => x l / x b)).div_mem (subset_adjoin k _ ⟨l, rfl⟩) (subset_adjoin k _ ⟨c, rfl⟩)
  rwa [e, div_div_div_cancel_right₀ n, div_one] at this
theorem aux_lem_13804 {K : Type} [Field K] (O : ValuationSubring K) (g : K) {c : K} (n : c ≠ 0) : g / c ∈ O ↔ O.valuation g ≤ O.valuation c := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 n)]
theorem aux_sym_6922 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (jac : AuxNs2186.auxDef_6107) (aux_sym_6853 : AuxNs2186.auxDef_3328) (aux_sym_799 : AuxNs2186.auxDef_5481) (aux_sym_2234 : AuxNs2186.mvpolyAevalDef_88) : AuxNs2186.auxDef_5028 := by
  intro k K _ _ _ _ fg σ _ _ z D aux_sym_4243 ι _ x top ac o aux_sym_10448
  have t := fun b => aux_eq_lem_4348 top o (aux_sym_10448 b).1
  have j := fun b => jac k K fg σ z D aux_sym_4243 ι _ (t b) ac (aux_sym_10448 b).2
  refine ⟨fun O b ⟨_, h, u, i, aux_sym_3308, hu⟩ => ?_, fun m g h => aux_sym_9017.aux_iff_lem_279.2 fun O aux_sym_8177 => ?_⟩
  · obtain ⟨J, Δ, aux_sym_783, v, tb⟩ := j b O (aux_sym_1466 k K fg σ O u i aux_sym_3308).1.2 h
    exact ⟨J, aux_sym_6853 k K fg σ z D aux_sym_4243 ι _ (t b) J Δ O u i aux_sym_783 tb h v aux_sym_3308 hu⟩
  haveI : Nonempty ι := ⟨o.choose⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun l => O.valuation (x l)
  have mem : ∀ l, x l / x b ∈ O := fun l => (aux_lem_13804 O _ (aux_sym_10448 b).1).2 (hb l)
  obtain ⟨J, Δ, aux_sym_783, v, tb⟩ := j b O aux_sym_8177.2 mem
  have n := pow_ne_zero m ((aux_sym_7649 k K fg σ _ tb).2 z D aux_sym_4243).1
  refine ⟨_, fun a => mem (J a), ?_⟩
  rw [one_mul, ← map_pow]
  refine (aux_lem_13804 O g n).1 (by_contra fun q => ?_)
  obtain ⟨O', u, i, aux_sym_3308, hu, m', v', q'⟩ := aux_sym_799 k K fg σ z D aux_sym_4243 ι _ (t b) Δ aux_sym_783.1 _ ⟨O, aux_sym_8177.2, mem, v, q⟩
  have := ((aux_sym_2234 k K fg σ z D aux_sym_4243 O' _ (aux_sym_1466 k K fg σ O' u i aux_sym_3308).1.2 (aux_sym_6853 k K fg σ z D aux_sym_4243 ι _ (t b) J Δ O' u i aux_sym_783 tb m' v' aux_sym_3308 hu)).2.1 m g 1).1
    (h O' b ⟨(aux_sym_10448 b).1, m', u, i, aux_sym_3308, hu⟩)
  rw [one_mul, ← map_pow] at this
  exact q' ((aux_lem_13804 O' g n).2 this)
end AuxNs2186.AuxNs3352
