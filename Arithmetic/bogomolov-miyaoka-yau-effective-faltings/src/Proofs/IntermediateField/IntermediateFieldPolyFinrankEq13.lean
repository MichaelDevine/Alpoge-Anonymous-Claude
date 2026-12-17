module
public import Proofs.IntermediateField.IntermediateFieldValuationPoly25

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open aux_sym_6463.V AuxNs4718 IntermediateField Module Polynomial

namespace AuxNs353

variable {k L aux_sym_1352 aux_sym_1288 : Type} [Field k] [Field L] [Algebra k L] [Field aux_sym_1352] [Field aux_sym_1288] [Algebra aux_sym_1352 aux_sym_1288]
  {R : AuxNs353 k L aux_sym_1352 aux_sym_1288}

theorem submodule_alg_hom_eq_lem [aux_sym_6047 aux_sym_1352 aux_sym_1288] {K : Type} [Field K] [Algebra K L] {x : L}
    (hx : Transcendental aux_sym_1352 (R.aux_sym_269 x))
    (hK : adjoin aux_sym_1352 (Set.range fun f : K => R.aux_sym_269 (algebraMap K L f)) = ⊤) :
    Submodule.span aux_sym_1352⟮R.aux_sym_269 x⟯ (Set.range fun f : K => R.aux_sym_269 (algebraMap K L f)) = ⊤ := by
  have := aux_lem_9664 hx
  set S := Set.range fun f : K => R.aux_sym_269 (algebraMap K L f)
  have hmul : ∀ {a b : aux_sym_1288}, a ∈ S → b ∈ S → a * b ∈ S := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    by_cases hf : algebraMap K L f ∈ R.W
    · by_cases hg : algebraMap K L g ∈ R.W
      · exact ⟨f * g, by dsimp only; rw [map_mul, R.aux_eq_lem_5377 hf hg]⟩
      · exact ⟨0, by simp [R.aux_eq_zero_lem_384 hg]⟩
    · exact ⟨0, by simp [R.aux_eq_zero_lem_384 hf]⟩
  have aux_sym_3753 : (1 : aux_sym_1288) ∈ S := ⟨1, by simp⟩
  let M : Submonoid aux_sym_1288 := ⟨⟨S, hmul⟩, aux_sym_3753⟩
  have htop : adjoin aux_sym_1352⟮R.aux_sym_269 x⟯ S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ adjoin aux_sym_1352 S := hK ▸ IntermediateField.mem_top
    have hle : adjoin aux_sym_1352 S ≤ (adjoin aux_sym_1352⟮R.aux_sym_269 x⟯ S).restrictScalars aux_sym_1352 :=
      adjoin_le_iff.2 fun s hs => subset_adjoin _ S hs
    exact hle hz
  have h := congrArg (fun E => Subalgebra.toSubmodule E.toSubalgebra) htop
  rw [adjoin_toSubalgebra_of_isAlgebraic fun s _ => Algebra.IsAlgebraic.isAlgebraic s,
    Algebra.adjoin_eq_span, show S = (M : Set aux_sym_1288) from rfl, Submonoid.closure_eq] at h
  exact h

theorem AuxNs4300.alg_hom_exists_lem_3 [aux_sym_6047 aux_sym_1352 aux_sym_1288] {K : Type} [Field K] [Algebra K L] {x : K}
    (hx : R.AuxNs4300 (algebraMap K L x))
    (hK : adjoin aux_sym_1352 (Set.range fun f : K => R.aux_sym_269 (algebraMap K L f)) = ⊤) :
    ∃ (n : ℕ) (y : Fin (n + 1) → K), R.AuxNs564 (algebraMap K L x) fun j => algebraMap K L (y j) := by
  have := aux_lem_9664 hx.transcendental
  set S := Set.range fun f : K => R.aux_sym_269 (algebraMap K L f)
  obtain ⟨b, h_step_23559, h_step_26873, hli⟩ := exists_linearIndependent aux_sym_1352⟮R.aux_sym_269 (algebraMap K L x)⟯ S
  have hfin : Finite b := hli.finite
  have aux_sym_8036 : Nonempty b := by
    by_contra hb
    rw [not_nonempty_iff, Set.isEmpty_coe_sort] at hb
    have h := h_step_26873.trans (submodule_alg_hom_eq_lem hx.transcendental hK)
    rw [hb, Submodule.span_empty] at h
    exact bot_ne_top h
  obtain ⟨n, hn⟩ : ∃ n, Nat.card b = n + 1 := Nat.exists_eq_succ_of_ne_zero Nat.card_pos.ne'
  let e : Fin (n + 1) ≃ b := ((Finite.equivFin b).trans (finCongr hn)).symm
  let y : Fin (n + 1) → K := fun j => (h_step_23559 (e j).2).choose
  have hy : (fun j => R.aux_sym_269 (algebraMap K L (y j))) = fun j => ((e j : b) : aux_sym_1288) :=
    funext fun j => (h_step_23559 (e j).2).choose_spec
  refine ⟨n, y, hx, fun j => ?_, ?_, ?_⟩
  · by_contra h
    have h0 := hli.ne_zero (e j)
    rw [← congrFun hy j, R.aux_eq_zero_lem_384 h] at h0
    exact h0 rfl
  · rw [hy]
    exact hli.comp e e.injective
  · rw [hy, show (fun j => ((e j : b) : aux_sym_1288)) = Subtype.val ∘ e from rfl, Set.range_comp, e.range_eq_univ,
      Set.image_univ, Subtype.range_coe, h_step_26873]
    exact submodule_alg_hom_eq_lem hx.transcendental hK

theorem AuxNs4300.aux_exists_lem_370 [aux_sym_6047 aux_sym_1352 aux_sym_1288] {x : L} (hx : R.AuxNs4300 x) :
    ∃ (n : ℕ) (y : Fin (n + 1) → L), R.AuxNs564 x y := by
  obtain ⟨n, y, h⟩ := AuxNs4300.alg_hom_exists_lem_3 (K := L) (x := x)
    (by rwa [Algebra.algebraMap_self, RingHom.id_apply]) (by
    rw [eq_top_iff]
    intro z _
    obtain ⟨f, -, rfl⟩ := R.aux_eq_lem_5833 z
    exact subset_adjoin _ _ ⟨f, by simp only [Algebra.algebraMap_self, RingHom.id_apply]⟩)
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
  exact ⟨n, y, h⟩

theorem AuxNs6404.aux_exists_lem_370 [aux_sym_6047 aux_sym_1352 aux_sym_1288] {K : Type} [Field K] [Algebra K L] (h : R.AuxNs6404 K) :
    ∃ (x : K) (n : ℕ) (y : Fin (n + 1) → K), R.AuxNs564 (algebraMap K L x) fun j => algebraMap K L (y j) := by
  obtain ⟨x, hx⟩ := h.fld_1539
  exact ⟨x, hx.alg_hom_exists_lem_3 h.aux_sym_5582⟩

theorem AuxNs4300.finrank_lem_4 [aux_sym_6047 aux_sym_1352 aux_sym_1288] {x y : L} (hx : R.AuxNs4300 x) (hy : y ∈ R.W)
    (hgen : adjoin aux_sym_1352 {R.aux_sym_269 x, R.aux_sym_269 y} = ⊤) :
    R.AuxNs564 x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ) := by
  have := aux_lem_9664 hx.transcendental
  have htop : aux_sym_1352⟮R.aux_sym_269 x⟯⟮R.aux_sym_269 y⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := aux_sym_1352), adjoin_simple_adjoin_simple]
    exact hgen
  have hint : IsIntegral aux_sym_1352⟮R.aux_sym_269 x⟯ (R.aux_sym_269 y) := .of_finite _ _
  have aux_sym_8921 : (minpoly aux_sym_1352⟮R.aux_sym_269 x⟯ (R.aux_sym_269 y)).natDegree = finrank k⟮x⟯ L := by
    rw [← adjoin.finrank hint, htop, finrank_top', hx.finrank_eq]
  have hli : LinearIndependent aux_sym_1352⟮R.aux_sym_269 x⟯ fun j : Fin (finrank k⟮x⟯ L) => R.aux_sym_269 y ^ (j : ℕ) := by
    rw [← aux_sym_8921]
    exact linearIndependent_pow _
  have hres : (fun j : Fin (finrank k⟮x⟯ L) => R.aux_sym_269 (y ^ (j : ℕ))) =
      fun j : Fin (finrank k⟮x⟯ L) => R.aux_sym_269 y ^ (j : ℕ) :=
    funext fun j => R.aux_eq_lem_15916 _ _
  refine ⟨hx, fun j => pow_mem hy _, ?_, ?_⟩
  · rw [hres]
    exact hli
  · rw [hres]
    exact hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hx.finrank_eq])

theorem AuxNs4300.finrank_mem_lem [aux_sym_6047 aux_sym_1352 aux_sym_1288] {x : L} (hx : R.AuxNs4300 x)
    (hs : auxDef_12956 aux_sym_1352 (R.aux_sym_269 x)) :
    ∃ y ∈ R.W, R.AuxNs564 x fun j : Fin (finrank k⟮x⟯ L) => y ^ (j : ℕ) := by
  have := aux_lem_9664 hx.transcendental
  have : Algebra.IsSeparable aux_sym_1352⟮R.aux_sym_269 x⟯ aux_sym_1288 := hs.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element aux_sym_1352⟮R.aux_sym_269 x⟯ aux_sym_1288
  obtain ⟨y, hy, rfl⟩ := R.aux_eq_lem_5833 α
  refine ⟨y, hy, hx.finrank_lem_4 hy ?_⟩
  rw [← adjoin_simple_adjoin_simple, hα, restrictScalars_top]

end AuxNs353

end aux_sym_5167.aux_sym_3096
