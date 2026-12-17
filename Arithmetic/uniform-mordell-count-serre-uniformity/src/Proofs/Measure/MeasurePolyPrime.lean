module

public import Proofs.Measure.MeasurePolyRingHomEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1811
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ}

def AuxNs4948 (nd : Fin k ↪ OnePoint K) (N : Finset (OnePoint K)) : Prop := ∀ v, v ∈ N ↔ v ∈ Set.range nd

def aux_sym_329 (N : Finset (OnePoint K)) : Fin N.card ↪ OnePoint K := N.equivFin.symm.toEmbedding.trans (.subtype _)

omit [Field K] in
theorem of_finset_lem_192 (N : Finset (OnePoint K)) : AuxNs4948 (aux_sym_329 N) N := fun v =>
  ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp [aux_sym_329]⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem AuxNs4948.aux_sym_208 (h : AuxNs4948 nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem AuxNs4948.sum_lem_2 (h : AuxNs4948 nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  have : N = Finset.univ.map nd := Finset.ext fun v => by simpa using h v
  rw [this, Finset.sum_map]

theorem AuxNs4948.aux_decl_226 [DecidableEq (OnePoint K)] (h : AuxNs4948 nd N) (r : OnePoint K ↪ OnePoint K) :
    AuxNs4948 (nd.trans r) (N.image r) := fun v => by
  simp only [Finset.mem_image, h _, Set.mem_range, exists_exists_eq_and, Function.Embedding.trans_apply]

theorem AuxNs4948.aux_lem_17536 {k' : ℕ} {aux_sym_3183 : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : AuxNs4948 nd N)
    (h' : AuxNs4948 aux_sym_3183 N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, aux_sym_3183 (e v) = nd v) ∧
      ∀ w ∉ Set.range e, aux_sym_3183 w ∉ N := by
  choose e he using fun v => (h' _).1 (sub (h.aux_sym_208 v))
  refine ⟨⟨e, fun v w hvw => nd.injective (by rw [← he, ← he, hvw])⟩, he, fun w hw hN => ?_⟩
  obtain ⟨v, aux_sym_6589⟩ := (h _).1 hN
  exact hw ⟨v, aux_sym_3183.injective ((he v).trans aux_sym_6589)⟩
end Sets

variable [Infinite K] (h : AuxNs4948 nd N) (z : OnePoint K → aux_sym_6424 M) (s : OnePoint K)
include h

theorem AuxNs4948.aux_eq_lem_453 (R : ℕ) : aux_sym_7634 N z R s = auxDef_7108 nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, aux_sym_1139⟩ := h.aux_lem_17536 (of_finset_lem_192 N) subset_rfl
  exact aux_eq_lem_15247 (aux_sym_3183 := aux_sym_329 N) (y' := fun v => z (aux_sym_329 N v)) _ _ _ _ e he (fun v => by rw [he])
    fun w hw => (aux_sym_1139 w hw ((of_finset_lem_192 N).aux_sym_208 w)).elim

theorem AuxNs4948.aux_eq_lem_5720 (Λ : AuxNs1460 K) : aux_sym_4697 Λ N z s = auxDef_8179 Λ nd (fun v => z (nd v)) s := funext fun f => by
  classical
  have := (h.aux_decl_226 (auxDef_6540 Λ f)).aux_eq_lem_453 (fun v => Λ.Q f • z (Λ.up f v)) (Λ.aux_sym_196 f s) (f * Λ.q ^ f)
  simp only [Function.Embedding.trans_apply, auxDef_6540, Function.Embedding.coeFn_mk, Λ.aux_eq_lem_7907] at this
  exact congrArg ((Λ.Q f)⁻¹ • ·) this

theorem AuxNs4948.aux_lem_4977 (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    aux_sym_10283 p N z s = filterDef_3 p nd (fun v => z (nd v)) s := by
  rw [aux_sym_10283, h.aux_eq_lem_5720, filterDef_3]

end aux_sym_4249.aux_sym_1256.AuxNs1811
