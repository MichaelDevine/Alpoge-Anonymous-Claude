module
public import Proofs.Measure.MeasurePolyRingHom3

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
  ⟨fun aux_sym_6589 => ⟨N.equivFin ⟨v, aux_sym_6589⟩, by simp [aux_sym_329]⟩, fun ⟨i, hi⟩ => hi ▸ (N.equivFin.symm i).2⟩

variable {nd : Fin k ↪ OnePoint K} {N : Finset (OnePoint K)}

section Sets
omit [Field K]
theorem AuxNs4948.aux_sym_208 (h : AuxNs4948 nd N) (i : Fin k) : nd i ∈ N := (h _).2 ⟨i, rfl⟩

theorem AuxNs4948.sum_lem_2 (h : AuxNs4948 nd N) (F : OnePoint K → ℝ) : ∑ v ∈ N, F v = ∑ i, F (nd i) := by
  rw [show N = Finset.univ.map nd from Finset.ext fun v => by simp [h v], Finset.sum_map]

theorem AuxNs4948.aux_decl_226 [DecidableEq (OnePoint K)] (h : AuxNs4948 nd N) (r : OnePoint K ↪ OnePoint K) :
    AuxNs4948 (nd.trans r) (N.image r) := by
  intro v
  simp [h _]

theorem AuxNs4948.aux_lem_17536 {k' : ℕ} {aux_sym_3183 : Fin k' ↪ OnePoint K} {N' : Finset (OnePoint K)} (h : AuxNs4948 nd N)
    (h' : AuxNs4948 aux_sym_3183 N') (sub : N ⊆ N') : ∃ e : Fin k ↪ Fin k', (∀ v, aux_sym_3183 (e v) = nd v) ∧
      ∀ w ∉ Set.range e, aux_sym_3183 w ∉ N := by
  have hx : ∀ v, ∃ w, aux_sym_3183 w = nd v := fun v => (h' (nd v)).1 (sub (h.aux_sym_208 v))
  choose f hf using hx
  refine ⟨⟨f, fun a b hab => nd.injective (by rw [← hf a, ← hf b, hab])⟩, hf, ?_⟩
  intro w hw hN
  obtain ⟨i, hi⟩ := (h _).1 hN
  exact hw ⟨i, aux_sym_3183.injective ((hf i).trans hi)⟩
end Sets

variable [Infinite K] (h : AuxNs4948 nd N) (z : OnePoint K → aux_sym_6424 M) (s : OnePoint K)
include h

theorem AuxNs4948.aux_eq_lem_453 (R : ℕ) : aux_sym_7634 N z R s = auxDef_7108 nd (fun v => z (nd v)) R s := by
  obtain ⟨e, he, hout⟩ := h.aux_lem_17536 (of_finset_lem_192 N) subset_rfl
  refine (aux_eq_lem_12281 (aux_sym_329 N) (fun v => z (aux_sym_329 N v)) R s (detFinsetCardDef N z R)
    (fun v => aux_eq_zero_lem_91 (aux_sym_329 N) (fun v => z (aux_sym_329 N v)) R v) fun _ => rfl).trans ?_
  refine aux_eq_lem_15247 nd _ R s e he (fun v => by simp only [he]) fun w hw => ?_
  exact absurd ((of_finset_lem_192 N).aux_sym_208 w) (hout w hw)

theorem AuxNs4948.aux_eq_lem_5720 (Λ : AuxNs1460 K) : aux_sym_4697 Λ N z s = auxDef_8179 Λ nd (fun v => z (nd v)) s := by
  classical
  funext f
  have key := (h.aux_decl_226 (auxDef_6540 Λ f)).aux_eq_lem_453 (fun v => Λ.Q f • z (Λ.up f v)) (Λ.aux_sym_196 f s) (f * Λ.q ^ f)
  refine congrArg (fun x => (Λ.Q f)⁻¹ • x) (key.trans (congrArg
    (fun y => auxDef_7108 (nd.trans (auxDef_6540 Λ f)) y (f * Λ.q ^ f) (Λ.aux_sym_196 f s)) (funext fun v => ?_)))
  show Λ.Q f • z (Λ.up f (Λ.aux_sym_196 f (nd v))) = Λ.Q f • z (nd v)
  rw [Λ.aux_eq_lem_7907]

theorem AuxNs4948.aux_lem_4977 (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    aux_sym_10283 p N z s = filterDef_3 p nd (fun v => z (nd v)) s := by
  unfold aux_sym_10283 filterDef_3
  rw [h.aux_eq_lem_5720 z s]

end aux_sym_4249.aux_sym_1256.AuxNs1811
