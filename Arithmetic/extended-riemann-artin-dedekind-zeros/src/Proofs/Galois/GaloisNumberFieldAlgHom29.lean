module

public import Proofs.Galois.GaloisNumberFieldAlgHomDefs3
public import Proofs.Galois.GaloisNumberFieldAlgHom28

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_10207.AuxNs316.AuxNs4043
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs316

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : AuxNs1686 L} {sc : AuxStruct286} {aux_sym_2847 : ℕ} {B : ℝ}

def finsetDef_205 (ℛ : AuxNs205 w sc aux_sym_2847 B) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (a : ℕ → aux_sym_4209 L) (aux_sym_9275 : ℕ → ℕ) [∀ j, NeZero (aux_sym_9275 j)]
    (v : ℕ → aux_sym_1797 → 𝓞 L) (h : ℕ) : w.W.M.F :=
  aux_sym_4518 (Finset.range G.n) fun j =>
    if j < h then ℛ.aux_sym_3555 (a (G.n - j)) (G.aux_sym_10933 j) (G.X j) else ℛ.aux_sym_3555 (a (G.n - j)) (aux_sym_9275 j) fun o => zmodDef_268 (w.aux_decl_33 1) (aux_sym_9275 j) (v j o)

def auxDef_9061 (w : AuxNs1686 L) (c' : ℤ) {q : ℕ} (aux_sym_9292 : aux_sym_1797 → aux_sym_8728 w.D q) : aux_sym_1797 → 𝓞 L := fun o => (c' : 𝓞 L) * w.algHomDef_175 1 aux_sym_9292 o

def algHomNnrealOptionDef (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) {g : aux_sym_6503} {n R : ℕ} {aux_sym_5829 : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ}
    (C : AuxNs6553 g n R aux_sym_5829 ϑ) (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => C.aux_sym_8338 (G.n - G.optionDef_5 k i.1) i.2

def auxDef_1562 (w : AuxNs1686 L) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (c' : ℤ) {q : ℕ} (aux_sym_9292 : aux_sym_1797 → aux_sym_8728 w.D q) :
    ℕ → aux_sym_1797 → 𝓞 L :=
  fun j => if j = G.n then w.algHomDef_175 1 aux_sym_9292 else G.small (auxDef_9061 w c' aux_sym_9292) j

theorem finset_eq_lem_60 (ℛ : AuxNs205 w sc aux_sym_2847 B) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (a : ℕ → aux_sym_4209 L) (aux_sym_9275 : ℕ → ℕ)
    [∀ j, NeZero (aux_sym_9275 j)] (v : ℕ → aux_sym_1797 → 𝓞 L) :
    finsetDef_205 ℛ G a aux_sym_9275 v 0 = aux_sym_4518 (Finset.range G.n) fun j =>
      ℛ.aux_sym_3555 (a (G.n - j)) (aux_sym_9275 j) fun o => zmodDef_268 (w.aux_decl_33 1) (aux_sym_9275 j) (v j o) := by
  simp only [finsetDef_205, Nat.not_lt_zero, if_false]

theorem aux_eq_lem_728 (ℛ : AuxNs205 w sc aux_sym_2847 B) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (a : ℕ → aux_sym_4209 L) :
    finsetDef_205 ℛ G a G.M G.aux_sym_7269 0 = finsetDef_392 ℛ G a := by
  rw [finset_eq_lem_60]
  rfl

theorem aux_eq_lem_8389 (ℛ : AuxNs205 w sc aux_sym_2847 B) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (a : ℕ → aux_sym_4209 L) (aux_sym_9275 : ℕ → ℕ)
    [∀ j, NeZero (aux_sym_9275 j)] (v : ℕ → aux_sym_1797 → 𝓞 L) : finsetDef_205 ℛ G a aux_sym_9275 v G.n = finsetDef_332 ℛ G a := by
  unfold finsetDef_205 finsetDef_332 aux_sym_4518
  rw [List.map_congr_left fun j hj => if_pos (Finset.mem_range.mp (Finset.mem_toList.mp hj))]

theorem dist_le_of_nnreal_lem_16 {cp : FinsetStruct w.toExt} {p₀ : aux_sym_360 L} (S : AuxNs2966 w.toAuxStruct6 cp p₀) (β : ℝ≥0) (ℛ : AuxNs205 w sc aux_sym_2847 B)
    (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (a : ℕ → aux_sym_4209 L) (aux_sym_9275 : ℕ → ℕ) [∀ j, NeZero (aux_sym_9275 j)] (v : ℕ → aux_sym_1797 → 𝓞 L) (ε : ℝ)
    (aux_sym_5024 : ∀ k < G.n, dist (S.aux_sym_344 (β • finsetDef_205 ℛ G a aux_sym_9275 v (k + 1))) (S.aux_sym_344 (β • finsetDef_205 ℛ G a aux_sym_9275 v k)) ≤ ε) :
    dist (S.aux_sym_344 (β • finsetDef_205 ℛ G a aux_sym_9275 v 0)) (S.aux_sym_344 (β • finsetDef_205 ℛ G a aux_sym_9275 v G.n)) ≤ G.n * ε := by
  calc dist (S.aux_sym_344 (β • finsetDef_205 ℛ G a aux_sym_9275 v 0)) (S.aux_sym_344 (β • finsetDef_205 ℛ G a aux_sym_9275 v G.n))
      ≤ ∑ k ∈ Finset.range G.n, dist (S.aux_sym_344 (β • finsetDef_205 ℛ G a aux_sym_9275 v k)) (S.aux_sym_344 (β • finsetDef_205 ℛ G a aux_sym_9275 v (k + 1))) :=
        dist_le_range_sum_dist (fun k => S.aux_sym_344 (β • finsetDef_205 ℛ G a aux_sym_9275 v k)) G.n
    _ ≤ ∑ _k ∈ Finset.range G.n, ε :=
        Finset.sum_le_sum fun k hk => by rw [dist_comm]; exact aux_sym_5024 k (Finset.mem_range.mp hk)
    _ = G.n * ε := by simp

end aux_sym_10207.AuxNs316.AuxNs4043
