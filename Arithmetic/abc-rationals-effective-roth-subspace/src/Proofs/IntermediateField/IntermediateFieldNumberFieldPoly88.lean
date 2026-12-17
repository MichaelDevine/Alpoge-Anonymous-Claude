import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEqZero10

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω]

private theorem alg_hom_of_ring_hom_list_lem (M : AuxNs400 K δ Λ) (ι : K →+* aux_sym_4014) (aux_sym_8690 : AuxStruct209 Ω) (y : Ω)
    (hM : M.AuxNs4317 ι aux_sym_8690 y)
    (l : List (ℕ × ℕ)) (A : (𝓞 K)[X][X]) (k : ℕ) :
    l.foldl (fun u (p : ℕ × ℕ) => (p.1 : Ω) * aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y
        (.C M.R) * aux_sym_8690.d u +
        (p.2 : Ω) * aux_sym_8690.d (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y (.C M.R)) * u)
        (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y A / aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y
            (.C M.Δ) ^ (k + 1)) =
      aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y (listDef_19 M l A k) /
        aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y (.C M.Δ) ^ (k + l.length + 1) := by
  induction l generalizing A k with
  | nil => simp [listDef_19]
  | cons p l ih =>
    rw [List.foldl_cons, alg_hom_of_ring_hom_lem_8 M ι aux_sym_8690 y hM, ih]
    simp only [listDef_19, List.foldl_cons, List.length_cons]
    congr 2
    omega
theorem alg_hom_of_ring_hom_lem_5 (M : AuxNs400 K δ Λ) (ι : K →+* aux_sym_4014) (aux_sym_8690 : AuxStruct209 Ω) (y : Ω)
    (hM : M.AuxNs4317 ι aux_sym_8690 y)
    (N m : ℕ) (A : (𝓞 K)[X][X]) :
    aux_sym_8690.aux_decl_178 (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y (.C M.R)) N m
        (aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y A / aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y
            (.C M.Δ)) =
      aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y (listDef_69 M N m A) /
        aux_sym_42 ((algebraMap aux_sym_4014 Ω).comp ι) aux_sym_8690.t y (.C M.Δ) ^ (N * m + 1) := by
  have hlen : ((List.range N).flatMap fun e => (List.range m).map fun i => (e + 1, m - i)).length =
      N * m := by
    simp [List.length_flatMap, List.sum_replicate]
  have h := alg_hom_of_ring_hom_list_lem M ι aux_sym_8690 y hM ((List.range N).flatMap fun e => (List.range m).map fun i =>
      (e + 1, m - i)) A 0
  rw [hlen, zero_add, pow_one, zero_add] at h
  exact h

end aux_sym_4781.AuxNs4211
