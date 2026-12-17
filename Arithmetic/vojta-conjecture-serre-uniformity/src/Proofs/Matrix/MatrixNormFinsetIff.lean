module

public import Proofs.Matrix.MatrixTendstoNhdsDefs3
public import Proofs.General.AuxModule21

@[expose] public section

open Finset Matrix
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2007
open AuxStruct26 AuxStruct26.Sub
variable {M : AuxStruct26.{0} ℚ} {ι ι' κ κ' μ μ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
  [Fintype μ] [Fintype μ']

theorem aux_iff_lem_1206 {p : Matrix κ μ ℚ} {K : κ → M.Sub Unit} {x} :
    x ∈ (aux_sym_6674 p K).1 ↔ ∀ k, (fun _ => aux_sym_47 M.W p x k) ∈ (K k).1 := by
  simp only [aux_sym_6674, iff_of_finset_lem_65, mem_univ, forall_true_left]
  rfl

theorem eq_of_matrix_lem_311 (p : Matrix κ μ ℚ) (p' : Matrix κ' μ ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    aux_sym_6674 (fromRows p p') (Sum.elim K K') = aux_sym_6674 p K ⊓ aux_sym_6674 p' K' :=
  aux_eq_lem_16641 fun x => by simp only [aux_iff_lem_1206, Sub.aux_iff_lem_49, aux_sym_7577, Sum.forall, Sum.elim_inl, Sum.elim_inr]

theorem eq_of_matrix_lem_366 (p : Matrix κ μ ℚ) (p' : Matrix κ' μ' ℚ) (K : κ → M.Sub Unit) (K' : κ' → M.Sub Unit) :
    aux_sym_6674 (fromBlocks p 0 0 p') (Sum.elim K K') = (aux_sym_6674 p K).aux_sym_6126 (aux_sym_6674 p' K') :=
  aux_eq_lem_16641 fun x => by
    simp only [aux_iff_lem_1206, aux_iff_lem_1132, aux_sym_5362, aux_sym_2933, add_zero, zero_add, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]

theorem eq_of_matrix_lem_62 [IsEmpty κ] (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) : aux_sym_6674 p K = ⊤ := by simp [aux_sym_6674]

theorem eq_of_matrix_lem_349 (m : Matrix μ' μ ℚ) (K : κ → M.Sub Unit) :
    ((univ.inf K).pow μ').aux_sym_254 m = aux_sym_6674 (m.submatrix Prod.fst id) (K ∘ (Prod.snd : μ' × κ → κ)) :=
  aux_eq_lem_16641 fun x => by
    simp only [aux_iff_lem_1206, iff_of_matrix_lem, Sub.aux_lem_614, iff_of_finset_lem_65, mem_univ, forall_true_left, Prod.forall]
    rfl

theorem aux_eq_lem_4726 (K : κ → M.Sub Unit) : aux_sym_6674 (of fun _ (_ : Unit) => 1) K = univ.inf K :=
  inf_congr rfl fun k _ => by
    have : (fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (aux_sym_254 · (K k)) this).trans (aux_lem_27450 _)

theorem aux_eq_lem_11911 (U : ι → M.Sub Unit) : aux_sym_3327 (of fun (_ : Unit) _ => 1) U = univ.sup U :=
  sup_congr rfl fun k _ => by
    have : (of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) = (1 : Matrix Unit Unit ℚ) := by ext; simp
    exact (congrArg (Sub.map · (U k)) this).trans (Sub.aux_lem_78 _)

theorem eq_of_matrix_lem_137 (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (aux_sym_3327 q U).map p = aux_sym_3327 (p * q) U := by
  unfold aux_sym_3327
  rw [apply_sup_eq_sup_comp (Sub.map p) (Sub.of_matrix_lem_4 p) (Sub.eq_of_matrix_lem_14 p)]
  exact sup_congr rfl fun i _ => Sub.aux_eq_lem_195 p _ (U i)

theorem aux_sym_8394 (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    aux_sym_3327 (fromCols q q') (Sum.elim U U') = aux_sym_3327 q U ⊔ aux_sym_3327 q' U' := by
  unfold aux_sym_3327
  rw [← univ_disjSum_univ, sup_disjSum]
  rfl

theorem eq_of_matrix_lem_106 (q : Matrix μ ι ℚ) (q' : Matrix μ' ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    aux_sym_3327 (fromBlocks q 0 0 q') (Sum.elim U U') = (aux_sym_3327 q U).aux_sym_6126 (aux_sym_3327 q' U') := by
  classical
  have h := matrix_eq_lem_72 (fromRows 1 0 : Matrix (μ ⊕ μ') μ ℚ) (fromRows 0 1 : Matrix (μ ⊕ μ') μ' ℚ)
    (aux_sym_3327 q U) (aux_sym_3327 q' U')
  rw [fromCols_fromRows_eq_fromBlocks, fromBlocks_one, Sub.aux_lem_78, eq_of_matrix_lem_137, eq_of_matrix_lem_137] at h
  rw [h, ← aux_sym_8394, fromRows_mul, fromRows_mul, fromCols_fromRows_eq_fromBlocks]
  simp

theorem of_matrix_lem_15 {ν ν' : Type} [Fintype ν] [Fintype ν'] (t : Matrix κ ι ℚ) (X : M.Sub ν) (X' : M.Sub ν')
    (m : Matrix ι ν ℚ) (m' : Matrix κ ν' ℚ) (L : M.Sub Unit) :
    (X.map m ⊔ L.pow ι) ⊓ (X'.map m' ⊔ L.pow κ).aux_sym_254 t =
      (X.aux_sym_6126 X' ⊓ (L.pow κ).aux_sym_254 (fromCols (t * m) (-m'))).map (fromCols m 0) ⊔ L.pow ι := by
  have h_step_53533 : ∀ {l}, l ∈ (L.pow ι).1 → aux_sym_47 M.W t l ∈ (L.pow κ).1 := fun hl => le_of_matrix_lem_94 t L ⟨_, hl, rfl⟩
  refine aux_eq_lem_16641 fun x => ⟨fun ⟨h, h'⟩ => ?_, fun h => ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, l, hl, rfl⟩ := aux_iff_lem_4.1 h
    obtain ⟨_, ⟨y', hy', rfl⟩, l', hl', e⟩ := aux_iff_lem_4.1 (iff_of_matrix_lem.1 h')
    refine aux_iff_lem_4.2 ⟨_, ⟨Sum.elim y y', ⟨⟨hy, hy'⟩, iff_of_matrix_lem.2 ?_⟩, rfl⟩, l, hl, by simp [aux_sym_573]⟩
    have : aux_sym_47 M.W (fromCols (t * m) (-m')) (Sum.elim y y') = l' - aux_sym_47 M.W t l := by
      rw [map_add] at e
      simp only [aux_sym_573, aux_sym_10662, aux_sym_7709, Sum.elim_inl, Sum.elim_inr]
      linear_combination (norm := abel) -e
    exact this ▸ (L.pow κ).1.sub_mem hl' (h_step_53533 hl)
  · obtain ⟨_, ⟨z, ⟨hz₀, hz⟩, rfl⟩, l, hl, rfl⟩ := aux_iff_lem_4.1 h
    obtain ⟨hy, hy'⟩ := aux_iff_lem_1132.1 hz₀
    refine ⟨aux_iff_lem_4.2 ⟨_, ⟨_, hy, rfl⟩, l, hl, by simp [aux_sym_573]⟩, iff_of_matrix_lem.2 <|
      aux_iff_lem_4.2 ⟨_, ⟨_, hy', rfl⟩, _, (L.pow κ).1.add_mem (iff_of_matrix_lem.1 hz) (h_step_53533 hl), ?_⟩⟩
    simp only [aux_sym_573, aux_sym_10662, aux_sym_7709, aux_sym_2933, map_add, add_zero]
    abel

end aux_sym_4249.AuxNs65.AuxNs2007
