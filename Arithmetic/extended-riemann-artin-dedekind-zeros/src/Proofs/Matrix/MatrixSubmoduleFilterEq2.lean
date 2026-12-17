module
public import Proofs.Matrix.MatrixSubmoduleFilterMem

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem eq_of_matrix_lem_537 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) (A : M.Sub ι) :
    A.aux_sym_254 s = (A ⊓ (⊥ : M.Sub ι).aux_sym_254 (1 - s * t)).map t := by
  ext y
  simp only [AuxStruct26.Sub.comap_eq_of_matrix_lem_3, AuxStruct26.Sub.eq_of_matrix_lem_4, AuxStruct26.Sub.aux_eq_lem_33, AuxStruct26.Sub.aux_eq_lem_65, Submodule.mem_comap,
    Submodule.mem_map, Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · intro hy
    refine ⟨aux_sym_47 M.W s y, ⟨hy, ?_⟩, ?_⟩
    · rw [eq_of_matrix_lem_242, aux_sym_324, ← aux_sym_2966, aux_sym_2966 t s, h, aux_sym_324, sub_self]
    · rw [aux_sym_2966, h, aux_sym_324]
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    rw [eq_of_matrix_lem_242, aux_sym_324, sub_eq_zero] at hx0
    rw [aux_sym_2966, ← hx0]
    exact hx

theorem AuxNs3670.aux_ne_lem_62 {T : aux_sym_223} {ω : Module.Basis D ℤ O} {f : ℕ} (B : AuxNs3670 T ω f) {κ : Type}
    [Fintype κ] {X : T.Sub (κ × D)} (h : B.AuxStruct101 X) : T.rel X (B.u κ) ≠ ∞ := by
  obtain ⟨φ, hφ, h_step_1004⟩ := ((h.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop (0 : ℝ))).exists
  have h2 : T.rel (T.aux_sym_9569 (-φ) (B.u κ)) (B.u κ) ≠ ∞ := by
    have e := aux_sym_223.aux_eq_lem_9031 φ (T.aux_sym_7336 (-φ) _ (B.aux_lem_7351 (κ := κ))) (B.aux_lem_7351 (κ := κ))
    rw [← aux_sym_223.aux_lem_19528 _ _ B.aux_lem_7351, add_neg_cancel, aux_sym_223.aux_eq_lem_845 B.aux_lem_7351] at e
    rw [← e, (B.pure κ).aux_eq_lem_9031 h_step_1004]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ne_top_of_lt hφ, h2⟩) (T.aux_le_lem_7259 _ _ _)

namespace AuxNs1813
variable {T : aux_sym_223} {ω : Module.Basis D ℤ O} {f : ℕ} (h_step_21536 : AuxNs5775 T ω f) (B : AuxNs3670 T ω f)

def aux_sym_2308 (κ : Type) [Fintype κ] : Sublattice (h_step_21536.Q.toAuxStruct26.Sub κ) where
  carrier := {A | h_step_21536.J κ A ∈ T.C (κ × D) ∧ B.AuxStruct101 (h_step_21536.J κ A)}
  supClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [h_step_21536.aux_eq_lem_515]
    exacts [(T.C _).sup_mem hA.1 hA'.1, AuxNs3670.AuxStruct101.aux_decl_213 B hA.2 hA'.2]
  infClosed' := fun A hA A' hA' => by
    refine ⟨?_, ?_⟩ <;> rw [h_step_21536.aux_eq_lem_11115]
    exacts [(T.C _).inf_mem hA.1 hA'.1, AuxNs3670.AuxStruct101.mono B hA.2 inf_le_left]

def aux_sym_2153 (κ : Type) [Fintype κ] : Sublattice (h_step_21536.Q.toAuxStruct26.Sub κ) where
  carrier := {A | A ∈ aux_sym_2308 h_step_21536 B κ ∧ T.rel (B.u κ) (h_step_21536.J κ A) ≠ ∞}
  supClosed' := fun A hA A' hA' => by
    refine ⟨(aux_sym_2308 h_step_21536 B κ).sup_mem hA.1 hA'.1, ?_⟩
    rw [h_step_21536.aux_eq_lem_515]
    exact ne_top_of_le_ne_top hA.2 (aux_le_lem_3213 _ le_sup_left)
  infClosed' := fun A hA A' hA' => by
    refine ⟨(aux_sym_2308 h_step_21536 B κ).inf_mem hA.1 hA'.1, ?_⟩
    rw [h_step_21536.aux_eq_lem_11115]
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩) (aux_le_lem_6889 _ _ _)

def aux_sym_1940 (r : ℝ) {κ : Type} [Fintype κ] (A : h_step_21536.Q.toAuxStruct26.Sub κ) : h_step_21536.Q.toAuxStruct26.Sub κ := h_step_21536.auxDef_13705 (T.aux_sym_9569 r (h_step_21536.J κ A))

variable {h_step_21536 B}

theorem aux_eq_lem_10163 {κ : Type} [Fintype κ] {A : h_step_21536.Q.toAuxStruct26.Sub κ} (hA : A ∈ aux_sym_2308 h_step_21536 B κ) (r : ℝ) :
    h_step_21536.J κ (aux_sym_1940 h_step_21536 r A) = T.aux_sym_9569 r (h_step_21536.J κ A) := by
  classical
  exact h_step_21536.aux_eq_lem_2246 (aux_lem_17426 hA.1 (h_step_21536.aux_lem_30144 A) r)

theorem aux_mem_lem_2279 {κ : Type} [Fintype κ] {A : h_step_21536.Q.toAuxStruct26.Sub κ} (hA : A ∈ aux_sym_2308 h_step_21536 B κ) (r : ℝ) :
    aux_sym_1940 h_step_21536 r A ∈ aux_sym_2308 h_step_21536 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [aux_eq_lem_10163 hA]
  exacts [T.aux_sym_7336 _ _ hA.1, AuxNs3670.AuxStruct101.aux_sym_9569 B hA.1 hA.2 r]

theorem aux_mem_lem_427 (κ : Type) [Fintype κ] : (h_step_21536.aux_sym_7042 B).pow κ ∈ aux_sym_2308 h_step_21536 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [h_step_21536.aux_eq_lem_9649]
  exacts [B.aux_lem_7351, AuxNs3670.aux_lem_20516 B]

theorem aux_mem_lem_1742 (κ : Type) [Fintype κ] : (h_step_21536.aux_sym_7042 B).pow κ ∈ aux_sym_2153 h_step_21536 B κ :=
  ⟨aux_mem_lem_427 κ, by rw [h_step_21536.aux_eq_lem_9649, T.aux_sym_7315 le_rfl]; exact ENNReal.zero_ne_top⟩

theorem aux_eq_lem_14047 (κ : Type) [Fintype κ] (r : ℝ) :
    h_step_21536.J κ (aux_sym_1940 h_step_21536 r ((h_step_21536.aux_sym_7042 B).pow κ)) = T.aux_sym_9569 r (B.u κ) := by
  rw [aux_eq_lem_10163 (aux_mem_lem_427 κ), h_step_21536.aux_eq_lem_9649]

end AuxNs1813

end aux_sym_9833.Field
