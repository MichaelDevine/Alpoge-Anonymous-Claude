module
public import Proofs.Topology.FilterEnnrealEq

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace AuxNs1813
variable {T : aux_sym_223} {ω : Module.Basis D ℤ O} {f : ℕ} {h_step_21536 : AuxNs5775 T ω f} {B : AuxNs3670 T ω f}

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_eq_lem_12465 (κ : Type) [Fintype κ] : h_step_21536.J κ ((h_step_21536.aux_sym_7042 B).pow κ) = B.u κ := h_step_21536.aux_eq_lem_9649 B κ

theorem eq_of_matrix_lem_827 (t : Matrix κ ι ℤ) (A : h_step_21536.Q.toAuxStruct26.Sub ι) :
    h_step_21536.J κ (A.map t) = (h_step_21536.J ι A).map (aux_decl_305 ω (toAuxStruct4 t)) := h_step_21536.aux_sym_6333 t A

theorem eq_of_matrix_lem_881 (t : Matrix κ ι ℤ) (A : h_step_21536.Q.toAuxStruct26.Sub κ) :
    h_step_21536.J ι (A.aux_sym_254 t) = (h_step_21536.J κ A).aux_sym_254 (aux_decl_305 ω (toAuxStruct4 t)) := h_step_21536.matrix_fld_25 t A

theorem aux_eq_lem_4520 {A : h_step_21536.Q.toAuxStruct26.Sub κ} (hA : h_step_21536.J κ A ∈ T.C (κ × D)) (r : ℝ) :
    h_step_21536.J κ (aux_sym_1940 h_step_21536 r A) = T.aux_sym_9569 r (h_step_21536.J κ A) := by
  classical
  exact h_step_21536.aux_eq_lem_2246 (aux_lem_17426 hA (h_step_21536.aux_lem_30144 A) r)

theorem le_of_matrix_lem_70 (t : Matrix κ ι ℤ) : B.u ι ≤ (B.u κ).aux_sym_254 (aux_decl_305 ω (toAuxStruct4 t)) :=
  AuxStruct26.Sub.iff_of_matrix_lem_7.1 (B.op (toAuxStruct4 t))

theorem aux_mem_lem_255 : (⊥ : h_step_21536.Q.toAuxStruct26.Sub κ) ∈ aux_sym_2308 h_step_21536 B κ := by
  refine ⟨?_, ?_⟩ <;> rw [h_step_21536.aux_eq_lem_322]
  exacts [T.bot_mem' _, AuxNs3670.aux_lem_32299 B]

theorem mem_of_matrix_lem_49 (t : Matrix κ ι ℤ) : ∀ S ∈ aux_sym_2308 h_step_21536 B ι, S.map t ∈ aux_sym_2308 h_step_21536 B κ := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [eq_of_matrix_lem_827]
  exacts [T.matrix_fld_28 _ _ hS.1, AuxNs3670.AuxStruct101.aux_decl_385 B hS.2 (toAuxStruct4 t)]

theorem mem_of_matrix_lem_31 (t : Matrix κ ι ℤ) : ∀ S ∈ aux_sym_2308 h_step_21536 B ι, ∀ S' ∈ aux_sym_2308 h_step_21536 B κ, S ⊓ S'.aux_sym_254 t ∈ aux_sym_2308 h_step_21536 B ι := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [h_step_21536.aux_eq_lem_11115, eq_of_matrix_lem_881]
  exacts [T.aux_sym_1331 _ _ hS.1 _ hS'.1, AuxNs3670.AuxStruct101.mono B hS.2 inf_le_left]

theorem aux_ne_lem_221 (hf : 0 < f) : ∀ A ∈ aux_sym_2153 h_step_21536 B κ,
    h_step_21536.Q.rel A ((h_step_21536.aux_sym_7042 B).pow κ) ≠ ∞ ∧ h_step_21536.Q.rel ((h_step_21536.aux_sym_7042 B).pow κ) A ≠ ∞ := by
  intro A hA
  rw [h_step_21536.aux_iff_lem_350 hf, h_step_21536.aux_iff_lem_350 hf, aux_eq_lem_12465]
  exact ⟨B.aux_ne_lem_62 hA.1.2, hA.2⟩

theorem mem_of_matrix_lem_43 (t : Matrix κ ι ℤ) : ∀ A ∈ aux_sym_2153 h_step_21536 B ι, ∀ A' ∈ aux_sym_2153 h_step_21536 B κ, A ⊓ A'.aux_sym_254 t ∈ aux_sym_2153 h_step_21536 B ι := by
  intro A hA A' hA'
  refine ⟨mem_of_matrix_lem_31 t A hA.1 A' hA'.1, ?_⟩
  rw [h_step_21536.aux_eq_lem_11115, eq_of_matrix_lem_881]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, ?_⟩) (aux_le_lem_6889 _ _ _)
  exact ne_top_of_le_ne_top hA'.2 ((aux_le_lem_6658 (le_of_matrix_lem_70 t) _).trans (AuxStruct318.le_of_matrix_lem_122 _ _ _ _))

theorem mem_of_matrix_lem_57 (t : Matrix κ ι ℤ) : ∀ A ∈ aux_sym_2153 h_step_21536 B ι, ∀ A' ∈ aux_sym_2153 h_step_21536 B κ, A.map t ⊔ A' ∈ aux_sym_2153 h_step_21536 B κ := by
  intro A hA A' hA'
  refine ⟨(aux_sym_2308 h_step_21536 B κ).sup_mem (mem_of_matrix_lem_49 t A hA.1) hA'.1, ?_⟩
  rw [h_step_21536.aux_eq_lem_515]
  exact ne_top_of_le_ne_top hA'.2 (aux_le_lem_3213 _ le_sup_right)

theorem mem_of_matrix_lem_2 [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ aux_sym_2153 h_step_21536 B ι, A.map t ∈ aux_sym_2153 h_step_21536 B κ) ∧ ∀ A ∈ aux_sym_2153 h_step_21536 B ι, A.aux_sym_254 s ∈ aux_sym_2153 h_step_21536 B κ := by
  refine ⟨fun A hA => ⟨mem_of_matrix_lem_49 t A hA.1, ?_⟩, fun A hA => ⟨?_, ?_⟩⟩
  · have hle : (h_step_21536.aux_sym_7042 B).pow κ ≤ ((h_step_21536.aux_sym_7042 B).pow ι).map t := by
      calc (h_step_21536.aux_sym_7042 B).pow κ = ((h_step_21536.aux_sym_7042 B).pow κ).map (t * s) := by rw [h, AuxStruct26.Sub.aux_lem_78]
        _ = (((h_step_21536.aux_sym_7042 B).pow κ).map s).map t := (AuxStruct26.Sub.aux_eq_lem_195 _ _ _).symm
        _ ≤ ((h_step_21536.aux_sym_7042 B).pow ι).map t := AuxStruct26.Sub.aux_lem_91 _ (by
          rw [← (h_step_21536.J ι).le_iff_le, eq_of_matrix_lem_827, aux_eq_lem_12465, aux_eq_lem_12465]
          exact B.op (toAuxStruct4 s))
    have h1 := aux_le_lem_6658 ((h_step_21536.J κ).monotone hle) (h_step_21536.J κ (A.map t))
    rw [aux_eq_lem_12465, eq_of_matrix_lem_827, eq_of_matrix_lem_827, aux_eq_lem_12465] at h1
    rw [eq_of_matrix_lem_827]
    exact ne_top_of_le_ne_top hA.2 (h1.trans (AuxStruct318.aux_le_lem_1306 _ _ _ _))
  · rw [eq_of_matrix_lem_537 h]
    exact mem_of_matrix_lem_49 t _ (mem_of_matrix_lem_31 _ A hA.1 ⊥ aux_mem_lem_255)
  · rw [eq_of_matrix_lem_881]
    exact ne_top_of_le_ne_top hA.2 ((aux_le_lem_6658 (le_of_matrix_lem_70 s) _).trans (AuxStruct318.le_of_matrix_lem_122 _ _ _ _))

theorem aux_le_lem_1709 (κ : Type) [Fintype κ] : aux_sym_2153 h_step_21536 B κ ≤ aux_sym_2308 h_step_21536 B κ := fun _ hA => hA.1

theorem aux_le_lem_9515 (t : ℝ) (ht : 0 ≤ t) : ∀ S ∈ aux_sym_2308 h_step_21536 B κ, aux_sym_1940 h_step_21536 t S ≤ S := by
  intro S hS
  rw [← (h_step_21536.J κ).le_iff_le, aux_eq_lem_10163 hS]
  exact T.aux_sym_2354 t ht _ hS.1

theorem aux_mem_lem_1215 (t φ : ℝ) : ∀ S ∈ aux_sym_2308 h_step_21536 B κ, aux_sym_1940 h_step_21536 t S ⊔ aux_sym_1940 h_step_21536 φ ((h_step_21536.aux_sym_7042 B).pow κ) =
    aux_sym_1940 h_step_21536 t (S ⊔ aux_sym_1940 h_step_21536 (φ - t) ((h_step_21536.aux_sym_7042 B).pow κ)) := by
  intro S hS
  have ho := aux_mem_lem_427 (h_step_21536 := h_step_21536) (B := B) κ
  have hs : S ⊔ aux_sym_1940 h_step_21536 (φ - t) ((h_step_21536.aux_sym_7042 B).pow κ) ∈ aux_sym_2308 h_step_21536 B κ := (aux_sym_2308 h_step_21536 B κ).sup_mem hS (aux_mem_lem_2279 ho _)
  apply (h_step_21536.J κ).injective
  rw [h_step_21536.aux_eq_lem_515, aux_eq_lem_10163 hS, aux_eq_lem_10163 ho, aux_eq_lem_10163 hs, h_step_21536.aux_eq_lem_515, aux_eq_lem_10163 ho, aux_eq_lem_12465,
    aux_sym_223.aux_eq_lem_4766 _ hS.1 (T.aux_sym_7336 _ _ B.aux_lem_7351), ← aux_sym_223.aux_lem_19528 _ _ B.aux_lem_7351, add_sub_cancel]

theorem aux_mem_lem_512 (φ : ℝ) : ∀ S ∈ aux_sym_2308 h_step_21536 B κ, S ⊔ aux_sym_1940 h_step_21536 φ ((h_step_21536.aux_sym_7042 B).pow κ) ∈ aux_sym_2153 h_step_21536 B κ := by
  intro S hS
  refine ⟨(aux_sym_2308 h_step_21536 B κ).sup_mem hS (aux_mem_lem_2279 (aux_mem_lem_427 κ) _), ?_⟩
  rw [h_step_21536.aux_eq_lem_515, aux_eq_lem_14047]
  exact ne_top_of_le_ne_top (aux_ne_lem_228 φ) (aux_le_lem_3213 _ le_sup_right)

theorem aux_eq_lem_6649 (r : ℝ) {A A' : h_step_21536.Q.toAuxStruct26.Sub κ} (hA : A ∈ aux_sym_2308 h_step_21536 B κ) (hA' : A' ∈ aux_sym_2308 h_step_21536 B κ) :
    aux_sym_1940 h_step_21536 r (A ⊔ A') = aux_sym_1940 h_step_21536 r A ⊔ aux_sym_1940 h_step_21536 r A' := by
  apply (h_step_21536.J κ).injective
  rw [aux_eq_lem_10163 ((aux_sym_2308 h_step_21536 B κ).sup_mem hA hA'), h_step_21536.aux_eq_lem_515, h_step_21536.aux_eq_lem_515, aux_eq_lem_10163 hA, aux_eq_lem_10163 hA', aux_sym_223.aux_eq_lem_4766 _ hA.1 hA'.1]

theorem eq_of_matrix_lem_507 (r : ℝ) (t : Matrix κ ι ℤ) {A : h_step_21536.Q.toAuxStruct26.Sub ι} (hA : A ∈ aux_sym_2308 h_step_21536 B ι) :
    aux_sym_1940 h_step_21536 r (A.map t) = (aux_sym_1940 h_step_21536 r A).map t := by
  apply (h_step_21536.J κ).injective
  rw [aux_eq_lem_10163 (mem_of_matrix_lem_49 t A hA), eq_of_matrix_lem_827, eq_of_matrix_lem_827, aux_eq_lem_10163 hA, aux_sym_223.aux_sym_10593 _ _ hA.1]

theorem eq_of_matrix_lem_517 (r : ℝ) (t : Matrix κ ι ℤ) {A : h_step_21536.Q.toAuxStruct26.Sub ι} (hA : A ∈ aux_sym_2308 h_step_21536 B ι)
    {A' : h_step_21536.Q.toAuxStruct26.Sub κ} (hA' : A' ∈ aux_sym_2308 h_step_21536 B κ) :
    aux_sym_1940 h_step_21536 r (A ⊓ A'.aux_sym_254 t) = aux_sym_1940 h_step_21536 r A ⊓ (aux_sym_1940 h_step_21536 r A').aux_sym_254 t := by
  apply (h_step_21536.J ι).injective
  rw [aux_eq_lem_10163 (mem_of_matrix_lem_31 t A hA A' hA'), h_step_21536.aux_eq_lem_11115, h_step_21536.aux_eq_lem_11115, eq_of_matrix_lem_881, eq_of_matrix_lem_881, aux_eq_lem_10163 hA, aux_eq_lem_10163 hA',
    aux_sym_223.eq_of_matrix_lem_327 _ _ hA.1 hA'.1]

theorem aux_eq_lem_12542 (r : ℝ) : aux_sym_1940 h_step_21536 r (⊥ : h_step_21536.Q.toAuxStruct26.Sub κ) = ⊥ := by
  apply (h_step_21536.J κ).injective
  rw [aux_eq_lem_4520 (by rw [h_step_21536.aux_eq_lem_322]; exact T.bot_mem' _), h_step_21536.aux_eq_lem_322, aux_sym_223.aux_eq_lem_13946]

theorem eq_of_matrix_lem_737 [DecidableEq ι] [DecidableEq κ] (r : ℝ) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : t * s = 1) {A : h_step_21536.Q.toAuxStruct26.Sub ι} (hA : A ∈ aux_sym_2308 h_step_21536 B ι) :
    aux_sym_1940 h_step_21536 r (A.aux_sym_254 s) = (aux_sym_1940 h_step_21536 r A).aux_sym_254 s := by
  rw [eq_of_matrix_lem_537 h, eq_of_matrix_lem_537 h, eq_of_matrix_lem_507 r t (mem_of_matrix_lem_31 _ A hA ⊥ aux_mem_lem_255),
    eq_of_matrix_lem_517 r _ hA aux_mem_lem_255, aux_eq_lem_12542]

theorem aux_eq_lem_6644 (r : ℝ) {A : h_step_21536.Q.toAuxStruct26.Sub ι} (hA : A ∈ aux_sym_2308 h_step_21536 B ι) {A' : h_step_21536.Q.toAuxStruct26.Sub κ}
    (hA' : A' ∈ aux_sym_2308 h_step_21536 B κ) : aux_sym_1940 h_step_21536 r (A.aux_sym_6126 A') = (aux_sym_1940 h_step_21536 r A).aux_sym_6126 (aux_sym_1940 h_step_21536 r A') := by
  classical
  have hC : h_step_21536.J (ι ⊕ κ) (A.aux_sym_6126 A') ∈ T.C ((ι ⊕ κ) × D) := by
    rw [h_step_21536.fld_2359]
    exact T.matrix_fld_28 _ _ (T.fld_1739 _ hA.1 _ hA'.1)
  apply (h_step_21536.J (ι ⊕ κ)).injective
  rw [aux_eq_lem_4520 hC, h_step_21536.fld_2359, h_step_21536.fld_2359, aux_eq_lem_10163 hA, aux_eq_lem_10163 hA',
    aux_sym_223.aux_sym_10593 _ _ (T.fld_1739 _ hA.1 _ hA'.1), aux_sym_223.aux_eq_lem_5407 _ hA.1 hA'.1]

theorem aux_eq_lem_10358 (s t : ℝ) (κ : Type) [Fintype κ] (A : aux_sym_2153 h_step_21536 B κ) :
    auxDef_3332 h_step_21536 B (s + t) κ A = auxDef_3332 h_step_21536 B s κ (auxDef_3332 h_step_21536 B t κ A) := by
  apply Subtype.ext
  rw [aux_eq_lem_6839, aux_eq_lem_6839, aux_eq_lem_6839, neg_add, aux_eq_lem_5804 _ _ A.2.1]

theorem aux_eq_lem_14984 (hf : 0 < f) (s : ℝ) (κ : Type) [Fintype κ] (A A' : aux_sym_2153 h_step_21536 B κ) :
    h_step_21536.Q.rel (auxDef_3332 h_step_21536 B s κ A).1 (auxDef_3332 h_step_21536 B s κ A').1 = h_step_21536.Q.rel A.1 A'.1 := by
  rw [aux_eq_lem_6839, aux_eq_lem_6839, h_step_21536.aux_lem_343 hf, h_step_21536.aux_lem_343 hf, aux_eq_lem_10163 A.2.1, aux_eq_lem_10163 A'.2.1,
    aux_sym_223.aux_eq_lem_9031 _ A.2.1.1 A'.2.1.1]

theorem ennreal_card_le_lem_2 (hf : 0 < f) (s : ℝ) (κ : Type) [Fintype κ] (hs : 0 ≤ s) :
    (h_step_21536.aux_sym_7042 B).pow κ ≤ (auxDef_3332 h_step_21536 B s κ ⟨_, aux_mem_lem_1742 κ⟩).1 ∧
    h_step_21536.Q.rel (auxDef_3332 h_step_21536 B s κ ⟨_, aux_mem_lem_1742 κ⟩).1 ((h_step_21536.aux_sym_7042 B).pow κ) = ENNReal.ofReal (s * Fintype.card κ) := by
  rw [aux_eq_lem_6839]
  have hm : T.aux_sym_9569 (-s) (B.u κ) ∈ T.C (κ × D) := T.aux_sym_7336 _ _ B.aux_lem_7351
  have e : B.u κ = T.aux_sym_9569 s (T.aux_sym_9569 (-s) (B.u κ)) := by
    rw [← aux_sym_223.aux_lem_19528 _ _ B.aux_lem_7351, add_neg_cancel, aux_sym_223.aux_eq_lem_845 B.aux_lem_7351]
  refine ⟨?_, ?_⟩
  · rw [← (h_step_21536.J κ).le_iff_le, aux_eq_lem_14047, aux_eq_lem_12465]
    calc B.u κ = T.aux_sym_9569 s (T.aux_sym_9569 (-s) (B.u κ)) := e
      _ ≤ T.aux_sym_9569 (-s) (B.u κ) := T.aux_sym_2354 s hs _ hm
  · rw [h_step_21536.aux_lem_343 hf, aux_eq_lem_14047, aux_eq_lem_12465]
    have e2 : T.rel (T.aux_sym_9569 (-s) (B.u κ)) (B.u κ) = T.rel (B.u κ) (T.aux_sym_9569 s (B.u κ)) := by
      rw [← aux_sym_223.aux_eq_lem_9031 s hm B.aux_lem_7351, ← e]
    rw [e2, (B.pure κ).aux_eq_lem_9031 hs, B.rk]
    have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
    rw [show s * ((f : ℝ) * (Fintype.card κ : ℝ)) = (f : ℝ) * (s * Fintype.card κ) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top f), one_mul]

end AuxNs1813

end aux_sym_9833.Field
