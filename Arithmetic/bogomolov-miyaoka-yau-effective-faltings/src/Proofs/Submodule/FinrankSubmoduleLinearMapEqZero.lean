import Proofs.Galois.GaloisIntermediateFieldValuation6
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291

open Module
open scoped NNReal

namespace FinrankSubmoduleNs13

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem submodule_eq_zero_of_nnreal_lem (hI : AuxNs5836 (aux_sym_181 (L := L) (t := t))) (ν : aux_sym_3292 L t → V → ℝ≥0) :
    aux_sym_2348 ν (⊥ : Submodule Ω V) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
  have aux_sym_6589 : ∀ b, aux_sym_10069 Ω (ν b) (aux_sym_363 (⊥ : Submodule Ω V)) = 1 := fun b => by
    simp only [aux_sym_10069, Finset.univ_eq_empty, Finset.prod_empty, ciInf_const]
  unfold aux_sym_2348
  simp only [aux_sym_6589, aux_sym_1385]
  exact hI.aux_sym_256

theorem aux_eq_zero_lem_1035 (hI : AuxNs5836 (aux_sym_181 (L := L) (t := t))) :
    aux_sym_181 (fun _ : aux_sym_3292 L t => aux_sym_6360 1) = 0 := by
  simp only [aux_sym_1385]
  exact hI.aux_sym_256

end FinrankSubmoduleNs13

open FinrankSubmoduleNs13 in
theorem aux_lem_31399 : auxDef_1970 := by
  intro _ hM hS _ hP _ hL L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν A B hAB
  have hI := (hM L Ω t hb).fld_1035
  have hA : AuxNs1126 ν A := hS L Ω t hb V V V ν (A ⊔ B) A hAB le_sup_left
  have hB : AuxNs1126 ν B := hS L Ω t hb V V V ν (A ⊔ B) B hAB le_sup_right
  obtain ⟨hW, h_step_16⟩ := hP L Ω t hb V V V ν ν A B hA hB
  set μ : aux_sym_3292 L t → V × V → ℝ≥0 := fun b p => ν b p.1 ⊔ ν b p.2
  let f : V × V →ₗ[Ω] V := LinearMap.coprod LinearMap.id LinearMap.id
  have hf : ∀ p : V × V, f p = p.1 + p.2 := fun p => by simp [f]
  have aux_sym_5060 : (A.prod B).map f = A ⊔ B := by
    rw [LinearMap.map_coprod_prod, Submodule.map_id, Submodule.map_id]
  have h_step_32982 : AuxNs46 (fun _ : aux_sym_3292 L t => aux_sym_6360 1) := by simp only [aux_sym_1385]; exact aux_lem_23833
  have hsum : ∀ b, ∀ v ∈ A.prod B, ν b (f v) ≤ 1 * μ b v := by
    rintro b ⟨x, y⟩ aux_sym_6589
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp aux_sym_6589
    obtain ⟨r, e, hs, hon⟩ := hAB.1 b
    rw [one_mul, hf]
    exact hon.aux_sym_266 (hs ▸ Submodule.mem_sup_left hx) (hs ▸ Submodule.mem_sup_right hy)
  have h1 := hL L Ω t hb (V × V) V V'' μ ν f (A.prod B) (fun _ => 1) hW (aux_sym_5060 ▸ hAB)
    (fun _ => one_pos) h_step_32982 hsum
  set K := A.prod B ⊓ LinearMap.ker f
  have hKW : AuxNs1126 μ K := hS L Ω t hb (V × V) V V μ (A.prod B) K hW inf_le_left
  have h_step_22906 : K.map (LinearMap.fst Ω V V) = A ⊓ B := by
    ext x
    constructor
    · rintro ⟨⟨x', y⟩, aux_sym_6589, rfl⟩
      obtain ⟨aux_sym_6589, hk⟩ := Submodule.mem_inf.mp aux_sym_6589
      obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp aux_sym_6589
      have hxy : x' = -y := eq_neg_of_add_eq_zero_left (by rw [LinearMap.mem_ker, hf] at hk; exact hk)
      refine Submodule.mem_inf.mpr ⟨hx, ?_⟩
      simp only [LinearMap.fst_apply]
      rw [hxy]
      exact B.neg_mem hy
    · intro hx
      obtain ⟨hxA, hxB⟩ := Submodule.mem_inf.mp hx
      refine ⟨(x, -x), Submodule.mem_inf.mpr ⟨Submodule.mem_prod.mpr ⟨hxA, B.neg_mem hxB⟩, ?_⟩, rfl⟩
      rw [LinearMap.mem_ker, hf, add_neg_cancel]
  have h_step_10310 : K ⊓ LinearMap.ker (LinearMap.fst Ω V V) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, y⟩ aux_sym_6589
    obtain ⟨aux_sym_6589, h0⟩ := Submodule.mem_inf.mp aux_sym_6589
    have hk := (Submodule.mem_inf.mp aux_sym_6589).2
    rw [LinearMap.mem_ker, hf] at hk
    rw [LinearMap.mem_ker, LinearMap.fst_apply] at h0
    simp only at hk h0
    subst h0
    rw [zero_add] at hk
    subst hk
    exact Submodule.zero_mem _
  have hfst : ∀ b, ∀ v ∈ K, ν b (LinearMap.fst Ω V V v) ≤ 1 * μ b v := fun b v _ => by
    rw [one_mul]
    exact le_sup_left
  have h2 := hL L Ω t hb (V × V) V V'' μ ν (LinearMap.fst Ω V V) K (fun _ => 1) hKW
    (h_step_22906 ▸ hS L Ω t hb V V V ν (A ⊔ B) (A ⊓ B) hAB inf_le_sup) (fun _ => one_pos) h_step_32982 hfst
  rw [aux_sym_5060, aux_eq_zero_lem_1035 hI, mul_zero, add_zero] at h1
  rw [h_step_22906, h_step_10310, submodule_eq_zero_of_nnreal_lem hI, aux_eq_zero_lem_1035 hI, mul_zero, add_zero, sub_zero] at h2
  linarith

end aux_sym_5167.AuxNs6291
