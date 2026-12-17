import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291
open scoped NNReal Classical Matrix

namespace AuxNs1487

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {r : ℕ}

theorem aux_lem_32589 : up K (0 : Fin r → Ω) = 0 := by
  ext <;> simp [up]

theorem aux_sym_8521 (a c : Fin r → Ω) : up K (a + c) = up K a + up K c := by
  ext <;> simp [up]

theorem aux_sym_7291 (c : Ω) (a : Fin r → Ω) : up K (c • a) = algebraMap Ω K c • up K a := by
  ext <;> simp [up, Algebra.smul_def]

def auxDef_4805 (ε : Matrix (Fin r) (Fin r) Ω) : Fin (r + 1) → aux_sym_5458 K r :=
  Fin.lastCases (0, 1) fun i => up K (ε i)

theorem lin_indep_of_matrix_det_lem_6 (ε : Matrix (Fin r) (Fin r) Ω) (hε : ε.det ≠ 0) :
    LinearIndependent K (auxDef_4805 (K := K) ε) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [auxDef_4805, Fin.lastCases_castSucc, Fin.lastCases_last] at hg
  have h2 := congrArg Prod.snd hg
  simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, up, mul_zero, Finset.sum_const_zero, zero_add,
    Prod.snd_zero, smul_eq_mul, mul_one] at h2
  have h1 := congrArg Prod.fst hg
  simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, h2, zero_smul, add_zero] at h1
  have aux_sym_6589 : (fun i : Fin r => g i.castSucc) ᵥ* ε.map (algebraMap Ω K) = 0 := by
    ext j
    have := congrFun h1 j
    simpa [up, Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using this
  have aux_sym_6395 : (ε.map (algebraMap Ω K)).det ≠ 0 := by
    rw [show (ε.map (algebraMap Ω K)).det = algebraMap Ω K ε.det from (RingHom.map_det _ _).symm]
    exact (map_ne_zero _).2 hε
  have hz : (fun i : Fin r => g i.castSucc) = 0 := by
    by_contra aux_sym_8036
    exact aux_sym_6395 (Matrix.exists_vecMul_eq_zero_iff.1 ⟨_, aux_sym_8036, aux_sym_6589⟩)
  intro i
  induction i using Fin.lastCases with
  | last => exact h2
  | cast i => exact congrFun hz i

theorem aux_lem_335 : Fintype.card (Fin (r + 1)) = finrank K (aux_sym_5458 K r) := by
  simp [Module.finrank_prod]

theorem aux_lem_4568 (ε : Matrix (Fin r) (Fin r) Ω) (hε : ε.det ≠ 0) :
    ∃ e : Basis (Fin (r + 1)) K (aux_sym_5458 K r), matrixDef_333 ε e := by
  refine ⟨basisOfLinearIndependentOfCardEqFinrank (lin_indep_of_matrix_det_lem_6 ε hε) aux_lem_335, ?_, ?_⟩
  · intro i
    simp [auxDef_4805]
  · simp [auxDef_4805]

theorem aux_lem_4302 {M : Submodule K (aux_sym_5458 K r)} (E : Set (Fin r → Ω)) (hE : ∀ e ∈ E, up K e ∈ M) {v : Fin r → Ω}
    (aux_sym_6589 : v ∈ Submodule.span Ω E) : up K v ∈ M := by
  induction aux_sym_6589 using Submodule.span_induction with
  | mem e he => exact hE e he
  | zero => rw [aux_lem_32589]; exact M.zero_mem
  | add a c _ _ ha hc => rw [aux_sym_8521]; exact M.add_mem ha hc
  | smul c a _ ha => rw [aux_sym_7291]; exact M.smul_mem _ ha

theorem eq_of_submodule_lem_44 {M : Submodule K (aux_sym_5458 K r)} (E : Set (Fin r → Ω)) (hE : ∀ e ∈ E, up K e ∈ M)
    (h_step_26873 : Submodule.span Ω E = ⊤) (w : Fin r → K) {σ : K} (hσ : σ ≠ 0) (hw : ((w, σ) : aux_sym_5458 K r) ∈ M) :
    M = ⊤ := by
  have hbase : ∀ v : Fin r → K, ((v, 0) : aux_sym_5458 K r) ∈ M := by
    intro v
    have aux_sym_6589 : ((v, 0) : aux_sym_5458 K r) = ∑ j, v j • up K (Pi.single j (1 : Ω)) := by
      ext i
      · simp [up, Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [up, Prod.snd_sum]
    rw [aux_sym_6589]
    exact M.sum_mem fun j _ => M.smul_mem _ (aux_lem_4302 E hE (h_step_26873 ▸ Submodule.mem_top))
  rw [eq_top_iff]
  rintro ⟨v, c⟩ -
  have hvc : ((v, c) : aux_sym_5458 K r) = (c / σ) • ((w, σ) : aux_sym_5458 K r) + ((v - (c / σ) • w, 0) : aux_sym_5458 K r) := by
    ext i
    · simp
    · simp [div_mul_cancel₀ _ hσ]
  rw [hvc]
  exact M.add_mem (M.smul_mem _ hw) (hbase _)

theorem submodule_lem {L : Type} [Field L] [Algebra L Ω] {t : Ω} {x : K} (k : AuxStruct41) (aux_sym_8265 : auxDef_10629) (hL : AuxNs311 L t)
    (hx : AuxNs311 Ω x) {A A' : Derivation ℤ K K} {κ : Fin r → Ω} {ν : aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0}
    {P : Finset (Fin r → Ω)} {G : Finset (aux_sym_5458 K r)} {D aux_sym_9593 aux_sym_4950 : AuxNs190 K} (hS : AuxStruct242 A A' κ ν P G D aux_sym_9593 aux_sym_4950) :
    Submodule.span K (G : Set (aux_sym_5458 K r)) = ⊤ := by
  have := hx.closed
  obtain ⟨b⟩ := k.aux_lem_18890 hL
  obtain ⟨u, θ, y, hu, hθ, hy, -, p, -, -, w, hG⟩ := hS.shape b ⊤ fun _ _ => ValuationSubring.mem_top _
  have hu0 := ((aux_sym_8265 K ⊤).2.1 D u hu).1
  have h_step_54337 := ((aux_sym_8265 K ⊤).2.1 aux_sym_9593 θ hθ).1
  have hy0 := ((aux_sym_8265 K ⊤).2.1 (-aux_sym_4950) y hy).1
  set M := Submodule.span K (G : Set (aux_sym_5458 K r))
  have key : ∀ s, s ∈ Submodule.span (⊤ : ValuationSubring K) (G : Set (aux_sym_5458 K r)) → s ∈ M := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem g hg => exact Submodule.subset_span hg
    | zero => exact M.zero_mem
    | add a c _ _ ha hc => exact M.add_mem ha hc
    | smul c a _ ha => exact M.smul_mem (c : K) ha
  have gen : ∀ s, s ∈ (fun e => u • up K e) '' {v | ν b v ≤ 1} ∪ {(u / y) • up K p, (w, u * θ * y)} → s ∈ M :=
    fun s hs => key s (hG ▸ Submodule.subset_span hs)
  have hE : ∀ e ∈ {v | ν b v ≤ 1}, up K e ∈ M := by
    intro e he
    have h1 := gen _ (Set.mem_union_left _ (Set.mem_image_of_mem _ he))
    have h2 := M.smul_mem u⁻¹ h1
    rwa [smul_smul, inv_mul_cancel₀ hu0, one_smul] at h2
  obtain ⟨n, e, he, h_step_2341⟩ := hS.fld_761.1 b
  have h_step_26873 : Submodule.span Ω {v | ν b v ≤ 1} = ⊤ := by
    rw [eq_top_iff, ← he]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    have hi := h_step_2341 (Pi.single i 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hi
    show ν b (e i) ≤ 1
    rw [hi]
    refine Finset.sup_le fun j _ => ?_
    by_cases hj : j = i <;> simp [hj]
  exact eq_of_submodule_lem_44 _ hE h_step_26873 w (mul_ne_zero (mul_ne_zero hu0 h_step_54337) hy0)
    (gen _ (Set.mem_union_right _ (Set.mem_insert_of_mem _ rfl)))

end AuxNs1487

theorem aux_sym_9168 : auxDef_13336 := by
  intro k h_step_6175 aux_sym_8265 L Ω K _ _ _ _ _ t x hL hx A A' _hA r κ ν P G D aux_sym_9593 aux_sym_4950 hS
  exact ⟨AuxNs1487.submodule_lem k aux_sym_8265 hL hx hS, fun ε hε => AuxNs1487.aux_lem_4568 ε hε⟩
