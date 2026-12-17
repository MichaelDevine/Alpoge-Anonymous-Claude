import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291
open scoped NNReal Matrix

namespace AuxNs5155

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {s : ℕ}

def nnrealFinsetDef_11 (b : aux_sym_3292 L t) (w : Fin s → Ω) : ℝ≥0 := Finset.univ.sup fun a => b.1 (w a)

theorem aux_eq_lem_200 (a : Fin s → Ω) : (∑ i, a i • (Pi.single i 1 : Fin s → Ω)) = a := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

theorem aux_lem_7201 (b : aux_sym_3292 L t) :
    AuxNs3290 b.1 (nnrealFinsetDef_11 b) (fun i : Fin s => (Pi.single i 1 : Fin s → Ω)) := by
  intro a
  rw [aux_eq_lem_200]
  rfl

theorem submodule_eq_lem_47 : Submodule.span Ω (Set.range fun i : Fin s => (Pi.single i 1 : Fin s → Ω)) = ⊤ := by
  have h := (Pi.basisFun Ω (Fin s)).span_eq
  convert h using 3
  funext i
  exact (Pi.basisFun_apply Ω (Fin s) i).symm

theorem submodule_lem_23 : AuxNs1126 (nnrealFinsetDef_11 (L := L) (t := t) (s := s)) (⊤ : Submodule Ω (Fin s → Ω)) := by
  refine ⟨fun b => ⟨s, _, submodule_eq_lem_47, aux_lem_7201 b⟩, AuxNs345.aux_decl_417, s, _, submodule_eq_lem_47, ?_,
    ⟨1, one_ne_zero, fun b _ => aux_lem_7201 b⟩⟩
  intro γ b b' hm a
  rw [aux_eq_lem_200, aux_eq_lem_200]
  exact Finset.sup_congr rfl fun j _ => hm (a j)

theorem aux_le_lem_6876 (aux_sym_6281 : GaloisFinrankAlgHomStruct L t) {v : Fin s → Ω} (h0 : v ≠ 0) (hs : AuxNs46 fun b : aux_sym_3292 L t => aux_sym_6360 (nnrealFinsetDef_11 b v)) : aux_sym_6081 (nnrealFinsetDef_11 (L := L) (t := t)) v ≤ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, v a ≠ 0 := by simpa using Function.ne_iff.1 h0
  obtain ⟨hsa, aux_sym_10627⟩ := aux_sym_6281.product (v a) ha
  have hle : (fun b : aux_sym_3292 L t => aux_sym_6360 (nnrealFinsetDef_11 b v)) ≤ fun b => aux_sym_6360 (b.1 (v a)) := fun b =>
    aux_sym_6850 (zero_lt_iff.2 ((map_ne_zero b.1).2 ha))
      (Finset.le_sup (f := fun a => b.1 (v a)) (Finset.mem_univ a))
  have := aux_sym_6281.fld_1035.mono aux_sym_6281.both hs hsa hle
  unfold aux_sym_6081
  linarith

theorem aux_le_lem_8812 (k : AuxStruct41) (hB : AuxNs311 L t) {U : Submodule Ω (Fin s → Ω)} :
    aux_sym_2348 (nnrealFinsetDef_11 (L := L) (t := t)) U ≤ 0 := by
  have aux_sym_6281 := k.aux_sym_5298 hB
  have dl := k.fld_761.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)
  have hU : AuxNs1126 nnrealFinsetDef_11 U := dl.sub _ ⊤ U submodule_lem_23 le_top
  by_cases hb : U = ⊥
  · subst hb
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω (Fin s → Ω)))) := by
      rw [finrank_bot]
      infer_instance
    have h1 : ∀ b : aux_sym_3292 L t, aux_sym_6360 (aux_sym_10069 Ω (nnrealFinsetDef_11 b) (aux_sym_363 (⊥ : Submodule Ω (Fin s → Ω)))) = 0 := fun b => by
      simp [aux_sym_10069, aux_sym_1385]
    unfold aux_sym_2348
    simp only [h1]
    exact (aux_sym_6281.fld_1035.aux_sym_256).le
  have : FiniteDimensional Ω U := inferInstance
  have hn : (0 : ℝ) < finrank Ω U := by
    have := (Submodule.finrank_eq_zero (S := U)).not.2 hb
    positivity
  have key : ∀ ε : ℝ, 0 < ε → aux_sym_2348 (nnrealFinsetDef_11 (L := L) (t := t)) U / finrank Ω U - ε ≤ 0 := fun ε hε => by
    obtain ⟨v, aux_sym_6589, h0, hle⟩ := dl.small _ U ε hU hb hε
    exact hle.trans (aux_le_lem_6876 aux_sym_6281 h0 (dl.line _ U v hU aux_sym_6589 h0).1)
  have hq : aux_sym_2348 (nnrealFinsetDef_11 (L := L) (t := t)) U / finrank Ω U ≤ 0 := by
    by_contra h
    push Not at h
    have := key _ (half_pos h)
    linarith
  have := (div_le_iff₀ hn).1 hq
  linarith

end AuxNs5155

open AuxNs5155 in
theorem aux_sym_9651 : auxDef_9997 := by
  intro k h_step_10607 L Ω _ _ _ t hB r ν hν s Ξ U hU
  have aux_sym_6281 := k.aux_sym_5298 hB
  have dl := k.fld_761.degree L Ω t hB (Fin r → Ω) (Fin s → Ω) (Fin s → Ω)
  obtain ⟨h_step_9237, h_step_55321, -⟩ := h_step_10607 L Ω t hB r ν hν s Ξ
  set f := Ξ.mulVecLin with hf
  set h_step_47281 : aux_sym_3292 L t → (Fin r → Ω) → ℝ≥0 := fun b => ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)
    with h_step_53131
  set U' := U.comap f with h_step_35834
  have h_step_27764 : U'.map f = U := Submodule.map_comap_eq_of_le (by simpa [Submodule.map_top] using hU)
  have h_step_13427 : AuxNs1126 ν U' := dl.sub _ ⊤ U' hν le_top
  have h_step_41650 : AuxNs1126 h_step_47281 U' := dl.sub _ ⊤ U' h_step_9237 le_top
  have h1 : aux_sym_2348 (fun b => aux_decl_310 (ν b) f ⊤) U = aux_sym_2348 (fun b => aux_decl_310 (ν b) f U') U := by
    refine eq_of_submodule_nnreal_lem_2 fun b y hy => ?_
    unfold aux_decl_310
    congr 1
    ext x
    constructor
    · rintro ⟨v, -, aux_sym_6589, rfl⟩
      exact ⟨v, show f v ∈ U from aux_sym_6589 ▸ hy, aux_sym_6589, rfl⟩
    · rintro ⟨v, -, aux_sym_6589, rfl⟩
      exact ⟨v, trivial, aux_sym_6589, rfl⟩
  have h2 := (dl.aux_sym_8109 ν f U' h_step_13427).2
  rw [h_step_27764] at h2
  have h3 := dl.map_le h_step_47281 nnrealFinsetDef_11 f U' (fun _ => 1) h_step_41650 (h_step_27764 ▸ (k.fld_761.degree L Ω t hB (Fin s → Ω) (Fin s → Ω) (Fin s → Ω)).sub _ ⊤ U submodule_lem_23 le_top)
    (fun _ => one_pos) (by simp only [aux_sym_1385]; exact aux_lem_23833)
    (fun b v _ => by
      rw [one_mul]
      exact le_sup_right (a := ν b v))
  have hm1 : aux_sym_181 (fun _ : aux_sym_3292 L t => aux_sym_6360 1) = 0 := by
    simp only [aux_sym_1385]
    exact aux_sym_6281.fld_1035.aux_sym_256
  rw [hm1, mul_zero, add_zero, h_step_27764] at h3
  have h4 := aux_le_lem_8812 (L := L) (t := t) k hB (U := U)
  have h5 : aux_sym_2348 h_step_47281 (U' ⊓ LinearMap.ker f) = aux_sym_2348 ν (U' ⊓ LinearMap.ker f) := by
    refine eq_of_submodule_nnreal_lem_2 fun b v aux_sym_6589 => ?_
    have aux_sym_10642 : Ξ *ᵥ v = 0 := by simpa [hf] using aux_sym_6589.2
    simp [h_step_53131, aux_sym_10642]
  obtain ⟨aux_sym_4289, hde⟩ := dl.drop_eq ν h_step_47281 U' h_step_13427 h_step_41650
  have aux_sym_10106 : (fun b => drop (ν b) (h_step_47281 b) U') ≤ aux_sym_7170 ν Ξ := fun b => by
    have := (k.fld_761.norm Ω (Fin r → Ω) (Fin s → Ω) b.1).nnreal_fld (h_step_47281 b) (ν b) ⊤ U' 1
      (h_step_9237.1 b) (hν.1 b) le_top one_pos fun v _ => by
        rw [one_mul]
        exact le_sup_left
    rw [aux_sym_1385, mul_zero, sub_zero] at this
    show drop (ν b) (h_step_47281 b) U' ≤ drop (ν b) (h_step_47281 b) ⊤
    unfold drop at this ⊢
    linarith
  have h7 := aux_sym_6281.fld_1035.mono aux_sym_6281.both aux_sym_4289 h_step_55321 aux_sym_10106
  rw [h1, h2]
  linarith


end aux_sym_5167.AuxNs6225.AuxNs18
