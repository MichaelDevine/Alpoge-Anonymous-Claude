module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly42

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {hT : AuxStruct81} {s : AuxNs1294} {d : ℕ} {Ω : Type}

theorem AuxNs1083.aux_eq_lem_6636 (hs : s.AuxNs670) (V : AuxNs1083 hT s d Ω) {U aux_sym_7085 q aux_sym_4614 : V.AuxNs109}
    (hU : U * aux_sym_7085 = 1) (hq : q * aux_sym_4614 = 1) :
    ∃ b : AuxNs1848 s V.AuxNs109, b.U = U ∧ b.aux_sym_7085 = aux_sym_7085 ∧ b.q = q ∧ b.aux_sym_4614 = aux_sym_4614 ∧
      ∀ o, (V.C o).AuxNs1843 (V.f o) (b.ringHomDef_94 (V.aux_sym_42 o)) := by
  classical
  obtain ⟨x, y, aux_sym_10258, t, W, h_step_20283, h_step_3386, h_step_34942, hG, hπ, aux_sym_1515, aux_sym_9449, h_step_39649, h_step_16388, h_step_50749⟩ := V.aux_ne_zero_lem_112 hs
  let b₀ : AuxNs1848 s V.AuxNs109 := ⟨x, y, aux_sym_10258, U, aux_sym_7085, q, aux_sym_4614, 0, 0, 0, 0⟩
  choose Uc D hD hUc using V.poly_ne_zero_lem_31 b₀ hG hπ h_step_3386
  choose l hl using fun η => AuxNs2579.poly_exists_lem_10 (D η) (hD η)
  have key : ∀ η, b₀.aux_sym_4716 (s.auxDef_10157 η) ∣
      (Polynomial.C (Polynomial.C (b₀.aux_sym_91 η)) * b₀.aux_sym_6956 η * Uc η) *
        (derivative (b₀.aux_sym_4716 (s.auxDef_10157 η)) ^ s.σ.auxDef_1669 * Polynomial.C (derivative (b₀.auxDef_6200 η))) -
      Polynomial.C (Polynomial.C (b₀.aux_sym_91 η)) * b₀.aux_sym_6956 η * Polynomial.C ((D η).comp (b₀.aux_sym_4650 η)) :=
    fun η => by
      have := (hUc η).mul_left (Polynomial.C (Polynomial.C (b₀.aux_sym_91 η)) * b₀.aux_sym_6956 η)
      convert this using 1
      ring
  let b : AuxNs1848 s V.AuxNs109 := ⟨x, y, aux_sym_10258, U, aux_sym_7085, q, aux_sym_4614,
    fun η => Polynomial.C (Polynomial.C (b₀.aux_sym_91 η)) * b₀.aux_sym_6956 η * Uc η, D, l, fun η => (D η).natDegree⟩
  have h_step_35614 : b.AuxNs5487 := ⟨h_step_20283, h_step_3386, h_step_34942, hU, hq, hl, key⟩
  refine ⟨b, rfl, rfl, rfl, rfl, fun o => ⟨h_step_35614.map (V.aux_sym_42 o), fun c => ?_, ?_, ?_, fun c i => ?_,
    ⟨t o, aux_sym_9449 o, fun c c' j => ?_⟩⟩⟩
  · exact (AuxNs1848.aux_eq_lem_865 _ _ c).trans (hG c o)
  · exact (AuxNs4401.eq_of_ring_hom_lem_428 _ _).trans (hπ o)
  · exact funext fun i => aux_sym_1515 o i
  · have h := h_step_50749 o c (s.basis i) fun ⟨l, hl⟩ => hs.ne l i hl
    rw [s.aux_sym_702, h_step_39649] at h
    rw [AuxNs1848.aux_eq_lem_6479]
    exact h
  · have h := h_step_50749 o c (s.σ.s c' j) fun ⟨l, hl⟩ => hs.aux_sym_2695.ne c' j l hl
    rw [s.σ.aux_sym_8720, h_step_16388] at h
    rw [AuxNs1848.aux_eq_lem_6479]
    exact h

end aux_sym_5167.aux_sym_3096
