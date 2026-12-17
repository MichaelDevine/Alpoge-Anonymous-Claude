module

public import Proofs.Polynomial.PolyFinsetCard5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
namespace PolyAlgHomNs2

open Polynomial IntermediateFieldPolyNs22 PolyPowerSeriesNs2 IntermediateFieldDerivationNs61 DerivationPolyNs2 PolyFinsetNs3 Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} (Y : AuxNs447 P)

theorem sum_of_finset_lem_10 {α : Type} (s : Finset α) (G : α → Fin (𝓑.m + 1) → P.L[X]) :
    aux_sym_113 𝓑 Y.y (fun l => ∑ p ∈ s, G p l) = ∑ p ∈ s, aux_sym_113 𝓑 Y.y (G p) := by
  simp only [aux_sym_113, map_sum, sum_mul]
  exact sum_comm

theorem aux_ne_zero_lem_266 (p : 𝓑.AuxNs73 ⊕ ι) : Y.aux_sym_350 p ≠ 0 := by
  rw [aeval_eq_lem_103]; exact aeval_ne_zero_lem_27 Y (X_sub_C_ne_zero _)

def aux_sym_2921 (p : 𝓑.AuxNs73 ⊕ ι) : P.L := P.x p 𝓑.t

def aux_sym_257 (r : 𝓑.AuxNs73 ⊕ ι →₀ P.L) (l : Fin (𝓑.m + 1)) (p : 𝓑.AuxNs73 ⊕ ι) : P.L := r p * P.x p (𝓑.dual l)

theorem aeval_sum_lem_6 (r : 𝓑.AuxNs73 ⊕ ι →₀ P.L) :
    aeval (Y.y 𝓑.t) (polyProdDef_3 r.support (aux_sym_2921 (P := P))) * (r.sum fun p c => c • Y.kernel p) =
      aux_sym_113 𝓑 Y.y (fun l => aux_sym_276 r.support (aux_sym_2921 (P := P)) (aux_sym_257 r l)) := by
  simp only [aux_sym_276, sum_of_finset_lem_10, Finsupp.sum, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have e1 : (fun l => C (aux_sym_257 r l p) * polyProdDef_7 r.support (aux_sym_2921 (P := P)) p) =
      fun l => polyProdDef_7 r.support (aux_sym_2921 (P := P)) p * (C (r p) * C (P.x p (𝓑.dual l))) := by
    funext l; rw [aux_sym_257, map_mul]; ring
  rw [e1, aeval_eq_of_poly_alg_hom_lem_4, alg_hom_eq_of_poly_lem_15, ← aux_eq_lem_2337 _ _ hp, map_mul, aux_lem_31475, aux_sym_2921, ← aeval_eq_lem_103]
  change _ = _ * (_ * auxDef_4668 Y p)
  rw [Algebra.smul_def]
  field_simp [aux_ne_zero_lem_266 Y p]

theorem sum_eq_lem_817 (r : 𝓑.AuxNs73 ⊕ ι →₀ P.L) (l : Fin (𝓑.m + 1)) (j : Fin (𝓑.d l - 1)) :
    (r.sum fun p c => c • aux_sym_317 P p) ⟨l, j⟩ = auxDef_249 r.support (aux_sym_2921 (P := P)) (aux_sym_257 r l) j := by
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, auxDef_249, aux_sym_257, aux_sym_2921, aux_sym_317, AuxNs143.s,
    map_mul, map_pow]
  exact sum_congr rfl fun p _ => by ring

theorem sum_iff_lem_12 (r : 𝓑.AuxNs73 ⊕ ι →₀ P.L) : (r.sum fun p c => c • aux_sym_317 P p) = 0 ↔
    ∀ l j, j + 1 < 𝓑.d l → auxDef_249 r.support (aux_sym_2921 (P := P)) (aux_sym_257 r l) j = 0 := by
  constructor
  · intro h l j hj
    have := congrFun h ⟨l, ⟨j, by omega⟩⟩
    rwa [sum_eq_lem_817] at this
  · intro h
    funext ⟨l, j⟩
    rw [sum_eq_lem_817]
    exact h l j (by have := j.2; omega)

theorem aux_ne_zero_lem_1190 (r : 𝓑.AuxNs73 ⊕ ι →₀ P.L) : polyProdDef_3 r.support (aux_sym_2921 (P := P)) ≠ 0 :=
  (poly_lem_55 _ _).ne_zero

theorem sum_iff_lem_5 (r : 𝓑.AuxNs73 ⊕ ι →₀ P.L) :
    (r.sum fun p c => c • Y.kernel p) ∈ polySubalgebraAevalDef Y ↔ (r.sum fun p c => c • aux_sym_317 P p) = 0 := by
  rw [sum_iff_lem_12]
  set aux_sym_4373 := polyProdDef_3 r.support (aux_sym_2921 (P := P))
  have aux_sym_8921 : aux_sym_4373.natDegree = r.support.card := poly_card_eq_lem_2 _ _
  constructor
  · rintro ⟨Q, hQ, c, hc, h_step_22712⟩ l j hj
    refine eq_zero_of_card_lem_4 _ _ _ _ ?_ j hj
    have e : aux_sym_113 𝓑 Y.y (fun l => aux_sym_4373 * c l) =
        aux_sym_113 𝓑 Y.y (fun l => Q * aux_sym_276 r.support (aux_sym_2921 (P := P)) (aux_sym_257 r l)) := by
      rw [aeval_eq_of_poly_alg_hom_lem_4, aeval_eq_of_poly_alg_hom_lem_4, ← aeval_sum_lem_6, ← h_step_22712]; ring
    have hl := congrFun (aux_lem_15891 Y e) l
    have hf := (hc l).aux_lem_454 aux_sym_4373
    rw [hl] at hf
    exact AuxNs1035.of_poly_lem hQ (hf.mono le_rfl (by omega))
  · intro h
    refine ⟨aux_sym_4373, aux_ne_zero_lem_1190 r, _, fun l => ?_, aeval_sum_lem_6 Y r⟩
    rw [aux_sym_8921]
    exact card_lem_122 _ _ _ _ (h l)

theorem alg_hom_eq_of_sum_lem (r : 𝓑.AuxNs73 ⊕ ι →₀ P.L) {h : Y.E} (hB : h ∈ auxDef_10237 Y)
    (hinf : (r.sum fun p c => c • Y.kernel p) + h ∈ polySubalgebraAevalDef Y) : ∃ c, algebraMap P.L Y.E c = h := by
  obtain ⟨b, rfl⟩ := hB
  obtain ⟨Q, hQ, c, hc, h_step_22712⟩ := hinf
  set aux_sym_4373 := polyProdDef_3 r.support (aux_sym_2921 (P := P))
  set F := fun l => aux_sym_276 r.support (aux_sym_2921 (P := P)) (aux_sym_257 r l)
  have aux_sym_8921 : aux_sym_4373.natDegree = r.support.card := poly_card_eq_lem_2 _ _
  have e : aux_sym_113 𝓑 Y.y (fun l => aux_sym_4373 * c l) = aux_sym_113 𝓑 Y.y (fun l => Q * (F l + aux_sym_4373 * b l)) := by
    have e2 : (fun l => Q * (F l + aux_sym_4373 * b l)) = (fun l => Q * F l) + fun l => Q * (aux_sym_4373 * b l) := by
      funext l; simp [mul_add]
    rw [e2, aux_sym_10549, aeval_eq_of_poly_alg_hom_lem_4, aeval_eq_of_poly_alg_hom_lem_4, aeval_eq_of_poly_alg_hom_lem_4, aeval_eq_of_poly_alg_hom_lem_4, ← aeval_sum_lem_6,
      ← h_step_22712, show polyProdDef_3 r.support (aux_sym_2921 (P := P)) = aux_sym_4373 from rfl]
    ring
  have h_step_34073 : ∀ l, AuxNs1035 (F l + aux_sym_4373 * b l) (𝓑.d l) r.support.card := by
    intro l
    have hl := congrFun (aux_lem_15891 Y e) l
    have hf := (hc l).aux_lem_454 aux_sym_4373
    rw [hl] at hf
    exact AuxNs1035.of_poly_lem hQ (hf.mono le_rfl (by omega))
  have hb : ∀ l, b l ≠ 0 → 𝓑.d l = 0 ∧ (b l).natDegree = 0 := by
    intro l hbl
    have hPb : (aux_sym_4373 * b l).natDegree = r.support.card + (b l).natDegree := by
      rw [natDegree_mul (aux_ne_zero_lem_1190 r) hbl, aux_sym_8921]
    have hsum : (F l + aux_sym_4373 * b l).natDegree = r.support.card + (b l).natDegree ∧ F l + aux_sym_4373 * b l ≠ 0 := by
      rcases aux_sym_1888 r.support (aux_sym_2921 (P := P)) (aux_sym_257 r l) with h0 | h0
      · change F l = 0 at h0
        rw [h0, zero_add]
        exact ⟨hPb, mul_ne_zero (aux_ne_zero_lem_1190 r) hbl⟩
      · have hlt : (F l).natDegree < (aux_sym_4373 * b l).natDegree := by rw [hPb]; change (F l).natDegree + 1 ≤ _ at h0; omega
        refine ⟨by rw [natDegree_add_eq_right_of_natDegree_lt hlt,    hPb], fun h1 => ?_⟩
        have := natDegree_add_eq_right_of_natDegree_lt hlt
        rw [h1, natDegree_zero, hPb] at this
        have hpos : 0 < (F l).natDegree + 1 := by omega
        omega
    rcases h_step_34073 l with h1 | h1
    · exact absurd h1 hsum.2
    · rw [hsum.1] at h1; omega
  have aux_sym_989 : ∀ l, l ≠ 0 → b l = 0 := fun l hl => by
    by_contra h'
    exact (𝓑.d_pos l hl).ne' (hb l h').1
  refine ⟨(b 0).coeff 0, (alg_hom_eq_zero_lem_10 𝓑 Y.y _).symm.trans ?_⟩
  congr 1
  funext l
  by_cases hl : l = 0
  · subst hl
    rw [if_pos rfl]
    rcases eq_or_ne (b 0) 0 with h0 | h0
    · rw [h0]; simp
    · exact (eq_C_of_natDegree_eq_zero (hb 0 h0).2).symm
  · rw [if_neg hl, aux_sym_989 l hl]

end PolyAlgHomNs2
end AuxNs3019.AuxNs6255
