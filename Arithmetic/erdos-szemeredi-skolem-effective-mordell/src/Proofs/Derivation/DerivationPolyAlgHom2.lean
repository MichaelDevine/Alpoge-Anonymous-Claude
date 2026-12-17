module

public import Proofs.IntermediateField.IntermediateFieldDerivationPoly26

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
namespace DerivationPolyNs2

open Polynomial IntermediateFieldPolyNs22 PolyPowerSeriesNs2 IntermediateFieldDerivationNs61

section AuxNs1035

variable {L : Type} [Field L]

def AuxNs1035 (c : L[X]) (d N : ℕ) : Prop := c = 0 ∨ c.natDegree + d ≤ N

theorem aux_lem_3742 (d N : ℕ) : AuxNs1035 (0 : L[X]) d N := Or.inl rfl

theorem AuxNs1035.mono {c : L[X]} {d d' N N' : ℕ} (h : AuxNs1035 c d N) (hd : d' ≤ d) (hN : N ≤ N') : AuxNs1035 c d' N' :=
  h.imp id fun h => by omega

theorem AuxNs1035.add {a b : L[X]} {d N : ℕ} (ha : AuxNs1035 a d N) (hb : AuxNs1035 b d N) : AuxNs1035 (a + b) d N := by
  rcases ha with rfl | ha
  · simpa using hb
  rcases hb with rfl | hb
  · rw [add_zero]; exact Or.inr ha
  right
  have := (natDegree_add_le a b).trans (max_le (Nat.le_sub_of_add_le ha) (Nat.le_sub_of_add_le hb))
  omega

theorem AuxNs1035.aux_sym_191 {a : L[X]} {d N : ℕ} (ha : AuxNs1035 a d N) : AuxNs1035 (-a) d N := by
  rcases ha with rfl | ha
  · simp [aux_lem_3742]
  · exact Or.inr (by rwa [natDegree_neg])

theorem AuxNs1035.aux_sym_60 {a b : L[X]} {d N : ℕ} (ha : AuxNs1035 a d N) (hb : AuxNs1035 b d N) : AuxNs1035 (a - b) d N := by
  rw [sub_eq_add_neg]; exact ha.add hb.aux_sym_191

theorem AuxNs1035.aux_sym_39 {α : Type} (s : Finset α) (f : α → L[X]) {d N : ℕ} (h : ∀ i ∈ s, AuxNs1035 (f i) d N) :
    AuxNs1035 (∑ i ∈ s, f i) d N :=
  Finset.sum_induction _ (fun c => AuxNs1035 c d N) (fun _ _ => AuxNs1035.add) (aux_lem_3742 d N) h

theorem AuxNs1035.aux_lem_454 {c : L[X]} {d N : ℕ} (Q : L[X]) (h : AuxNs1035 c d N) : AuxNs1035 (Q * c) d (Q.natDegree + N) := by
  rcases h with rfl | h
  · simp [aux_lem_3742]
  · exact Or.inr (by have := natDegree_mul_le (p := Q) (q := c); omega)

theorem AuxNs1035.mul {a b : L[X]} {d₁ d₂ N₁ N₂ d : ℕ} (ha : AuxNs1035 a d₁ N₁) (hb : AuxNs1035 b d₂ N₂) (r : L[X])
    (hr : r = 0 ∨ r.natDegree + d ≤ d₁ + d₂) : AuxNs1035 (a * b * r) d (N₁ + N₂) := by
  rcases ha with rfl | ha
  · simp [aux_lem_3742]
  rcases hb with rfl | hb
  · simp [aux_lem_3742]
  rcases hr with rfl | hr
  · simp [aux_lem_3742]
  right
  have h1 := natDegree_mul_le (p := a * b) (q := r)
  have h2 := natDegree_mul_le (p := a) (q := b)
  omega

theorem AuxNs1035.of_poly_lem {c Q : L[X]} {d N : ℕ} (hQ : Q ≠ 0) (h : AuxNs1035 (Q * c) d (Q.natDegree + N)) :
    AuxNs1035 c d N := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact aux_lem_3742 d N
  rcases h with h | h
  · exact absurd h (mul_ne_zero hQ hc)
  · rw [natDegree_mul hQ hc] at h
    exact Or.inr (by omega)

end AuxNs1035

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : AuxNs143 k K} {ι : Type} [DecidableEq ι]
  {P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ ι)} (Y : AuxNs447 P)

theorem of_poly_lem_249 {a b : Fin (𝓑.m + 1) → P.L[X]} {N N' : ℕ} (ha : ∀ l, AuxNs1035 (a l) (𝓑.d l) N)
    (hb : ∀ l, AuxNs1035 (b l) (𝓑.d l) N') (c : Fin (𝓑.m + 1)) : AuxNs1035 (polySumDef_19 𝓑 a b c) (𝓑.d c) (N + N') := by
  refine AuxNs1035.aux_sym_39 _ _ fun l _ => AuxNs1035.aux_sym_39 _ _ fun l' _ => AuxNs1035.mul (ha l) (hb l') _ ?_
  by_cases h : 𝓑.table l l' c = 0
  · left; simp [h]
  · right
    rw [natDegree_map_eq_of_injective (algebraMap k P.L).injective]
    exact 𝓑.poly_fld_10 l l' c h

def polySubalgebraAevalDef : Subalgebra P.L Y.E where
  carrier := {f | ∃ Q : P.L[X], Q ≠ 0 ∧ ∃ c : Fin (𝓑.m + 1) → P.L[X],
    (∀ l, AuxNs1035 (c l) (𝓑.d l) Q.natDegree) ∧ aeval (Y.y 𝓑.t) Q * f = aux_sym_113 𝓑 Y.y c}
  mul_mem' := by
    rintro f g ⟨Q, hQ, c, hc, hf⟩ ⟨Q', hQ', c', hc', hg⟩
    refine ⟨Q * Q', mul_ne_zero hQ hQ', polySumDef_19 𝓑 c c', fun l => ?_, ?_⟩
    · rw [natDegree_mul hQ hQ']; exact of_poly_lem_249 hc hc' l
    · rw [← aux_eq_lem_5460, ← hf, ← hg, map_mul]; ring
  add_mem' := by
    rintro f g ⟨Q, hQ, c, hc, hf⟩ ⟨Q', hQ', c', hc', hg⟩
    refine ⟨Q * Q', mul_ne_zero hQ hQ', fun l => Q' * c l + Q * c' l, fun l => ?_, ?_⟩
    · rw [natDegree_mul hQ hQ']
      exact (((hc l).aux_lem_454 Q').add (((hc' l).aux_lem_454 Q).mono le_rfl (by omega))).mono le_rfl (by omega)
    · rw [show (fun l => Q' * c l + Q * c' l) = (fun l => Q' * c l) + (fun l => Q * c' l) from rfl, aux_sym_10549,
        aeval_eq_of_poly_alg_hom_lem_4, aeval_eq_of_poly_alg_hom_lem_4, ← hf, ← hg, map_mul]
      ring
  algebraMap_mem' c := ⟨1, one_ne_zero, fun l => if l = 0 then C c else 0, fun l => by
      by_cases h : l = 0
      · subst h; right; simp [𝓑.d_zero]
      · left; simp [h],
    by rw [alg_hom_eq_zero_lem_10, map_one, one_mul]⟩

theorem poly_aeval_iff_lem_5 {f : Y.E} : f ∈ polySubalgebraAevalDef Y ↔ ∃ Q : P.L[X], Q ≠ 0 ∧ ∃ c : Fin (𝓑.m + 1) → P.L[X],
    (∀ l, AuxNs1035 (c l) (𝓑.d l) Q.natDegree) ∧ aeval (Y.y 𝓑.t) Q * f = aux_sym_113 𝓑 Y.y c := Iff.rfl

theorem aux_mem_lem_1264 (j : 𝓑.AuxNs73 ⊕ ι) {f : Y.E} (hf : f ∈ polySubalgebraAevalDef Y) : Y.pd j f ∈ polySubalgebraAevalDef Y := by
  obtain ⟨Q, hQ, c, hc, hf⟩ := hf
  refine ⟨Q * Q, mul_ne_zero hQ hQ, fun l => Q * polyFinsetCoeffDef_2 (P.pd j) (c l) - polyFinsetCoeffDef_2 (P.pd j) Q * c l,
    fun l => ?_, ?_⟩
  · rw [natDegree_mul hQ hQ]
    refine AuxNs1035.aux_sym_60 (AuxNs1035.aux_lem_454 Q ?_) (((hc l).aux_lem_454 _).mono le_rfl ?_)
    · rcases hc l with h | h
      · left; rw [h]; ext n; simp [coeff_eq_of_poly_lem_48]
      · right; have := poly_le_lem_157 (P.pd j) (c l); omega
    · have := poly_le_lem_157 (P.pd j) Q; omega
  · have e := congrArg (Y.pd j) hf
    rw [Derivation.leibniz, eq_of_poly_lem_110, aeval_eq_of_poly_lem_57, smul_eq_mul, smul_eq_mul] at e
    rw [show (fun l => Q * polyFinsetCoeffDef_2 (P.pd j) (c l) - polyFinsetCoeffDef_2 (P.pd j) Q * c l) =
      (fun l => Q * polyFinsetCoeffDef_2 (P.pd j) (c l)) - (fun l => polyFinsetCoeffDef_2 (P.pd j) Q * c l) from rfl, aux_eq_lem_357,
      aeval_eq_of_poly_alg_hom_lem_4, aeval_eq_of_poly_alg_hom_lem_4, ← e, ← hf, map_mul]
    ring

end DerivationPolyNs2
end AuxNs3019.AuxNs6255
