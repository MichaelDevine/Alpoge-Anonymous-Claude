module

public import Proofs.Measure.MeasurableMeasureZmod4
public import Proofs.WittVector.WittMvpolySubmodule10

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4229
open aux_sym_3844 AuxStruct26 MvPolynomial

section aux_sym_3532
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι : Type} (G : AuxNs3239 M ι)

theorem sum_eq_lem_493 (t : M.toAuxStruct26.subalgebraDef_25) : t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, mul_one, one_mul]

theorem aux_eq_zero_lem_1045 {t : M.toAuxStruct26.subalgebraDef_25} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [sum_eq_lem_493 G t]
  simp only [h, Finset.sum_const_zero]

theorem aux_ne_zero_lem_635 {a b : M.toAuxStruct26.subalgebraDef_25} {h' h : ι} (aux_sym_8036 : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h = ∑ k ∈ G.π.support, (G.π h' * a * G.π k) * (G.π k * b * G.π h) := by
    have : ∀ k, (G.π h' * a * G.π k) * (G.π k * b * G.π h) = G.π h' * a * (G.π k * G.π k) * (b * G.π h) :=
      fun k => by simp only [mul_assoc]
    simp only [this, G.idem, ← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
    simp only [mul_assoc]
  rw [e] at aux_sym_8036
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_8036
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem aux_eq_lem_6258 {t : M.toAuxStruct26.subalgebraDef_25} {S S' : Set ι} (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.aux_sym_297 S = G.aux_sym_297 S' * t := by
  classical
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e₁ : t * G.aux_sym_297 S = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h ∈ S then G.π h' * t * G.π h else 0 := by
    rw [← one_mul (t * _), ← h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [AuxNs3239.aux_sym_297, Finsupp.sum, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
  have e₂ : G.aux_sym_297 S' * t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h' ∈ S' then G.π h' * t * G.π h else 0 := by
    rw [← mul_one (_ * t), ← h1, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [AuxNs3239.aux_sym_297, Finsupp.sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [e₁, e₂]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases h0 : G.π h' * t * G.π h = 0
  · simp only [h0, ite_self]
  · simp only [hS h' h h0]
end aux_sym_3532

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : aux_sym_3844.{0} (aux_sym_7328 p)} {c : ℕ}
  (w : AuxNs218 M j c)

abbrev aux_sym_23 (l r : M.toAuxStruct26.subalgebraDef_25) : M.toAuxStruct26.subalgebraDef_25 →ₗ[aux_sym_7328 p] M.toAuxStruct26.subalgebraDef_25 :=
  LinearMap.mulRight (aux_sym_7328 p) r ∘ₗ LinearMap.mulLeft (aux_sym_7328 p) l

theorem aux_eq_lem_14884 (l r a : M.toAuxStruct26.subalgebraDef_25) : aux_sym_23 l r a = l * a * r := rfl

theorem aux_le_lem_5837 {ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)} {h h' : B → ℕ} (aux_sym_8036 : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  rw [w.inv_eq] at aux_sym_8036
  refine aux_sym_8036 (mem_of_submodule_linear_map_lem_5 (N := ⊥) (aux_sym_23 (w.G.π h') (w.G.π h)) (x := w.aux_sym_9011) (fun a => ?_) ε)
  by_contra ha
  have e := w.hom a h h' (Or.inr ha) β
  have := Nat.mul_lt_mul_of_pos_right (not_le.1 hlt) (pow_pos (Fact.out : p.Prime).pos (j β))
  omega

def aux_sym_139 (I : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) : aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ M.toAuxStruct26.subalgebraDef_25 :=
  ∑ a ∈ w.aux_sym_9011.support, ∑ b ∈ w.co.support, shift p a (monomial (b + I) (1 : aux_sym_7328 p)) (w.aux_sym_9011 a * w.co b)

theorem aux_eq_lem_12825 (I : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) (ξ ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) :
    aux_sym_2124 ξ (aux_sym_2124 ε (aux_sym_139 w I)) = aux_sym_192 (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [aux_sym_139, map_sum, aux_eq_lem_7700, aux_sym_2167, aux_sym_9450.val, Finsupp.sum, Finset.sum_mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : (monomial (b + I) 1 : aux_sym_9450.AuxStruct4 (aux_sym_7328 p) (auxDef_1572 j)) = monomial b 1 * monomial I 1 := by
    rw [monomial_mul_monomial, one_mul]
  rw [smul_mul_smul_comm, smul_smul, e, map_mul]
  congr 1
  ring

theorem aux_lem_4110 {I J I' : aux_sym_9450.aux_sym_87 (auxDef_1572 j)} {h h' : B → ℕ} (aux_sym_8036 : w.G.π h' * aux_sym_139 w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + aux_sym_9450.aux_sym_8248 p I β = h β * p ^ j β + aux_sym_9450.aux_sym_8248 p I' β + aux_sym_9450.aux_sym_8248 p J β := by
  simp only [aux_sym_139, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul] at aux_sym_8036
  obtain ⟨a, -, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_8036
  obtain ⟨b, -, aux_sym_8036⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_8036
  have e := congrFun (aux_lem_7484 fun h0 => aux_sym_8036 (by rw [h0, mul_zero, zero_mul])) β
  have hab : w.G.π h' * (w.aux_sym_9011 a * w.co b) * w.G.π h ≠ 0 := fun h0 => aux_sym_8036 (by
    rw [aux_lem_30880, mul_smul_comm, smul_mul_assoc, h0, smul_zero])
  obtain ⟨k, hk', hk⟩ := aux_ne_zero_lem_635 w.G hab
  have e₁ := w.hom a k h' (Or.inr hk') β
  have e₂ := w.hom b h k (Or.inl hk) β
  simp only [aux_eq_lem_7971, Pi.add_apply] at e
  omega

theorem aux_eq_zero_lem_1617 {I I' : aux_sym_9450.aux_sym_87 (auxDef_1572 j)} {β : B} (hI : aux_sym_9450.aux_sym_8248 p I β + c * p ^ j β < aux_sym_9450.aux_sym_8248 p I' β)
    (J : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) : aux_sym_139 w I J I' = 0 := by
  refine aux_eq_zero_lem_20 (p := p) (Finsupp.lapply (R := aux_sym_7328 p) I') (fun ε => ?_) J
  suffices hz : (w.U ε)⁻¹.1 * aux_sym_2124 ε (aux_sym_139 w I) I' = 0 from (Units.mul_right_eq_zero _).1 hz
  refine aux_eq_zero_lem_1045 w.G fun h' h => ?_
  rw [← mul_assoc]
  by_cases hc : h β + c < h' β
  ·
    refine aux_eq_zero_lem_20 (p := p) (aux_sym_23 (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h)) (fun ξ => ?_) I'
    have e := w.aux_sym_7843 ξ ε h h' β hc
    rw [aux_eq_lem_12825, map_smul]
    refine smul_eq_zero_of_right _ ?_
    simpa only [aux_eq_lem_14884, Units.val_mul, mul_assoc] using e
  ·
    refine mem_of_submodule_linear_map_lem_5 (N := ⊥) (aux_sym_23 (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h) ∘ₗ Finsupp.lapply I') (fun J => ?_) ε
    by_contra aux_sym_8036
    have hne' : w.G.π h' * ((w.U ε)⁻¹.1 * aux_sym_139 w I J I') * w.G.π h ≠ 0 := by rwa [← mul_assoc]
    obtain ⟨k, hk', hk⟩ := aux_ne_zero_lem_635 w.G hne'
    have e := aux_lem_4110 w hk β
    have hle := Nat.mul_le_mul_right (p ^ j β) ((aux_le_lem_5837 w hk' β).trans (not_lt.1 hc))
    rw [add_mul] at hle
    omega

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4229
