module

public import Proofs.Measure.MeasurableMeasureZmod4
public import Proofs.WittVector.WittMvpolySubmodule122

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4229
open aux_sym_3844 AuxStruct26 MvPolynomial

section aux_sym_3532
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι : Type} (G : AuxNs3239 M ι)

theorem sum_eq_lem_493 (t : M.toAuxStruct26.subalgebraDef_25) :
    t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, one_mul, mul_one]

theorem aux_eq_zero_lem_1045 {t : M.toAuxStruct26.subalgebraDef_25} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [sum_eq_lem_493 G t]
  simp [h]

theorem aux_ne_zero_lem_635 {a b : M.toAuxStruct26.subalgebraDef_25} {h' h : ι} (aux_sym_8036 : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h =
      ∑ k ∈ G.π.support, G.π h' * a * G.π k * (G.π k * b * G.π h) := by
    conv_lhs => rw [← mul_one a, ← h1]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    conv_lhs => rw [← G.idem k]
    simp only [mul_assoc]
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e ▸ aux_sym_8036)
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem aux_eq_lem_6258 {t : M.toAuxStruct26.subalgebraDef_25} {S S' : Set ι}
    (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.aux_sym_297 S = G.aux_sym_297 S' * t := by
  classical
  have key : ∀ (s : Set ι) i, G.aux_sym_297 (s ∩ {i}) = if i ∈ s then G.π i else 0 := by
    intro s i
    split_ifs with hi
    · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hi), G.aux_eq_lem_14439]
    · rw [Set.inter_singleton_eq_empty.2 hi]
      simp [AuxNs3239.aux_sym_297, Finsupp.sum]
  refine sub_eq_zero.1 (aux_eq_zero_lem_1045 G fun i' i => ?_)
  have e1 : G.aux_sym_297 S * G.π i = if i ∈ S then G.π i else 0 := by
    rw [← G.aux_eq_lem_14439 i, G.aux_eq_lem_1168, key, G.aux_eq_lem_14439]
  have e2 : G.π i' * G.aux_sym_297 S' = if i' ∈ S' then G.π i' else 0 := by
    rw [← G.aux_eq_lem_14439 i', G.aux_eq_lem_1168, Set.inter_comm, key, G.aux_eq_lem_14439]
  have e : G.π i' * (t * G.aux_sym_297 S - G.aux_sym_297 S' * t) * G.π i =
      G.π i' * t * (G.aux_sym_297 S * G.π i) - G.π i' * G.aux_sym_297 S' * t * G.π i := by
    simp only [mul_sub, sub_mul, mul_assoc]
  have := hS i' i
  rw [e, e1, e2]
  split_ifs <;> simp_all
end aux_sym_3532

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : aux_sym_3844.{0} (aux_sym_7328 p)} {c : ℕ}
  (w : AuxNs218 M j c)

abbrev aux_sym_23 (l r : M.toAuxStruct26.subalgebraDef_25) : M.toAuxStruct26.subalgebraDef_25 →ₗ[aux_sym_7328 p] M.toAuxStruct26.subalgebraDef_25 :=
  LinearMap.mulRight (aux_sym_7328 p) r ∘ₗ LinearMap.mulLeft (aux_sym_7328 p) l

theorem aux_eq_lem_14884 (l r a : M.toAuxStruct26.subalgebraDef_25) : aux_sym_23 l r a = l * a * r := rfl

theorem aux_le_lem_5837 {ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)} {h h' : B → ℕ}
    (aux_sym_8036 : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  refine aux_sym_8036 ?_
  rw [show (w.U ε)⁻¹.1 = aux_sym_2124 ε w.aux_sym_9011 from w.inv_eq ε, ← aux_eq_lem_14884, ← Submodule.mem_bot (aux_sym_7328 p)]
  refine mem_of_submodule_linear_map_lem_5 _ (fun I => ?_) ε
  rw [Submodule.mem_bot, aux_eq_lem_14884]
  by_contra hI
  have := w.hom I h h' (Or.inr hI) β
  have hp : 0 < p ^ j β := pow_pos (Fact.out : p.Prime).pos _
  nlinarith [not_le.1 hlt]

def aux_sym_139 (I : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) :
    aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ aux_sym_9450.aux_sym_87 (auxDef_1572 j) →₀ M.toAuxStruct26.subalgebraDef_25 :=
  ∑ a ∈ w.aux_sym_9011.support, ∑ b ∈ w.co.support,
    shift p a (monomial (b + I) (1 : aux_sym_7328 p)) (w.aux_sym_9011 a * w.co b)

theorem aux_eq_lem_12825 (I : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) (ξ ε : aux_sym_9450.aux_sym_3628 p B (aux_sym_7328 p)) :
    aux_sym_2124 ξ (aux_sym_2124 ε (aux_sym_139 w I)) = aux_sym_192 (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [aux_sym_139, map_sum, aux_eq_lem_7700, aux_sym_192, aux_sym_2167, aux_sym_9450.val, Finsupp.sum, Finset.sum_mul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_smul_comm, smul_smul,
    show monomial (b + I) (1 : aux_sym_7328 p) = monomial b 1 * monomial I 1 by rw [monomial_mul, one_mul],
    map_mul]
  ring_nf

theorem aux_lem_4110 {I J I' : aux_sym_9450.aux_sym_87 (auxDef_1572 j)} {h h' : B → ℕ}
    (aux_sym_8036 : w.G.π h' * aux_sym_139 w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + aux_sym_9450.aux_sym_8248 p I β =
      h β * p ^ j β + aux_sym_9450.aux_sym_8248 p I' β + aux_sym_9450.aux_sym_8248 p J β := by
  simp only [aux_sym_139, Finsupp.finset_sum_apply, Finset.mul_sum, Finset.sum_mul] at aux_sym_8036
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero aux_sym_8036
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hs : shift p a (monomial (b + I) (1 : aux_sym_7328 p)) (w.aux_sym_9011 a * w.co b) J I' ≠ 0 := fun h0 => by
    rw [h0, mul_zero, zero_mul] at hb
    exact hb rfl
  have e := congrFun (aux_lem_7484 hs) β
  rw [aux_eq_lem_7971] at e
  simp only [Pi.add_apply] at e
  rw [aux_lem_30880, mul_smul_comm, smul_mul_assoc] at hb
  obtain ⟨k, h1, h2⟩ := aux_ne_zero_lem_635 w.G (right_ne_zero_of_smul hb)
  have := w.hom a k h' (Or.inr h1) β
  have := w.hom b h k (Or.inl h2) β
  linarith

theorem aux_eq_zero_lem_1617 {I I' : aux_sym_9450.aux_sym_87 (auxDef_1572 j)} {β : B}
    (hI : aux_sym_9450.aux_sym_8248 p I β + c * p ^ j β < aux_sym_9450.aux_sym_8248 p I' β)
    (J : aux_sym_9450.aux_sym_87 (auxDef_1572 j)) : aux_sym_139 w I J I' = 0 := by
  have key : ∀ ε, (aux_sym_2124 ε (aux_sym_139 w I)) I' = 0 := fun ε => by
    refine (Units.mul_right_eq_zero (w.U ε)⁻¹).1 (aux_eq_zero_lem_1045 w.G fun h' h => ?_)
    by_cases hc : h β + c < h' β
    · refine aux_eq_zero_lem_20 (p := p)
        (aux_sym_23 (w.G.π h') (w.G.π h) ∘ₗ .mulLeft (aux_sym_7328 p) (w.U ε)⁻¹.1) (fun ξ => ?_) I'
      show w.G.π h' * (_ * aux_sym_2124 ξ _) * w.G.π h = 0
      rw [aux_eq_lem_12825, mul_smul_comm, mul_smul_comm, smul_mul_assoc, ← Units.val_mul, ← mul_assoc,
        w.aux_sym_7843 ξ ε h h' β hc, smul_zero]
    · refine (Submodule.mem_bot _).1 (mem_of_submodule_linear_map_lem_5 (aux_sym_23 (w.G.π h') (w.G.π h) ∘ₗ
        .mulLeft (aux_sym_7328 p) (w.U ε)⁻¹.1 ∘ₗ Finsupp.lapply I') (fun J' => ?_) ε)
      refine (Submodule.mem_bot _).2 (by_contra fun aux_sym_8036 => ?_)
      obtain ⟨k, h1, h2⟩ := aux_ne_zero_lem_635 w.G aux_sym_8036
      have e1 := Nat.mul_le_mul_right (p ^ j β) (aux_le_lem_5837 w h1 β)
      have e2 := Nat.mul_le_mul_right (p ^ j β) (not_lt.1 hc)
      have := aux_lem_4110 w h2 β
      rw [add_mul] at e2
      linarith
  exact aux_eq_zero_lem_20 (p := p) (Finsupp.lapply (R := aux_sym_7328 p) I') key J

end aux_sym_4249.AuxNs4096.AuxNs5507.AuxNs4229
