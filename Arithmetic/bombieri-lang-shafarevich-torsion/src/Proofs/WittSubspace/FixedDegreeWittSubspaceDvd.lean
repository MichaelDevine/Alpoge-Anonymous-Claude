import Proofs.WittSubspace.FixedDegreeSubmoduleStruct22

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.V.CombinatoricsGraphNs30 (wittSubmoduleWittDef_2 ArtinGaloisNs544)

namespace WittSubspaceNs978

lemma witt_subspace_dvd_lem_38 {p : ℕ} {a : ℤ} (ha : a ≠ 0) (hlt : a.natAbs < p) : ¬ (p : ℤ) ∣ a := by
  intro h
  have h' : p ∣ a.natAbs := Int.natCast_dvd.mp h
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) h'
  omega

lemma sum_eq_zero_of_prime_lem_8 (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] (κ : WittSubspaceNs8 ι) (D W : ℕ) (P₀ : Prop)
    (hL : κ.IsLinearRecurrenceEqZeroPred W) (hp : W < p) (h₀ : κ.kind ≠ 1 → P₀) :
    ∃ N δ : ℕ, N + δ = κ.artin_galois_exists_lem_16 D W ∧ WittSubspaceNs18 p D W κ.e (if κ.kind = 2 then 1 else 0) N ∧
      (δ = 1 ∧ (if κ.kind = 2 then 1 else 0) = 0 ∨ δ = 0 ∧ P₀) ∧
      N ≤ D + W + 2 * ∑ l, (κ.e l).natAbs := by
  obtain ⟨hW, he, hi⟩ := hL
  have hk : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  rcases hk κ.kind with h | h | h
  · refine ⟨0, 0, ?_, Or.inl ⟨he h, by simp [h], rfl⟩, Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [WittSubspaceNs8.artin_galois_exists_lem_16, h]
  · refine ⟨D + 2 * ∑ l, (κ.e l).natAbs, 1, ?_, Or.inr (Or.inl ⟨⟨κ.i₀, ?_⟩, by simp [h], rfl⟩),
      Or.inl ⟨rfl, by simp [h]⟩, by omega⟩
    · simp [WittSubspaceNs8.artin_galois_exists_lem_16, h]
    · exact witt_subspace_dvd_lem_38 (hi h) (lt_of_le_of_lt (hW κ.i₀) hp)
  · refine ⟨W + ∑ l, (κ.e l).natAbs, 0, ?_, Or.inr (Or.inr ⟨by simp [h], rfl⟩),
      Or.inr ⟨rfl, h₀ (by rw [h]; decide)⟩, by omega⟩
    simp [WittSubspaceNs8.artin_galois_exists_lem_16, h]

end WittSubspaceNs978

open WittSubspaceNs978 in
theorem witt_subspace_eq_lem_722 : WittSubspaceNs978 := by
  intro hL hW hM hD p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔅 j f I hC hΓ hk h_le_hyp_4390 hI
  obtain ⟨hxu, -, core_arithmetic_lt_lem_364⟩ := hC.convex_measure_eq_zero_lem_160.2 f
  obtain ⟨hy0, -, -, -⟩ := core_arithmetic_lt_lem_364 j
  have hsize := hC.size
  have h_step_hyp_27566 := hC.degree_lt
  have h_eq_hyp_6774 := hC.matrix_linear_le_lem_2140.2.2.2.1 f
  obtain ⟨N, δ, h_le_hyp_2556, h_step_hyp_50916, hδ, hN⟩ := sum_eq_zero_of_prime_lem_8 p (P.shape f) D W _ h_eq_hyp_6774 (by have := hC.val_fld_1034; omega) hy0
  have hsum : ∑ l, ((P.shape f).e l).natAbs ≤ (s + r) * W := by
    calc ∑ l, ((P.shape f).e l).natAbs ≤ ∑ _l : Fin s ⊕ Fin r, W := Finset.sum_le_sum fun l _ => h_eq_hyp_6774.1 l
      _ = (s + r) * W := by simp
  have h_step_hyp_54628 : (s + r) * W ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_le_hyp_7018 : (s + r) * (D + 1) ≤ g * g := Nat.mul_le_mul (by omega) (by omega)
  have h_step_hyp_36490 : (g + 1) ^ 3 = g * (g * g) + 3 * (g * g) + 3 * g + 1 := by ring
  have hgg : 2 * g ≤ g * (g * g) + 3 := by
    rcases Nat.lt_or_ge g 2 with h | h
    · interval_cases g <;> simp
    · nlinarith [Nat.mul_le_mul h h]
  rw [h_step_hyp_36490] at hk
  have hQ : Q ∈ IsSubmoduleAbsLePred p _ K 1 k := by
    refine hD p m K _ Q k fun b hb => ?_
    calc ∑ l, absDef_436 p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
          Finset.sum_le_sum fun l _ => hC.prime_eq_lem_28.2.1 b hb l
      _ = (s + r) * (D + 1) * p ^ m := by simp [mul_assoc]
      _ ≤ k * p ^ m := Nat.mul_le_mul_right _ (by omega)
  have h_mem_hyp_3206 := hM p m K _ Q D _ k (P.shape f).e _ N (by omega) (hC.prime_eq_lem_28.2.2.2 _ _ N h_step_hyp_50916)
  have hu := (hC.units.2.1 (P.shape f).real).1
  have hinv : z.u (P.shape f).real * Ring.inverse (z.u (P.shape f).real) = 1 := by
    obtain ⟨a', ha', -⟩ := hu.2
    exact Ring.mul_inverse_cancel _ (IsUnit.of_mul_eq_one _ ha')
  have h_step_hyp_260 : ∀ l a, z.u (P.shape f).real * P.artin_galois_eq_lem_7100 z j f l a = z.x l *
      (z.u (P.shape f).real * z.y j f (some l, a) + ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) := by
    intro l a
    simp only [WittSubspaceNs422.artin_galois_eq_lem_7100]
    linear_combination (z.x l * ((P.shape f).e l : WittVector p S) * z.y j f (none, a)) * hinv
  have h_le_hyp_860 := hW p m Γ θ' D k g _ N δ K S (Fin s ⊕ Fin r) (Fin (s + r)) η Q (P.shape f).e z.x (z.u' f) (z.t f)
    (z.u (P.shape f).real) (z.y j f) (P.artin_galois_eq_lem_7100 z j f) w 𝔅 I hΓ (by simp only [Fintype.card_sum, Fintype.card_fin]; split_ifs <;> omega) hQ h_mem_hyp_3206 hδ
    (fun l => (hxu l).2) (fun l => (hxu l).1) h_step_hyp_260 hu (fun l => hC.units.1 l)
    (fun i => hC.elements.2.2 (some j) f (Sum.inl (Sum.inr i))) h_le_hyp_4390 hI
  rw [h_le_hyp_2556] at h_le_hyp_860
  refine SetLike.le_def.mp (sup_le_sup_right (mul_le_mul_right ?_ _) _) h_le_hyp_860
  have hsub := (hL p K (m + 1) _ S (P.wittSubspaceDef_20 z (some j) f)).2.2.2.2.2.2.2 _
    (Sum.elim (Sum.elim (fun o : Option (Fin s ⊕ Fin r) => o.elim (z.u (P.shape f).real) (z.u' f)) (z.t f))
      (z.y j f)) 1 ((k + 2) ^ 10 : ℕ) fun l => by
        rw [Nat.cast_one]; exact (hL p K (m + 1) _ S (P.wittSubspaceDef_20 z (some j) f)).2.2.2.1 (Sum.inl l)
  simpa using hsub

end Arithmetic2.FixedDegree
