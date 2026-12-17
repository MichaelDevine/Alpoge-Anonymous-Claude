import Proofs.Polynomial.PolyMatrixDetLe6
import Proofs.Matrix.MatrixDetLinearMapLe11
import Proofs.Matrix.MatrixRingHomComplex5
import Proofs.Matrix.MatrixComplexTendsto4

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_5562
open aux_sym_6671.aux_sym_122 (aux_eq_lem_11509)
variable {D : AuxStruct54}

theorem aux_sym_10256 : F.aux_sym_3740 := aux_lem_15211 aux_lem_25823 aux_lem_31058 aux_lem_6194 aux_lem_11768
theorem aux_lem_31283 {V : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ} {t t' : aux_sym_3583 D.n ℤ} (pr : ∀ x ∈ D.X, ‖x‖ ≤ -aux_decl_12 D (aux_sym_8218 (aux_sym_7755 t')) x) (h : D.aux_sym_5787 V y)
    (m : aux_sym_7755 t ∈ V) (o : ∀ x ∈ V, (aux_sym_7755 t' - aux_sym_7755 t) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0) : ∃ x ∈ D.aux_sym_179 V y, AuxNs2409 D V t x := by
  obtain ⟨⟨N, d⟩, e, -⟩ := aux_sym_10256 D V y h
  obtain ⟨v, pj⟩ := (e N).1 d
  obtain ⟨x, hx, -, p⟩ := aux_sym_8566.aux_decl_162 D t' V y N v pr h pj
  have k : (N : ℚ) • aux_sym_7755 t = aux_sym_7755 (v *ᵥ t') := sub_eq_zero.1 (aux_sym_122.aux_sym_5360 h (sub_mem (V.smul_mem _ m) (pj.2 t').1) fun a ha => by
    have a1 := (pj.2 t').2 a ha
    have a2 := o a ha
    rw [sub_dotProduct, sub_eq_zero] at a2
    rwa [sub_dotProduct, smul_dotProduct, a2, ← smul_dotProduct, ← sub_dotProduct] at a1)
  exact ⟨x, hx, m, fun a ha z => p a ha (by rw [← k, mulVec_smul, z, smul_zero])⟩

open Polynomial in
theorem aux_sym_3763 (t₀ : aux_sym_3583 D.n ℤ) : ∃ c : ℕ, ∀ V y (B : ℕ), D.aux_sym_5787 V y → AuxNs4273 V B → ∃ (l : ℤ) (w : aux_sym_3583 D.n ℤ), 0 < l ∧ aux_sym_7755 w ∈ V ∧
    (∀ x ∈ V, ((l : ℚ) • aux_sym_7755 t₀ - aux_sym_7755 w) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0) ∧ ∀ i, |w i| ≤ ((B + 2) ^ c : ℕ) := by
  obtain ⟨a, ha⟩ := aux_decl_255 (D.n + 1)
  obtain ⟨b, hb⟩ := aux_sym_23 D.n
  obtain ⟨K, hK⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => max (aux_sym_9261 D.L ℤ p.1 p.2).natAbs (t₀ p.1).natAbs
  have K1 : ∀ i j, |aux_sym_9261 D.L ℤ i j| ≤ K := fun i j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_left (hK (i, j))))
  have K2 : ∀ i, |t₀ i| ≤ K := fun i => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (le_of_max_le_right (hK (i, i))))
  obtain ⟨c, H⟩ := aux_decl_11 (((X + 2) ^ b + C D.n * (C K * X) + C D.n * (C K * (C D.n * (C K * X))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H
  refine ⟨c, fun V y B h sp => ?_⟩
  obtain ⟨S, s1, s2⟩ := hb V B sp
  obtain ⟨W, m⟩ : ∃ W : aux_sym_5898 (D.n + 1), ∀ p, p ∈ W ↔ p ∘ Fin.succ ∈ V ∧
      ∀ x ∈ V, (p 0 • aux_sym_7755 t₀ - p ∘ Fin.succ) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ x = 0 :=
    ⟨V.comap (LinearMap.funLeft ℚ ℚ Fin.succ) ⊓ ⨅ x ∈ V, (aux_decl_262 (aux_sym_9261 D.L ℚ *ᵥ x)).comap
      ((LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ).smulRight (aux_sym_7755 t₀) - LinearMap.funLeft ℚ ℚ Fin.succ), fun p => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]
        exact and_congr Iff.rfl (forall₂_congr fun x _ => Eq.congr_left (dotProduct_comm (aux_sym_9261 D.L ℚ *ᵥ x) (p 0 • aux_sym_7755 t₀ - p ∘ Fin.succ)))⟩
  have e0 : ∀ (p : aux_sym_3583 (D.n + 1) ℚ) (r : ℤ) (s : aux_sym_3583 D.n ℤ), p ⬝ᵥ aux_sym_7755 (Fin.cons r s) = p 0 * r + (p ∘ Fin.succ) ⬝ᵥ aux_sym_7755 s :=
    fun p r s => Fin.sum_univ_succ _
  have aux_sym_6568 : ∀ {n} (u : aux_sym_3583 n ℤ), aux_sym_7755 (-u) = -aux_sym_7755 u := fun u => funext fun _ => Int.cast_neg _
  have e2 : ∀ (p : aux_sym_3583 (D.n + 1) ℚ) (s : aux_sym_3583 D.n ℤ), p ⬝ᵥ aux_sym_7755 (Fin.cons (t₀ ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ s) (-(aux_sym_9261 D.L ℤ *ᵥ s))) =
      (p 0 • aux_sym_7755 t₀ - p ∘ Fin.succ) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ aux_sym_7755 s := fun p s => by
    have aux_sym_8706 : aux_sym_9261 D.L ℚ *ᵥ aux_sym_7755 s = aux_sym_7755 (aux_sym_9261 D.L ℤ *ᵥ s) := (aux_eq_lem_11509 _ _).symm
    have aux_sym_5284 : ∀ u : aux_sym_3583 D.n ℤ, ((t₀ ⬝ᵥ u : ℤ) : ℚ) = aux_sym_7755 t₀ ⬝ᵥ aux_sym_7755 u := fun u => by simp [dotProduct, aux_sym_7755]
    rw [e0, aux_sym_8706, aux_sym_5284, aux_sym_6568, dotProduct_neg, sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_add_neg]
  have aux_sym_2220 := mono (ha W ((B + 2) ^ b + D.n * (K * B) + D.n * (K * (D.n * (K * B)))) ⟨(fun s => Fin.cons 0 s) '' S ∪
    (fun s => Fin.cons (t₀ ⬝ᵥ aux_sym_9261 D.L ℤ *ᵥ s) (-(aux_sym_9261 D.L ℤ *ᵥ s))) '' {a | aux_sym_7755 a ∈ V ∧ ∀ i, |a i| ≤ B}, ?_, fun p => ?_⟩) (H B)
  rotate_left
  · rintro _ (⟨s, q, rfl⟩ | ⟨s, q, rfl⟩)
    · exact Fin.cases (abs_zero.trans_le (Int.natCast_nonneg _)) fun i => (s1 s q i).trans (Int.ofNat_le.2 (by omega))
    · have k : ∀ i, |(aux_sym_9261 D.L ℤ *ᵥ s) i| ≤ (D.n * (K * B) : ℕ) := fun i => aux_sym_2926 (K1 i) q.2
      exact Fin.cases ((aux_sym_2926 K2 k).trans (Int.ofNat_le.2 (by omega))) fun i => (abs_neg _).trans_le ((k i).trans (Int.ofNat_le.2 (by omega)))
  · rw [m, s2, Set.forall_mem_union, Set.forall_mem_image, Set.forall_mem_image]
    simp only [e2]
    simp only [e0, Int.cast_zero, mul_zero, zero_add]
    exact and_congr Iff.rfl ⟨fun k s q => k _ q.1, fun k x q =>
      aux_sym_294 (W := (aux_decl_262 (p 0 • aux_sym_7755 t₀ - p ∘ Fin.succ)).comap (aux_sym_9261 D.L ℚ).mulVecLin) sp (fun a u v => k ⟨u, v⟩) q⟩
  obtain ⟨⟨N, aux_sym_3759, d⟩, -⟩ := aux_sym_10256 D V y h
  obtain ⟨u, u1, aux_sym_8753⟩ := d t₀
  obtain ⟨p, p1, p2, aux_sym_838⟩ : ∃ p : aux_sym_3583 (D.n + 1) ℤ, aux_sym_7755 p ∈ W ∧ (∀ i, |p i| ≤ ((B + 2) ^ c : ℕ)) ∧ p 0 ≠ 0 := by
    by_contra! z
    exact (Nat.cast_ne_zero.2 aux_sym_3759.ne' : (N : ℚ) ≠ 0) (aux_sym_294 (W := LinearMap.ker (LinearMap.proj 0 : (Fin (D.n + 1) → ℚ) →ₗ[ℚ] ℚ)) aux_sym_2220
      (fun a u v => Int.cast_eq_zero.2 (z a u v)) ((m (Fin.cons N (aux_sym_7755 u))).2 ⟨u1, aux_sym_8753⟩))
  wlog l : 0 < p 0 generalizing p
  · exact this (-p) (by rw [aux_sym_6568]; exact neg_mem p1) (fun i => (abs_neg _).trans_le (p2 i)) (neg_ne_zero.2 aux_sym_838)
      (neg_pos.2 (lt_of_le_of_ne (not_lt.1 l) aux_sym_838))
  exact ⟨p 0, p ∘ Fin.succ, l, ((m _).1 p1).1, ((m _).1 p1).2, fun i => p2 _⟩

end aux_sym_6671.aux_sym_2639.aux_sym_4937
