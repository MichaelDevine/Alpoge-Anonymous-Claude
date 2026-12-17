import Proofs.MvPolynomial.MvpolyMatrixSubmoduleLt
import Proofs.MvPolynomial.MvpolyMatrixFinrankEq2

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace aux_sym_918

theorem aux_eq_lem_4133 (A B : AuxNs196 g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem aux_sym_5360 (h5 : aux_sym_3740) {𝔩 : Lie g} {x : aux_sym_3628 g} (n : aux_sym_5787 𝔩 x) {C : AuxNs196 g ℚ} (hC : C ∈ 𝔩)
    (h : ∀ Y ∈ 𝔩, (C * Y).trace = 0) : C = 0 := by
  have := (h5 g 𝔩 x n).2.1 (toR C) (Submodule.subset_span ⟨C, hC, rfl⟩) fun Z aux_sym_5944 => by
    induction aux_sym_5944 using Submodule.span_induction with
    | mem Z aux_sym_5944 =>
      obtain ⟨Y, hY, rfl⟩ := aux_sym_5944
      have e : (toR (C * Y)).trace = ((C * Y).trace : ℚ) := by simp [toR, Matrix.trace]
      have := h Y hY
      change (toR C * toR Y).trace = 0
      rw [← aux_eq_lem_4133, e, this, Rat.cast_zero]
    | zero => simp
    | add _ _ _ _ a b => rw [mul_add, trace_add, a, b, add_zero]
    | smul _ _ _ a => rw [mul_smul_comm, trace_smul, a, smul_zero]
  ext i j
  exact Rat.cast_eq_zero.1 (congrFun (congrFun this i) j)

def auxDef_10440 (𝔩 : Lie g) : Set ((AuxNs196 g ℚ →ₗ[ℚ] AuxNs196 g ℚ) × Submodule ℚ (AuxNs196 g ℚ)) :=
  {p | p = (aux_sym_8947 g, ⊥) ∨ ∃ Y : AuxNs196 g ℤ, aux_sym_2941 Y ∧ (aux_sym_345 Y ∈ 𝔩 ∧ p = (aux_sym_1028 (aux_sym_345 Y), 𝔩.toSubmodule) ∨
    (∀ A ∈ 𝔩, aux_sym_345 Y * A = A * aux_sym_345 Y) ∧ p = (aux_sym_1028 (aux_sym_345 Y), ⊥))}
def aux_sym_6 (𝔩 : Lie g) : Submodule ℚ (AuxNs196 g ℚ) := ⨅ p ∈ auxDef_10440 𝔩, p.2.comap p.1
theorem aux_iff_lem_347 {𝔩 : Lie g} {A : AuxNs196 g ℚ} : A ∈ aux_sym_6 𝔩 ↔ ∀ p ∈ auxDef_10440 𝔩, p.1 A ∈ p.2 := by
  simp [aux_sym_6, Submodule.mem_iInf]
theorem aux_sym_10131 {U : Submodule ℚ (AuxNs196 g ℚ)} {D : ℕ} (hD : 0 < D) {A : AuxNs196 g ℚ} (h : (D : ℚ) • A ∈ U) : A ∈ U :=
  (U.smul_mem_iff (Nat.cast_ne_zero.2 hD.ne')).1 h

theorem aux_mem_lem_872 (h5 : aux_sym_3740) {𝔩 : Lie g} {x : aux_sym_3628 g} (n : aux_sym_5787 𝔩 x) {A B : AuxNs196 g ℚ} (hA : A ∈ aux_sym_6 𝔩) (hB : B ∈ aux_sym_6 𝔩) :
    A * B - B * A ∈ 𝔩 := by
  have norm : ∀ C ∈ aux_sym_6 𝔩, ∀ Y ∈ 𝔩, C * Y - Y * C ∈ 𝔩 := fun C hC Y hY => by
    obtain ⟨D, hD, Y', e⟩ := aux_lem_509 Y
    have m : aux_sym_345 Y' ∈ 𝔩 := e ▸ 𝔩.smul_mem _ hY
    have := aux_iff_lem_347.1 hC _ (Or.inr ⟨Y', aux_iff_lem_1888.1 (n.2.1 _ m), Or.inl ⟨m, rfl⟩⟩)
    refine aux_sym_10131 (U := 𝔩.toSubmodule) hD ?_
    rwa [aux_eq_lem_8142, e, mul_smul_comm, smul_mul_assoc, ← smul_sub] at this
  obtain ⟨N, hN, den⟩ := (h5 g 𝔩 x n).2.2.1
  obtain ⟨D, hD, B', e⟩ := aux_lem_509 B
  obtain ⟨C, hC, aux_sym_1558⟩ := den B'
  have aux_sym_8287 : (N : ℚ) • aux_sym_345 B' ∈ aux_sym_6 𝔩 := (aux_sym_6 𝔩).smul_mem _ (e ▸ (aux_sym_6 𝔩).smul_mem _ hB)
  have aux_sym_2418 : aux_sym_345 ((N : ℤ) • B' - C) = (N : ℚ) • aux_sym_345 B' - aux_sym_345 C := by rw [aux_eq_lem_11200, aux_eq_lem_8133, Int.cast_natCast]
  have aux_sym_8803 : aux_sym_2941 ((N : ℤ) • B' - C) := by
    rw [← aux_iff_lem_1888, aux_sym_2418]
    have a : aux_sym_8947 g ((N : ℚ) • aux_sym_345 B') = 0 := aux_iff_lem_347.1 aux_sym_8287 _ (Or.inl rfl)
    have b : aux_sym_8947 g (aux_sym_345 C) = 0 := n.2.1 _ hC
    have : aux_sym_8947 g ((N : ℚ) • aux_sym_345 B' - aux_sym_345 C) = 0 := by rw [map_sub, a, b, sub_zero]
    exact this
  have aux_sym_6792 : ∀ Y ∈ 𝔩, aux_sym_345 ((N : ℤ) • B' - C) * Y = Y * aux_sym_345 ((N : ℤ) • B' - C) := fun Y hY => by
    rw [aux_sym_2418, ← sub_eq_zero]
    refine aux_sym_5360 h5 n ?_ fun Y' hY' => ?_
    · have := 𝔩.sub_mem (norm _ aux_sym_8287 Y hY) (𝔩.lie_mem hC hY)
      convert this using 1
      rw [LieRing.of_associative_ring_bracket]; noncomm_ring
    · have := aux_sym_1558 _ (𝔩.lie_mem hY hY')
      rw [LieRing.of_associative_ring_bracket] at this
      generalize (N : ℚ) • aux_sym_345 B' - aux_sym_345 C = P at *
      rw [mul_sub, trace_sub] at this
      rw [sub_mul, trace_sub, mul_assoc P, mul_assoc Y, trace_mul_comm Y, mul_assoc P]
      exact this
  have z : aux_sym_1028 (aux_sym_345 ((N : ℤ) • B' - C)) A = 0 := aux_iff_lem_347.1 hA _ (Or.inr ⟨_, aux_sym_8803, Or.inr ⟨aux_sym_6792, rfl⟩⟩)
  rw [aux_eq_lem_8142, aux_sym_2418, e] at z
  refine aux_sym_10131 (U := 𝔩.toSubmodule) hD (aux_sym_10131 hN ?_)
  have : (N : ℚ) • (D : ℚ) • (A * B - B * A) = A * aux_sym_345 C - aux_sym_345 C * A := by
    rw [← sub_eq_zero, ← z]
    simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc]; abel
  rw [this]; exact norm A hA _ hC

theorem aux_lem_285 {R ι : Type} [Ring R] [Fintype ι] (u v A Y : R) (δ δ' β β' : ι → R) (D : ℤ) (n : ι → ℤ)
    (aux_sym_6921 : u * v = 1) (hδ : ∀ i, δ' i * δ i = 1) (aux_sym_7407 : v * u = 1) (hβ : ∀ i, β i * β' i = 1)
    (e : ∀ i, u * δ i = β i * u)
    (h : D • (A * (v * Y * u) - v * Y * u * A) = ∑ i, n i • (δ i * (v * Y * u) * δ' i - v * Y * u)) :
    D • (u * A * v * Y - Y * (u * A * v)) = ∑ i, n i • (β i * Y * β' i - Y) := by
  have h_step_12888 : ∀ z, u * (v * z) = z := fun z => by rw [← mul_assoc, aux_sym_6921, one_mul]
  have e1 : ∀ i, β i = u * δ i * v := fun i => by rw [e, mul_assoc, aux_sym_6921, mul_one]
  have e2 : ∀ i, β' i = u * δ' i * v := fun i => by
    have : u * δ' i * v * β i = 1 := by
      rw [e1, mul_assoc (u * δ' i), ← mul_assoc v, ← mul_assoc v, aux_sym_7407, one_mul, mul_assoc u, ← mul_assoc (δ' i),
        hδ, one_mul, aux_sym_6921]
    rw [← mul_one (u * δ' i * v), ← hβ i, ← mul_assoc, this, one_mul]
  have := congrArg (fun z => u * z * v) h
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_assoc, aux_sym_6921, h_step_12888,
    mul_one] at this
  simp only [e2, mul_assoc]
  simp only [e1, mul_assoc]
  exact this

theorem aux_sym_4544 (h5 : aux_sym_3740) (h_step_42554 : AuxNs5713) (c0 : AuxNs195) (c2 : aux_sym_2246) (aux_sym_5918 : matrixDef_101) (aux_sym_10146 : aux_sym_6164) : aux_sym_11020 := by
  intro g M 𝒯 ρ x' x u 𝔩 h_step_24355 B l mk ht gen hx' aux_sym_10976 ht' mono
  obtain ⟨⟨u', mk', hu'⟩, aux_sym_6944⟩ := c0 g ρ x' x u mk
  have aux_sym_5783 : ∀ δ ∈ aux_sym_472 g M, aux_sym_47 δ.1 x' ∈ B → ∀ N, 0 < N → ∃ β : aux_sym_5458 g, AuxNs1940 N (u N * δ.1) (β.1 * u N) ∧
      aux_sym_8668 (aux_sym_345 β.1) 𝔩 𝔩 ∧ ∀ z : AuxNs196 g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → aux_sym_345 β.1 * z = z * aux_sym_345 β.1 := by
    intro δ hδ hB N hN
    have aux_sym_2364 : 0 < 4 * N := by omega
    obtain ⟨q, hq, u₁, m₁, c₁⟩ := aux_sym_10976 _ aux_sym_2364 _ hB
    obtain ⟨β, rfl, cβ⟩ := aux_sym_6944 δ q u₁ m₁
    have k : ∀ K, 0 < K → K ∣ 4 * N → AuxNs1940 K (u K * δ.1) (β.1 * u K) := fun K a b =>
      aux_sym_10467 (aux_sym_10034 (aux_lem_27892 (of_ring_hom_complex_lem_78 mk m₁ aux_sym_2364 b c₁)) (aux_sym_7878 _ _)) (cβ K a)
    obtain ⟨a, b⟩ := c2 g 𝔩 x β ht (gen.2 β hq)
    refine ⟨β, k N hN (Dvd.intro_left 4 rfl), a, b ?_⟩
    have e1 := aux_sym_4059.1 (k 4 (by norm_num) (Dvd.intro N rfl))
    have e2 := aux_sym_4059.1 (hu' 4 (by norm_num)).2.1
    rw [map_mul, map_mul] at e1
    rw [map_mul, map_one] at e2
    have aux_sym_7858 : aux_sym_3555 4 β.1 = aux_sym_3555 4 (u 4) * aux_sym_3555 4 δ.1 * aux_sym_3555 4 (u' 4) := by rw [e1, mul_assoc, e2, mul_one]
    refine (of_finset_lem_387 l hδ).imp (fun h => ?_) fun h => ?_ <;> rw [aux_sym_4059] at h ⊢ <;> rw [aux_sym_7858, h] <;> simp [e2]
  have aux_sym_5336 : AuxNs339 u h_step_24355.toSubmodule (aux_sym_6 𝔩) := by
    intro N hN A hA
    have aux_sym_10768 : aux_sym_2941 A := aux_iff_lem_1888.1 (ht'.1.2.1 _ hA)
    obtain ⟨n, c, δ, hδ, ad⟩ := mono _ hA
    obtain ⟨F, hF, r, hr⟩ := aux_lem_739 c
    have h_step_32412 : ∀ Y : AuxNs196 g ℤ, aux_sym_2941 Y →
        (F : ℤ) • (A * Y - Y * A) = ∑ i, r i • ((δ i).1 * Y * (δ i)⁻¹.1 - Y) := fun Y hY => by
      apply aux_sym_5009
      simp only [sum_eq_of_finset_lem_26, aux_eq_lem_8133, aux_eq_lem_11200, aux_sym_2869, ad _ (aux_iff_lem_1888.2 hY), Finset.smul_sum, smul_smul, ← hr,
        Int.cast_natCast]
    have main : ∀ Y : AuxNs196 g ℤ, aux_sym_2941 Y → ∀ K, 0 < K → ∃ β : Fin n → aux_sym_5458 g, (∀ i, aux_sym_8668 (aux_sym_345 (β i).1) 𝔩 𝔩 ∧
        ∀ z : AuxNs196 g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → aux_sym_345 (β i).1 * z = z * aux_sym_345 (β i).1) ∧ ∃ Z : AuxNs196 g ℤ,
        ((F * 2 : ℕ) : ℚ) • aux_sym_1028 (aux_sym_345 Y) (aux_sym_345 (u K * A * u' K)) - (K : ℚ) • aux_sym_345 Z =
          ∑ i, ((r i * 2 : ℤ) : ℚ) • (aux_sym_345 (β i).1 * aux_sym_345 Y * (aux_sym_345 (β i).1)⁻¹ - aux_sym_345 Y) := by
      intro Y hY K hK
      choose β hβ using fun i => aux_sym_5783 (δ i) (hδ i).1 ((hδ i).2 x' hx') K hK
      have e := congrArg (aux_sym_3555 K) (h_step_32412 _ (aux_lem_26816 (u' K * Y * u K)))
      have w : aux_sym_3555 K (u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ) =
          (2 : ℤ) • (aux_sym_3555 K (u' K) * aux_sym_3555 K Y * aux_sym_3555 K (u K)) := by
        have j : aux_sym_3555 K (J (Fin g) ℤ) = J (Fin g) (ZMod K) := eq_of_ring_hom_lem_8 _
        have t : aux_sym_3555 K (u' K * Y * u K)ᵀ = (aux_sym_3555 K (u' K * Y * u K))ᵀ := rfl
        rw [map_add, map_mul (aux_sym_3555 K) _ (J (Fin g) ℤ), map_mul (aux_sym_3555 K) (J (Fin g) ℤ), j, t,
          aux_eq_lem_7831 (of_ring_hom_complex_lem_7 mk' hK (hu' K hK).1 hY), two_zsmul, map_mul, map_mul]
      generalize u' K * Y * u K + J (Fin g) ℤ * (u' K * Y * u K)ᵀ * J (Fin g) ℤ = W at e w
      simp only [map_zsmul, map_sum, map_sub, map_mul, w, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul] at e
      have e' := aux_lem_285 (aux_sym_3555 K (u K)) (aux_sym_3555 K (u' K)) (aux_sym_3555 K A) (aux_sym_3555 K Y) (fun i => aux_sym_3555 K (δ i).1)
        (fun i => aux_sym_3555 K (δ i)⁻¹.1) (fun i => aux_sym_3555 K (β i).1) (fun i => aux_sym_3555 K (β i)⁻¹.1) _ _
        (by simpa using aux_sym_4059.1 (hu' K hK).2.1) (fun i => by rw [← map_mul, aux_eq_lem_1484, map_one])
        (by simpa using aux_sym_4059.1 (hu' K hK).1) (fun i => by rw [← map_mul, aux_eq_lem_14113, map_one])
        (fun i => by simpa using aux_sym_4059.1 (hβ i).1) e
      have cg : AuxNs1940 K (((F : ℤ) * 2) • (u K * A * u' K * Y - Y * (u K * A * u' K)))
          (∑ i, (r i * 2) • ((β i).1 * Y * (β i)⁻¹.1 - Y)) := by
        rw [aux_sym_4059]
        simp only [map_zsmul, map_sum, map_sub, map_mul]
        exact e'
      obtain ⟨Z, aux_sym_5944⟩ := aux_eq_lem_577 cg
      refine ⟨β, fun i => (hβ i).2, Z, ?_⟩
      generalize u K * A * u' K = A' at aux_sym_5944 ⊢
      simp only [sum_eq_of_finset_lem_26, aux_eq_lem_8133, aux_eq_lem_11200, aux_sym_2869] at aux_sym_5944
      simp only [aux_eq_lem_16242, aux_eq_lem_8142]
      rw [← aux_sym_5944]; push_cast; rfl
    obtain ⟨D, hD, h⟩ := aux_sym_3679 aux_sym_5918 (auxDef_10440 𝔩) (fun K => u K * A * u' K) (by
      rintro _ (rfl | ⟨Y, hY, ⟨m, rfl⟩ | ⟨m, rfl⟩⟩)
      · exact ⟨1, one_pos, fun K hK => submodule_mem_lem_44 (of_ring_hom_complex_lem_7 mk hK (hu' K hK).2.1 aux_sym_10768)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        exact ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.sub_mem _ (((hβ i).1 _).1 m) m)⟩
      · refine ⟨F * 2, by omega, fun K hK => ?_⟩
        obtain ⟨β, hβ, Z, e⟩ := main Y hY K hK
        refine ⟨Z, e ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_⟩
        rw [(hβ i).2 _ m, aux_eq_lem_16242, mul_assoc, ← aux_sym_2869, aux_eq_lem_14113, aux_eq_lem_9282, mul_one, sub_self]
        exact Submodule.zero_mem _)
    obtain ⟨C, hC, aux_sym_6769⟩ := h N hN
    have p := Nat.mul_pos hD hN
    have d : N ∣ D * N := Dvd.intro_left D rfl
    refine ⟨C, aux_iff_lem_347.2 hC, ?_⟩
    have a := aux_sym_10034 (aux_sym_10034 (aux_lem_27892 (mk.aux_sym_6375 N _ p d)) (aux_sym_7878 N A)) (aux_sym_7137 d (hu' _ p).1)
    rw [mul_one, ← mul_assoc] at a
    exact aux_sym_10467 (aux_lem_27892 a) (aux_sym_10034 aux_sym_6769 (aux_lem_27892 (mk.aux_sym_6375 N _ p d)))
  intro N hN A hA
  obtain ⟨C, hC, aux_sym_6769⟩ := (aux_sym_10146 g u mk.aux_sym_6375 (lt_of_ring_hom_complex_lem c0 mk) _ _ aux_sym_5336).2.2 N hN A (((h_step_42554 g h_step_24355 x').2 ht').2.1 _ hA)
  refine ⟨C, (Submodule.span_le (p := 𝔩.toSubmodule)).2 ?_ hC, aux_sym_6769⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact aux_mem_lem_872 h5 ht.1 ha hb

end aux_sym_918
end aux_sym_9078
