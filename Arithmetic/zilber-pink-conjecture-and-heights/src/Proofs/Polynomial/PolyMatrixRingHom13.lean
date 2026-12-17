import Proofs.Padic.PadicPolyMatrixLe
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_4990
open Matrix Polynomial
open L (aux_sym_10576)
open E (AuxStruct297)
open aux_sym_10278 (aux_sym_9701)
section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] (v : Val K)
variable {L v} {g : GL (Fin n) K} {h : aux_sym_3583 n K} {r : ℝ}
end
variable {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q)
section
variable {K : Type} [Field K] {v : Val K}
end
variable {l : ℕ} [Fact l.Prime] {v : aux_sym_360 l}
theorem aux_lem_26552 [aux_sym_4729.T.Sc] (aux_sym_5325 : T.auxDef_9884) (hE : auxDef_10730) : aux_sym_6671.aux_sym_6929.T.auxDef_12615 := by
  intro c c₁
  obtain ⟨N, hN⟩ := aux_sym_5325 c₁
  refine ⟨N + 2, fun C C' hC => ⟨0, fun D D' i q s τ q₁ κ l m k hk p0 k₁ g₁ e₁ => ?_⟩⟩
  obtain ⟨-, -, aux_sym_2418, -, -, num, aux_sym_3262⟩ := κ.on l m
  rw [aux_sym_2418]
  generalize κ.d l m = d at aux_sym_3262
  have hε := s.aux_sym_5284.1.fa.2.2.1
  obtain ⟨Φ, hΦ⟩ := (hE _ _ _ _ _ κ.b hε).1 ℚ_[l] (τ.v l).κ
  have t : aux_sym_9729 κ.b (τ.v l) d.e₁ := ⟨aux_sym_3262.on.1, fun σ n => (aux_sym_3262.off σ n).1⟩
  have l1 : (1 : ℝ) ≤ l.1 := Nat.one_le_cast.2 l.2.pos
  have aux_sym_6612 := (τ.pl l m).2.2.2.1
  have ok : AuxNs149 κ.D₁.L (τ.v l).toVal c₁ (l.1 ^ q₁.factorization l) := ⟨d.ok.1.1, by
    rw [← aux_eq_lem_5615 (τ.v l).κ, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← map_natCast (τ.v l).κ, ← map_mul, (τ.v l).nm]
    exact d.ok.1.2⟩
  have e1 {y} (h : d.e *ᵥ y = y) : d.e₁ *ᵥ y = y := by rw [← h, mulVec_mulVec, d.cut.2.2.1]
  have H (k) (hk : k ∈ aux_sym_10459 D.L (aux_sym_10744 l) (l.1 ^ (C * q₁.factorization l))⁻¹) (p0 : aux_sym_3824 (τ.v l) k ∈ AuxNs49 τ l) (k₁) (e : k₁ = (Φ ⟨k, hk.1⟩).1.1) :
      (aux_sym_8736 (aux_sym_10744 l) 1 k₁ ∧ aux_sym_8736 (aux_sym_10744 l) |((l.1 : ℝ) ^ (C * q₁.factorization l))⁻¹| (k₁ - 1)) ∧
      ∀ h ∈ [d.h, d.h'], aux_sym_9700 κ.D₁.L (aux_sym_10744 l) h ((l.1 : ℝ) ^ (τ.a l + C * q₁.factorization l))⁻¹ k₁ := by
    obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
    rw [← e] at a1 a2
    have aux_sym_7635 : aux_sym_8736 (aux_sym_10744 l) 1 k₁ := a1 ▸ aux_lem_17352 κ.b one_pos.le (aux_iff_lem_700.1 hk).2.1.1
    refine ⟨⟨aux_sym_7635, by rw [a1, aux_eq_lem_3216]; exact aux_lem_17352 κ.b (abs_nonneg _) (aux_iff_lem_700.1 hk).2.1.2⟩, fun h aux_sym_442 => ?_⟩
    have z : aux_sym_9732 κ.D₁.L c₁ h := by
      rcases List.mem_pair.1 aux_sym_442 with rfl | rfl
      exacts [d.ty.1.aux_sym_1289.1, d.ty.2]
    refine of_complex_lem_200 κ.b hε a2 aux_sym_7635 (h₀ := τ.h) (fun σ => ?_) (aux_iff_lem_138.1 p0.2).1.2 z (by positivity) (hN _ _ _ _ _ ok _ ((aux_iff_lem_1896 _).2 z)
      (aux_iff_lem_280.2 (d.aux_sym_2926.1 h (by rcases List.mem_pair.1 aux_sym_442 with rfl | rfl <;> simp)))) (lt_of_le_of_lt ?_ num)
    · rcases List.mem_pair.1 aux_sym_442 with rfl | rfl
      · exact (t.cases (e1 d.ty.1.mem.1) σ).imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, aux_sym_3262.on.2.2.1 ▸ b⟩
      · by_cases n : aux_sym_7508 (τ.v l) i.F σ
        · exact .inl (by rw [← t.on n, ← mulVec_mulVec, ← aux_sym_192, d.cut.2.2.2.2, aux_decl_40, mulVec_zero])
        · exact (aux_sym_3262.off σ n).2.2.imp_right fun ⟨ρ, a, _, b⟩ => ⟨ρ, a, b⟩
    · generalize q₁.factorization l = β
      rw [abs_of_pos aux_sym_6612, show ((l.1 : ℝ) ^ β) ^ N * (l.1 ^ β * (τ.r l * l.1 ^ β)) * l.1 ^ (τ.a l + C * β) =
        τ.r l * l.1 ^ (τ.a l + (C + (N + 2)) * β) by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ l1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)) aux_sym_6612.le
  obtain ⟨a1, -, a2⟩ := hΦ ⟨k, hk.1⟩
  have aux_sym_6527 : k₁ = (Φ ⟨k, hk.1⟩).1 := Units.ext (e₁.trans a1.symm)
  obtain ⟨u1, aux_sym_8753⟩ := H k hk p0 k₁.1 (by rw [aux_sym_6527])
  obtain ⟨aux_sym_3055, aux_sym_2416⟩ := H k⁻¹ (inv_mem hk) (map_inv (aux_sym_3824 (τ.v l)) k ▸ inv_mem p0) k₁⁻¹.1
    (by rw [aux_sym_6527]; exact congrArg (·.1.1) (map_inv Φ ⟨k, hk.1⟩).symm)
  rw [← aux_sym_6527] at a2
  obtain ⟨⟨⟨aux_sym_1208, aux_sym_9551⟩, pt⟩, -⟩ := p0
  replace aux_sym_9551 := fun σ : aux_sym_5908 => aux_iff_lem_396.1 aux_sym_9551 _ ⟨σ, rfl⟩
  replace pt := fun a m => aux_iff_lem_665.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 pt a) m)
  have a3 : κ.b.J' * k₁.1.map (τ.v l).κ = (aux_sym_3824 (τ.v l) k).1 * κ.b.J' := a2 (.refl ℂ)
  have c1 := (aux_iff_lem_718.1 g₁).2 _ d.cut.1
  refine ⟨⟨⟨⟨aux_iff_lem_700.2 ⟨g₁, u1, aux_sym_3055⟩, aux_iff_lem_396.2 ?_⟩, aux_iff_lem_665.2 ?_⟩, aux_iff_lem_138.2 ⟨⟨u1.1, aux_sym_8753 _ (by simp)⟩, aux_sym_3055.1, aux_sym_2416 _ (by simp)⟩⟩,
    aux_iff_lem_138.2 ⟨⟨u1.1, aux_sym_8753 _ (by simp)⟩, aux_sym_3055.1, aux_sym_2416 _ (by simp)⟩⟩
  · rintro _ (rfl | rfl)
    · have := t.eq_of_matrix_lem_587 (A := d.e * k₁.1) (B := k₁.1 * d.e) (by
        rw [aux_decl_370, aux_decl_370, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_3262.on.2.1, a3, Matrix.mul_assoc, Matrix.mul_assoc, aux_sym_3262.on.2.1, a3,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc]
        exact congrArg (· * κ.b.J') (aux_sym_9551 (.refl ℂ)))
      rwa [← mul_assoc, ← mul_assoc, c1, mul_assoc k₁.1, d.cut.2.2.1] at this
    · refine aux_sym_5879 (τ.v l).κ (eq_of_matrix_complex_lem_149 κ.b fun σ => ?_)
      have := aux_iff_lem_1168.1 ((s.aux_sym_5284.1.ww.2.2.2.2.2.2.2 _ (aux_sym_5801 (σ.symm : ℂ →+* ℂ) aux_sym_1208)).1 (aux_iff_lem_1168.2 (aux_sym_5879 σ (by
        rw [aux_decl_370, aux_decl_370]; exact (aux_lem_16800 σ (aux_sym_3824 (τ.v l) k).1).symm ▸ aux_sym_9551 σ))) fun a m => aux_iff_lem_665.2 (aux_sym_3596 σ (by
        rw [aux_sym_192]; exact (aux_lem_16800 σ (aux_sym_3824 (τ.v l) k).1).symm ▸ pt _ (aux_lem_7480 σ m))))
      replace this : s.w.1.map σ * k.1.map (τ.v l).κ = k.1.map (τ.v l).κ * s.w.1.map σ := by
        rw [← aux_lem_16800 σ (k.1.map _), ← aux_decl_370, ← aux_decl_370]; exact congrArg (Matrix.map · σ) this
      rw [aux_decl_370, aux_decl_370, aux_eq_lem_2129, ← Matrix.mul_assoc, ← Matrix.mul_assoc, up κ.b κ.aux_sym_1254.2.1, a2, Matrix.mul_assoc, Matrix.mul_assoc,
        up κ.b κ.aux_sym_1254.2.1, a2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this]
  · have e2 : d.e₁ *ᵥ (d.x - d.e *ᵥ d.x) = d.x - d.e *ᵥ d.x := by rw [mulVec_sub, mulVec_mulVec, d.cut.2.2.1, d.cut.2.2.2.1]
    have aux_sym_7858 : κ.b.J' *ᵥ ((τ.v l).κ ∘ (d.x - d.e *ᵥ d.x)) = τ.x - i.e *ᵥ τ.x := by
      rw [aux_decl_976, aux_sym_192, mulVec_sub, mulVec_mulVec, aux_sym_3262.on.2.1, ← mulVec_mulVec, aux_sym_3262.on.2.2.2]
    have := t.aux_eq_lem_5137 (x := k₁.1 *ᵥ (d.x - d.e *ᵥ d.x)) (y := d.x - d.e *ᵥ d.x) (by
      rw [aux_sym_192, mulVec_mulVec, a3, ← mulVec_mulVec, aux_sym_7858]
      rcases τ.aux_sym_5862.mem.2.2.2.2 with h | h
      · exact pt _ (h ▸ s.aux_sym_5284.1.mu.2.2.2.2.1)
      · rw [h, sub_self, mulVec_zero])
    rwa [mulVec_mulVec, c1, ← mulVec_mulVec, e2] at this
end aux_sym_6671.aux_sym_6929.aux_sym_4990
