import Proofs.Scheme.SchemeNumberFieldMatrix4
import Proofs.Matrix.MatrixLinearMapZmodEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs5850
open AuxNs4536 CategoryTheory AlgebraicGeometry MonObj aux_sym_9716 Matrix

variable {K : aux_decl_563} {A B : AuxNs6036 K} {g g' : ℕ}

theorem aux_lem_9287 (Φ : aux_sym_2504 A g) (Φ' : aux_sym_2504 B g') (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)) (hT : AuxNs3319 Φ.L Φ'.L X) :
    AuxNs5258 X A B := by
  obtain ⟨N, aux_sym_6804, hNX, hN⟩ := hT
  refine ⟨N, aux_sym_6804, hNX, fun n hn φ hφ h_step_43967 => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have h_step_44887 : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.aux_sym_6437 m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := matrix_zmod_eq_lem_13 (Φ.t m) (Φ'.t m) (Φ.aux_sym_6437 m).2 (Φ'.aux_sym_6437 m).1 (Φ'.aux_sym_6437 m).2 hφ
  have hc : ∀ s, M * aux_sym_3555 m (Φ.L.ρ s) = aux_sym_3555 m (Φ'.L.ρ s) * M := by
    intro s
    refine eq_of_matrix_zmod_lem_15 (Φ'.t m) (Φ'.aux_sym_6437 m).1 fun p => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← Φ'.law, ← hM, ← Φ.law]
    exact h_step_43967 s _ (h_step_44887 p)
  obtain ⟨a, haU, ha⟩ := hN m M hc
  obtain ⟨f, hf⟩ := hD.mor a haU
  refine ⟨f, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.aux_sym_6437 m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  refine (hf m p).trans ?_
  rw [ha, smul_mulVec, ofAdd_nsmul, map_pow, ← hM]

theorem aux_lem_10542 (Φ : aux_sym_2504 A g) (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤)) (hI : aux_sym_7606 Φ.L X) :
    AuxNs309 X A := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  obtain ⟨N, aux_sym_6804, hNX, hN⟩ := hI m
  refine ⟨N, aux_sym_6804, hNX, fun φ hφ h_step_50760 => ?_⟩
  have h_step_44887 : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.aux_sym_6437 m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := matrix_zmod_eq_lem_13 (Φ.t m) (Φ.t m) (Φ.aux_sym_6437 m).2 (Φ.aux_sym_6437 m).1 (Φ.aux_sym_6437 m).2 hφ
  have hc : ∀ u ∈ Hom Φ.L Φ.L ⊤, M * aux_sym_364 (ZMod m) u = aux_sym_364 (ZMod m) u * M := by
    intro u hu
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine eq_of_matrix_zmod_lem_15 (Φ.t m) (Φ.aux_sym_6437 m).1 fun p => ?_
    have h1 := hf m (M *ᵥ p)
    have h2 := hf m p
    have h3 := h_step_50760 f (Φ.t m (Multiplicative.ofAdd p)) (h_step_44887 p)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← h1, ← hM, ← h2]
    exact h3
  obtain ⟨l, hl⟩ := hN M hc
  refine ⟨l, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.aux_sym_6437 m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  rw [hM, ← map_pow, ← ofAdd_nsmul, ← smul_mulVec, hl]
  clear hl
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, add_mulVec, ofAdd_add, map_mul]
    rw [ih, Φ.law]

end aux_sym_9716.P.AuxNs5850

theorem aux_sym_9716.P.aux_sym_2808 : aux_sym_9716.auxDef_1917 := fun _ _ _ _ _ _ Φ Φ' X =>
  ⟨aux_sym_9716.P.AuxNs5850.aux_lem_9287 Φ Φ' X, aux_sym_9716.P.AuxNs5850.aux_lem_10542 Φ X⟩
