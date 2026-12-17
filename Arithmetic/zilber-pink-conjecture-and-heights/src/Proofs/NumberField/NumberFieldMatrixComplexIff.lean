import Proofs.NumberField.NumberFieldMatrixFinrank54
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 linear_map_iff_of_matrix_submodule_lem mem_of_matrix_submodule_lem_8 mem_of_matrix_submodule_lem_16 aux_decl_596 aux_sym_10238 aux_iff_lem_2036 aux_sym_4684 aux_sym_154 pp aux_sym_7290)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {m n : Type} {D : ℕ} {α β : Matrix m n ℚ}
theorem aux_iff_lem_142 : aux_sym_10647 D α ↔ 0 < D ∧ ∀ i j, ∃ z : ℤ, (z : ℚ) = D * α i j :=
  ⟨fun ⟨a, A, e⟩ => ⟨a, fun i j => ⟨A i j, congrFun (congrFun e i) j⟩⟩, fun ⟨a, h⟩ => by
    choose A e using h
    exact ⟨a, of A, Matrix.ext e⟩⟩
theorem aux_sym_10647.aux_sym_191 (h : aux_sym_10647 D α) : aux_sym_10647 D (-α) := aux_iff_lem_142.2 ⟨h.1, fun i j => ((aux_iff_lem_142.1 h).2 i j).elim fun z e =>
  ⟨-z, by simp [e]⟩⟩
theorem aux_sym_10647.aux_sym_79 (h : aux_sym_10647 D α) : aux_sym_10647 D αᵀ := aux_iff_lem_142.2 ⟨h.1, fun i j => (aux_iff_lem_142.1 h).2 j i⟩
theorem aux_sym_10647.aux_sym_60 (h : aux_sym_10647 D α) (h' : aux_sym_10647 D β) : aux_sym_10647 D (α - β) := aux_iff_lem_142.2 ⟨h.1, fun i j => ((aux_iff_lem_142.1 h).2 i j).elim fun z e =>
  ((aux_iff_lem_142.1 h').2 i j).elim fun z' e' => ⟨z - z', by simp [e, e', mul_sub]⟩⟩
theorem aux_sym_10647.aux_decl_448 (h : aux_sym_10647 D α) {q : ℕ} (q0 : 0 < q) : aux_sym_10647 (q * D) ((q : ℚ)⁻¹ • α) :=
  ⟨Nat.mul_pos q0 h.1, h.2.imp fun A e => by
    rw [e, smul_smul, Nat.cast_mul, mul_right_comm, mul_inv_cancel₀ (Nat.cast_ne_zero.2 q0.ne'), one_mul]⟩
theorem aux_sym_10647.aux_sym_148 (h : aux_sym_10647 D α) {D' : ℕ} (p : 0 < D') (d : D ∣ D') : aux_sym_10647 D' α := by
  obtain ⟨c, rfl⟩ := d
  exact h.up (Nat.pos_of_mul_pos_left p)
theorem matrix_lem_123 (h : 0 < D) : aux_sym_10647 D (0 : Matrix m n ℚ) := aux_iff_lem_142.2 ⟨h, fun _ _ => ⟨0, by simp⟩⟩
theorem matrix_lem_117 [DecidableEq n] (h : 0 < D) : aux_sym_10647 D (1 : Matrix n n ℚ) :=
  aux_iff_lem_142.2 ⟨h, fun i j => ⟨if i = j then D else 0, by simp [one_apply]⟩⟩
end
theorem aux_lem_17979 : aux_sym_10647 1 (J (Fin g) ℚ) := map_J (Fin g) (Int.castRingHom ℚ) ▸ aux_sym_10647.int _
theorem aux_lem_14029 {D : ℕ} {γ : AuxNs196 g ℚ} {b : aux_sym_2832.aux_sym_8656 g r ℚ} {c : AuxNs4330 r ℚ} (h1 : aux_sym_10647 D γ) (h2 : aux_sym_10647 D b) (h3 : aux_sym_10647 D c) :
    aux_sym_10647 (2 * D * D) (aux_sym_175 γ b c) := by
  have p : 0 < 2 * D * D := by have := h1.1; positivity
  have a1 := (aux_iff_lem_142.1 (h1.aux_sym_148 p (dvd_mul_left _ _))).2
  have a2 := (aux_iff_lem_142.1 (h2.aux_sym_148 p (dvd_mul_left _ _))).2
  have a3 := (aux_iff_lem_142.1 (((h2.aux_sym_79.mul aux_lem_17979).mul h1).aux_sym_191.aux_sym_148 p ⟨2, by ring⟩)).2
  have aux_sym_6438 := (aux_iff_lem_142.1 ((h3.aux_sym_148 p (dvd_mul_left _ _)).aux_sym_60 ((((h2.aux_sym_79.mul aux_lem_17979).mul h2).aux_decl_448 two_pos).aux_sym_148 p ⟨1, by ring⟩))).2
  have aux_sym_6135 := (aux_iff_lem_142.1 (matrix_lem_117 (n := Fin r) p)).2
  refine aux_iff_lem_142.2 ⟨p, fun x y => ?_⟩
  obtain ⟨x, rfl⟩ := (aux_sym_7858 g r).surjective x
  obtain ⟨y, rfl⟩ := (aux_sym_7858 g r).surjective y
  rw [aux_sym_175, aux_eq_lem_305]
  rcases x with x | x | x <;> rcases y with y | y | y
  exacts [a1 x y, ⟨0, by simp⟩, a2 x y, a3 x y, aux_sym_6135 x y, aux_sym_6438 x y, ⟨0, by simp⟩, ⟨0, by simp⟩, aux_sym_6135 x y]

section
variable (E : Ext) {γ : AuxNs196 g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : aux_sym_2832.aux_sym_8656 g r ℚ) {c : AuxNs4330 r ℚ} (hc : c.IsSymm)
include E hγ hc
theorem aux_lem_23128 : aux_decl_405 (aux_sym_175 γ b c) := (((E.aux_sym_2765.2.1 g r).1 ℚ).1 _).2 ⟨γ, hγ, b, c, hc, rfl⟩
theorem aux_eq_lem_13894 {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) : complexDef_601 (aux_sym_175 γ b c) T ∈ aux_sym_10858 g r ∧
    aux_sym_358 (complexDef_601 (aux_sym_175 γ b c) T) = complexDef_601 γ (aux_sym_358 T) ∧ aux_sym_4028 (complexDef_601 (aux_sym_175 γ b c) T) = toR γ * aux_sym_4028 T + aux_sym_4062 b ∧
    aux_sym_9323 (complexDef_601 (aux_sym_175 γ b c) T) = aux_sym_9323 T + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (toR γ * aux_sym_4028 T)) := by
  obtain ⟨m1, -, aux_sym_9946, -⟩ := E.aux_sym_2765
  obtain ⟨e, s, -⟩ := (aux_sym_9946 g r).1 T hT
  have x := ((aux_sym_9946 g r).2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T) _ s).2.2.2.2 γ hγ b c hc
  rw [e] at x
  obtain ⟨a1, a2, a3, aux_sym_6438, -⟩ := (aux_sym_9946 g r).2.1 _ (((E.fr.hL2 g).2.2.2 γ hγ).2 (aux_sym_358 T) hT.2).1 (toR γ * aux_sym_4028 T + aux_sym_4062 b) _
    (s.add (((hc.map (Rat.cast : ℚ → ℝ)).add (((m1 g r).1 ℝ 0 0 0 0 0 (aux_sym_4062 b) (toR γ * aux_sym_4028 T) 0 0).2.2.2.1.smul
      (2 : ℝ)⁻¹)).map ofReal))
  rw [x]
  exact ⟨a1, a2, a3, aux_sym_6438⟩
theorem aux_lem_19807 (t : ℚ) {a : AuxNs196 g ℚ} (ha : aux_sym_2941 a) (v : aux_sym_2832.aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ) :
    aux_sym_175 γ b c * aux_sym_241 t a v S * (aux_sym_175 γ b c)⁻¹ = aux_sym_241 t (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + t • b)
      (S + aux_sym_6869 b (γ * v) - (2 : ℚ)⁻¹ • aux_sym_6869 b (γ * a * γ⁻¹ * b) + (2 * t) • c) := by
  rw [(((E.aux_sym_2765.2.1 g r).1 ℚ).2.2 γ hγ b c).2.2 t a v S ha,
    mul_nonsing_inv_cancel_right _ _ (SymplecticGroup.symplectic_det (aux_lem_23128 E hγ b hc).1)]
end
end aux_sym_2832.aux_sym_6662
