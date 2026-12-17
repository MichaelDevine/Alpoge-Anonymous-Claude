import Proofs.NumberField.NumberFieldPolyMatrixNeZero3
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq5
import Proofs.MvPolynomial.MvpolyMatrixSubmodule26
import Proofs.Scheme.SchemeMvpolyPolyLe
import Proofs.Matrix.MatrixSubmoduleLinearMapEq9

namespace aux_sym_2950.T

open CategoryTheory AlgebraicGeometry Matrix AuxNs1944 AuxNs2092.K aux_sym_1701 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AuxStruct297} {e : aux_sym_4014 →+* ℂ} {B : AuxNs4256 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ AuxNs372.aux_sym_3628 B (e.comp (algebraMap M aux_sym_4014))} {σ : RingAut ℂ}

theorem aux_iff_lem_303 {x : V (Fin g)} : x ∈ aux_sym_5109 g ↔ ∃ l, x = aux_sym_5846 l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [aux_sym_5846]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [aux_sym_5846]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [aux_sym_5846]⟩

def auxDef_8694 (g : ℕ) : aux_sym_9092 (Fin g) →+ V (Fin g) := AddMonoidHom.mk' aux_sym_152 fun a b => by ext <;> simp [aux_sym_152]

theorem aux_iff_lem_1845 {n : ℕ} {a : aux_sym_9092 (Fin g)} : n • aux_sym_152 a ∈ aux_sym_5109 g ↔ n • a ∈ AuxStruct291 _ := by
  rw [AuxNs4764.aux_iff_lem_1106, ← aux_iff_lem_303]
  exact iff_of_eq (congrArg _ (map_nsmul (auxDef_8694 g) n a).symm)

theorem aux_iff_lem_2033 {a : aux_sym_9092 (Fin g)} : aux_sym_152 a ∈ aux_sym_5109 g ↔ a ∈ AuxStruct291 _ := by simpa using aux_iff_lem_1845 (n := 1)

theorem aux_eq_lem_1763 {n : ℕ} (hn : n ≠ 0) {x : V (Fin g)} (h : n • x ∈ aux_sym_5109 g) : ∃ a, aux_sym_152 a = x := by
  obtain ⟨l, hl⟩ := aux_iff_lem_303.1 h
  exact AuxNs4764.aux_eq_lem_13947 ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem linear_map_eq_lem_45 {U : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ l ∈ aux_sym_5109 g, U l ∈ aux_sym_5109 g) :
    ∃ U' : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g), (∀ a, aux_sym_152 (U' a) = U (aux_sym_152 a)) ∧ ∀ l ∈ AuxStruct291 _, U' l ∈ AuxStruct291 _ := by
  choose f hf using fun a : aux_sym_9092 (Fin g) => show ∃ b, auxDef_8694 g b = U (auxDef_8694 g a) by
    obtain ⟨m, m0, hm⟩ := AuxNs4764.aux_lem_29426 a
    exact aux_eq_lem_1763 m0 (map_nsmul U m _ ▸ h _ (aux_iff_lem_1845.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => AuxNs4764.aux_injective_lem_41 (show auxDef_8694 g _ = auxDef_8694 g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => aux_iff_lem_2033.1 ?_⟩
  exact (congrArg (· ∈ aux_sym_5109 g) (hf l)).mpr (h _ (aux_iff_lem_2033.2 hl))

open AuxNs4764 in
theorem eq_of_linear_map_lem_60 (h : aux_sym_4990 Ω) {n : ℕ} (hn : n ≠ 0) {U : aux_sym_9092 (Fin g) →ₗ[ℚ] aux_sym_9092 (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ AuxStruct291 _ → U a - a ∈ AuxStruct291 _) {a : aux_sym_9092 (Fin g)} (ha : n • a ∈ AuxStruct291 _) :
    aux_sym_4578 Ω (aux_sym_152 (U a)) = aux_sym_4578 Ω (aux_sym_152 a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := aux_eq_lem_15078 ha hμ
  have := (aux_lem_20576 h one_ne_zero).aux_sym_5201 ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + aux_sym_4960 a ((2 * n) • l) = 2 * (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [aux_sym_4960, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, aux_sym_6445.eq_of_complex_lem_13 (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), aux_sym_6445.aux_eq_lem_5043, one_mul]

end aux_sym_2950.T
