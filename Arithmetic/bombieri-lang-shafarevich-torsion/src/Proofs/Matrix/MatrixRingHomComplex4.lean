import Proofs.MvPolynomial.MvpolyRingHomAlgHomDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyRingHom12
import Proofs.MvPolynomial.MvpolyPolyFinrank11
import Proofs.Scheme.SchemeMvpolyPolyEqZero
import Proofs.Scheme.SchemeIntermediateFieldMvpolyEqZero
import Proofs.MvPolynomial.MvpolyMatrixRingHom20
import Proofs.Matrix.MatrixLinearMapRingHom
import Proofs.Matrix.MatrixMod15
import Proofs.MvPolynomial.MvpolyRingHomComplexExists

set_option linter.unusedSectionVars false
namespace aux_sym_4240.aux_sym_2264

open AuxNs1944 AuxNs372 aux_sym_1701 aux_sym_9917 AuxNs2092.K Matrix aux_sym_4240.K
variable {g : ℕ} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {L : AuxStruct297} {Ω : Matrix (Fin g) (Fin g) ℂ} {c : ℂ}
  {θ : aux_sym_9092 (Fin g) → aux_sym_4014} {Φ : AuxStruct247 L (Fin g)}

noncomputable def aux_sym_1315 (Ω : Matrix (Fin g) (Fin g) ℂ) : AddSubgroup (Fin g → ℂ) :=
  (AddMonoidHom.mk' (fun l => aux_sym_5201 Ω (aux_sym_5846 l)) fun l l' => by rw [aux_sym_6445.aux_lem_8507, aux_eq_lem_8190]).range

theorem aux_eq_lem_931 (h : aux_sym_6412 e Ω c ε θ) (a : aux_sym_9092 (Fin g)) (b : aux_sym_6119 (Fin g) 4) :
    AuxNs2092.K.aux_sym_317 4 Ω (aux_sym_152 a) b = c * e (aux_sym_10744 4 ε θ a b) := by
  rw [← aux_sym_2950.T.aux_sym_4814.aux_eq_lem_11672, aux_sym_10744, aux_sym_10744, map_mul, h.ex, h.aux_sym_5344, mul_left_comm]

theorem complex_lem_375 (h : aux_sym_6412 e Ω c ε θ) (a : aux_sym_9092 (Fin g)) : ∃ t : ℂ, t ≠ 0 ∧
    aux_sym_7047 4 Ω (aux_sym_5201 Ω (aux_sym_152 a)) = t • fun b => e (aux_sym_10744 4 ε θ a b) := by
  have k := h.sg.aux_eq_lem_3278 4 (aux_sym_152 a)
  refine ⟨_, mul_ne_zero (inv_ne_zero (ne_zero_of_complex_lem_37 _)) fun z : c = 0 => h.sg.aux_ne_zero_lem_1108 (m := 4) (by decide)
    four_ne_zero (aux_sym_152 a) (funext fun b => by rw [aux_eq_lem_931 h, z, zero_mul, Pi.zero_apply]),
    ((eq_inv_smul_iff₀ (ne_zero_of_complex_lem_37 _)).2 k.symm).trans (Eq.trans (congrArg _ ?_) (mul_smul _ _ _).symm)⟩
  exact funext (aux_eq_lem_931 h a)

theorem eq_of_complex_lem_509 (h : aux_sym_4990 Ω) (z : Fin g → ℂ) (n : ℕ) (n0 : n ≠ 0) (m : n • z ∈ aux_sym_1315 Ω) :
    ∃ a, aux_sym_5201 Ω (aux_sym_152 a) = z := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨l, hl⟩ := m
  obtain ⟨a, rfl⟩ := AuxNs4764.aux_eq_lem_13947 (x := a) ⟨n, l, n0, P.injective (by
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, ← hl, hP]
    rfl)⟩
  exact ⟨a, by rw [hP]⟩

theorem tor (h : aux_sym_6412 e Ω c ε θ) : AuxNs104 e (aux_sym_1315 Ω) (aux_sym_7047 4 Ω) := by
  obtain ⟨P, hP⟩ := h.sg.aux_lem_29120
  obtain ⟨Λ, m, k⟩ := aux_sym_2950.T.ring_hom_complex_iff_lem_7 h.sg
  obtain rfl : Λ = aux_sym_1315 Ω := AddSubgroup.ext fun z => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, m]
    constructor
    · intro t
      rw [← hP]
      refine (AddSubgroup.closure_le ((aux_sym_1315 Ω).comap (P : V (Fin g) →+ _))).2 ?_ t
      rintro _ ⟨l, rfl⟩
      exact ⟨l, (congrFun hP _).symm⟩
    · rintro ⟨l, t⟩
      exact AddSubgroup.subset_closure ⟨l, P.injective (hP ▸ t)⟩
  refine ⟨k.diff, k.ne, k.inj, k.aux_sym_8220, k.aux_sym_1588, fun z n n0 m => ?_⟩
  obtain ⟨a, rfl⟩ := eq_of_complex_lem_509 h.sg z n n0 m
  obtain ⟨t, -, ht⟩ := complex_lem_375 h a
  exact ⟨t, _, ht⟩

theorem aux_lem_16956 (h : aux_sym_6412 e Ω c ε θ) (co : AuxNs165 ε θ Φ) :
    ∃ (A : AuxNs4256 L) (d u : _) (π : aux_sym_9092 (Fin g) ⧸ AuxStruct291 (Fin g) →+ AuxStruct92 A),
      AuxNs6098 e A d (aux_sym_1315 Ω) (aux_sym_7047 4 Ω) u ∧ (∀ a : aux_sym_9092 (Fin g), aux_sym_3628.map A e rfl (π a) = u (aux_sym_5201 Ω (aux_sym_152 a))) ∧
      Function.Injective π ∧ (∀ P, IsOfFinAddOrder P → P ∈ π.range) ∧
      ∀ τ y, π (Φ τ y) = τ • π y := by
  obtain ⟨P, hP⟩ := h.sg.aux_lem_29120
  refine aux_lem_29013 (tor h) (.mk' (fun a => aux_sym_5201 Ω (aux_sym_152 a)) fun a b => by
    rw [← aux_eq_lem_8190]
    refine congrArg (aux_sym_5201 Ω) ?_
    ext <;> simp [aux_sym_1701.aux_sym_152]) (fun a => ?_) (eq_of_complex_lem_509 h.sg) AuxNs4764.aux_lem_29426 Φ fun τ σ s a a' q => ?_
  · refine (exists_congr fun l => ?_).trans AuxNs4764.aux_iff_lem_1106.symm
    change aux_sym_5201 Ω _ = aux_sym_5201 Ω _ ↔ _
    rw [← hP, P.injective.eq_iff, eq_comm]
  · obtain ⟨x, -, hx⟩ := co τ a a' q
    obtain ⟨t, -, ht⟩ := complex_lem_375 h a
    obtain ⟨t', t0, ht'⟩ := complex_lem_375 h a'
    refine ⟨σ t * e x / t', funext fun b => ?_⟩
    change σ (aux_sym_7047 4 Ω (aux_sym_5201 Ω (aux_sym_152 a)) b) = _ * aux_sym_7047 4 Ω (aux_sym_5201 Ω (aux_sym_152 a')) b
    simp only [ht, ht', Pi.smul_apply, smul_eq_mul, map_mul, s, congrFun hx b]
    field_simp

end aux_sym_4240.aux_sym_2264
