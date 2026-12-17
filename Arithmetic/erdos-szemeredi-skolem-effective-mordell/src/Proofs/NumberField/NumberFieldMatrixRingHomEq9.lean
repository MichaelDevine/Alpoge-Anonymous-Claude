import Proofs.NumberField.NumberFieldPrime
import Proofs.NumberField.NumberFieldRingHomAlgHomEq
import Proofs.MvPolynomial.MvpolyMatrixCoprimeExists
import Proofs.Matrix.MatrixLinearMapRingHomEq5
import Proofs.NumberField.NumberFieldSubgroupExists
import Proofs.Matrix.MatrixRingHomComplexNeZero
import Proofs.Prime.CoprimeEq

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M : AuxStruct297} {A B C : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g : ℕ} {X : Ab M e ε (Fin g)}
  {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A}

theorem eq_of_number_field_finset_lem_2 [NumberField K] (Y : Finset aux_sym_4014) :
    ∃ m, ∀ g : AuxNs181 K, ringHomPrimeDef_5 m g.1 → ∀ z ∈ Y, g.1 z = z := by
  have f := aux_lem_20938 (N := (AuxNs1944.aux_sym_34 (Y : Set aux_sym_4014)).comap (AuxNs181 K).subtype) ⟨Y, fun _ a => a⟩
  let E₀ := fun w : AuxNs5604 K => (aux_nonempty_lem_14 w).some
  refine ⟨f.toFinset.sup fun w => (E₀ w).p, fun g ⟨p, hp, e, lt, i⟩ => by_contra fun c => ?_⟩
  let E : AuxNs79 (AuxNs5077.aux_decl_50 (e.comp (algebraMap K aux_sym_4014))) := ⟨p, e, fun _ => Iff.rfl⟩
  have a := Finset.le_sup (f := fun w => (E₀ w).p) (f.mem_toFinset.2 ⟨g, ⟨E, i⟩, c⟩)
  have b := ((E₀ _).aux_iff_lem_249 _).1 ((E.aux_iff_lem_249 p).2 dvd_rfl)
  rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq (E₀ _).prime.out hp.out] at b
  exact (b ▸ a).not_gt lt

theorem aux_sym_3305.aux_sym_4418 (h : aux_sym_3305 A X π) (σ : AuxNs181 K) (a) : ∃ a', σ • π a = π a' := by
  obtain ⟨n, n0, k⟩ := aux_ne_zero_lem_716 h a
  obtain ⟨a', e⟩ := h.aux_sym_1139 (σ • π a) (isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨n, Nat.pos_of_ne_zero n0, by rw [← smul_comm, k, smul_zero]⟩)
  exact ⟨a', e.symm⟩

theorem aux_sym_3305.aux_sym_105 (h : aux_sym_3305 A X π) {j : ℕ} {P : AuxNs372.AuxStruct92 A} (p : 2 ^ j • P = 0) : ∃ a, π a = P :=
  h.aux_sym_1139 P (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, by positivity, p⟩)

theorem aux_sym_3305.aux_sym_4978 [NumberField K] [NumberField M] (h : aux_sym_3305 A X π) : ∃ m, ∀ σ : AuxNs181 K, ringHomPrimeDef_5 m σ.1 →
    ∀ (j : ℕ) (P : AuxNs372.AuxStruct92 A), 2 ^ j • P = 0 → σ • P = P := by
  obtain ⟨S, hS⟩ := AuxNs1944.AuxStruct92.aux_sym_4179 M
  obtain ⟨m₁, h₁⟩ := eq_of_number_field_finset_lem_2 (K := K) S
  obtain ⟨m₂, h₂⟩ := X.aux_sym_7835.aux_sym_4978
  obtain ⟨n, n0, hn⟩ := h.ker.2
  obtain ⟨k, c, hc, d⟩ := aux_sym_2950.T.MvpolyMatrixNs24.aux_decl_365 (r := 2) n n0
  refine ⟨max m₁ m₂, fun σ i j P p => ?_⟩
  obtain ⟨a, rfl⟩ := h.aux_sym_105 p
  let D : AuxNs372.AuxStruct92 A →+ AuxNs372.AuxStruct92 A := DistribSMul.toAddMonoidHom _ σ - AddMonoidHom.id _
  have hD : ∀ P, D P = σ • P - P := fun _ => rfl
  rw [← sub_eq_zero, ← hD]
  refine eq_zero_of_coprime_lem_4 π D hc d (aux_eq_lem_9315 (by positivity)) (fun j a p => ?_) j a p
  obtain ⟨a', e⟩ := h.aux_sym_4418 σ a
  obtain ⟨γ, hγ⟩ : ∃ γ : AuxNs181 M, σ.1 = γ.1 :=
    ⟨⟨σ.1, hS _ (h₁ σ (aux_lem_33256 i (le_max_left ..)))⟩, rfl⟩
  have u := h.aux_sym_7594 γ σ hγ a a' e
  rw [h₂ γ (hγ ▸ aux_lem_33256 i (le_max_right ..)) j _ (by
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact h.ker.1 ((map_nsmul π _ _).trans p))] at u
  rw [hD, e, ← map_sub, ← map_nsmul]
  exact hn _ (QuotientAddGroup.eq_iff_sub_mem.1 u.symm)

end aux_sym_4240.aux_sym_7528

end
