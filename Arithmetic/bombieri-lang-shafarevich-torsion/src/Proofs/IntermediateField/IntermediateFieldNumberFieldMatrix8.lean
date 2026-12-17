import Proofs.MvPolynomial.MvpolyMatrixNormLe
import Proofs.Galois.GaloisIntermediateFieldNumberField
import Proofs.MvPolynomial.MvpolyMatrixCoprimeExists
import Proofs.Matrix.MatrixLinearMapRingHom
import Proofs.Matrix.MatrixLinearMapRingHomEq5

namespace aux_sym_9917

open AuxNs1944 aux_sym_2950 aux_sym_1701 AuxNs2092.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AuxStruct297} [NumberField M] {E : ℚ → aux_sym_4014} {θ : aux_sym_9092 n → aux_sym_4014}
  {Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ AuxStruct291 n)} {e : aux_sym_4014 →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (aux_sym_9092 n)} {R : Finset (aux_sym_9092 n)} {F : V n → ℂ}
set_option linter.unusedSectionVars false

def aux_decl_496 (Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ AuxStruct291 n)) (g : AuxNs181 M) (A : ℕ) : Prop :=
  ∀ y, A • y = 0 → Φ g y = y

theorem aux_eq_lem_14462 (h : aux_sym_3574 E θ Φ) (g : AuxNs181 M) {N : ℕ} (hN : N ≠ 0) : ∃ U, aux_decl_536 E θ g.1 N U ∧
    (∀ a : aux_sym_9092 n, N • a ∈ AuxStruct291 n → Φ g a = U a) ∧
      ∀ A, A ∣ N → aux_decl_496 Φ g A → ∀ a, A • a ∈ AuxStruct291 n → U a - a ∈ AuxStruct291 n := by
  obtain ⟨U, u1, aux_sym_8753⟩ := h.law g N hN
  refine ⟨U, u1, aux_sym_8753, ?_⟩
  rintro A ⟨c, rfl⟩ f a ha
  rw [← QuotientAddGroup.eq_iff_sub_mem, ← aux_sym_8753 a (by
    rw [mul_comm, mul_smul]; exact nsmul_mem ha c)]
  exact f _ ((QuotientAddGroup.eq_zero_iff (A • a)).2 ha)

theorem aux_mem_lem_679 {A B : ℕ} (h : A ∣ B) {a : aux_sym_9092 n} (ha : A • a ∈ AuxStruct291 n) : B • a ∈ AuxStruct291 n :=
  MvpolyMatrixNs8.aux_sym_10381 h ha

theorem aux_eq_lem_5400 (h : aux_sym_3574 E θ Φ) {g : AuxNs181 M} {m : ℕ} (hm : m ≠ 0) (f : aux_decl_496 Φ g (2 * m ^ 2))
    {a : aux_sym_9092 n} (ha : m • a ∈ AuxStruct291 n) : g.1 (θ a) = θ a := by
  obtain ⟨U, u1, -, aux_sym_10939⟩ := aux_eq_lem_14462 h g (N := 2 * m ^ 2) (by positivity)
  obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := eq_of_linear_map_lem_24 (h.aux_sym_2332 2 le_rfl) hm (aux_sym_10939 _ dvd_rfl f) ha
  rw [(u1.2 a (aux_mem_lem_679 ⟨2 * m, by ring⟩ ha)).1, y2, (h.aux_sym_2332 2 le_rfl).aux_sym_5201 _ _ aux_sym_2778, h_step_28263, one_mul]

theorem aux_lem_8332 {g : AuxNs181 M} {A : ℕ} (hA : A ≠ 0) (h₁ : aux_decl_496 Φ g A)
    (h₂ : ∀ j, aux_decl_496 Φ g (2 ^ j)) (j : ℕ) : aux_decl_496 Φ g (A * 2 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, e, he⟩ := T.MvpolyMatrixNs24.aux_decl_365 (r := 2) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have e1 : D = x • c • D + y • 2 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [e1, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 2 ^ (k + j) * c = e * (A * 2 ^ j) by
      rw [pow_add]; linear_combination 2 ^ j * he, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 2 ^ (k + j) = 2 ^ k * (A * 2 ^ j) by ring, mul_smul, h, smul_zero])]

theorem number_field_le_lem_7 (h : aux_sym_3574 E θ Φ) {A : ℕ} (hA : A ≠ 0) : ∃ (K : AuxStruct297) (_ : NumberField K) (le : M ≤ K),
    ∀ g : AuxNs181 K, aux_decl_496 Φ (aux_sym_81 le g) A := by
  obtain ⟨S, hS⟩ := h.cont A hA
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set aux_sym_4014)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  exact ⟨M ⊔ IntermediateField.adjoin ℚ (S : Set aux_sym_4014), ⟨⟩, le_sup_left, fun g => hS _ fun t ht =>
    g.2 t (le_sup_right (a := M) (IntermediateField.subset_adjoin _ _ ht))⟩

theorem norm_ne_zero_of_ring_hom_prime_lem_2 (h : aux_sym_3574 E θ Φ) (k : aux_sym_6412 e Ω c E θ) [Fact l.Prime] (h2 : ¬ l ∣ 2)
    (ι : aux_sym_4014 →+* PadicAlgCl l) (u : ∀ g : AuxNs181 M, ringHomPrimeNormDef_7 ι 1 g.1 → ∀ j, aux_decl_496 Φ g (2 ^ j)) :
    ∃ a₀, 2 • a₀ ∈ AuxStruct291 n ∧ θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧
      ∃ b, 2 • b ∈ AuxStruct291 n ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖ := by
  obtain ⟨a₀, z0, aux_sym_4537⟩ := (of_ring_hom_lem_226 (h.aux_sym_2332 2 le_rfl) ι).aux_decl_429 le_rfl (norm_eq_of_prime_lem_11 h2)
    (of_ring_hom_complex_lem_10 k.sg le_rfl e k.aux_sym_5344 ι) fun N aux_sym_3759 => by
      obtain ⟨K, _, le, hK⟩ := number_field_le_lem_7 h (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, h_step_16186, hρ⟩ := AuxNs4764.aux_sym_8326 ι K
      refine ⟨ρ, h_step_16186, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := AuxNs5077.aux_decl_929 K l ι (θ a) fun g hg =>
        aux_eq_lem_5400 h (g := aux_sym_81 le g) (m := N * 2 ^ j) (by positivity) (by
          rw [show 2 * (N * 2 ^ j) ^ 2 = 2 * N ^ 2 * 2 ^ (2 * j) by ring]
          exact aux_lem_8332 (by positivity) (hK g) (u _ hg) _) ha
      by_cases aux_sym_6643 : w = 0
      · left
        simpa [aux_sym_6643] using hw
      · exact Or.inr (hw ▸ hρ w aux_sym_6643)
  obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := (aux_sym_4537 0).2
  rw [zero_add] at aux_sym_6691
  refine ⟨b, aux_sym_8407, fun d => z0 (norm_eq_zero.1 (by rw [← aux_sym_6691, d, map_zero, norm_zero])), ?_⟩
  rwa [aux_sym_6691]

end aux_sym_9917
