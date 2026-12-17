import Proofs.NumberField.NumberFieldMatrixLinearMapEq6
import Proofs.Matrix.MatrixLinearMapRingHomNeZero
import Proofs.IntermediateField.IntermediateFieldNumberField3

open Module Matrix AuxNs2092.K aux_sym_1701 aux_sym_9917
open AuxNs1944 hiding aux_sym_4014
open IntermediateFieldNumberFieldNs10 (aux_sym_4014)
open scoped InnerProductSpace
noncomputable section
namespace aux_sym_4240

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AuxStruct297} [NumberField M] {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014}
section
variable (q : n ≃ n')

def aux_sym_9299 (a : V n') : V n := (a.1 ∘ q, a.2 ∘ q)

def aux_sym_816 : aux_sym_9092 n' →ₗ[ℚ] aux_sym_9092 n where
  toFun a := (a.1 ∘ q, a.2 ∘ q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem aux_eq_lem_1456 (a : V n) : aux_sym_9299 q (aux_sym_9299 q.symm a) = a := by ext <;> simp [aux_sym_9299]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem aux_eq_lem_9121 (a : aux_sym_9092 n) : aux_sym_816 q (aux_sym_816 q.symm a) = a := by ext <;> simp [aux_sym_816]

omit [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] in
theorem aux_mem_lem_990 {a : aux_sym_9092 n'} (h : a ∈ AuxStruct291 n') : aux_sym_816 q a ∈ AuxStruct291 n :=
  ⟨fun i _ => h.1 (q i) trivial, fun i _ => h.2 (q i) trivial⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem aux_eq_lem_10366 (a b : V n') : sym (aux_sym_9299 q a) (aux_sym_9299 q b) = sym a b := by
  simp only [sym, aux_sym_9299, comp_equiv_dotProduct_comp_equiv]

omit [DecidableEq n] [DecidableEq n'] in
theorem aux_eq_lem_918 (a b : aux_sym_9092 n') : aux_sym_4960 (aux_sym_816 q a) (aux_sym_816 q b) = aux_sym_4960 a b :=
  congrArg₂ (· - ·) (comp_equiv_dotProduct_comp_equiv _ _ q) (comp_equiv_dotProduct_comp_equiv _ _ q)

omit [DecidableEq n] [DecidableEq n'] in
theorem aux_eq_lem_8492 (Ω : Matrix n' n' ℂ) (x : n' → ℂ) : Ω.submatrix q q *ᵥ (x ∘ q) = (Ω *ᵥ x) ∘ q := by
  rw [submatrix_mulVec_equiv]
  congr 2
  funext i
  simp

omit [DecidableEq n] [DecidableEq n'] in
theorem eq_of_matrix_complex_lem_287 (Ω : Matrix n' n' ℂ) (a : V n') : aux_sym_5201 (Ω.submatrix q q) (aux_sym_9299 q a) = aux_sym_5201 Ω a ∘ q :=
  congrArg (· + aux_sym_822 a.2 ∘ q) (aux_eq_lem_8492 q Ω (aux_sym_822 a.1))

omit [DecidableEq n] [DecidableEq n'] in
theorem eq_of_matrix_complex_lem_23 (Ω : Matrix n' n' ℂ) (a : V n') :
    aux_sym_822 (aux_sym_9299 q a).1 ⬝ᵥ aux_sym_5201 (Ω.submatrix q q) (aux_sym_9299 q a) = aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a := by
  rw [eq_of_matrix_complex_lem_287]
  exact comp_equiv_dotProduct_comp_equiv (aux_sym_822 a.1) (aux_sym_5201 Ω a) q

omit [DecidableEq n] [DecidableEq n'] in
theorem eq_of_matrix_complex_lem_292 (Ω : Matrix n' n' ℂ) (a : V n') : aux_sym_4578 (Ω.submatrix q q) (aux_sym_9299 q a) = aux_sym_4578 Ω a := by
  rw [aux_sym_4578, aux_sym_4578, eq_of_matrix_complex_lem_23, eq_of_matrix_complex_lem_287]
  congr 1
  unfold AuxNs2092.K.aux_sym_153
  rw [← (Equiv.arrowCongr q.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun l => congrArg ex ?_
  rw [← comp_equiv_dotProduct_comp_equiv (fun i => (l i : ℂ)) _ q]
  congr 1
  exact congrArg (· + 2 • (aux_sym_5201 Ω a ∘ q)) (aux_eq_lem_8492 q Ω fun i => (l i : ℂ))

theorem aux_lem_14191 (h : aux_sym_4990 Ω') : aux_sym_4990 (Ω'.submatrix q q) :=
  ⟨h.1.submatrix q, h.2.submatrix q.injective⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem of_complex_lem_850 {F : V n' → ℂ} (h : aux_sym_4509 Ω' (AuxStruct291 n') F) :
    aux_sym_4509 (Ω'.submatrix q q) (AuxStruct291 n) fun a => F (aux_sym_9299 q.symm a) := by
  obtain ⟨⟨f, f1, f2⟩, s⟩ := h
  refine ⟨⟨fun z => f (z ∘ q.symm), f1.comp (differentiable_pi.2 fun i => by fun_prop),
    fun a => ?_⟩, fun b hb => ?_⟩
  · obtain ⟨a, rfl⟩ : ∃ x, a = aux_sym_9299 q x := ⟨_, (aux_eq_lem_1456 q a).symm⟩
    have := aux_eq_lem_1456 q.symm a
    rw [Equiv.symm_symm] at this
    simp only [this, eq_of_matrix_complex_lem_23, f2]
    rw [eq_of_matrix_complex_lem_287]
    congr 2
    funext i
    simp
  · refine (s _ (aux_mem_lem_990 q.symm hb)).imp fun ε k => ⟨k.1, funext fun a => ?_⟩
    have := congrFun k.2 (aux_sym_9299 q.symm a)
    simp only [aux_sym_79, Pi.smul_apply] at this ⊢
    rw [← this, ← aux_eq_lem_10366 q.symm]
    rfl

end

theorem linear_map_ne_zero_of_complex_lem_4 (h : aux_sym_4990 Ω) (σ : RingAut ℂ) : ∃ Ω' F, aux_sym_4990 Ω' ∧ aux_sym_4509 Ω' (AuxStruct291 n) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n, (∀ l ∈ AuxStruct291 n, U l ∈ AuxStruct291 n) ∧ ∀ a, N • a ∈ AuxStruct291 n →
      σ (aux_sym_4578 Ω (aux_sym_152 a)) = F (aux_sym_152 (U a)) ∧
        ∀ b, N • b ∈ AuxStruct291 n → σ (ex (aux_sym_4960 a b : ℚ)) = ex (aux_sym_4960 (U a) (U b) : ℚ) := by
  let q := Fintype.equivFin n
  obtain ⟨Ω', F, s, f, k⟩ := aux_sym_9917.J.linear_map_ne_zero_of_complex_lem_3 (aux_lem_14191 q.symm h) σ
  refine ⟨_, _, aux_lem_14191 q s, of_complex_lem_850 q f, fun N hN => ?_⟩
  obtain ⟨U, u1, aux_sym_8753⟩ := k N hN
  have m : ∀ a, N • a ∈ AuxStruct291 n → N • aux_sym_816 q.symm a ∈ AuxStruct291 _ := fun a ha => by
    rw [← map_nsmul]
    exact aux_mem_lem_990 _ ha
  refine ⟨aux_sym_816 q ∘ₗ U ∘ₗ aux_sym_816 q.symm, fun l hl => aux_mem_lem_990 _ (u1 _ (aux_mem_lem_990 _ hl)), fun a ha =>
    ⟨?_, fun b hb => ?_⟩⟩
  · rw [← eq_of_matrix_complex_lem_292 q.symm]
    refine (aux_sym_8753 _ (m a ha)).1.trans (congrArg F ?_)
    exact (aux_eq_lem_1456 q.symm _).symm
  · rw [← aux_eq_lem_918 q.symm, (aux_sym_8753 _ (m a ha)).2 _ (m b hb)]
    simp only [LinearMap.comp_apply, aux_eq_lem_918]

theorem of_complex_lem_636 {c : ℂ} {θ : aux_sym_9092 n → aux_sym_4014} {Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ AuxStruct291 n)}
    (h : aux_sym_6412 e Ω c ε θ) (k : aux_sym_9917.Lw ε θ Φ)
    (u : ∃ m, ∀ g : AuxNs181 M, ringHomPrimeDef_5 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    aux_sym_3574 ε θ Φ := by
  have hc : c ≠ 0 := left_ne_zero_of_mul (aux_ne_zero_lem_413 h 0).choose_spec
  refine ⟨fun r hr => AuxNs5024.aux_lem_51 e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.aux_sym_5344] using aux_lem_20576 h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable aux_sym_4014 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ aux_sym_4014 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ aux_sym_4014).trans (by simp))
  obtain ⟨σ, hσ⟩ := aux_eq_lem_4319 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, aux_sym_2616⟩ := linear_map_ne_zero_of_complex_lem_4 h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [aux_sym_79, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (aux_sym_2616 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.aux_sym_5344, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end aux_sym_4240

end
