import Proofs.NumberField.NumberFieldMatrixComplex2
import Proofs.NumberField.NumberFieldMatrixDetNeZero

namespace aux_sym_9917

open AuxNs1944 aux_sym_1701 AuxNs2092.K Matrix
set_option linter.unusedSectionVars false
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {M : AuxStruct297} [NumberField M]
  {E : ℚ → aux_sym_4014} {θ : aux_sym_9092 n → aux_sym_4014} {Φ : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n ⧸ aux_sym_1701.AuxStruct291 n)} {θ' : aux_sym_9092 n' → aux_sym_4014}
  {Φ' : AuxNs181 M →* AddMonoid.End (aux_sym_9092 n' ⧸ aux_sym_1701.AuxStruct291 n')} {e : aux_sym_4014 →+* ℂ} {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}
section
omit [DecidableEq n] [DecidableEq n']

noncomputable def linearMapDef_76 (l : ℝ →ₗ[ℚ] ℚ) : V n →ₗ[ℚ] aux_sym_9092 n := (l.compLeft n).prodMap (l.compLeft n)

noncomputable def linearMapDef_117 : aux_sym_9092 n →ₗ[ℚ] V n := (AddMonoidHom.mk' aux_sym_152 aux_eq_lem_12072).toRatLinearMap

omit [Fintype n] in
theorem eq_of_linear_map_lem_86 (l : ℝ →ₗ[ℚ] ℚ) (t : ℝ) (a : aux_sym_9092 n) : linearMapDef_76 l (t • aux_sym_152 a) = l t • a := by
  have : ∀ q : ℚ, l (t * q) = l t * q := fun q => by
    rw [mul_comm t, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  ext i <;> simp [linearMapDef_76, aux_sym_152, this]

omit [Fintype n] in
theorem aux_eq_lem_6348 {x y : V n} (h : ∀ l, linearMapDef_76 l x = linearMapDef_76 l y) : x = y := by
  have : ∀ s t : ℝ, (∀ l : ℝ →ₗ[ℚ] ℚ, l s = l t) → s = t := fun s t e => sub_eq_zero.1
    ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by rw [map_sub, e, sub_self])
  exact Prod.ext (funext fun i => this _ _ fun l => congrFun (congrArg Prod.fst (h l)) i)
    (funext fun i => this _ _ fun l => congrFun (congrArg Prod.snd (h l)) i)

theorem aux_eq_lem_6265 : ∃ (b : Module.Basis (n ⊕ n) ℝ (V n)) (b' : Module.Basis (n ⊕ n) ℚ (aux_sym_9092 n)),
    (∀ i, aux_sym_152 (b' i) = b i) ∧ ∀ a ∈ aux_sym_1701.AuxStruct291 n, ∀ i, ∃ z : ℤ, b'.repr a i = z := by
  classical
  refine ⟨(Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n), (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n),
    fun i => ?_, fun a ha i => ?_⟩
  · rcases i with i | i <;> ext j <;> simp [aux_sym_152, Pi.single_apply, apply_ite]
  · obtain ⟨l, rfl⟩ := AuxNs4764.aux_iff_lem_550.1 ha
    rcases i with i | i <;> simp

theorem aux_lem_4100 {p : V n → Prop} (h₀ : p 0) (h₁ : ∀ x y, p x → p y → p (x + y))
    (h₂ : ∀ (t : ℝ) a, p (t • aux_sym_152 a)) (x) : p x := by
  obtain ⟨b, b', e, -⟩ := aux_eq_lem_6265 (n := n)
  rw [← b.sum_repr x]
  exact Finset.sum_induction _ p h₁ h₀ fun i _ => e i ▸ h₂ _ _

theorem linear_map_eq_lem_12 (φ : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n') : ∃ φ' : V n →ₗ[ℝ] V n', (∀ a, φ' (aux_sym_152 a) = aux_sym_152 (φ a)) ∧
    ∀ l x, linearMapDef_76 l (φ' x) = φ (linearMapDef_76 l x) := by
  obtain ⟨b, b', e, -⟩ := aux_eq_lem_6265 (n := n)
  have k : ∀ a, b.constr ℝ (fun i => aux_sym_152 (φ (b' i))) (aux_sym_152 a) = aux_sym_152 (φ a) := LinearMap.congr_fun (b'.ext
    (f₁ := ((b.constr ℝ fun i => aux_sym_152 (φ (b' i))).restrictScalars ℚ).comp linearMapDef_117)
    (f₂ := linearMapDef_117.comp φ) fun i => by
      change b.constr ℝ _ (aux_sym_152 (b' i)) = _
      rw [e, b.constr_basis]
      rfl)
  refine ⟨_, k, fun l => aux_lem_4100 (by simp) (fun x y p q => by simp only [map_add, p, q])
    fun t a => ?_⟩
  rw [map_smul, k, eq_of_linear_map_lem_86, eq_of_linear_map_lem_86, map_smul]

end

structure AuxNs5037 (Ω : Matrix n n ℂ) (P : V n ≃ₗ[ℝ] (n → ℂ)) (J : V n →ₗ[ℝ] V n)
    (j : (ℝ →ₗ[ℚ] ℚ) → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n) : Prop where
  p : ∀ a, P a = aux_sym_5201 Ω a
  i : ∀ a, P (J a) = Complex.I • P a
  j : ∀ l a, j l a = linearMapDef_76 l (J (aux_sym_152 a))
  adj : ∀ a b, sym (J a) b = sym (J b) a
  pos : ∀ a ≠ 0, 0 < sym (J a) a

theorem aux_sym_1873 (h : aux_sym_4990 Ω) : ∃ P J j, AuxNs5037 Ω P J j := by
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  obtain ⟨J, aux_sym_7167, aux_sym_4350, aux_sym_725⟩ := complex_ne_zero_lem_39 h
  rw [← hP] at aux_sym_7167
  let J' : V n →ₗ[ℝ] V n := ⟨⟨J, fun a b => P.injective (by simp only [aux_sym_7167, map_add, smul_add])⟩,
    fun t a => P.injective (by simp only [aux_sym_7167, map_smul, RingHom.id_apply]; exact smul_comm _ _ _)⟩
  exact ⟨P.toLinearEquiv, J', fun l => linearMapDef_76 l ∘ₗ J'.restrictScalars ℚ ∘ₗ linearMapDef_117, congrFun hP, aux_sym_7167,
    fun _ _ => rfl, fun a b => (aux_sym_4350 a b).2, aux_sym_725⟩

variable {P : V n ≃ₗ[ℝ] (n → ℂ)} {J : V n →ₗ[ℝ] V n} {j : (ℝ →ₗ[ℚ] ℚ) → aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n}
  {P' : V n' ≃ₗ[ℝ] (n' → ℂ)} {J' : V n' →ₗ[ℝ] V n'} {j' : (ℝ →ₗ[ℚ] ℚ) → aux_sym_9092 n' →ₗ[ℚ] aux_sym_9092 n'}

theorem AuxNs5037.aux_sym_378 (h : AuxNs5037 Ω P J j) (h' : AuxNs5037 Ω' P' J' j') {φ : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n'} :
    matrixComplexDef_58 Ω Ω' φ ↔ ∀ l a, φ (j l a) = j' l (φ a) := by
  obtain ⟨φ', p, q⟩ := linear_map_eq_lem_12 φ
  constructor
  · rintro ⟨N, hN⟩ l a
    have : ∀ x, P' (φ' x) = N *ᵥ P x := aux_lem_4100 (by simp)
      (fun x y p q => by simp only [map_add, p, q, mulVec_add]) fun t a => by
        rw [map_smul, map_smul, map_smul, mulVec_smul, p, h.p, h'.p, hN]
    rw [h.j, h'.j, ← q, ← p]
    refine congrArg _ (P'.injective ?_)
    rw [this, h.i, h'.i, this, mulVec_smul]
  · intro k
    have c : ∀ x, φ' (J x) = J' (φ' x) := aux_lem_4100 (by simp)
      (fun x y p q => by simp only [map_add, p, q]) fun t a => by
        simp only [map_smul]
        exact congrArg _ (aux_eq_lem_6348 fun l => by rw [q, ← h.j, k, h'.j, p])
    have c' : ∀ z, P' (φ' (P.symm (Complex.I • z))) = Complex.I • P' (φ' (P.symm z)) := fun z => by
      rw [← h'.i, ← c]
      refine congrArg _ (congrArg _ (P.injective ?_))
      rw [h.i, P.apply_symm_apply, P.apply_symm_apply]
    let f : (n → ℂ) →ₗ[ℂ] n' → ℂ := ⟨⟨fun z => P' (φ' (P.symm z)), fun _ _ => by
      simp only [map_add]⟩, fun s z => by
        have e : ∀ {m : Type} (z : m → ℂ), s • z = s.re • z + s.im • Complex.I • z := fun z => by
          funext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
          linear_combination (-z i) * Complex.re_add_im s
        simp only [RingHom.id_apply]
        rw [e, e]
        simp only [map_add, map_smul, c']⟩
    refine ⟨LinearMap.toMatrix' f, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← h.p, ← h'.p, ← p]
    exact congrArg _ (congrArg _ (P.symm_apply_apply _).symm)

end aux_sym_9917
