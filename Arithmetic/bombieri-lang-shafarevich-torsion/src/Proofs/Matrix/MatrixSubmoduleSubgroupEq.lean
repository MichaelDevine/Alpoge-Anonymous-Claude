import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixLinearMapSubgroupIff

namespace AuxNs4304.AuxNs98.AuxNs3325

open AuxNs2092.K aux_sym_1701 Matrix AuxNs3983

variable {g k q r : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : AuxNs3983 g k Γ} {σ : Γ} {F F' : V (Fin g) → ℂ}

theorem aux_eq_lem_2541 (Ω : Matrix (Fin g) (Fin g) ℂ) (x y : V (Fin g)) : aux_sym_5201 Ω (x - y) = aux_sym_5201 Ω x - aux_sym_5201 Ω y := by
  have c (u v : Fin g → ℝ) : aux_sym_822 (u - v) = aux_sym_822 u - aux_sym_822 v := funext fun i => by simp [aux_sym_822]
  simp only [aux_sym_5201, Prod.fst_sub, Prod.snd_sub, c, mulVec_sub]
  abel

theorem aux_eq_lem_8546 (h : AuxNs3529 X.Ω X.lattice q F) {l : aux_sym_9092 (Fin g)} (hl : l ∈ X.lattice)
    (x : V (Fin g)) : F (x + aux_sym_152 l) = (ex ((q : ℝ) * sym (aux_sym_152 l) x))⁻¹ * F x := by
  rw [← congrFun (h.2 l hl) x, aux_sym_79, inv_mul_cancel_left₀ (aux_sym_6445.aux_ne_zero_lem_866 _)]

theorem aux_lem_12557 (r₀ : r ≠ 0) (hr : Even r) (h : AuxNs3529 X.Ω X.lattice (r ^ 2) F)
    (h' : AuxNs3529 X.Ω X.lattice (r ^ 2) F') (c : AuxNs2310 (σ⁻¹).1 (X.action σ⁻¹) F F') :
    AuxNs2310 σ.1 (X.action σ) F' F := by
  obtain ⟨F'', h'', c'⟩ := aux_lem_28993 σ r₀ hr h'
  have t := aux_lem_10261 h' h'' c c'
  rw [mul_inv_cancel] at t
  rwa [aux_eq_lem_12338 h'' h t (aux_lem_13455 h)] at c'

theorem aux_lem_25906 (r₀ : r ≠ 0) (hr : Even r) (h : AuxNs3529 X.Ω X.lattice (r ^ 2) F') :
    ∃ F, AuxNs3529 X.Ω X.lattice (r ^ 2) F ∧ AuxNs2310 σ.1 (X.action σ) F F' := by
  obtain ⟨F, hF, c⟩ := aux_lem_28993 σ⁻¹ r₀ hr h
  exact ⟨F, hF, aux_lem_12557 r₀ hr h hF c⟩

theorem aux_lem_9204 {a a' p p' : V (Fin g)} (h : X.auxDef_8468 σ a a') (hp : p ∈ X.auxDef_170)
    (hp' : p' ∈ X.auxDef_170) : X.auxDef_8468 σ (a + p) (a' + p') := by
  obtain ⟨l, hl, rfl⟩ := AuxNs4304.AuxNs3983.aux_iff_lem_123.1 hp
  obtain ⟨l', hl', rfl⟩ := AuxNs4304.AuxNs3983.aux_iff_lem_123.1 hp'
  intro r r₀ hr
  obtain ⟨κ, aux_sym_6518, hκ⟩ := h r r₀ hr
  refine ⟨σ.1 (ex (((r ^ 2 : ℕ) : ℝ) * sym (aux_sym_152 l) a))⁻¹ * κ * ex (((r ^ 2 : ℕ) : ℝ) * sym (aux_sym_152 l') a'),
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero (aux_sym_6445.aux_ne_zero_lem_866 _))) aux_sym_6518) (aux_sym_6445.aux_ne_zero_lem_866 _),
    fun F F' hF hF' c => ?_⟩
  rw [aux_eq_lem_8546 hF hl, aux_eq_lem_8546 hF' hl', map_mul, hκ F F' hF hF' c, map_inv₀,
    mul_assoc _ (ex _) _, mul_inv_cancel_left₀ (aux_sym_6445.aux_ne_zero_lem_866 _), mul_assoc]

theorem aux_mem_lem_2509 (hE : AuxNs3075) {b a' b' : V (Fin g)} (h : X.auxDef_8468 σ b a') (h' : X.auxDef_8468 σ b b') :
    b' - a' ∈ X.auxDef_170 := by
  obtain ⟨m, ψ, f, Λ, span, emb, h_step_32513, hψ⟩ := hE _ _ _ X
  obtain ⟨κ, aux_sym_6518, hκ⟩ := h 16 (by norm_num) (by decide)
  obtain ⟨μ, μ₀, hμ⟩ := h' 16 (by norm_num) (by decide)
  have form (i : Fin m) : AuxNs3529 X.Ω X.lattice (16 ^ 2) (ψ i) := by
    have : ψ i ∈ matrixSubmoduleComplexDef_3 X.Ω X.lattice (16 ^ 2) := span ▸ Submodule.subset_span ⟨i, rfl⟩
    exact this
  have prop : (ψ · a') = (μ / κ) • (ψ · b') := funext fun i => by
    obtain ⟨F, hF, c⟩ := aux_lem_25906 (r := 16) (σ := σ) (by norm_num) (by decide) (form i)
    have e := (hκ F (ψ i) hF (form i) c).symm.trans (hμ F (ψ i) hF (form i) c)
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination e
  obtain ⟨ν, h_step_20693, hν⟩ := hψ a'
  obtain ⟨ν', h_step_50114, hν'⟩ := hψ b'
  have fib : aux_sym_5201 X.Ω a' - aux_sym_5201 X.Ω b' ∈ Λ := (emb.fibre _ _).1 ⟨ν⁻¹ * (μ / κ) * ν', by
    rw [mul_smul, mul_smul, ← hν', ← prop, hν, inv_smul_smul₀ h_step_20693]⟩
  rw [← aux_eq_lem_2541, h_step_32513] at fib
  simpa using neg_mem fib

theorem aux_lem_6728 {a a' : aux_sym_9092 (Fin g)} (q : ℕ) (ha : X.action σ a = a') : ∃ c : ℂ, c ≠ 0 ∧ ∀ F F',
    AuxNs3529 X.Ω X.lattice q F' → AuxNs2310 σ.1 (X.action σ) F F' → σ.1 (F (aux_sym_152 a)) = c * F' (aux_sym_152 a') := by
  obtain ⟨n, n₀, hn⟩ := X.aux_ne_zero_lem_470 a
  have m₁ : 2 * n ≠ 0 := mul_ne_zero two_ne_zero n₀
  obtain ⟨a'', h⟩ := aux_lem_10226 (X := X) σ m₁ a
  have h₁ := AuxNs3684.aux_sym_339 m₁ (one_dvd _) h
  rw [AuxNs3684, Nat.cast_one, inv_one, one_smul, one_smul, ha] at h₁
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ X.lattice, a'' = a' + l := ⟨_, QuotientAddGroup.eq.1 h₁, (add_neg_cancel_left _ _).symm⟩
  refine ⟨(ex ((q : ℝ) * sym (aux_sym_152 l) (aux_sym_152 a')))⁻¹, inv_ne_zero (aux_sym_6445.aux_ne_zero_lem_866 _), fun F F' h' c => ?_⟩
  rw [aux_eq_lem_2603 h' c n₀ hn h, aux_eq_lem_8864, aux_eq_lem_8546 h' hl]

end AuxNs4304.AuxNs98.AuxNs3325

namespace AuxNs4304.AuxNs98

open AuxNs2092.K AuxNs3983 AuxNs3325

theorem aux_sym_10546 : AuxNs3075 → AuxNs3325 := by
  intro hE g k Γ X σ
  refine ⟨fun a a' b b' h hb => ⟨fun h' => ?_, fun hp => ?_⟩, fun a a' e r r₀ hr => ?_, fun a a' h r r₀ hr => ?_⟩
  · have s := aux_lem_9204 h hb (zero_mem _)
    rw [add_sub_cancel, add_zero] at s
    exact aux_mem_lem_2509 hE s h'
  · have s := aux_lem_9204 h hb hp
    rwa [add_sub_cancel, add_sub_cancel] at s
  · obtain ⟨c, c₀, hc⟩ := aux_lem_6728 (r ^ 2) e
    exact ⟨c, c₀, fun F F' _ h' aux_sym_4629 => hc F F' h' aux_sym_4629⟩
  · obtain ⟨κ, aux_sym_6518, hκ⟩ := h r r₀ hr
    refine ⟨(σ⁻¹).1 κ⁻¹, (map_ne_zero _).2 (inv_ne_zero aux_sym_6518), fun F F' hF hF' c => ?_⟩
    have e := hκ F' F hF' hF (aux_lem_12557 r₀ hr hF hF' c)
    have e' : F a' = κ⁻¹ * σ.1 (F' a) := by rw [e, inv_mul_cancel_left₀ aux_sym_6518]
    rw [e', map_mul]
    congr 1
    show σ.1.symm (σ.1 (F' a)) = F' a
    exact σ.1.symm_apply_apply _

end AuxNs4304.AuxNs98
