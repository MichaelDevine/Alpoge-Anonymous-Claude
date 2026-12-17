import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace75

noncomputable section
namespace aux_sym_5167.AuxNs99.AuxNs4949
open aux_sym_6463.V WithZero AuxNs2369 AuxNs2369.AuxNs409 AuxNs2369.aux_sym_126 aux_sym_5586
open scoped Classical

namespace DerivationNs
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] [aux_sym_6047 K L] (x : aux_sym_360 K L)

theorem aux_lem_15202 {f : L} (h : x.1 f ≤ 1) (n : ℕ) : x.ev (f ^ n) = x.ev f ^ n := by
  obtain ⟨φ, e⟩ := x.aux_eq_lem_7928
  exact (e (⟨f, h⟩ ^ n)).symm.trans ((map_pow φ _ n).trans (congrArg (· ^ n) (e ⟨f, h⟩)))

theorem le_of_derivation_lem_98 {d : Derivation K L L} (d0 : d ≠ 0) {τ u : L} (hτ : x.aux_sym_61 τ = 1) (hu : x.aux_sym_61 u = 1) :
    x.1 (d τ / d u) ≤ 1 ∧ x.ev (d τ / d u) = x.ev (τ / u) := by
  obtain ⟨u0, aux_sym_538⟩ := aux_ne_zero_lem_606 x hu
  obtain ⟨du, h_step_45665⟩ := ne_zero_of_derivation_lem_38 d0 x hu
  have aux_sym_3055 : x.1 (τ / u) ≤ 1 := by
    rw [map_div₀, (aux_ne_zero_lem_606 x hτ).2, aux_sym_538]
    exact div_self_le_one _
  have e : d τ / d u = τ / u + u * (d (τ / u) / d u) := by
    have : d τ = d (τ / u * u) := by rw [div_mul_cancel₀ _ u0]
    rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_cancel_right₀ _ du, mul_div_assoc]
  have s : x.1 (u * (d (τ / u) / d u)) < 1 := by
    rw [map_mul]
    refine mul_lt_one_of_lt_of_le ((x.aux_lem_281 u0).1 (by omega)) ?_
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 du)), h_step_45665]
    exact aux_sym_10098 d x aux_sym_3055
  rw [e, x.aux_sym_3258 aux_sym_3055 s.le, (x.aux_iff_lem_914 s.le).2 s, add_zero]
  exact ⟨x.1.map_add_le aux_sym_3055 s.le, rfl⟩

theorem aux_sym_5199 {n : ℕ} {A : Fin n → L} {a : Fin n → K} (h : aux_decl_898 x.1.valuationSubring A a) {i : Fin n}
    (hi : ∀ i', x.1.valuationSubring.valuation (A i') ≤ x.1.valuationSubring.valuation (A i)) :
    ∃ μ, x.1 (μ * A i) = 1 ∧ ∀ i', x.1 (μ * A i') ≤ 1 ∧ x.ev (μ * A i') = a i' := by
  obtain ⟨a0, μ, hμ⟩ := h
  have q := x.1.isEquiv_valuation_valuationSubring
  have k : ∀ i', x.1 (μ * A i') ≤ 1 ∧ x.ev (μ * A i') = a i' := fun i' =>
    have := q.lt_one_iff_lt_one.2 (hμ i')
    ⟨le_of_alg_hom_lem_39 x this, x.aux_sym_4299 this⟩
  obtain ⟨i', h'⟩ := Function.ne_iff.1 a0
  refine ⟨μ, le_antisymm (k i).1 ?_, k⟩
  have : 1 ≤ x.1 (μ * A i') := not_lt.1 fun c => h' ((k i').2.symm.trans ((x.aux_iff_lem_914 c.le).2 c))
  refine this.trans ?_
  rw [map_mul, map_mul]
  exact mul_le_mul' le_rfl ((q _ _).2 (hi i'))

end DerivationNs
open DerivationNs

theorem aux_lem_33217 (_h : AuxStruct321) : AuxNs4949.derivationDef_76 := by
  intro K L _ _ _ _ _ _ Φ d S x τ a b hτ ⟨t0, i₀, j₀, hi, hj, e⟩ aux_sym_5026 aux_sym_8370
  obtain ⟨μ, μ1, hμ⟩ := aux_sym_5199 x aux_sym_5026 hi
  obtain ⟨ν, aux_sym_5277, hν⟩ := aux_sym_5199 x aux_sym_8370 hj
  have d0 : d ≠ 0 := fun c => t0 (by simp [c])
  have h_step_5294 : ν ≠ 0 := fun c => by simp [c] at aux_sym_5277
  rw [← map_pow, ← map_mul] at e
  have e' := x.1.isEquiv_valuation_valuationSubring.eq_iff.2 e
  have one : x.1 (d τ ^ Φ.k * μ / ν) = 1 := by
    have : x.1 (d τ ^ Φ.k * μ / ν) * x.1 (ν * S.B j₀) = 1 := by
      rw [← map_mul, ← mul_assoc, div_mul_cancel₀ _ h_step_5294, mul_right_comm, map_mul, ← e', ← map_mul, mul_comm, μ1]
    rwa [aux_sym_5277, mul_one] at this
  refine ⟨x.ev (d τ ^ Φ.k * μ / ν), fun c => ((x.aux_iff_lem_914 one.le).1 c).ne one, ?_⟩
  rintro u β hu ⟨i, a0, aux_sym_1480⟩
  refine ⟨i, fun j => ⟨_, (aux_sym_1480 j).2, ?_⟩⟩
  obtain ⟨r, aux_sym_5656⟩ := le_of_derivation_lem_98 x d0 hτ hu
  have du := (ne_zero_of_derivation_lem_38 d0 x hu).1
  have p1 : x.1 (d u ^ Φ.k * S.B j / S.A i * (μ * S.A i)) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' (aux_sym_1480 j).1 (hμ i).1
  have p2 : x.1 ((d τ / d u) ^ Φ.k) ≤ 1 := by rw [map_pow]; exact pow_le_one' r _
  rw [← (hν j).2, ← (hμ i).2, ← aux_sym_5656, ← aux_lem_15202 x r, ← x.aux_sym_3137 one.le (hν j).1, ← x.aux_sym_3137 (aux_sym_1480 j).1 (hμ i).1,
    ← x.aux_sym_3137 p1 p2]
  congr 1
  rw [div_pow]
  field_simp

end aux_sym_5167.AuxNs99.AuxNs4949
