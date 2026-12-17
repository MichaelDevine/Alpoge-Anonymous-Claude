module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.General.AuxModule153
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Galois.GaloisNumberFieldPolyLe2
public import Proofs.Galois.GaloisNumberFieldAlgHom18

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs175

def aux_decl_96 (p : aux_sym_360 L) (τ : L ≃ₐ[ℚ] L) : aux_sym_360 L :=
  ⟨⟨p.1.P, p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)⟩, p.2⟩

theorem eq_of_alg_hom_lem_138 (p : aux_sym_360 L) (τ : L ≃ₐ[ℚ] L) (a : 𝓞 L) : (aux_decl_96 p τ).1.ι a = p.1.ι (τ • a) := rfl

theorem ring_hom_alg_hom_eq_lem_12 (p : aux_sym_360 L) (τ : L ≃ₐ[ℚ] L) :
    (aux_decl_96 p τ).1.aux_decl_50 = RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) := rfl

theorem ring_hom_card_eq_of_alg_hom_lem (p : aux_sym_360 L) (τ : L ≃ₐ[ℚ] L) :
    Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Nat.card (𝓞 L ⧸ (aux_decl_96 p τ).1.aux_decl_50) := by
  have hr : (aux_decl_96 p τ).1.ι.range = p.1.ι.range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨τ • x, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨τ⁻¹ • x, ?_⟩
      rw [eq_of_alg_hom_lem_138, smul_inv_smul]
  calc Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Nat.card p.1.ι.range :=
        Nat.card_congr (RingHom.quotientKerEquivRange p.1.ι).toEquiv
    _ = Nat.card (aux_decl_96 p τ).1.ι.range := (congrArg (fun S : Subring (aux_sym_7243 (aux_decl_96 p τ).1.P) => Nat.card S) hr).symm
    _ = Nat.card (𝓞 L ⧸ (aux_decl_96 p τ).1.aux_decl_50) :=
        (Nat.card_congr (RingHom.quotientKerEquivRange (aux_decl_96 p τ).1.ι).toEquiv).symm

theorem ne_of_alg_hom_lem_7 (σ : L ≃ₐ[ℚ] L) {a : 𝓞 L} (ha : ∀ n : ℤ, a = (n : 𝓞 L) → 0 ≤ n) (n : ℤ)
    (hn : n < 0) : σ • a ≠ (n : 𝓞 L) := by
  intro h
  have h_step_11397 : σ • ((n : ℤ) : 𝓞 L) = (n : 𝓞 L) := map_intCast (MulSemiringAction.toRingHom _ _ σ) n
  rw [← h_step_11397] at h
  have := ha n (MulAction.injective σ h)
  omega

theorem eq_of_ring_hom_alg_hom_lem_19 (p : aux_sym_360 L) {τ τ' : L ≃ₐ[ℚ] L}
    (aux_sym_5181 : RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')))
    {a b : 𝓞 L} (h : p.1.ι (τ' • a) = p.1.ι (τ' • b)) : p.1.ι (τ • a) = p.1.ι (τ • b) := by
  have h1 : a - b ∈ RingHom.ker (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) :=
    (RingHom.sub_mem_ker_iff (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))).2 h
  rw [← aux_sym_5181] at h1
  exact (RingHom.sub_mem_ker_iff (p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ))).1 h1

theorem ideal_le_of_alg_hom_lem (E : AuxNs3964 L) (τ : L ≃ₐ[ℚ] L) :
    (Ideal.absNorm (aux_decl_96 E.p τ).1.aux_decl_50 : ℝ) ≤ E.Z := by
  obtain ⟨hN, -, hfd⟩ := AuxNs305.AuxNs6869.finrank_ideal_le_lem_7 (aux_decl_96 E.p τ)
  have hd : Module.finrank ℚ L = Fintype.card E.w.D := Module.finrank_eq_card_basis E.w.b
  have hP1 : (1 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.p.1.P.2.one_lt.le
  rw [hN]
  push_cast
  calc ((E.p.1.P : ℕ) : ℝ) ^ aux_sym_504 L (aux_decl_96 E.p τ).1.P (aux_decl_96 E.p τ).1.aux_decl_50
      ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_right₀ hP1 (hd ▸ hfd)
    _ ≤ E.Z := E.pow_le

theorem aux_le_lem_1132 (E : AuxNs3964 L) : ((E.p.1.P : ℕ) : ℝ) ≤ E.Z := by
  have hd : Module.finrank ℚ L = Fintype.card E.w.D := Module.finrank_eq_card_basis E.w.b
  have hP1 : (1 : ℝ) ≤ (E.p.1.P : ℕ) := by exact_mod_cast E.p.1.P.2.one_lt.le
  have h_step_21006 : 1 ≤ Fintype.card E.w.D := by rw [← hd]; exact Module.finrank_pos
  calc ((E.p.1.P : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ 1 := (pow_one _).symm
    _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_right₀ hP1 h_step_21006
    _ ≤ E.Z := E.pow_le

theorem aux_le_lem_2641 (E : AuxNs3964 L) {k : ℕ} (hk : k ≤ 10) : E.w.aux_sym_9065 ^ k ≤ E.Z := by
  have hc1 : 1 ≤ E.w.aux_sym_9065 := (AuxNs263.of_galois_number_field_lem_11 E.w.fld_2853 1).one_le
  exact le_trans (pow_le_pow_right₀ hc1 hk) E.aux_sym_5715

theorem aux_le_lem_4213 (E : AuxNs3964 L) (hE : E.AuxNs149 1) : 1 ≤ E.Z ∧ E.Z ≤ E.sc.T := by
  refine ⟨le_trans (by norm_num) E.aux_sym_5516, ?_⟩
  simpa using hE.2.1

theorem aux_lem_4669 {D : Type} [Fintype D] (b : Module.Basis D ℤ (𝓞 L)) {c Z : ℝ} (hb : AuxNs2825 b c)
    (h_step_12891 : c ^ 3 ≤ Z) {𝔞 : Ideal (𝓞 L)} (aux_sym_2510 : 𝔞 ≠ ⊥) (hN : (Ideal.absNorm 𝔞 : ℝ) ≤ Z ^ 2) (x : 𝓞 L) :
    ∃ y : 𝓞 L, y - x ∈ 𝔞 ∧ NumberField.house (y : L) ≤ Z ^ 3 := by
  obtain ⟨rep, hrep, h_step_15688⟩ := hb.aux_lem_93 aux_sym_2510
  have hd : Fintype.card D = Module.finrank ℚ L := by
    rw [← Module.finrank_eq_card_basis b, NumberField.RingOfIntegers.rank]
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card D := by
    rw [hd]; exact_mod_cast Module.finrank_pos
  have hc1 : 1 ≤ c := hb.one_le
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm 𝔞 := by
    have : Ideal.absNorm 𝔞 ≠ 0 := (Ideal.absNorm_eq_zero_iff (I := 𝔞)).not.2 aux_sym_2510
    exact_mod_cast Nat.one_le_iff_ne_zero.2 this
  have aux_sym_5102 : (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ Z ^ 2 := by
    calc (Ideal.absNorm 𝔞 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ (Ideal.absNorm 𝔞 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1
          rw [div_le_one (by linarith)]; exact aux_sym_1538
      _ ≤ Z ^ 2 := by rw [Real.rpow_one]; exact hN
  refine ⟨rep (Ideal.Quotient.mk 𝔞 x), Ideal.Quotient.eq.1 (hrep _), ?_⟩
  calc NumberField.house ((rep (Ideal.Quotient.mk 𝔞 x) : 𝓞 L) : L)
      ≤ c ^ 2 * finsetDef_86 b (rep (Ideal.Quotient.mk 𝔞 x)) := hb.number_field_le_lem _
    _ ≤ c ^ 2 * (c * Z ^ 2) := by
        gcongr
        exact (h_step_15688 _).trans (mul_le_mul_of_nonneg_left aux_sym_5102 (by linarith))
    _ = c ^ 3 * Z ^ 2 := by ring
    _ ≤ Z * Z ^ 2 := by gcongr
    _ = Z ^ 3 := by ring

end MeasureGaloisNs175

open MeasureGaloisNs175

theorem number_field_ring_hom_eq_zero_lem : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ τ τ' : L ≃ₐ[ℚ] L,
    RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ (C : Type) (_ : Fintype C) (_ : DecidableEq C) (c₀ v₁ : C) (ul : C → 𝓞 L),
      ul c₀ = 0 ∧ ul v₁ = 1 ∧ Nat.card (𝓞 L ⧸ RingHom.ker E.p.1.ι) = Fintype.card C ∧
      (Fintype.card C : ℝ) ≤ E.sc.T ∧ Function.Injective (fun v => E.p.1.ι (τ • ul v)) ∧
      Function.Injective (fun v => E.p.1.ι (τ' • ul v)) ∧
      (∀ v (n : ℤ), n < 0 → τ • ul v ≠ (n : 𝓞 L)) ∧ (∀ v (n : ℤ), n < 0 → τ' • ul v ≠ (n : 𝓞 L)) ∧
      ∀ v, NumberField.house (ul v : L) ≤ E.sc.T ^ 62 := by
  classical
  refine ⟨1, fun E hE τ τ' aux_sym_5181 => ?_⟩
  have hb := AuxNs263.of_galois_number_field_lem_11 E.w.fld_2853 1
  obtain ⟨C, hC, c₀, ul, h0, hinj, hsurj, hcard, -, h_step_6378, hneg⟩ := AuxNs305.AuxNs6869.number_field_card_eq_zero_lem _ hb (aux_decl_96 E.p τ)
  obtain ⟨v₁, hv₁⟩ := hsurj 1
  rw [map_one] at hv₁
  obtain ⟨aux_sym_1266, hZT⟩ := aux_le_lem_4213 E hE
  have aux_sym_9572 : 1 ≤ E.sc.T := le_trans aux_sym_1266 hZT
  let h_step_1359 : C → 𝓞 L := Function.update ul v₁ 1
  have hι : ∀ v, (aux_decl_96 E.p τ).1.ι (h_step_1359 v) = (aux_decl_96 E.p τ).1.ι (ul v) := by
    intro v
    by_cases aux_sym_6589 : v = v₁
    · subst aux_sym_6589
      simp only [h_step_1359, Function.update_self, hv₁, map_one]
    · simp only [h_step_1359, Function.update_of_ne aux_sym_6589]
  have hc₀ : c₀ ≠ v₁ := by
    intro h
    rw [← h, h0, map_zero] at hv₁
    exact zero_ne_one hv₁
  have h_step_21209 : Function.Injective (fun v => E.p.1.ι (τ • h_step_1359 v)) := by
    intro v w hvw
    have h' : (aux_decl_96 E.p τ).1.ι (h_step_1359 v) = (aux_decl_96 E.p τ).1.ι (h_step_1359 w) := hvw
    rw [hι, hι] at h'
    exact hinj h'
  have hnn : ∀ v (n : ℤ), h_step_1359 v = (n : 𝓞 L) → 0 ≤ n := by
    intro v n hn
    by_cases aux_sym_6589 : v = v₁
    · subst aux_sym_6589
      simp only [h_step_1359, Function.update_self] at hn
      have : n = 1 := by exact_mod_cast hn.symm
      omega
    · simp only [h_step_1359, Function.update_of_ne aux_sym_6589] at hn
      exact hneg v n hn
  have h_step_35666 : (Fintype.card C : ℝ) ≤ E.Z := by
    rw [hcard]; exact ideal_le_of_alg_hom_lem E τ
  refine ⟨C, hC, inferInstance, c₀, v₁, h_step_1359, ?_, ?_, ?_, le_trans h_step_35666 hZT, h_step_21209, ?_, ?_, ?_, ?_⟩
  · simp only [h_step_1359, Function.update_of_ne hc₀, h0]
  · simp only [h_step_1359, Function.update_self]
  · rw [ring_hom_card_eq_of_alg_hom_lem E.p τ, hcard, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  · intro v w hvw
    exact h_step_21209 (eq_of_ring_hom_alg_hom_lem_19 E.p aux_sym_5181 hvw)
  · exact fun v n hn => ne_of_alg_hom_lem_7 τ (hnn v) n hn
  · exact fun v n hn => ne_of_alg_hom_lem_7 τ' (hnn v) n hn
  · intro v
    have hZ2 : E.Z ^ 2 ≤ E.sc.T ^ 62 :=
      le_trans (pow_le_pow_left₀ (by linarith) hZT 2) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
    by_cases aux_sym_6589 : v = v₁
    · subst aux_sym_6589
      simp only [h_step_1359, Function.update_self]
      have h1 : NumberField.house (((1 : 𝓞 L) : L)) = 1 := by
        simpa using NumberField.house_intCast (K := L) (1 : ℤ)
      rw [h1]
      exact one_le_pow₀ aux_sym_9572
    · simp only [h_step_1359, Function.update_of_ne aux_sym_6589]
      calc NumberField.house (ul v : L) ≤ E.w.aux_sym_9065 ^ 5 * ((E.p.1.P : ℕ) : ℝ) := h_step_6378 v
        _ ≤ E.Z * E.Z := mul_le_mul (aux_le_lem_2641 E (by norm_num)) (aux_le_lem_1132 E) (by positivity)
            (by linarith)
        _ = E.Z ^ 2 := by ring
        _ ≤ E.sc.T ^ 62 := hZ2

theorem number_field_ring_hom_eq_zero_lem_3 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ τ τ' : L ≃ₐ[ℚ] L,
    RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) ≠
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∃ v : 𝓞 L, E.p.1.ι (τ • v) = 0 ∧ E.p.1.ι (τ' • v) = 1 ∧ NumberField.house (v : L) ≤ E.sc.T ^ 62 := by
  refine ⟨1, fun E hE τ τ' aux_sym_5181 => ?_⟩
  have hb := AuxNs263.of_galois_number_field_lem_11 E.w.fld_2853 1
  obtain ⟨aux_sym_1266, hZT⟩ := aux_le_lem_4213 E hE
  have aux_sym_9572 : 1 ≤ E.sc.T := le_trans aux_sym_1266 hZT
  have hmax : ∀ σ : L ≃ₐ[ℚ] L, (aux_decl_96 E.p σ).1.aux_decl_50.IsMaximal := fun σ =>
    (ideal_ring_hom_of_zmod_lem ((aux_decl_96 E.p σ).1.P : ℕ) (aux_decl_96 E.p σ).1.ι).1
  have hbot : ∀ σ : L ≃ₐ[ℚ] L, (aux_decl_96 E.p σ).1.aux_decl_50 ≠ ⊥ := by
    intro σ h
    have hmem : (((aux_decl_96 E.p σ).1.P : ℕ) : 𝓞 L) ∈ (aux_decl_96 E.p σ).1.aux_decl_50 := ring_hom_mem_lem_6 _
    rw [h, Ideal.mem_bot] at hmem
    exact (aux_decl_96 E.p σ).1.P.2.ne_zero (by exact_mod_cast hmem)
  have aux_sym_8036 : (aux_decl_96 E.p τ).1.aux_decl_50 ≠ (aux_decl_96 E.p τ').1.aux_decl_50 := by
    rw [ring_hom_alg_hom_eq_lem_12, ring_hom_alg_hom_eq_lem_12]; exact aux_sym_5181
  have htop := (hmax τ).coprime_of_ne (hmax τ') aux_sym_8036
  have h_step_14645 : (1 : 𝓞 L) ∈ (aux_decl_96 E.p τ).1.aux_decl_50 ⊔ (aux_decl_96 E.p τ').1.aux_decl_50 := by
    rw [htop]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb', hab⟩ := Submodule.mem_sup.1 h_step_14645
  have h_step_35065 : (aux_decl_96 E.p τ).1.aux_decl_50 * (aux_decl_96 E.p τ').1.aux_decl_50 ≠ ⊥ := by
    rw [Ne, Ideal.mul_eq_bot, not_or]; exact ⟨hbot τ, hbot τ'⟩
  have hN : (Ideal.absNorm ((aux_decl_96 E.p τ).1.aux_decl_50 * (aux_decl_96 E.p τ').1.aux_decl_50) : ℝ) ≤ E.Z ^ 2 := by
    rw [map_mul]; push_cast
    rw [pow_two]
    exact mul_le_mul (ideal_le_of_alg_hom_lem E τ) (ideal_le_of_alg_hom_lem E τ') (by positivity) (by linarith)
  obtain ⟨y, hya, hy⟩ := aux_lem_4669 _ hb (aux_le_lem_2641 E (by norm_num)) h_step_35065 hN a
  have h_step_22516 : (aux_decl_96 E.p τ).1.aux_decl_50 * (aux_decl_96 E.p τ').1.aux_decl_50 ≤ (aux_decl_96 E.p τ).1.aux_decl_50 :=
    Ideal.mul_le_inf.trans inf_le_left
  have h_step_22545 : (aux_decl_96 E.p τ).1.aux_decl_50 * (aux_decl_96 E.p τ').1.aux_decl_50 ≤ (aux_decl_96 E.p τ').1.aux_decl_50 :=
    Ideal.mul_le_inf.trans inf_le_right
  have hy1 : y - a ∈ (aux_decl_96 E.p τ).1.aux_decl_50 := h_step_22516 hya
  have hy2 : y - a ∈ (aux_decl_96 E.p τ').1.aux_decl_50 := h_step_22545 hya
  refine ⟨y, ?_, ?_, ?_⟩
  · have aux_sym_4921 : y ∈ RingHom.ker (aux_decl_96 E.p τ).1.ι := by
      have h := (aux_decl_96 E.p τ).1.aux_decl_50.add_mem hy1 ha
      rwa [sub_add_cancel] at h
    rw [← eq_of_alg_hom_lem_138]
    exact RingHom.mem_ker.1 aux_sym_4921
  · have aux_sym_989 : (aux_decl_96 E.p τ').1.ι b = 0 := RingHom.mem_ker.1 (show b ∈ RingHom.ker (aux_decl_96 E.p τ').1.ι from hb')
    have h_step_14943 : (aux_decl_96 E.p τ').1.ι y = (aux_decl_96 E.p τ').1.ι a :=
      (RingHom.sub_mem_ker_iff (aux_decl_96 E.p τ').1.ι).1 hy2
    have hab' := congrArg (aux_decl_96 E.p τ').1.ι hab
    rw [map_add, aux_sym_989, add_zero, map_one] at hab'
    exact (eq_of_alg_hom_lem_138 E.p τ' y).symm.trans (h_step_14943.trans hab')
  · calc NumberField.house (y : L) ≤ E.Z ^ 3 := hy
      _ ≤ E.sc.T ^ 3 := pow_le_pow_left₀ (by linarith) hZT 3
      _ ≤ E.sc.T ^ 62 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)

end aux_sym_10207.AuxNs3964

end
