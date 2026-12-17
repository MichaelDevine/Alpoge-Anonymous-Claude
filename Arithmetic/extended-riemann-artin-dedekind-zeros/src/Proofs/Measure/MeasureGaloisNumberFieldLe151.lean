module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Measure.MeasureGaloisNumberFieldEq82
public import Proofs.Measure.MeasureIntegralZmodLe3
public import Proofs.Measure.MeasureGaloisNumberFieldLe190
public import Proofs.Galois.GaloisNumberFieldAlgHomLe30
public import Proofs.Measure.MeasureZmodNnrealLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205.MeasureGaloisNs61
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_7106 (w : AuxNs1686 L) {sc : AuxStruct286} {c : ℕ} {B : ℝ} (hc : 1 ≤ c) {m Q : ℕ} {a : aux_sym_4209 L}
    (ha : AuxNs5212 w sc c B m a) (hQ : aux_sym_7570 w sc m Q) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    (((P : ℕ) ^ m : ℕ) : ℝ) / Q ≤ sc.τ / sc.T := by
  obtain ⟨-, -, g, ⟨⟨⟨-, h_step_37521⟩, hW⟩, -⟩, -, -⟩ := ha
  obtain ⟨-, -, h_step_49283, h_step_38957, -⟩ := hW
  have hT := sc.aux_sym_5686
  have hτ := sc.aux_sym_3445
  have h_step_13241 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hβ : sc.T ≤ g.β := h_step_13241.trans h_step_49283
  have h_step_49034 : 0 < g.β := by linarith
  have h_step_17974 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_step_17974 (by omega)).trans h_step_38957
  have h_step_166 : 1 ≤ g.β * sc.τ := by
    have := mul_le_mul_of_nonneg_left h_step_37521 h_step_49034.le
    rwa [mul_inv_cancel₀ h_step_49034.ne'] at this
  obtain ⟨-, h_step_43370⟩ := sc.aux_sym_7862 P hP
  have hP0 : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have h_step_1237 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0.le h_step_43370 m
  have h_step_33655 : 0 < sc.Y ^ m := (pow_pos hP0 m).trans_le h_step_1237
  have h_step_40341 : sc.Y ^ m * sc.lo ≤ Q := hQ.1
  have h_step_54627 : 0 < sc.lo := by linarith
  have h_step_17208 : (0 : ℝ) < Q := lt_of_lt_of_le (mul_pos h_step_33655 h_step_54627) h_step_40341
  rw [div_le_div_iff₀ h_step_17208 (by linarith), Nat.cast_pow]
  calc ((P : ℕ) : ℝ) ^ m * sc.T ≤ sc.Y ^ m * sc.T := mul_le_mul_of_nonneg_right h_step_1237 (by linarith)
    _ ≤ sc.Y ^ m * (sc.T * (g.β * sc.τ)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) h_step_166) h_step_33655.le
    _ = sc.τ * (sc.Y ^ m * (g.β * sc.T)) := by ring
    _ ≤ sc.τ * (sc.Y ^ m * sc.lo) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo h_step_33655.le) hτ.le
    _ ≤ sc.τ * Q := mul_le_mul_of_nonneg_left h_step_40341 hτ.le

theorem log_sqrt_le_of_zmod_lem_2 (w : AuxNs1686 L) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a)
    (aux_sym_4153 : ∀ j μ, a j μ ≤ 1) {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) :
    aux_sym_2804 (w.aux_sym_345.aux_decl_194 P n a E) ≤ Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by
  by_cases h7 : 7 ≤ (P : ℕ)
  · haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    rw [← Real.sqrt_sq (aux_sym_6881 (w.aux_sym_345.aux_decl_194 P n a E)), ← aux_sym_2604, w.of_nnreal_lem_367 P h7 ha ha hE]
    refine Real.sqrt_le_sqrt ?_
    have h := log_le_of_nnreal_lem_8 (p := (P : ℕ)) (n := n) (B := 1) zero_le_one (a := a)
      (fun j μ => by exact_mod_cast aux_sym_4153 j μ)
    simpa using h
  · have h0 : w.aux_sym_345.aux_decl_194 P n a E = 0 := by
      unfold aux_sym_9833.AuxNs1686.aux_decl_194
      rw [dif_neg h7]
    rw [h0]
    show dist (0 : (w.A.res P).M.F) 0 ≤ _
    rw [dist_self]
    exact Real.sqrt_nonneg _

theorem aux_le_lem_3726 (w : AuxNs1686 L) (P : Nat.Primes) {n : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν]
    (a : ν → ℕ → ℝ → ℝ≥0) (ha : ∀ i, AuxNs5949 n (a i)) (aux_sym_4153 : ∀ i j μ, a i j μ ≤ 1)
    (E : ν → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 fun o i => E i o) :
    aux_sym_2804 (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P n (a i) (E i)) ≤
      Fintype.card ν * Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by
  refine (AuxNs6869.MeasureGaloisNs216.sum_le_lem_402 _ _).trans ?_
  calc ∑ i ∈ Finset.univ, aux_sym_2804 (w.aux_sym_345.aux_decl_194 P n (a i) (E i))
      ≤ ∑ _i ∈ (Finset.univ : Finset ν), Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun i _ => log_sqrt_le_of_zmod_lem_2 w P (ha i) (aux_sym_4153 i) (aux_lem_23252 hE i)
    _ = Fintype.card ν * Real.sqrt (n * Real.log ((P : ℕ) : ℝ)) := by simp

theorem dist_sqrt_le_of_log_lem (w : AuxNs1686 L) (sc : AuxStruct286) {Γ : Type} [Fintype Γ] {Z Z' : aux_sym_1797 → Γ} (aux_sym_5944 : Loc Z)
    (hZ' : Loc Z') {δ : ℝ} (hδ : aux_sym_297 (fun o => Z o ≠ Z' o) ≤ δ) (h_step_41130 : δ ≤ sc.T * sc.τ)
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ 2) :
    dist (aux_sym_9505 w.W Z) (aux_sym_9505 w.W Z') ≤ 4 * sc.e / Real.sqrt sc.T := by
  have hT := sc.aux_sym_5686
  have he := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / sc.T := sc.aux_sym_2272
  have hτ := sc.fld_2523
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_53037 : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 aux_sym_4786
  have hsq : Real.sqrt sc.T ^ 2 = sc.T := Real.sq_sqrt aux_sym_4786.le
  have aux_sym_6035 : 0 ≤ δ := (AuxNs325.aux_sym_9130 _).trans hδ
  have h_step_38886 : sc.e ≤ 1 := he1.trans (by rw [div_le_one aux_sym_4786]; linarith)
  have hee : sc.e ^ 4 ≤ sc.e ^ 2 := by
    have h2 : sc.e ^ 2 ≤ 1 := pow_le_one₀ he.le h_step_38886
    nlinarith [mul_nonneg (sq_nonneg sc.e) (sub_nonneg.2 h2)]
  have hδ1 : δ ≤ sc.e ^ 4 / sc.T ^ 3 := by
    calc δ ≤ sc.T * sc.τ := h_step_41130
      _ ≤ sc.T * (sc.e / sc.T) ^ 4 := mul_le_mul_of_nonneg_left hτ aux_sym_4786.le
      _ = sc.e ^ 4 / sc.T ^ 3 := by field_simp
  have hu2 : (sc.e / Real.sqrt sc.T) ^ 2 = sc.e ^ 2 / sc.T := by rw [div_pow, hsq]
  have h_step_14865 : (sc.e / Real.sqrt sc.T) ^ 4 = sc.e ^ 4 / sc.T ^ 2 := by
    rw [show (sc.e / Real.sqrt sc.T) ^ 4 = ((sc.e / Real.sqrt sc.T) ^ 2) ^ 2 by ring, hu2, div_pow]
    ring
  have h_step_53049 : sc.T ^ 2 ≤ sc.T ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hx : δ ≤ (sc.e / Real.sqrt sc.T) ^ 4 := by
    rw [h_step_14865]
    exact hδ1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h_step_53049)
  have h_step_14262 : δ * sc.T ^ 2 ≤ (sc.e / Real.sqrt sc.T) ^ 2 := by
    rw [hu2]
    calc δ * sc.T ^ 2 ≤ sc.e ^ 4 / sc.T ^ 3 * sc.T ^ 2 := mul_le_mul_of_nonneg_right hδ1 (by positivity)
      _ = sc.e ^ 4 / sc.T := by field_simp
      _ ≤ sc.e ^ 2 / sc.T := div_le_div_of_nonneg_right hee aux_sym_4786.le
  have h12 : δ ≤ 1 / 2 := by
    have : sc.e ^ 4 / sc.T ^ 3 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h4 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le h_step_38886
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3]
    linarith
  have hf := dist_le_of_log_card_lem_3 w.W aux_sym_5944 hZ' hδ h12 hΓ
  have aux_sym_8343 := GaloisNumberFieldNs40.aux_le_lem_5282 aux_sym_6035 (by positivity) h12 hx h_step_14262
  calc dist (aux_sym_9505 w.W Z) (aux_sym_9505 w.W Z') ≤ 2 * aux_sym_2300 δ (sc.T ^ 2) := hf
    _ ≤ 2 * (2 * (sc.e / Real.sqrt sc.T)) := by linarith
    _ = 4 * sc.e / Real.sqrt sc.T := by ring

theorem of_alg_hom_zmod_lem_12 (w : AuxNs1686 L) {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε δ : ℝ} {q₁ q₂ : ℕ}
    {E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : ν → aux_sym_1797 → aux_sym_8728 w.D q₁} {V' : ν → aux_sym_1797 → aux_sym_8728 w.D q₂}
    (h : w.algHomZmodDef_5 P n ε E fun k => w.algHomDef_175 1 (V' k))
    (hδ : aux_sym_297 (fun o => ∃ k j, ((V' k o j).val : ℕ) ≠ (V k o j).val) ≤ δ) :
    w.algHomZmodDef_5 P n (ε + δ) E fun k => w.algHomDef_175 1 (V k) := by
  refine ⟨h.1, fun α τ' => ?_⟩
  refine (AuxNs325.aux_le_lem_2945 (B := fun o => E (α, τ') o ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (V' α) o))
    (C := fun o => ∃ k j, ((V' k o j).val : ℕ) ≠ (V k o j).val) ?_).trans (add_le_add (h.2 α τ') hδ)
  intro o hB hC
  push_neg at hB hC
  have aux_sym_6589 : w.algHomDef_175 1 (V α) o = w.algHomDef_175 1 (V' α) o := by
    show aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (V α o) = aux_sym_9833.Field.aux_sym_1850 (w.aux_decl_33 1) (V' α o)
    simp only [aux_sym_9833.Field.aux_sym_1850, hC α]
  show ¬(E (α, τ') o ≠ w.aux_sym_3555 P n (τ' • w.algHomDef_175 1 (V α) o))
  rw [aux_sym_6589, hB]
  exact fun h' => h' rfl

theorem aux_le_lem_201 {T k d c : ℝ} (hT : 100 ≤ T) (aux_sym_6640 : 1 ≤ k) (h_step_54209 : k ^ 4 ≤ T) (aux_sym_1538 : 1 ≤ d) (hdc : d ≤ c)
    (aux_sym_10160 : c ^ 10 ≤ T) : 8 * k * d ≤ T := by
  have aux_sym_4786 : 0 < T := by linarith
  have hc1 : 1 ≤ c := aux_sym_1538.trans hdc
  have h_step_8279 : c ^ 4 ≤ T := (pow_le_pow_right₀ hc1 (by norm_num)).trans aux_sym_10160
  have h_step_44035 : d ^ 4 ≤ T := (pow_le_pow_left₀ (by linarith) hdc 4).trans h_step_8279
  have aux_sym_10464 : (4096 : ℝ) ≤ T ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
  have h4 : (8 * k * d) ^ 4 ≤ T ^ 4 := by
    calc (8 * k * d) ^ 4 = 4096 * (k ^ 4 * d ^ 4) := by ring
      _ ≤ 4096 * (T * T) := by gcongr
      _ = 4096 * T ^ 2 := by ring
      _ ≤ T ^ 2 * T ^ 2 := by gcongr
      _ = T ^ 4 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) aux_sym_4786.le (by norm_num)).1 h4

theorem dist_le_lem_112 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (a b y y' : X)
    (h : a ⊞₂ y' = b ⊞₂ y') : dist (a ⊞₂ y) (b ⊞₂ y) ≤ 2 * dist y y' := by
  have h1 : dist (a ⊞₂ y) (a ⊞₂ y') ≤ dist y y' := by simpa using dist_lem_19 a y a y'
  have h2 : dist (b ⊞₂ y') (b ⊞₂ y) ≤ dist y y' := by
    have := dist_lem_19 b y' b y
    rw [dist_self, zero_add, dist_comm y' y] at this
    exact this
  calc dist (a ⊞₂ y) (b ⊞₂ y) ≤ dist (a ⊞₂ y) (a ⊞₂ y') + dist (a ⊞₂ y') (b ⊞₂ y) := dist_triangle _ _ _
    _ = dist (a ⊞₂ y) (a ⊞₂ y') + dist (b ⊞₂ y') (b ⊞₂ y) := by rw [h]
    _ ≤ 2 * dist y y' := by linarith

theorem dist_le_lem_286 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (a y y' : X) (h : aux_sym_6129 a y' = 0) :
    |aux_sym_6129 a y| ≤ aux_sym_2804 a * dist y y' := by
  have := aux_le_lem_3977 a y y'
  rwa [h, sub_zero] at this

end aux_sym_10207.AuxNs205.MeasureGaloisNs61
