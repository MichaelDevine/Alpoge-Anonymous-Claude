module
public import Proofs.Measure.MeasureGaloisNumberField358
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero62
public import Proofs.Measure.MeasureGaloisNumberField369
public import Proofs.Measure.MeasureGaloisNumberFieldLe370
public import Proofs.Galois.GaloisNumberFieldMatrix42
public import Proofs.Galois.GaloisNumberFieldEnnrealEq2
public import Proofs.Galois.GaloisNumberFieldMatrixEq16
public import Proofs.Measure.MeasurePolyMatrixMono2
public import Proofs.Matrix.MatrixDetSubmoduleEq23
public import Proofs.Measure.MeasureMatrixFilter20
public import Proofs.Measure.MeasureMatrixDetEq11

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace aux_sym_9833.Field.AuxNs4978.AuxNs1161.AuxNs3653
open aux_sym_4249 aux_sym_10020 AuxNs355

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

namespace MeasureGaloisNs97

theorem eq_of_ring_hom_lem_394 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (aux_sym_10033.aux_sym_8762 x e).map φ = aux_sym_10033.aux_sym_8762 (φ x.1, φ x.2) e := by
  ext i j
  simp [aux_sym_10033.aux_sym_8762, map_mul, map_pow]

theorem le_of_matrix_lem_59 (q : aux_sym_360 L) {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.AuxNs457 X)
    (t : Matrix κ' κ (𝓞 L)) :
    aux_sym_3844.aux_sym_6360 (X.map (toF t)) - aux_sym_3844.aux_sym_6360 (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) ≤
      ((h.aux_sym_7739 q).aux_sym_358 t X).toReal := by
  have hle := (h.res q).aux_sym_8319 t X
  have hc := (h.res q).matrix_fld_20 t X
  have hE : h.A.auxDef_10820 (aux_decl_305 h.ω t) (h.e κ X) ≠ ∞ := aux_sym_279.ne_of_matrix_lem_4 _ (h.aux_sym_10175 _ hX)
  have aux_sym_8036 : (h.aux_sym_7739 q).aux_sym_358 t X ≠ ∞ := by
    have h1 := h.aux_sym_10848 q.1.P {q} (by simp) t X
    rw [Finset.sum_singleton] at h1
    exact ne_top_of_le_ne_top (aux_sym_279.aux_ne_lem_227 (ℓ := q.1.P) hE) h1
  rw [← (h.res q).aux_sym_9838 (X.map (toF t))]
  have heq : aux_sym_3844.aux_sym_6360 (M := (h.A.res q.1.P).M) ((h.res q).red (X.map (toF t))) -
      aux_sym_3844.aux_sym_6360 (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) =
      ((h.A.res q.1.P).M.rel ((h.res q).red (X.map (toF t))) (((h.res q).red X).map (t.map q.1.ι))).toReal := by
    rw [aux_sym_3844.aux_eq_lem_6490, AuxStruct315.rel, inf_eq_right.2 hle, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150]
  rw [heq]
  exact ENNReal.toReal_mono aux_sym_8036 hc

theorem card_sum_le_of_matrix_lem_2 {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.AuxNs457 X)
    (t : Matrix κ' κ (𝓞 L)) (s : Finset (aux_sym_360 L)) :
    ∑ q ∈ s, ((h.aux_sym_7739 q).aux_sym_358 t X).toReal * h.logCardDef_9 q ≤
      h.A.aux_sym_358 (aux_decl_305 h.ω t) (h.e κ X) / Fintype.card h.D := by
  classical
  have hE : h.A.auxDef_10820 (aux_decl_305 h.ω t) (h.e κ X) ≠ ∞ := aux_sym_279.ne_of_matrix_lem_4 _ (h.aux_sym_10175 _ hX)
  have h_step_23817 : ∀ P : Nat.Primes, ∑ q ∈ s.filter (fun q => q.1.P = P), ((h.aux_sym_7739 q).aux_sym_358 t X).toReal ≤
      h.A.aux_sym_9836 P (aux_decl_305 h.ω t) (h.e κ X) := by
    intro P
    have h1 := h.aux_sym_10848 P (s.filter (fun q => q.1.P = P)) (fun q hq => (Finset.mem_filter.1 hq).2) t X
    have aux_sym_8036 : h.A.matrixEnnrealNnrealDef_2 P (aux_decl_305 h.ω t) (h.e κ X) ≠ ∞ := aux_sym_279.aux_ne_lem_227 (ℓ := P) hE
    have hfin : ∀ q ∈ s.filter (fun q => q.1.P = P), (h.aux_sym_7739 q).aux_sym_358 t X ≠ ∞ := fun q hq =>
      ne_top_of_le_ne_top aux_sym_8036 (le_trans (Finset.single_le_sum (f := fun q => (h.aux_sym_7739 q).aux_sym_358 t X)
        (fun _ _ => bot_le) hq) h1)
    rw [aux_sym_279.eq_of_matrix_lem_838, ← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono aux_sym_8036 h1
  have hd : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have h_step_12338 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * h.A.aux_sym_9836 ℓ (aux_decl_305 h.ω t) (h.e κ X) := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) (by rw [aux_sym_279.eq_of_matrix_lem_838]; exact ENNReal.toReal_nonneg)
  calc ∑ q ∈ s, ((h.aux_sym_7739 q).aux_sym_358 t X).toReal * h.logCardDef_9 q
      = ∑ P ∈ s.image (fun q => q.1.P), ∑ q ∈ s.filter (fun q => q.1.P = P),
          ((h.aux_sym_7739 q).aux_sym_358 t X).toReal * h.logCardDef_9 q :=
        (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem _ hq) _).symm
    _ = ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) *
          (∑ q ∈ s.filter (fun q => q.1.P = P), ((h.aux_sym_7739 q).aux_sym_358 t X).toReal) / Fintype.card h.D := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hP := (Finset.mem_filter.1 hq).2
        simp only [Ext.logCardDef_9, hP]
        ring
    _ ≤ ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.aux_sym_9836 P (aux_decl_305 h.ω t) (h.e κ X) /
          Fintype.card h.D := by
        refine Finset.sum_le_sum fun P _ => ?_
        gcongr
        exact h_step_23817 P
    _ = (∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.aux_sym_9836 P (aux_decl_305 h.ω t) (h.e κ X)) /
          Fintype.card h.D := (Finset.sum_div _ _ _).symm
    _ ≤ h.A.aux_sym_358 (aux_decl_305 h.ω t) (h.e κ X) / Fintype.card h.D := by
        gcongr
        exact (aux_sym_279.log_of_matrix_lem hE).sum_le_tsum _ (fun ℓ _ => h_step_12338 ℓ)

theorem log_le_lem_830 {e R H : ℝ} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * Real.log (2 * H * (R + 1)) ∧
      (e + 1) * Real.log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * Real.log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have h_step_44469 : Real.log 2 ≤ Real.log (2 * H * (R + 1)) := Real.log_le_log (by norm_num) (by linarith)
  have hℓ : 1 ≤ 2 * Real.log (2 * H * (R + 1)) := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨hℓ, ?_⟩
  have hsq : 2 * (e + 1) ≤ (2 * H * (R + 1)) ^ 2 := by
    have a : 2 * (e + 1) ≤ 4 * (R + 1) := by linarith
    have b : 4 * (R + 1) ≤ 4 * (R + 1) ^ 2 := by nlinarith
    have c : 4 * (R + 1) ^ 2 ≤ (2 * H * (R + 1)) ^ 2 :=
      calc 4 * (R + 1) ^ 2 = (2 * (R + 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) c0 2
    linarith
  have h_step_49918 : 2 * Real.log (2 * H * (R + 1)) = Real.log ((2 * H * (R + 1)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have aux_sym_5417 : Real.log (2 * (e + 1)) ≤ 2 * Real.log (2 * H * (R + 1)) := by
    rw [h_step_49918]; exact Real.log_le_log (by positivity) hsq
  have h_step_46413 : 0 ≤ Real.log (2 * (e + 1)) := Real.log_nonneg (by linarith)
  exact mul_le_mul (by linarith) aux_sym_5417 h_step_46413 (by positivity)

theorem aux_le_lem_7763 {n l s a b x : ℝ} (hn1 : 1 ≤ n) (hl : 1 ≤ 2 * l) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    a + 2 * n * x + 2 * (2 * n * (2 * l)) + 4 * n * b ≤ (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) := by
  have h_step_17229 : 0 ≤ l := by linarith
  have hc0 : 0 ≤ 2 * a + 8 * b + 10 := by positivity
  have aux_sym_7077 : 0 ≤ (2 * a + 8 * b + 10) * n := mul_nonneg hc0 (by linarith)
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have a1 : 0 ≤ (2 * a + 8 * b + 10) * n * s := mul_nonneg aux_sym_7077 hs
  have a2 : (2 * a + 8 * b + 10) * n * l ≤ (2 * a + 8 * b + 10) * n * (n ^ 2 * l) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h_step_17229 hn2) aux_sym_7077
  have h_step_11814 : 2 ≤ (2 * a + 8 * b + 10) * n := by nlinarith
  have a3 : 2 * (n * x) ≤ (2 * a + 8 * b + 10) * n * (n * x) :=
    mul_le_mul_of_nonneg_right h_step_11814 (mul_nonneg (by linarith) hx)
  have hnl : 1 ≤ 2 * (n * l) := by nlinarith
  have aux_sym_8407 : a * 1 ≤ a * (2 * (n * l)) := mul_le_mul_of_nonneg_left hnl ha
  have aux_sym_6691 : 4 * n * b * 1 ≤ 4 * n * b * (2 * l) := mul_le_mul_of_nonneg_left hl (by positivity)
  have h_step_55831 : 0 ≤ n * l := mul_nonneg (by linarith) h_step_17229
  have e1 : (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) = (2 * a + 8 * b + 10) * n * s +
      (2 * a + 8 * b + 10) * n * (n ^ 2 * l) + (2 * a + 8 * b + 10) * n * (n * x) := by ring
  have e2 : (2 * a + 8 * b + 10) * n * l = a * (2 * (n * l)) + 4 * n * b * (2 * l) + 10 * (n * l) := by ring
  rw [e1]
  nlinarith

end MeasureGaloisNs97

namespace MeasureGaloisNs97

theorem aux_le_lem_3906 : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.AuxNs4061 k) (Hp : ℕ), 1 ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.aux_sym_5734 → -h.auxDef_6549 (E.aux_sym_10797 e e) ≤ logSumDef_30 h c E Hp := by
  obtain ⟨c1, hc1, h_step_50760⟩ := aux_le_lem_1720 h
  obtain ⟨c2, aux_sym_514, h_step_26873⟩ := aux_le_lem_3322 h
  obtain ⟨aux_sym_10146, hc3, aux_sym_2022⟩ := aux_le_lem_8396 h
  refine ⟨c1 + c2 + 2 * max 1 aux_sym_10146, by linarith [le_max_left (1 : ℝ) aux_sym_10146],
    fun {k} E Hp hHp e he1 aux_sym_5187 => ?_⟩
  have a1 := h_step_50760 E e he1 aux_sym_5187
  have a2 := h_step_26873 E e he1 aux_sym_5187
  have a3 := aux_sym_2022 E e he1 aux_sym_5187
  have hR : (0 : ℝ) ≤ 2 * (E.aux_sym_5734 : ℝ) + 1 := by positivity
  have aux_sym_6438 : (2 * (E.aux_sym_5734 : ℝ) + 1) * -h.auxDef_6549 (E.aux_decl_973 e) ≤ (2 * (E.aux_sym_5734 : ℝ) + 1) * logSumDef_3 h aux_sym_10146 E :=
    mul_le_mul_of_nonneg_left a3 hR
  have aux_sym_6135 := aux_le_lem_6570 h (c := aux_sym_10146) E hHp
  have aux_sym_8407 := aux_le_lem_828 h hc1 E hHp
  have aux_sym_6691 := aux_le_lem_828 h aux_sym_514 E hHp
  rw [← aux_eq_lem_7990, ← aux_eq_lem_7990]
  linarith

end MeasureGaloisNs97

theorem number_field_finset_ne_zero_lem : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.AuxNs4061 k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.aux_sym_5734 → ∀ s : Finset (aux_sym_360 L),
      ∑ q ∈ s, (aux_sym_3844.aux_sym_6360 ((E.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e)) -
        aux_sym_3844.aux_sym_6360 (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.aux_sym_10797 e e)).map (aux_sym_10033.aux_sym_8762 (q.1.ι p.1, q.1.ι p.2) e))) * h.logCardDef_9 q ≤
        logSumDef_30 h c E Hp := by
  obtain ⟨aux_sym_9065, aux_sym_10160, hreg⟩ := GaloisNumberFieldNs35.number_field_matrix_le_lem_2 h
  obtain ⟨aux_sym_10046, h_step_8279, hneg⟩ := MeasureGaloisNs97.aux_le_lem_3906 h
  have aux_sym_6653 : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have h_step_35407 : 0 ≤ Real.log aux_sym_9065 := Real.log_nonneg aux_sym_10160
  refine ⟨2 * Real.log aux_sym_9065 + 8 * Real.log (Fintype.card h.D) + 10 + aux_sym_10046, by linarith,
    fun {k} E p Hp _ hHp h1 h2 e he1 aux_sym_5187 s => ?_⟩
  have hw : h.W.AuxNs457 (E.aux_sym_10797 e e) := (E.toAuxStruct29.aux_lem_23312 (fun v b => (E.fin v).2 b) e e).1
  let t : Matrix Unit (Fin e) (𝓞 L) := aux_sym_10033.aux_sym_8762 p e
  have htF : (toF t : Matrix Unit (Fin e) L) = aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e := by
    ext u i
    simp [t, toF, aux_sym_10033.aux_sym_8762]
  have hcol : ∑ q ∈ s, (aux_sym_3844.aux_sym_6360 ((E.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e)) -
        aux_sym_3844.aux_sym_6360 (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.aux_sym_10797 e e)).map (aux_sym_10033.aux_sym_8762 (q.1.ι p.1, q.1.ι p.2) e))) * h.logCardDef_9 q ≤
      h.A.aux_sym_358 (aux_decl_305 h.ω t) (h.e (Fin e) (E.aux_sym_10797 e e)) / Fintype.card h.D := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) (MeasureGaloisNs97.card_sum_le_of_matrix_lem_2 h (E.aux_sym_10797 e e) hw t s)
    have hwt : 0 ≤ h.logCardDef_9 q := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    have h_step_41325 : t.map q.1.ι = aux_sym_10033.aux_sym_8762 (q.1.ι p.1, q.1.ι p.2) e := MeasureGaloisNs97.eq_of_ring_hom_lem_394 _ p e
    have hq := MeasureGaloisNs97.le_of_matrix_lem_59 h q (E.aux_sym_10797 e e) hw t
    rw [htF, h_step_41325] at hq
    exact mul_le_mul_of_nonneg_right hq hwt
  have h_step_34662 : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
  have h_step_6378 : ∀ u i, NumberField.house ((t u i : 𝓞 L) : L) ≤ (Hp : ℝ) ^ (e - 1) := by
    intro u i
    have hi : (i : ℕ) + (e - 1 - i) = e - 1 := by omega
    calc NumberField.house ((t u i : 𝓞 L) : L)
        = NumberField.house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := by simp [t, aux_sym_10033.aux_sym_8762]
      _ ≤ NumberField.house ((p.1 : L) ^ (i : ℕ)) * NumberField.house ((p.2 : L) ^ (e - 1 - i)) :=
          NumberField.house_mul_le _ _
      _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := by
          rw [NumberField.house_pow, NumberField.house_pow]
          exact mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) h1 _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) h2 _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = (Hp : ℝ) ^ (e - 1) := by rw [← pow_add, hi]
  have h_step_51424 := hreg t _ h_step_6378
  have h_step_7190 : 0 < aux_sym_9065 * (Hp : ℝ) ^ (e - 1) := mul_pos (by linarith) (pow_pos (by linarith) _)
  have aux_sym_6589 := h.toExt.log_card_le_of_matrix_lem_2 (E.aux_sym_10797 e e) hw t h_step_7190 h_step_51424
  rw [htF] at aux_sym_6589
  have hk : h.W.AuxNs457 (E.aux_sym_10797 e e ⊓ (⊥ : h.W.M.Sub Unit).aux_sym_254 (aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e)) :=
    AuxStruct26.AuxNs457.inf hw (AuxStruct26.AuxNs457.comap _ (AuxStruct26.AuxNs457.bot _))
  have hK := h.toExt.aux_le_lem_6387 _ hk
  have hI := h.toExt.aux_le_lem_6387 _ (AuxStruct26.AuxNs457.map (aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e) hw)
  have hlg : aux_sym_3844.aux_sym_6360 ((E.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e)) ≤ 1 := by
    calc _ ≤ aux_sym_3844.aux_sym_6360 (⊤ : h.W.M.Sub Unit) := aux_sym_3844.aux_sym_4351.monotone le_top
      _ = 1 := by rw [aux_sym_3844.aux_eq_lem_930, h.W.mass]; simp
  have h_step_33088 : Real.log (aux_sym_9065 * (Hp : ℝ) ^ (e - 1)) = Real.log aux_sym_9065 + ((e - 1 : ℕ) : ℝ) * Real.log Hp := by
    rw [Real.log_mul (by linarith) (pow_pos (by linarith) _).ne', Real.log_pow]
  have h_step_13874 : 0 ≤ Real.log (aux_sym_9065 * (Hp : ℝ) ^ (e - 1)) := by
    rw [h_step_33088]; have := Real.log_nonneg h_step_34662; positivity
  simp only [Fintype.card_fin, Fintype.card_unit] at aux_sym_6589
  push_cast at aux_sym_6589
  have h_step_12408 : (0 : ℝ) ≤ E.aux_sym_5734 := Nat.cast_nonneg _
  have h_step_6656 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have aux_sym_3326 : (e : ℝ) ≤ 2 * E.aux_sym_5734 := by exact_mod_cast aux_sym_5187
  have h_step_6256 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  obtain ⟨hℓ, h_step_2539⟩ := MeasureGaloisNs97.log_le_lem_830 aux_sym_3326 h_step_6256 h_step_12408 h_step_6656
  have aux_sym_6613 : aux_sym_9945 (e + 1) ≤ 2 * ((E.aux_sym_5734 : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1))) := by
    unfold aux_sym_9945; push_cast; exact h_step_2539
  have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.aux_sym_5734 : ℝ) + 1) := by
    have : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
    linarith
  have h_step_17968 : 0 ≤ Real.log Hp := Real.log_nonneg h_step_34662
  have h_step_46956 : ((e - 1 : ℕ) : ℝ) * Real.log Hp ≤ 2 * ((E.aux_sym_5734 : ℝ) + 1) * Real.log Hp :=
    mul_le_mul_of_nonneg_right hem h_step_17968
  have h_step_5943 : aux_sym_3844.aux_sym_6360 ((E.aux_sym_10797 e e).map (aux_sym_10033.aux_sym_8762 ((p.1 : L), (p.2 : L)) e)) *
      Real.log (aux_sym_9065 * (Hp : ℝ) ^ (e - 1)) ≤ 1 * Real.log (aux_sym_9065 * (Hp : ℝ) ^ (e - 1)) :=
    mul_le_mul_of_nonneg_right hlg h_step_13874
  have hdt : 2 * ((e : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      4 * ((E.aux_sym_5734 : ℝ) + 1) * Real.log (Fintype.card h.D) :=
    mul_le_mul_of_nonneg_right (by linarith) aux_sym_6653
  have h_step_47666 : Real.log aux_sym_9065 + 2 * ((E.aux_sym_5734 : ℝ) + 1) * Real.log Hp +
      2 * (2 * ((E.aux_sym_5734 : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.aux_sym_5734 : ℝ) + 1)))) +
      4 * ((E.aux_sym_5734 : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      logSumDef_30 h (2 * Real.log aux_sym_9065 + 8 * Real.log (Fintype.card h.D) + 10) E Hp := by
    rw [aux_eq_lem_16254]
    unfold aux_decl_39
    exact MeasureGaloisNs97.aux_le_lem_7763 (by linarith) hℓ (sum_le_lem_132 h E) h_step_35407 aux_sym_6653 h_step_17968
  have hX := hneg E Hp hHp e he1 aux_sym_5187
  rw [← aux_eq_lem_7990]
  linarith [h_step_33088]

end aux_sym_9833.Field.AuxNs4978.AuxNs1161.AuxNs3653
