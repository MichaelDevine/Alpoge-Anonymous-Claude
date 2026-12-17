module
public import Proofs.Measure.MeasureIntegralGalois24
public import Proofs.Integration.IntegralGaloisNumberField4
public import Proofs.Galois.GaloisNumberFieldMatrixLe19
public import Proofs.Galois.GaloisNumberFieldMatrixLe23
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero8
public import Proofs.Galois.GaloisNumberFieldLogLe12
public import Proofs.Galois.GaloisNumberFieldAlgHomLe63
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureIntegrableGalois3
public import Proofs.Metric.ZmodDistLogLe15
public import Proofs.Prime.PrimeLogNnrealEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.MeasureGaloisNs218
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

theorem aux_sym_1658 {X Y Λ G M : ℝ} (h_step_54353 : 0 ≤ X) (h_step_33655 : 0 ≤ Y) (hX : X ^ 90 ≤ Λ) (h4 : (4 : ℝ) ^ 10 ≤ Λ)
    (hG : G ^ 20 ≤ Λ) (hM : M ^ 1280 ≤ Λ) (h_step_5484 : 2 * Y ≤ G * M ^ 64) :
    (X + Y) ^ 10 ≤ Λ := by
  have h_step_24673 : 0 ≤ Λ := le_trans (by positivity) h4
  rcases le_total X Y with hXY | hXY
  · have h1 : (X + Y) ^ 10 ≤ (G * M ^ 64) ^ 10 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 10
    have h2 : ((G * M ^ 64) ^ 10) ^ 2 ≤ Λ ^ 2 := by
      calc ((G * M ^ 64) ^ 10) ^ 2 = G ^ 20 * M ^ 1280 := by ring
        _ ≤ Λ * Λ := mul_le_mul hG hM (by positivity) h_step_24673
        _ = Λ ^ 2 := by ring
    exact h1.trans (le_of_pow_le_pow_left₀ two_ne_zero h_step_24673 h2)
  · have h1 : (X + Y) ^ 10 ≤ (2 * X) ^ 10 := pow_le_pow_left₀ (by positivity) (by linarith) 10
    refine h1.trans ?_
    rcases le_total X 2 with hX2 | hX2
    · exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith) 10) h4
    · have h80 : (2 : ℝ) ^ 10 ≤ X ^ 80 := by
        calc (2 : ℝ) ^ 10 ≤ 2 ^ 80 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ X ^ 80 := pow_le_pow_left₀ (by norm_num) hX2 80
      calc (2 * X) ^ 10 = 2 ^ 10 * X ^ 10 := by ring
        _ ≤ X ^ 80 * X ^ 10 := mul_le_mul_of_nonneg_right h80 (by positivity)
        _ = X ^ 90 := by ring
        _ ≤ Λ := hX

theorem aux_le_lem_776 {T β aux_sym_998 e : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β) (h_step_47831 : 0 ≤ aux_sym_998)
    (h_step_8832 : aux_sym_998 ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hk : T ^ 60 ≤ k) :
    3 * (β * (T ^ 190)⁻¹ + aux_sym_998 * e) + 2 * (β * T ^ 2) * T ^ 2 / k + 10 ≤ β / T ^ 9 := by
  obtain ⟨-, -, h_step_10671, -, hε, -, -, h1, -⟩ :=
    _root_.aux_sym_9833.AuxNs5429.aux_le_lem_9085 (hi := β * T ^ 2) hc hT hβ h_step_47831 h_step_8832 he0 he le_rfl hk
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_45916 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have aux_sym_6142 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have hq : 2 * (β * T ^ 2) * T ^ 2 / k ≤ β / T ^ 10 := by
    rw [div_le_div_iff₀ aux_sym_6142 (by positivity)]
    have aux_sym_464 : 2 * T ^ 14 ≤ T ^ 60 := by
      have : (2 : ℝ) ≤ T ^ 46 := le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by norm_num))
      calc 2 * T ^ 14 ≤ T ^ 46 * T ^ 14 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = T ^ 60 := by ring
    calc 2 * (β * T ^ 2) * T ^ 2 * T ^ 10 = β * (2 * T ^ 14) := by ring
      _ ≤ β * k := mul_le_mul_of_nonneg_left (aux_sym_464.trans hk) h_step_45916.le
  have hsplit : β / T ^ 9 = T * (β / T ^ 10) := by field_simp
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_right hT (by linarith : (0 : ℝ) ≤ β / T ^ 10)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]

open Classical in
theorem aux_le_lem_6365 {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (h_step_4520 : w.AuxNs3444 c sc g)
    (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : aux_sym_10033.AuxStruct29 w.W.M k} {R B : ℝ}
    (hI : AlgHomZmodDistStruct w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B aux_sym_7877.j aux_sym_7877.τ aux_sym_7877.b k aux_sym_7877.V cN D) :
    0 ≤ aux_sym_7877.aux_sym_998 ∧ 0 ≤ aux_sym_7877.aux_sym_998 * sc.G ∧ 0 ≤ R ∧ 0 ≤ B ∧ sc.T ^ 60 ≤ (k : ℝ) ∧
    1 / 10 + ((k : ℝ) + 1) * ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) ≤ 1 / 2 ∧
    (((k : ℝ) + 2) * (R + aux_sym_7877.aux_sym_998 * sc.G + (B + aux_sym_7877.aux_sym_998 * sc.G) + sc.T ^ 2 + 100)) ^ 10 ≤ sc.ω.Λ ∧
    3 * (g.β * (sc.T ^ 190)⁻¹ + aux_sym_7877.aux_sym_998 * sc.e) + 2 * (g.β * sc.T ^ 2) * sc.T ^ 2 / k + 10 ≤
      g.β / sc.T ^ 9 := by
  obtain ⟨⟨⟨he, -⟩, -, -, h_step_49283, -, h_step_34540, -⟩, -⟩ := h_step_4520
  have hT := hI.hT
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_42354 : 200 ≤ c := by omega
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_47831 : 0 ≤ aux_sym_7877.aux_sym_998 := g.fld_2271.le.trans aux_sym_7877.fld_529
  have hG : sc.T ≤ sc.G := sc.aux_sym_10381
  have h_step_41509 : 0 ≤ sc.G := by linarith
  have h_step_26352 : 0 ≤ aux_sym_7877.aux_sym_998 * sc.G := mul_nonneg h_step_47831 h_step_41509
  have h_step_12408 : 0 ≤ R := le_trans (by positivity) hI.aux_sym_1093
  have aux_sym_9068 := hI.hk
  have hB0 : 0 ≤ B := (w.aux_sym_5700 (hI.hfin ⟨0, by omega⟩)).trans (hI.hD _)
  have h_step_3121 : sc.T ^ 60 ≤ (k : ℝ) := by rw [hk]; exact Nat.le_ceil _
  have h_step_4343 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 : (k : ℝ) < sc.T ^ 60 + 1 := by rw [hk]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : sc.T ^ 60 + 1 ≤ sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ aux_sym_9572
      rw [pow_succ]; nlinarith
    linarith
  have hM1 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_8671 : ∀ m : ℕ, m ≤ c → (g.β * sc.T) ^ m ≤ sc.ω.Λ := fun m hm =>
    (pow_le_pow_right₀ hM1 hm).trans h_step_34540
  have h_step_9608 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left aux_sym_4786.le h_step_10953
  have h_step_659 : sc.T ^ 187 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ aux_sym_4786.le h_step_9608 187).trans (h_step_8671 187 (by omega))
  have he0 := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans ((div_le_one aux_sym_4786).mpr aux_sym_9572)
  refine ⟨h_step_47831, h_step_26352, h_step_12408, hB0, h_step_3121, _root_.aux_sym_9833.AuxNs5429.aux_le_lem_1956 hT (Nat.cast_nonneg k) h_step_4343 h_step_659, ?_,
    aux_le_lem_776 h_step_42354 hT h_step_49283 h_step_47831 aux_sym_7877.fld_901 he0 he h_step_3121⟩
  have h_step_23329 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_step_54353 : 0 ≤ ((k : ℝ) + 2) * (R + B + sc.T + 100) := mul_nonneg (by positivity) (by linarith)
  have h_step_5343 : 0 ≤ 2 * (aux_sym_7877.aux_sym_998 * sc.G) + (sc.T ^ 2 - sc.T) := by linarith
  have h_step_33655 : 0 ≤ ((k : ℝ) + 2) * (2 * (aux_sym_7877.aux_sym_998 * sc.G) + (sc.T ^ 2 - sc.T)) := mul_nonneg (by positivity) h_step_5343
  have h4 : (4 : ℝ) ^ 10 ≤ sc.ω.Λ :=
    le_trans (pow_le_pow_left₀ (by norm_num) (by linarith) 10) (h_step_8671 10 (by omega))
  have h_step_29810 : sc.G ^ 20 ≤ sc.ω.Λ :=
    (pow_le_pow_left₀ h_step_41509 (le_div_self h_step_41509 he0 he1) 20).trans sc.fld_1990
  have h_step_5484 : 2 * (((k : ℝ) + 2) * (2 * (aux_sym_7877.aux_sym_998 * sc.G) + (sc.T ^ 2 - sc.T))) ≤ sc.G * (g.β * sc.T) ^ 64 := by
    have aux_sym_969 : (k : ℝ) + 2 ≤ 3 * sc.T ^ 61 := by
      have : (1 : ℝ) ≤ sc.T ^ 61 := one_le_pow₀ aux_sym_9572
      linarith
    have aux_sym_7472 : 2 * (aux_sym_7877.aux_sym_998 * sc.G) + (sc.T ^ 2 - sc.T) ≤ 3 * g.β * sc.T ^ 2 * sc.G := by
      have h1 : aux_sym_7877.aux_sym_998 * sc.G ≤ g.β * sc.T ^ 2 * sc.G := mul_le_mul_of_nonneg_right aux_sym_7877.fld_901 h_step_41509
      have h2 : sc.T ^ 2 ≤ g.β * sc.T ^ 2 * sc.G := by
        have : 1 ≤ g.β * sc.G := one_le_mul_of_one_le_of_one_le h_step_10953 (by linarith)
        nlinarith [sq_nonneg sc.T]
      nlinarith
    have h_step_36220 : 18 * g.β * sc.T ^ 63 ≤ (g.β * sc.T) ^ 64 := by
      have hb : g.β ≤ g.β ^ 64 := le_self_pow₀ h_step_10953 (by norm_num)
      have ht : 18 * sc.T ^ 63 ≤ sc.T ^ 64 := by
        rw [pow_succ]; nlinarith [pow_pos aux_sym_4786 63]
      calc 18 * g.β * sc.T ^ 63 = g.β * (18 * sc.T ^ 63) := by ring
        _ ≤ g.β ^ 64 * sc.T ^ 64 := mul_le_mul hb ht (by positivity) (by positivity)
        _ = (g.β * sc.T) ^ 64 := by ring
    calc 2 * (((k : ℝ) + 2) * (2 * (aux_sym_7877.aux_sym_998 * sc.G) + (sc.T ^ 2 - sc.T)))
        ≤ 2 * ((3 * sc.T ^ 61) * (3 * g.β * sc.T ^ 2 * sc.G)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul aux_sym_969 aux_sym_7472 h_step_5343 (by positivity)) (by norm_num)
      _ = sc.G * (18 * g.β * sc.T ^ 63) := by ring
      _ ≤ sc.G * (g.β * sc.T) ^ 64 := mul_le_mul_of_nonneg_left h_step_36220 h_step_41509
  have h_step_42243 := aux_sym_1658 h_step_54353 h_step_33655 hI.hΛ h4 h_step_29810 (h_step_8671 1280 (by omega)) h_step_5484
  have hsum : ((k : ℝ) + 2) * (R + aux_sym_7877.aux_sym_998 * sc.G + (B + aux_sym_7877.aux_sym_998 * sc.G) + sc.T ^ 2 + 100) =
      ((k : ℝ) + 2) * (R + B + sc.T + 100) + ((k : ℝ) + 2) * (2 * (aux_sym_7877.aux_sym_998 * sc.G) + (sc.T ^ 2 - sc.T)) := by
    ring
  rw [hsum]
  exact h_step_42243

end aux_sym_9833.Field.AuxNs305.MeasureGaloisNs218

namespace aux_sym_9833.Field.AuxNs305.AuxNs3284
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
  {N : ℕ} [NeZero N] {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]

open Classical in
theorem number_field_dist_le_lem {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_step_4520 : w.AuxNs3444 c sc g)
    (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : aux_sym_10033.AuxStruct29 w.W.M k} {R B : ℝ}
    (hI : AlgHomZmodDistStruct w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B aux_sym_7877.j aux_sym_7877.τ aux_sym_7877.b k aux_sym_7877.V cN D) :
    ∀ u : 𝓞 L, (∀ v, aux_sym_7877.τ • u ≠ (cN v : 𝓞 L)) → Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2 →
    ∀ V₀ : aux_sym_1797 → 𝓞 L, Loc V₀ → aux_sym_297 (fun o => V₀ o ≠ aux_sym_7877.V none o + u * aux_sym_7877.V (some (.inr aux_sym_7877.j)) o) ≤ sc.τ / 4 →
    ∀ x : w.W.M.F, w.AuxNs6522 sc aux_sym_7877.a (fun α => α.elim V₀ fun γ => w.algHomDef_175 1 (aux_sym_7877.U γ)) x →
      dist (((k : ℝ≥0))⁻¹ • (D.aux_sym_228.aux_sym_347 ((((aux_sym_7877.τ • u : 𝓞 L)) : L), 1)).aux_sym_2728) (aux_sym_7877.aux_sym_998.toNNReal • x) ≤
        g.β / sc.T ^ 9 := by
  intro u hu h_step_12595 V₀ h_step_47763 h_step_2013 x hx
  obtain ⟨h_step_47831, h_step_26352, h_step_12408, hB0, h_step_3121, h_step_29987, hΛ, hnum⟩ := MeasureGaloisNs218.aux_le_lem_6365 hc h_step_4520 aux_sym_7877 hk hI
  have hT := hI.hT
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_step_23329 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_24673 : 0 < sc.ω.Λ := sc.ω.fld_258
  obtain ⟨hx0, hxA, h_step_42628⟩ := AuxNs1686.alg_hom_zmod_eq_zero_of_nnreal_lem w sc aux_sym_7877.aux_sym_3831 hx h_step_47831
  have h_step_11398 : (aux_sym_7877.aux_sym_998.toNNReal • aux_sym_7877.a) = aux_sym_7877.b := by
    funext i m μ
    rfl
  have h_step_23264 : sc.ω.AuxNs6603 (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      w.algHomZmodDef_5 P sc.n sc.τ E' (fun α => Option.elim α V₀ fun γ => aux_sym_7877.V (some γ)) →
      dist (w.aux_sym_27 P (aux_sym_7877.aux_sym_998.toNNReal • x)) (w.aux_sym_345.aux_decl_413 P sc.n aux_sym_7877.b E') ≤ aux_sym_7877.aux_sym_998 * sc.e := by
    rw [← h_step_11398]
    exact h_step_42628
  have hd : (Fintype.card w.D : ℝ) ≤ k := by
    have h1 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by exact_mod_cast Fintype.card_pos
    have h2 := hI.hcard
    have h3 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ aux_sym_9572 (by norm_num)
    have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    have h4 := mul_le_mul_of_nonneg_left h1 aux_sym_6653
    linarith only [h2, h3, h4, h_step_3121]
  have aux_sym_6589 : ∀ v ∈ (Finset.univ : Finset (Fin k)),
      sc.ω.AuxNs6603 (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
        (fun P => w.aux_sym_3555 P 1 (aux_sym_7877.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) := by
    intro v _
    have aux_sym_8036 : aux_sym_7877.τ • u - ((cN v : ℤ) : 𝓞 L) ≠ 0 := sub_ne_zero.mpr (hu v)
    have hH : Real.log (1 + NumberField.house (((aux_sym_7877.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L)) ≤
        2 * sc.T ^ 2 := by
      have hcast : (((aux_sym_7877.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) =
          ((aux_sym_7877.τ • u : 𝓞 L) : L) + (((-cN v : ℤ)) : L) := by
        simp [sub_eq_add_neg]
      have h1 := NumberField.house_add_le (((aux_sym_7877.τ • u : 𝓞 L)) : L) (((-cN v : ℤ)) : L)
      rw [NumberField.house_intCast, AuxNs615.number_field_eq_of_alg_hom_lem_4, ← hcast] at h1
      have habs : (((|-cN v| : ℤ)) : ℝ) = |(cN v : ℝ)| := by push_cast; exact abs_neg _
      rw [habs] at h1
      have aux_sym_8602 := NumberField.house_nonneg (u : L)
      have hpos : 0 < 1 + NumberField.house (((aux_sym_7877.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L) :=
        add_pos_of_pos_of_nonneg one_pos (NumberField.house_nonneg _)
      have ha0 := abs_nonneg (cN v : ℝ)
      calc Real.log (1 + NumberField.house (((aux_sym_7877.τ • u - ((cN v : ℤ) : 𝓞 L) : 𝓞 L)) : L))
          ≤ Real.log ((1 + NumberField.house (u : L)) * (1 + |(cN v : ℝ)|)) :=
            Real.log_le_log hpos (by nlinarith only [h1, aux_sym_8602, ha0, mul_nonneg aux_sym_8602 ha0])
        _ = Real.log (1 + NumberField.house (u : L)) + Real.log (1 + |(cN v : ℝ)|) :=
            Real.log_mul (by linarith only [aux_sym_8602] : (0 : ℝ) < 1 + NumberField.house (u : L)).ne'
              (by linarith only [ha0] : (0 : ℝ) < 1 + |(cN v : ℝ)|).ne'
        _ ≤ sc.T ^ 2 + sc.T ^ 2 := add_le_add h_step_12595 (hI.aux_sym_5417 v)
        _ = 2 * sc.T ^ 2 := by ring
    refine AuxNs26.AuxNs6603.mono _ (card_ne_zero_of_number_field_log_lem w hI.hω aux_sym_8036 (by positivity) hH) le_rfl fun P hP h => ?_
    intro heq
    apply h
    rw [map_sub, heq, w.zmod_eq_lem_22 (hI.hω (Finset.mem_coe.mpr hP)) 1 (cN v), sub_self]
  have aux_sym_3246 := AuxNs26.mem_of_finset_lem_74 sc.ω Finset.univ
    (fun _ => 2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ)
    (fun v P => w.aux_sym_3555 P 1 (aux_sym_7877.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1))) aux_sym_6589
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at aux_sym_3246
  have aux_sym_1427 : (k : ℝ) * (2 * (Fintype.card w.D : ℝ) * (2 * sc.T ^ 2 + 1) / sc.ω.Λ) ≤
      4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := by
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ h_step_24673.le
    have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hdk := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ k * (2 * sc.T ^ 2 + 1))
    nlinarith only [hdk, aux_sym_6142, mul_nonneg aux_sym_6142 (sq_nonneg sc.T), sq_nonneg sc.T]
  have h_step_23811 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) h_step_24673.le)
  have aux_sym_10702 : sc.ω.AuxNs6603 ((sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) fun P =>
      Function.Injective (fun v => (cN v : ZMod P)) ∧
        ∀ v, w.aux_sym_3555 P 1 (aux_sym_7877.τ • u) ≠ ((cN v : ℤ) : ZMod ((P : ℕ) ^ 1)) :=
    AuxNs26.AuxNs6603.mono _ (AuxNs26.AuxNs6603.aux_decl_400 _ hI.aux_sym_10702 aux_sym_3246) (by linarith only [aux_sym_1427]) fun P _ hP =>
      ⟨hP.1, fun v => hP.2 v (Finset.mem_univ v)⟩
  have aux_sym_9320 := fun v => AuxNs26.AuxNs6603.mono _ (hI.aux_sym_9320 v) h_step_23811 fun P _ hP => hP
  have h_step_23817 := dist_nnreal_le_of_number_field_lem_2 w (T := sc.T ^ 2) (aux_sym_1872 := g.β * sc.T ^ 2)
    (e := aux_sym_7877.aux_sym_998 * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + aux_sym_7877.aux_sym_998 * sc.G) (B := B + aux_sym_7877.aux_sym_998 * sc.G)
    (τ₀ := sc.τ / 4) (τ' := sc.τ) (h_step_30182 := 1 / 10) (one_le_pow₀ aux_sym_9572) (fun P hP => (hI.hn P hP).trans h_step_23329)
    aux_sym_7877.j aux_sym_7877.τ (hI.hcard.trans h_step_23329) aux_sym_7877.b hI.hb (le_trans (by norm_num) hI.aux_sym_4053) hI.aux_sym_6184 hI.hsupp hI.aux_sym_9839 hI.hint
    hI.hk hI.aux_sym_3898 hI.heq aux_sym_7877.V hI.hV hI.hω (hI.aux_sym_10160.trans h_step_23329) hI.aux_sym_1020 cN hI.hc hI.aux_sym_5417 u hu h_step_12595 aux_sym_10702 D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) h_step_26352) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) h_step_26352) aux_sym_9320 h_step_47763 h_step_2013 (by linarith only [sc.aux_sym_3445]) hx0
    (AuxNs1686.aux_sym_49.mono w hxA (le_add_of_nonneg_left h_step_12408) (le_add_of_nonneg_left hB0) le_rfl) h_step_23264 h_step_29987
    (by linarith only [sc.aux_sym_3445]) (le_trans (mul_le_mul_of_nonneg_left hI.aux_sym_8195 (by positivity)) hI.aux_sym_959) hΛ
  exact h_step_23817.trans hnum

open Classical in
theorem dist_nnreal_le_lem_6 {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (h_step_4520 : w.AuxNs3444 c sc g)
    (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : aux_sym_10033.AuxStruct29 w.W.M k} {R B : ℝ}
    (hI : AlgHomZmodDistStruct w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B aux_sym_7877.j aux_sym_7877.τ aux_sym_7877.b k aux_sym_7877.V cN D) :
    ∀ x : w.W.M.F,
    w.AuxNs6522 sc (aux_sym_7877.a ∘ @Equiv.swap _ (Classical.decEq _) (none, aux_sym_7877.τ) (some (.inr aux_sym_7877.j), aux_sym_7877.τ)) aux_sym_7877.V x →
      dist (((k : ℝ≥0))⁻¹ • (D.aux_sym_228.aux_sym_347 (1, 0)).aux_sym_2728) (aux_sym_7877.aux_sym_998.toNNReal • x) ≤ g.β / sc.T ^ 9 := by
  intro x hx
  obtain ⟨h_step_47831, h_step_26352, h_step_12408, hB0, -, h_step_29987, hΛ, hnum⟩ := MeasureGaloisNs218.aux_le_lem_6365 hc h_step_4520 aux_sym_7877 hk hI
  have hT := hI.hT
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have h_step_23329 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_24673 : 0 < sc.ω.Λ := sc.ω.fld_258
  obtain ⟨hx0, hxA, h_step_42628⟩ := AuxNs1686.alg_hom_zmod_eq_zero_of_nnreal_lem w sc (fun i => aux_sym_7877.aux_sym_3831 _) hx h_step_47831
  have h_step_11398 : (aux_sym_7877.aux_sym_998.toNNReal •
      (aux_sym_7877.a ∘ @Equiv.swap _ (Classical.decEq _) (none, aux_sym_7877.τ) (some (.inr aux_sym_7877.j), aux_sym_7877.τ))) =
      aux_sym_7877.b ∘ Equiv.swap (none, aux_sym_7877.τ) (some (.inr aux_sym_7877.j), aux_sym_7877.τ) := by
    have h_step_12413 : @Equiv.swap (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) (Classical.decEq _) (none, aux_sym_7877.τ)
        (some (Sum.inr aux_sym_7877.j), aux_sym_7877.τ) = Equiv.swap (none, aux_sym_7877.τ) (some (Sum.inr aux_sym_7877.j), aux_sym_7877.τ) := by
      convert rfl
    rw [h_step_12413]
    funext i m μ
    rfl
  have h_step_23264 : sc.ω.AuxNs6603 (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      w.algHomZmodDef_5 P sc.n (sc.τ / 4) E' aux_sym_7877.V →
      dist (w.aux_sym_27 P (aux_sym_7877.aux_sym_998.toNNReal • x))
        (w.aux_sym_345.aux_decl_413 P sc.n (aux_sym_7877.b ∘ Equiv.swap (none, aux_sym_7877.τ) (some (.inr aux_sym_7877.j), aux_sym_7877.τ)) E') ≤ aux_sym_7877.aux_sym_998 * sc.e := by
    rw [← h_step_11398]
    refine AuxNs26.AuxNs6603.mono _ h_step_42628 le_rfl fun P _ hP E' h_step_42058 => hP E' ⟨h_step_42058.1, fun α τ' => ?_⟩
    exact (h_step_42058.2 α τ').trans (by linarith only [sc.aux_sym_3445])
  have h_step_23811 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right (div_nonneg (by positivity) h_step_24673.le)
  have aux_sym_10702 := AuxNs26.AuxNs6603.mono _ hI.aux_sym_10702 h_step_23811 fun P _ hP => hP
  have aux_sym_9320 := fun v => AuxNs26.AuxNs6603.mono _ (hI.aux_sym_9320 v) h_step_23811 fun P _ hP => hP
  have h_step_23817 := dist_nnreal_le_of_alg_hom_lem_3 w (T := sc.T ^ 2) (aux_sym_1872 := g.β * sc.T ^ 2)
    (e := aux_sym_7877.aux_sym_998 * sc.e) (e₁ := g.β * (sc.T ^ 190)⁻¹) (R := R + aux_sym_7877.aux_sym_998 * sc.G) (B := B + aux_sym_7877.aux_sym_998 * sc.G)
    (h_step_30182 := 1 / 10) (one_le_pow₀ aux_sym_9572) (fun P hP => (hI.hn P hP).trans h_step_23329)
    aux_sym_7877.j aux_sym_7877.τ (hI.hcard.trans h_step_23329) aux_sym_7877.b hI.hb (le_trans (by norm_num) hI.aux_sym_4053) hI.aux_sym_6184 hI.hsupp hI.aux_sym_9839 hI.hint
    hI.hk hI.aux_sym_3898 hI.heq aux_sym_7877.V hI.hV hI.hω (hI.aux_sym_10160.trans h_step_23329) hI.aux_sym_1020 cN hI.hc hI.aux_sym_5417 aux_sym_10702 D
    hI.hg (fun v => le_add_of_le_of_nonneg (hI.hR v) h_step_26352) hI.hfin
    (fun v => le_add_of_le_of_nonneg (hI.hD v) h_step_26352) aux_sym_9320 hx0
    (AuxNs1686.aux_sym_49.mono w hxA (le_add_of_nonneg_left h_step_12408) (le_add_of_nonneg_left hB0) le_rfl) h_step_23264 h_step_29987
    (by linarith only [sc.aux_sym_3445]) (le_trans (mul_le_mul_of_nonneg_left hI.aux_sym_8195 (by positivity)) hI.aux_sym_959) hΛ
  exact h_step_23817.trans hnum

end aux_sym_9833.Field.AuxNs305.AuxNs3284
