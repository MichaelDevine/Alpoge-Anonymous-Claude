module
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.ZMod.ZmodFinsetCard11
public import Proofs.Measure.MeasurableExpNnreal2
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Galois.GaloisNumberFieldAlgHomLe70
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureGaloisNumberField263
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero64
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero46
public import Proofs.Measure.MeasureFilterDistEq13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs4125
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field aux_sym_9833 aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

open Classical in
theorem of_alg_hom_zmod_lem_3 {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : ν → aux_sym_1797 → 𝓞 L} (h : w.algHomZmodDef_5 P n ε E V)
    (i : ν × (L ≃ₐ[ℚ] L)) : AuxNs2909 (E i) :=
  aux_sym_9833.aux_lem_23252 h.1 i

theorem of_alg_hom_zmod_lem_13 (sc : AuxStruct286) (σ : L ≃ₐ[ℚ] L) {q : ℕ} [NeZero q] {a₁ a₂ : ℕ → ℝ → ℝ≥0}
    (a : Unit × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {G₀ e₀ : ℝ}
    (J₁ : w.AuxStruct96 sc.ω 1 q sc.n a₁ G₀ G₀ e₀ sc.τ e₀) (J₂ : w.AuxStruct96 sc.ω σ q sc.n a₂ G₀ G₀ e₀ sc.τ e₀)
    (hcone : ∀ (P : Nat.Primes) (E : Unit × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n)), (∀ i, AuxNs2909 (E i)) →
      (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E i)) =
        w.aux_sym_345.aux_decl_194 P sc.n a₁ (E ((), 1)) ⊞₂ w.aux_sym_345.aux_decl_194 P sc.n a₂ (E ((), σ)))
    (hω : w.AuxStruct101 sc.ω) (he₀ : 0 < e₀) (he : 60 * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (h_step_13977 : Real.log (G₀ / e₀) ≤ sc.T) (hG : 200 * w.aux_sym_9065 * sc.T * G₀ ≤ sc.G)
    (Y : aux_sym_1797 → aux_sym_8728 w.D q) (hY : AuxNs2909 Y) :
    w.AuxNs6522 sc a (fun _ => w.algHomDef_175 1 Y) (J₁.Y Y ⊞₂ J₂.Y Y) := by
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have hep := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / 100 := sc.aux_sym_2272.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hc1 : (1 : ℝ) ≤ w.aux_sym_9065 := aux_sym_1538.trans hdc
  have h_step_14258 : e₀ ≤ 1 := by linarith
  have h_step_12095 : (0 : ℝ) < G₀ := by linarith
  have h_step_14040 : (100 : ℝ) ≤ w.aux_sym_9065 * sc.T := by nlinarith
  obtain ⟨X, h_step_47152⟩ : ∃ X : ℝ, X = w.aux_sym_9065 * sc.T * G₀ := ⟨_, rfl⟩
  have h_step_9071 : 100 * G₀ ≤ X := by rw [h_step_47152]; nlinarith
  have hGX : 200 * X ≤ sc.G := by rw [h_step_47152]; linarith [hG]
  obtain ⟨S, h_step_38171⟩ : ∃ S : ℝ, S = ((2 : ℕ) : ℝ) * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_step_38171]; positivity
  have h_step_12023 : S ≤ 6 * G₀ := by rw [h_step_38171]; push_cast; linarith
  have hpos : 0 < 2 * S / e₀ := by rw [h_step_38171]; positivity
  have h_step_14704 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by
    rw [le_div_iff₀ he₀, h_step_38171]; push_cast; nlinarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have h_step_6083 : 2 * S / e₀ ≤ 12 * (G₀ / e₀) := by
      rw [show 12 * (G₀ / e₀) = 12 * G₀ / e₀ by ring]
      exact div_le_div_of_nonneg_right (by linarith) he₀.le
    have h12 : Real.log 12 ≤ 11 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (12 * (G₀ / e₀)) := Real.log_le_log hpos h_step_6083
      _ = Real.log 12 + Real.log (G₀ / e₀) := Real.log_mul (by norm_num) (div_pos h_step_12095 he₀).ne'
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨aux_sym_5128, h_step_47527⟩ : ∃ aux_sym_5128 : ℝ, aux_sym_5128 = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← h_step_47527] at h_step_14704 hL
  obtain ⟨aux_sym_4554, h_step_17132⟩ : ∃ aux_sym_4554 : ℝ, aux_sym_4554 = ((2 : ℕ) : ℝ) * G₀ + w.aux_sym_9065 * ((2 : ℕ) : ℝ) * S * aux_sym_5128 := ⟨_, rfl⟩
  have aux_sym_9614 : S * aux_sym_5128 ≤ (6 * G₀) * (3 * sc.T) := mul_le_mul h_step_12023 hL h_step_14704 (by positivity)
  have h_step_40651 : w.aux_sym_9065 * (S * aux_sym_5128) ≤ 18 * X := by
    have h := mul_le_mul_of_nonneg_left aux_sym_9614 (by linarith : (0 : ℝ) ≤ w.aux_sym_9065)
    have e : w.aux_sym_9065 * ((6 * G₀) * (3 * sc.T)) = 18 * X := by rw [h_step_47152]; ring
    linarith
  have h_step_39381 : 0 ≤ w.aux_sym_9065 * (S * aux_sym_5128) := mul_nonneg (by linarith) (mul_nonneg hS0 h_step_14704)
  have h_step_46705 : aux_sym_4554 = 2 * G₀ + 2 * (w.aux_sym_9065 * (S * aux_sym_5128)) := by rw [h_step_17132]; push_cast; ring
  have h_step_21425 : 0 ≤ aux_sym_4554 := by rw [h_step_46705]; linarith
  have h_step_42719 : aux_sym_4554 ≤ sc.G := by rw [h_step_46705]; linarith
  have h_step_50900 : 2 * S ≤ sc.G := by linarith
  have h_step_17680 : S ≤ sc.G := by linarith
  have h_step_21523 : (Fintype.card w.D : ℝ) ≤ sc.G := by nlinarith
  have h_step_298 : (100 : ℝ) ≤ sc.G := hT.trans h_step_41943
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * aux_sym_4554) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.fld_1990
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 4 ^ 3) = sc.G ^ 20 / (64 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have h_step_20782 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have h_step_42603 : (4096 : ℝ) ≤ sc.G ^ 17 :=
      calc (4096 : ℝ) ≤ 100 ^ 17 := by norm_num
        _ ≤ sc.G ^ 17 := pow_le_pow_left₀ (by norm_num) h_step_298 17
    have h_step_7039 : S * aux_sym_4554 ≤ sc.G * sc.G := mul_le_mul h_step_17680 h_step_42719 h_step_21425 (by linarith)
    have h_step_45096 : (Fintype.card w.D : ℝ) * (S * aux_sym_4554) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul h_step_21523 h_step_7039 (mul_nonneg hS0 h_step_21425) (by linarith)
    have h_step_21241 : (Fintype.card w.D : ℝ) * (S * aux_sym_4554) * sc.e ^ 17 ≤ sc.G * (sc.G * sc.G) * 1 :=
      mul_le_mul h_step_45096 h_step_20782 (by positivity) (by positivity)
    have h_step_504 := mul_le_mul_of_nonneg_right h_step_42603 (by positivity : (0 : ℝ) ≤ sc.G ^ 3)
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * aux_sym_4554) * (64 * sc.e ^ 17) =
        4096 * ((Fintype.card w.D : ℝ) * (S * aux_sym_4554) * sc.e ^ 17) := by push_cast; ring
    have e2 : sc.G * (sc.G * sc.G) * 1 = sc.G ^ 3 := by ring
    have aux_sym_7858 : sc.G ^ 17 * sc.G ^ 3 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at h_step_21241
    rw [aux_sym_7858] at h_step_504
    linarith
  have h_step_46660 : (Fintype.card w.D : ℝ) * (8 * S * ((2 : ℕ) : ℝ) ^ 3 * (((2 : ℕ) : ℝ) * G₀ +
      w.aux_sym_9065 * ((2 : ℕ) : ℝ) * S * Real.log (2 * S / e₀))) / (sc.e / 4) ^ 3 ≤ sc.ω.Λ := by
    rw [← h_step_47527, ← h_step_17132]; exact hΛ
  set u : Fin 2 → w.W.M.F := ![J₁.Y Y, J₂.Y Y] with hu
  have hu0 : ∀ i, (u i).aux_sym_181 = 0 ∧ w.aux_sym_49 (u i) G₀ G₀ e₀ := by
    intro i
    fin_cases i
    exacts [⟨AuxNs1686.AuxStruct96.aux_sym_181 w J₁ hY, J₁.approx Y hY⟩, ⟨AuxNs1686.AuxStruct96.aux_sym_181 w J₂ hY, J₂.approx Y hY⟩]
  obtain ⟨h_step_35244, h_step_455⟩ := w.dist_log_le_of_nnreal_lem_2 (Finset.univ : Finset (Fin 2)) (N := 2) (by simp) (by norm_num) u
    (fun _ => 1) sc.ω hω (fun i _ => (hu0 i).1) (fun i _ => (hu0 i).2) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ h_step_14258 (by positivity) h_step_38171 h_step_46660
  simp only [one_smul] at h_step_35244 h_step_455
  rw [← h_step_47527, ← h_step_17132] at h_step_35244
  have hx : (aux_sym_4518 Finset.univ u) = J₁.Y Y ⊞₂ J₂.Y Y := AuxNs2796.finset_eq_lem_94 u
  rw [hx] at h_step_35244 h_step_455
  refine ⟨hx ▸ w.eq_zero_of_finset_lem_37 Finset.univ u (fun i _ => (hu0 i).1),
    AuxNs1686.aux_sym_49.mono w h_step_35244 h_step_50900 h_step_42719 (by push_cast; linarith), ?_⟩
  have hn₁ := J₁.names Y hY
  have hn₂ := J₂.names Y hY
  refine AuxNs26.AuxNs6603.mono (ω := sc.ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) hn₁ hn₂) h_step_455)
    (by linarith) ?_
  rintro P _ ⟨⟨h₁, h₂⟩, hm⟩ E hE
  have h_step_23314 : ∀ i, AuxNs2909 (E i) := of_alg_hom_zmod_lem_3 w hE
  convert_to dist (w.aux_sym_27 P (J₁.Y Y ⊞₂ J₂.Y Y))
      (w.aux_sym_345.aux_decl_194 P sc.n a₁ (E ((), 1)) ⊞₂ w.aux_sym_345.aux_decl_194 P sc.n a₂ (E ((), σ))) ≤ sc.e using 2
  · exact hcone P E h_step_23314
  have hh₁ : w.AuxNs4512 P sc.n sc.τ (E ((), 1)) (fun o => aux_sym_1850 (w.aux_decl_33 1) (Y o)) :=
    ⟨h_step_23314 _, by simpa only [one_smul] using hE.2 () 1⟩
  have hh₂ : w.AuxNs4512 P sc.n sc.τ (E ((), σ)) (fun o => aux_sym_1850 (w.aux_decl_33 σ) (Y o)) := by
    refine ⟨h_step_23314 _, ?_⟩
    have h := hE.2 () σ
    convert h using 4 with o
    exact congrArg (w.aux_sym_3555 P sc.n) (w.eq_of_alg_hom_lem_149 σ Y o)
  have aux_sym_6589 : (aux_sym_4518 Finset.univ fun i => w.aux_sym_27 P (u i)) = w.aux_sym_27 P (J₁.Y Y) ⊞₂ w.aux_sym_27 P (J₂.Y Y) :=
    AuxNs2796.finset_eq_lem_94 _
  have hlip := dist_sum_le_of_finset_lem_2 (Finset.univ : Finset (Fin 2)) (fun i => w.aux_sym_27 P (u i))
    ![w.aux_sym_345.aux_decl_194 P sc.n a₁ (E ((), 1)), w.aux_sym_345.aux_decl_194 P sc.n a₂ (E ((), σ))]
  rw [aux_sym_6589, AuxNs2796.finset_eq_lem_94, Fin.sum_univ_two] at hlip
  have hd₁ : dist (w.aux_sym_27 P (J₁.Y Y)) (w.aux_sym_345.aux_decl_194 P sc.n a₁ (E ((), 1))) ≤ e₀ := h₁ _ hh₁
  have hd₂ : dist (w.aux_sym_27 P (J₂.Y Y)) (w.aux_sym_345.aux_decl_194 P sc.n a₂ (E ((), σ))) ≤ e₀ := h₂ _ hh₂
  rw [aux_sym_6589] at hm
  calc dist (w.aux_sym_27 P (J₁.Y Y ⊞₂ J₂.Y Y))
        (w.aux_sym_345.aux_decl_194 P sc.n a₁ (E ((), 1)) ⊞₂ w.aux_sym_345.aux_decl_194 P sc.n a₂ (E ((), σ)))
      ≤ dist (w.aux_sym_27 P (J₁.Y Y ⊞₂ J₂.Y Y)) (w.aux_sym_27 P (J₁.Y Y) ⊞₂ w.aux_sym_27 P (J₂.Y Y)) +
          dist (w.aux_sym_27 P (J₁.Y Y) ⊞₂ w.aux_sym_27 P (J₂.Y Y))
            (w.aux_sym_345.aux_decl_194 P sc.n a₁ (E ((), 1)) ⊞₂ w.aux_sym_345.aux_decl_194 P sc.n a₂ (E ((), σ))) := dist_triangle _ _ _
    _ ≤ (20 * ((2 : ℕ) : ℝ) * e₀ + sc.e / 4) + (e₀ + e₀) := by
        refine add_le_add hm (hlip.trans ?_)
        exact add_le_add (by simpa [hu] using hd₁) (by simpa [hu] using hd₂)
    _ ≤ sc.e := by push_cast; linarith

theorem alg_hom_of_log_card_lem (sc sc₁ sc' : AuxStruct286) (g : aux_sym_6503) (h1 : sc₁.n = 1) (hω : sc₁.ω = sc.ω) (hT : sc₁.T = sc.T)
    (he : sc₁.e = sc.e) (hτ : sc₁.τ = sc.τ) (hG : sc₁.G = sc.G) (hlo : sc₁.lo = sc.lo) (hY : sc₁.Y = sc.Y)
    (hc : w.aux_sym_9065 ≤ sc.T) (h_step_23329 : sc.T ≤ sc'.T) (h_step_22505 : sc'.ω = sc.ω) (hn' : sc'.n = sc.n) (h_step_50089 : sc'.lo = sc.lo) (hY' : sc'.Y = sc.Y)
    (hτ' : sc'.τ ≤ sc.τ) (aux_sym_7719 : 60 * (Fintype.card w.D : ℝ) * sc.e ≤ sc'.e)
    (h_step_4642 : (Fintype.card w.D : ℝ) * sc.e + sc'.e / 2 ≤ 1 / 10)
    (hG' : 50 * w.aux_sym_9065 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc'.T * sc.G ≤ sc'.G) (aux_sym_5417 : Real.log (sc.G / sc.e) ≤ sc'.T)
    (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (aux_sym_8806 : AuxStruct14 g Lp) (iA aux_sym_6470 : ℕ) (h_step_2835 : iA ≤ aux_sym_6470) (htA : aux_sym_6470 ≤ g.K) {aux_sym_3147 : ℕ} [NeZero aux_sym_3147]
    (aux_sym_903 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc'.τ * aux_sym_3147)
    (aux_sym_4873 : w.AuxNs3805 sc₁ 1 aux_sym_3147 (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470)) (h_step_9553 : w.AuxNs3805 sc σ aux_sym_3147 (aux_sym_8806.nnrealFinsetIndicatorDef iA))
    (Y : aux_sym_1797 → aux_sym_8728 w.D aux_sym_3147) (h_step_21911 : AuxNs2909 Y) :
    w.AuxNs6522 sc' (fun i : Unit × (L ≃ₐ[ℚ] L) => (algHomDef_44 σ (g.aux_sym_4361 iA aux_sym_6470) (aux_sym_8806.auxDef_13255 iA) i.2).aux_sym_3831)
      (fun _ => w.algHomDef_175 1 Y) (aux_sym_4873.Y Y ⊞₂ h_step_9553.Y Y) := by
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hc1 : (1 : ℝ) ≤ w.aux_sym_9065 := aux_sym_1538.trans w.card_le_lem_138
  have h_step_51548 : (0 : ℝ) < sc.G := by linarith [sc.aux_sym_5686, sc.aux_sym_10381]
  have hA1 : AuxNs5949 1 (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470) := h1 ▸ aux_sym_4873.aux_sym_3831
  have hAn : AuxNs5949 sc'.n (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470) :=
    ⟨hA1.1, hA1.2.1, hA1.2.2.1, fun m hm => hA1.2.2.2 m (le_trans sc'.aux_sym_1418 hm)⟩
  have h_step_6099 : AuxNs5949 sc'.n (aux_sym_8806.nnrealFinsetIndicatorDef iA) := hn' ▸ h_step_9553.aux_sym_3831
  have key : ∀ {ω₁ : AuxNs26} {n₁ : ℕ} {G₁ e₁ τ₁ : ℝ}
      (J : w.AuxStruct96 ω₁ 1 aux_sym_3147 n₁ (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470) G₁ G₁ e₁ τ₁ e₁), ω₁ = sc.ω → n₁ = 1 → G₁ = sc.G →
      e₁ = sc.e → τ₁ = sc.τ →
      ∃ J' : w.AuxStruct96 sc.ω 1 aux_sym_3147 1 (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470) sc.G sc.G sc.e sc.τ sc.e, J'.Y = J.Y := by
    intro ω₁ n₁ G₁ e₁ τ₁ J h₁ h₂ h₃ h₄ h₅
    subst h₁ h₂ h₃ h₄ h₅
    exact ⟨J, rfl⟩
  obtain ⟨J₀, hJ₀⟩ := key aux_sym_4873.toAuxStruct96 hω h1 hG he hτ
  obtain ⟨J₁', h_step_48303⟩ := AuxNs1686.AuxStruct96.aux_decl_132 w hA1 J₀ sc.aux_sym_1418
  obtain ⟨h_step_9596, h_step_10969⟩ := AuxNs1686.AuxStruct96.mono w J₁' le_rfl le_rfl le_rfl hτ' le_rfl
  obtain ⟨h_step_13851, h_step_36401⟩ := AuxNs1686.AuxStruct96.mono w h_step_9553.toAuxStruct96 le_rfl le_rfl le_rfl hτ' le_rfl
  have hJ₁ : ∃ J : w.AuxStruct96 sc'.ω 1 aux_sym_3147 sc'.n (g.nnrealFinsetIndicatorDef_9 iA aux_sym_6470) sc.G sc.G sc.e sc'.τ sc.e, J.Y = aux_sym_4873.Y := by
    rw [h_step_22505, hn']
    exact ⟨h_step_9596, by rw [h_step_10969, h_step_48303, hJ₀]⟩
  have h_step_18401 : ∃ J : w.AuxStruct96 sc'.ω σ aux_sym_3147 sc'.n (aux_sym_8806.nnrealFinsetIndicatorDef iA) sc.G sc.G sc.e sc'.τ sc.e, J.Y = h_step_9553.Y := by
    rw [h_step_22505, hn']
    exact ⟨h_step_13851, h_step_36401⟩
  obtain ⟨K₁, hK₁⟩ := hJ₁
  obtain ⟨K₂, hK₂⟩ := h_step_18401
  have h_step_46737 : w.AuxStruct101 sc'.ω := h_step_22505 ▸ hω ▸ aux_sym_4873.aux_sym_1790
  have h_step_12285 : 60 * sc.e ≤ sc'.e := by nlinarith [sc.aux_sym_1729]
  have aux_sym_5488 : (4 : ℝ) ≤ ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have h_step_22119 : 200 * w.aux_sym_9065 * sc'.T * sc.G ≤ sc'.G := by
    have h0 : 0 ≤ 50 * w.aux_sym_9065 * sc'.T * sc.G := by
      have := sc'.aux_sym_5686
      positivity
    nlinarith
  have hres := of_alg_hom_zmod_lem_13 w sc' σ
    (fun i : Unit × (L ≃ₐ[ℚ] L) => (algHomDef_44 σ (g.aux_sym_4361 iA aux_sym_6470) (aux_sym_8806.auxDef_13255 iA) i.2).aux_sym_3831) K₁ K₂
    (fun P E hE => MeasureGaloisNs215.alg_hom_finset_of_zmod_lem w P sc'.n g σ aux_sym_8806 iA aux_sym_6470 h_step_2835 htA hAn h_step_6099 E hE) h_step_46737 sc.aux_sym_1729 h_step_12285
    (by linarith [sc.aux_sym_5686, sc.aux_sym_10381]) aux_sym_5417 h_step_22119 Y h_step_21911
  rw [hK₁, hK₂] at hres
  exact hres

end aux_sym_9833.Field.AuxNs305.AuxNs4125
