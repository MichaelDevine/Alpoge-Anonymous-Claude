module
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureGaloisNumberField263
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero64
public import Proofs.Measure.MeasureGaloisNumberField273

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L) {sc : AuxStruct286}

private theorem aux_le_lem_2492 {β γ : Type} (E : aux_sym_1797 → β) (f : γ → β) (V V' : aux_sym_1797 → γ) :
    aux_sym_297 (fun o => E o ≠ f (V' o)) ≤ aux_sym_297 (fun o => E o ≠ f (V o)) + aux_sym_297 (fun o => V o ≠ V' o) := by
  unfold aux_sym_297
  calc aux_sym_7730.real {o | E o ≠ f (V' o)} ≤ aux_sym_7730.real ({o | E o ≠ f (V o)} ∪ {o | V o ≠ V' o}) := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro o ho
        by_contra hc
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc ho
        exact ho (by rw [hc.1, hc.2])
    _ ≤ aux_sym_7730.real {o | E o ≠ f (V o)} + aux_sym_7730.real {o | V o ≠ V' o} := measureReal_union_le _ _

open Classical in
private theorem AuxNs1686.of_alg_hom_zmod_lem_8 {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : ν → aux_sym_1797 → 𝓞 L} (h : w.algHomZmodDef_5 P n ε E V)
    (i : ν × (L ≃ₐ[ℚ] L)) : AuxNs2909 (E i) :=
  aux_sym_9833.aux_lem_23252 h.1 i

open Classical in
private theorem AuxNs1686.of_alg_hom_zmod_lem_5 {ν : Type} [Fintype ν] {P : Nat.Primes} {n : ℕ} {ε : ℝ}
    {E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} {V : ν → aux_sym_1797 → 𝓞 L} (h : w.algHomZmodDef_5 P n ε E V) (g : auxDef_4947) :
    AuxNs2909 fun o i => aux_decl_574 g⁻¹ (E i) o :=
  h.1.aux_decl_574 g⁻¹

theorem AuxNs1686.of_exp_log_lem_4 {ν : Type} [Fintype ν] [DecidableEq ν] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → ν × (L ≃ₐ[ℚ] L)) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0)
    (ha : ∀ α, AuxNs5949 sc.n (a α)) {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.AuxStruct96 sc.ω (e i).2 (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀) (hω : w.AuxStruct101 sc.ω)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, aux_sym_1797 → aux_sym_8728 w.D (q i)) (aux_sym_5944 : ∀ i ∈ s, AuxNs2909 (Z i)) (V : ν → aux_sym_1797 → 𝓞 L)
    (hV : ∀ i ∈ s, V (e i).1 = w.algHomDef_175 1 (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10)
    (aux_sym_7719 : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀) (h_step_13977 : Real.log (G₀ / e₀) ≤ sc.T)
    (hN' : (N : ℝ) ≤ Real.exp sc.T) (hG : 50 * w.aux_sym_9065 * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.AuxNs6522 sc a V (aux_sym_4518 s fun i => (J i).Y (Z i)) := by
  rename_i h_step_31253 _
  clear h_step_31253
  classical
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have hep := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / 100 := sc.aux_sym_2272.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.card_le_lem_138
  have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  have hc1 : (1 : ℝ) ≤ w.aux_sym_9065 := aux_sym_1538.trans hdc
  have aux_sym_3331 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_7190 : (0 : ℝ) < N := by linarith
  have h_step_12095 : (0 : ℝ) < G₀ := by linarith
  have hNe : (0 : ℝ) ≤ N * e₀ := by positivity
  have h_step_22700 : e₀ ≤ N * e₀ := le_mul_of_one_le_left he₀.le aux_sym_3331
  have h_step_14258 : e₀ ≤ 1 := by linarith
  obtain ⟨S, h_step_38171⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_step_38171]; positivity
  have aux_sym_6639 : S ≤ 3 * N * G₀ := by
    have h := mul_le_mul_of_nonneg_left hG₀ (by positivity : (0 : ℝ) ≤ 2 * N)
    rw [h_step_38171]
    linarith
  have h_step_6083 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by rw [h_step_38171]; positivity
  have h_step_14704 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by
    rw [le_div_iff₀ he₀, h_step_38171]
    have h := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ G₀ + 2) (by positivity : (0 : ℝ) ≤ N)
    linarith)
  have hL : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have h_step_8977 : Real.log N ≤ sc.T := by
      calc Real.log N ≤ Real.log (Real.exp sc.T) := Real.log_le_log h_step_7190 hN'
        _ = sc.T := Real.log_exp _
    have aux_sym_10106 : Real.log 6 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6); linarith
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos h_step_6083
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (mul_pos (by norm_num) h_step_7190).ne' (div_pos h_step_12095 he₀).ne',
            Real.log_mul (by norm_num) h_step_7190.ne']
      _ ≤ 3 * sc.T := by linarith
  obtain ⟨aux_sym_5128, h_step_47527⟩ : ∃ aux_sym_5128 : ℝ, aux_sym_5128 = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← h_step_47527] at h_step_14704 hL
  obtain ⟨aux_sym_4554, h_step_17132⟩ : ∃ aux_sym_4554 : ℝ, aux_sym_4554 = N * G₀ + w.aux_sym_9065 * N * S * aux_sym_5128 := ⟨_, rfl⟩
  have aux_sym_9614 : S * aux_sym_5128 ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul aux_sym_6639 hL h_step_14704 (by positivity)
  have hc0 : 0 ≤ w.aux_sym_9065 := by linarith
  have h_step_21425 : 0 ≤ aux_sym_4554 := by
    rw [h_step_17132]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have h2 : 0 ≤ w.aux_sym_9065 * (N : ℝ) * (S * aux_sym_5128) := mul_nonneg (by positivity) (mul_nonneg hS0 h_step_14704)
    nlinarith
  have h_step_38920 : (1 : ℝ) ≤ N * sc.T := one_le_mul_of_one_le_of_one_le aux_sym_3331 (by linarith)
  have h_step_54353 : (0 : ℝ) ≤ N ^ 2 * sc.T * G₀ := by positivity
  have hA : (N : ℝ) * G₀ ≤ N ^ 2 * sc.T * G₀ := by
    have h := mul_le_mul_of_nonneg_left h_step_38920 (by positivity : (0 : ℝ) ≤ N * G₀)
    calc (N : ℝ) * G₀ = N * G₀ * 1 := by ring
      _ ≤ N * G₀ * (N * sc.T) := h
      _ = N ^ 2 * sc.T * G₀ := by ring
  have hB : (1 : ℝ) ≤ N ^ 2 * sc.T * G₀ := le_trans (one_le_mul_of_one_le_of_one_le aux_sym_3331 hG₀) hA
  have h_step_31711 : N ^ 2 * sc.T * G₀ ≤ w.aux_sym_9065 * (N ^ 2 * sc.T * G₀) := le_mul_of_one_le_left h_step_54353 hc1
  have h_step_32086 : 50 * (w.aux_sym_9065 * (N ^ 2 * sc.T * G₀)) ≤ sc.G := by
    have e : 50 * (w.aux_sym_9065 * (N ^ 2 * sc.T * G₀)) = 50 * w.aux_sym_9065 * (N : ℝ) ^ 2 * sc.T * G₀ := by ring
    rw [e]; exact hG
  have h_step_42719 : aux_sym_4554 ≤ sc.G := by
    have h1 : w.aux_sym_9065 * (N : ℝ) * (S * aux_sym_5128) ≤ w.aux_sym_9065 * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left aux_sym_9614 (by positivity)
    have h2 : (N : ℝ) * G₀ ≤ w.aux_sym_9065 * (N ^ 2 * sc.T * G₀) := hA.trans h_step_31711
    have h5 : w.aux_sym_9065 * N * ((3 * N * G₀) * (3 * sc.T)) = 9 * (w.aux_sym_9065 * (N ^ 2 * sc.T * G₀)) := by ring
    have aux_sym_10106 : w.aux_sym_9065 * N * S * aux_sym_5128 = w.aux_sym_9065 * N * (S * aux_sym_5128) := by ring
    rw [h_step_17132, aux_sym_10106]
    linarith
  have h_step_50900 : 2 * S ≤ sc.G := by linarith
  have h_step_4998 : (1 : ℝ) ≤ N * sc.T * G₀ := one_le_mul_of_one_le_of_one_le h_step_38920 hG₀
  have hNX : (N : ℝ) ≤ N ^ 2 * sc.T * G₀ := by
    have h := mul_le_mul_of_nonneg_left h_step_4998 (by positivity : (0 : ℝ) ≤ N)
    calc (N : ℝ) = N * 1 := by ring
      _ ≤ N * (N * sc.T * G₀) := h
      _ = N ^ 2 * sc.T * G₀ := by ring
  have h_step_41074 : (N : ℝ) ≤ sc.G := by linarith
  have aux_sym_4071 : w.aux_sym_9065 ≤ w.aux_sym_9065 * (N ^ 2 * sc.T * G₀) := le_mul_of_one_le_right hc0 hB
  have h_step_21523 : (Fintype.card w.D : ℝ) ≤ sc.G := by linarith
  have hG : (100 : ℝ) ≤ sc.G := hT.trans h_step_41943
  have hΛ : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * aux_sym_4554) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.fld_1990
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 2 ^ 3) = sc.G ^ 20 / (8 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have h_step_20782 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have h_step_31608 : (64 : ℝ) ≤ sc.G ^ 14 :=
      calc (64 : ℝ) ≤ 100 ^ 14 := by norm_num
        _ ≤ sc.G ^ 14 := pow_le_pow_left₀ (by norm_num) hG 14
    have aux_sym_4271 : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) h_step_41074 3
    have h_step_32815 : S ≤ sc.G := by linarith
    have h_step_12985 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul h_step_32815 aux_sym_4271 (by positivity) (by linarith)
    have h_step_34918 : S * N ^ 3 * aux_sym_4554 ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul h_step_12985 h_step_42719 h_step_21425 (by positivity)
    have hX : 0 ≤ S * N ^ 3 * aux_sym_4554 := mul_nonneg (mul_nonneg hS0 (by positivity)) h_step_21425
    have h_step_22871 : (Fintype.card w.D : ℝ) * (S * N ^ 3 * aux_sym_4554) ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) :=
      mul_le_mul h_step_21523 h_step_34918 hX (by linarith)
    have hX' : 0 ≤ (Fintype.card w.D : ℝ) * (S * N ^ 3 * aux_sym_4554) := mul_nonneg (by positivity) hX
    have h_step_21241 : (Fintype.card w.D : ℝ) * (S * N ^ 3 * aux_sym_4554) * sc.e ^ 17 ≤ sc.G * (sc.G * sc.G ^ 3 * sc.G) * 1 :=
      mul_le_mul h_step_22871 h_step_20782 (by positivity) (by positivity)
    have aux_sym_9153 : 0 ≤ sc.G ^ 6 := by positivity
    have h_step_504 := mul_le_mul_of_nonneg_right h_step_31608 aux_sym_9153
    have e1 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * aux_sym_4554) * (8 * sc.e ^ 17) =
        64 * ((Fintype.card w.D : ℝ) * (S * N ^ 3 * aux_sym_4554) * sc.e ^ 17) := by ring
    have e2 : sc.G * (sc.G * sc.G ^ 3 * sc.G) * 1 = sc.G ^ 6 := by ring
    have aux_sym_7858 : sc.G ^ 14 * sc.G ^ 6 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at h_step_21241
    rw [aux_sym_7858] at h_step_504
    linarith
  have h_step_46660 : (Fintype.card w.D : ℝ) * (8 * S * N ^ 3 * (N * G₀ + w.aux_sym_9065 * N * S * Real.log (2 * S / e₀))) /
      (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    rw [← h_step_47527, ← h_step_17132]; exact hΛ
  obtain ⟨h_step_35244, h_step_455⟩ := w.dist_log_le_of_nnreal_lem_2 s hs hN (fun i => (J i).Y (Z i)) (fun _ => 1) sc.ω hω
    (fun i hi => ((J i).aux_sym_3123 _ (aux_sym_5944 i hi)).aux_sym_181) (fun i hi => (J i).approx _ (aux_sym_5944 i hi)) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ h_step_14258 (by positivity) h_step_38171 h_step_46660
  simp only [one_smul] at h_step_35244 h_step_455
  rw [← h_step_47527, ← h_step_17132] at h_step_35244
  refine ⟨w.eq_zero_of_finset_lem_37 s _ fun i hi => ((J i).aux_sym_3123 _ (aux_sym_5944 i hi)).aux_sym_181,
    AuxNs1686.aux_sym_49.mono w h_step_35244 h_step_50900 h_step_42719 (by linarith), ?_⟩
  have h_step_33781 := AuxNs26.mem_of_finset_lem_74 (ω := sc.ω) s (fun _ => ε₀)
    (fun i P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.AuxNs4512 P sc.n sc.τ E (fun o => aux_sym_1850 (w.aux_decl_33 (e i).2) (Z i o)) →
      dist (w.aux_sym_27 P ((J i).Y (Z i))) (w.aux_sym_345.aux_decl_194 P sc.n (a (e i)) E) ≤ e₀)
    fun i hi => (J i).names (Z i) (aux_sym_5944 i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at h_step_33781
  have hsN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have h_step_11817 : (s.card : ℝ) * ε₀ ≤ N * ε₀ := mul_le_mul_of_nonneg_right hsN hε₀
  have h_step_29987 : (s.card : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by linarith
  refine AuxNs26.AuxNs6603.mono (ω := sc.ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) h_step_33781 h_step_455) h_step_29987 ?_
  rintro P _ ⟨hn, hm⟩ E hE
  have h_step_23314 := w.of_alg_hom_zmod_lem_8 hE
  have hci := w.finset_of_zmod_nnreal_lem_9 P sc.n a ha E hE.1 s e he ha0
  have h_step_24901 : ∀ i ∈ s, aux_sym_297 (fun o => E (e i) o ≠ w.aux_sym_3555 P sc.n (aux_sym_1850 (w.aux_decl_33 (e i).2) (Z i o))) ≤ sc.τ := by
    intro i hi
    have h1 := hE.2 (e i).1 (e i).2
    rw [hV i hi] at h1
    convert h1 using 4 with o
    exact congrArg (w.aux_sym_3555 P sc.n) (w.eq_of_alg_hom_lem_149 (e i).2 (Z i) o)
  calc dist (w.aux_sym_27 P (aux_sym_4518 s fun i => (J i).Y (Z i))) (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E i))
      = dist (w.aux_sym_27 P (aux_sym_4518 s fun i => (J i).Y (Z i)))
          (aux_sym_4518 s fun i => w.aux_sym_345.aux_decl_194 P sc.n (a (e i)) (E (e i))) :=
        congrArg (fun z => dist (w.aux_sym_27 P (aux_sym_4518 s fun i => (J i).Y (Z i))) z) hci.symm
    _ ≤ dist (w.aux_sym_27 P (aux_sym_4518 s fun i => (J i).Y (Z i))) (aux_sym_4518 s fun i => w.aux_sym_27 P ((J i).Y (Z i))) +
          dist (aux_sym_4518 s fun i => w.aux_sym_27 P ((J i).Y (Z i)))
            (aux_sym_4518 s fun i => w.aux_sym_345.aux_decl_194 P sc.n (a (e i)) (E (e i))) := dist_triangle _ _ _
    _ ≤ (20 * N * e₀ + sc.e / 2) +
          ∑ i ∈ s, dist (w.aux_sym_27 P ((J i).Y (Z i))) (w.aux_sym_345.aux_decl_194 P sc.n (a (e i)) (E (e i))) :=
        add_le_add hm (dist_sum_le_of_finset_lem_2 _ _ _)
    _ ≤ (20 * N * e₀ + sc.e / 2) + ∑ i ∈ s, e₀ := by
        gcongr with i hi
        exact hn i hi (E (e i)) ⟨h_step_23314 (e i), h_step_24901 i hi⟩
    _ ≤ sc.e := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have aux_sym_7598 : (s.card : ℝ) * e₀ ≤ N * e₀ := mul_le_mul_of_nonneg_right hsN he₀.le
        linarith

theorem AuxNs1686.AuxNs6522.g {ν : Type} [Fintype ν] [DecidableEq ν] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {V : ν → aux_sym_1797 → 𝓞 L} {x : w.W.M.F} (h : w.AuxNs6522 sc a V x) (hω : w.AuxStruct101 sc.ω)
    (ha : ∀ i, AuxNs5949 sc.n (a i)) (hV : ∀ α, Loc (V α)) (g : auxDef_4947) :
    w.AuxNs6522 sc a (fun α => aux_decl_574 g (V α)) (g • x) := by
  rename_i h_step_31253
  clear h_step_31253
  classical
  obtain ⟨hm, ⟨y, hy, hd⟩, hM⟩ := h
  refine ⟨?_, ⟨g • y, AuxNs1686.IsRat.g w hy g, ?_⟩, ?_⟩
  · rw [(aux_eq_lem_2011 g x).2]; exact hm
  · rw [_root_.dist_smul]; exact hd
  · refine AuxNs26.AuxNs6603.mono (ω := sc.ω) hM le_rfl ?_
    intro P h_step_32314 hQ E hE
    have hP : P ∈ w.aux_sym_5458 := hω h_step_32314
    have h_step_23314 : ∀ i, AuxNs2909 (E i) := w.of_alg_hom_zmod_lem_8 hE
    set E' : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n) := fun i => aux_decl_574 g⁻¹ (E i) with h_step_37010
    have h_step_5022 : ∀ i, aux_decl_574 g (E' i) = E i := fun i => aux_sym_1069.aux_eq_lem_2021 g (E i)
    have h_step_34122 : w.algHomZmodDef_5 P sc.n sc.τ E' V := by
      refine ⟨w.of_alg_hom_zmod_lem_5 hE g, fun α τ' => ?_⟩
      have hloc : Loc (fun o => E' (α, τ') o ≠ w.aux_sym_3555 P sc.n (τ' • V α o)) :=
        (Loc.aux_sym_352 ((h_step_23314 (α, τ')).1.aux_decl_574 g⁻¹) ((hV α).comp fun v : 𝓞 L => w.aux_sym_3555 P sc.n (τ' • v))).comp
          fun p => p.1 ≠ p.2
      rw [← aux_eq_lem_7317 g hloc]
      have e1 : aux_decl_574 g (fun o => E' (α, τ') o ≠ w.aux_sym_3555 P sc.n (τ' • V α o)) =
          fun o => aux_decl_574 g (E' (α, τ')) o ≠ w.aux_sym_3555 P sc.n (τ' • aux_decl_574 g (V α) o) := rfl
      rw [e1, h_step_5022 (α, τ')]
      exact hE.2 α τ'
    have h1 := hQ E' h_step_34122
    have hcone : ∀ i, w.aux_sym_345.aux_decl_194 P sc.n (a i) (E i) = g • w.aux_sym_345.aux_decl_194 P sc.n (a i) (E' i) := by
      intro i
      simp only [aux_sym_9833.AuxNs1686.aux_decl_194]
      split_ifs with h7
      · rw [← (w.aux_sym_345.core P).aux_sym_5140 g,
          (aux_sym_9833.Cone.aux_sym_460 (w.aux_sym_345.sys P h7) (ha i)).eqv g (E' i) ((h_step_23314 i).aux_decl_574 g⁻¹), h_step_5022 i]
      · exact (aux_sym_9332 g).symm
    have aux_sym_903 : (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E i)) =
        g • aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E' i) := by
      rw [eq_of_finset_lem_52]; simp only [hcone]
    rw [w.aux_eq_lem_7466 hP g x]
    calc dist (g • w.aux_sym_27 P x) (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E i))
        = dist (g • w.aux_sym_27 P x) (g • aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E' i)) :=
          congrArg (fun z => dist (g • w.aux_sym_27 P x) z) aux_sym_903
      _ = dist (w.aux_sym_27 P x) (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E' i)) :=
          _root_.dist_smul g _ _
      _ ≤ sc.e := h1

theorem AuxNs1686.AuxNs6522.aux_le_lem_87 {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {V V' : ν → aux_sym_1797 → 𝓞 L} {x x' : w.W.M.F}
    (h : w.AuxNs6522 sc a V x) (h' : w.AuxNs6522 sc a V' x') (hω : w.AuxStruct101 sc.ω) (hc : w.aux_sym_9065 ≤ sc.T)
    (h_step_29830 : ∀ α, aux_sym_297 (fun o => V α o ≠ V' α o) ≤ sc.τ / 2)
    (aux_sym_1041 : ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), w.algHomZmodDef_5 P sc.n (sc.τ / 4) E V) :
    dist x x' ≤ 20 * sc.e := by
  rename_i h_step_31253
  clear h_step_31253
  classical
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.aux_sym_3445
  have he := sc.aux_sym_1729
  have key : sc.ω.AuxNs6603 (1 / 10 + 1 / 10) fun P => dist (w.aux_sym_27 P x) (w.aux_sym_27 P x') ≤ 2 * sc.e := by
    refine AuxNs26.AuxNs6603.mono (ω := sc.ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, h_step_50981, h_step_41553⟩ := aux_sym_1041 P hP
    have h1 := hx E ⟨h_step_50981, fun α τ' => (h_step_41553 α τ').trans (by linarith)⟩
    have h2 := hx' E ⟨h_step_50981, fun α τ' =>
      (aux_le_lem_2492 (E (α, τ')) (fun v => w.aux_sym_3555 P sc.n (τ' • v)) (V α) (V' α)).trans
        (by linarith [h_step_41553 α τ', h_step_29830 α])⟩
    calc dist (w.aux_sym_27 P x) (w.aux_sym_27 P x')
        ≤ dist (w.aux_sym_27 P x) (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E i)) +
            dist (aux_sym_4518 Finset.univ fun i => w.aux_sym_345.aux_decl_194 P sc.n (a i) (E i)) (w.aux_sym_27 P x') :=
          dist_triangle _ _ _
      _ ≤ sc.e + sc.e := add_le_add h1 ((dist_comm _ _).trans_le h2)
      _ = 2 * sc.e := by ring
  have hS : sc.G + 2 * (sc.e / 4) ≤ sc.G + sc.e / 2 := by linarith
  have hS0 : 0 < sc.G + sc.e / 2 := by have := sc.aux_sym_5686; have := sc.aux_sym_10381; linarith
  have hK : 0 < 18 * sc.e ^ 2 / (sc.G + sc.e / 2) := div_pos (by positivity) hS0
  have hd := w.dist_sqrt_le_lem_4 hA hA' (by positivity : (0 : ℝ) < sc.e / 4) hS hS hK sc.ω hω key
    (by have := aux_lt_lem_391 w sc hc; linarith)
  have hsq : Real.sqrt (8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2))) = 12 * sc.e := by
    rw [show 8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2)) = (12 * sc.e) ^ 2 by
      rw [mul_div_assoc', div_eq_iff hS0.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq] at hd
  linarith

end aux_sym_9833.Field.AuxNs305
