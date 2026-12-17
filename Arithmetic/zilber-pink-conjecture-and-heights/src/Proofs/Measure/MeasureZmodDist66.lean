module
public import Proofs.Measure.MeasureZmodDistLe71
public import Proofs.Measure.MeasureZmodNnrealLe14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable (w : AuxNs1686) {sc : AuxStruct286}

theorem AuxNs1686.of_exp_log_lem_4 {σ : Type} [Fintype σ] [DecidableEq σ] {ι : Type} (s : Finset ι) {N : ℕ}
    (hs : s.card ≤ N) (hN : 1 ≤ N) (e : ι → σ) (he : ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j)
    (a : σ → ℕ → ℝ → ℝ≥0) (ha0 : ∀ α, (∀ i ∈ s, e i ≠ α) → a α = 0) (ha : ∀ α, AuxNs5949 sc.n (a α))
    {q : ι → ℕ} [∀ i, NeZero (q i)] {G₀ e₀ ε₀ : ℝ} (J : ∀ i, w.AuxStruct96 sc.ω (q i) sc.n (a (e i)) G₀ G₀ e₀ sc.τ ε₀)
    (hε₀ : 0 ≤ ε₀) (Z : ∀ i, aux_sym_1797 → ZMod (q i)) (aux_sym_5944 : ∀ i ∈ s, AuxNs2909 (Z i)) (V : σ → aux_sym_1797 → ℤ)
    (hV : ∀ i ∈ s, V (e i) = aux_sym_1850 (Z i)) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ 1 / 10) (aux_sym_7719 : 60 * N * e₀ ≤ sc.e)
    (hG₀ : 1 ≤ G₀) (h_step_13977 : Real.log (G₀ / e₀) ≤ sc.T) (hN' : (N : ℝ) ≤ Real.exp sc.T)
    (hG : 10 ^ 5 * (N : ℝ) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.AuxNs6522 sc a V (aux_sym_4518 s fun i => (J i).Y (Z i)) := by
  classical
  have hT := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have hep := sc.aux_sym_1729
  have he1 : sc.e ≤ 1 / 100 := sc.aux_sym_2272.trans (by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have aux_sym_3331 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_7190 : (0 : ℝ) < N := by linarith
  have h_step_12095 : (0 : ℝ) < G₀ := by linarith
  have h_step_14258 : e₀ ≤ 1 := by nlinarith
  obtain ⟨S, h_step_38171⟩ : ∃ S : ℝ, S = N * (G₀ + 2) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [h_step_38171]; positivity
  have aux_sym_6639 : S ≤ 3 * N * G₀ := by rw [h_step_38171]; nlinarith
  have h_step_6083 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
    rw [show 6 * (N : ℝ) * (G₀ / e₀) = 6 * N * G₀ / e₀ by ring]
    exact div_le_div_of_nonneg_right (by linarith) he₀.le
  have hpos : 0 < 2 * S / e₀ := by rw [h_step_38171]; positivity
  have h_step_14704 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg (by rw [le_div_iff₀ he₀, h_step_38171]; nlinarith)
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
  obtain ⟨L, h_step_47527⟩ : ∃ L : ℝ, L = Real.log (2 * S / e₀) := ⟨_, rfl⟩
  rw [← h_step_47527] at h_step_14704 hL
  obtain ⟨aux_sym_4554, h_step_17132⟩ : ∃ aux_sym_4554 : ℝ, aux_sym_4554 = N * G₀ + 2000 * N * S * L := ⟨_, rfl⟩
  have aux_sym_9614 : S * L ≤ (3 * N * G₀) * (3 * sc.T) := mul_le_mul aux_sym_6639 hL h_step_14704 (by positivity)
  have h_step_21425 : 0 ≤ aux_sym_4554 := by
    rw [h_step_17132]
    have h1 : 0 ≤ (N : ℝ) * G₀ := by positivity
    have h2 : 0 ≤ 2000 * (N : ℝ) * (S * L) := mul_nonneg (by positivity) (mul_nonneg hS0 h_step_14704)
    linarith
  have h_step_38920 : (1 : ℝ) ≤ N * sc.T := by nlinarith
  have h_step_42719 : aux_sym_4554 ≤ sc.G := by
    have h1 : 2000 * (N : ℝ) * (S * L) ≤ 2000 * N * ((3 * N * G₀) * (3 * sc.T)) :=
      mul_le_mul_of_nonneg_left aux_sym_9614 (by positivity)
    have h2 : (N : ℝ) * G₀ ≤ N ^ 2 * G₀ * sc.T := by
      have := mul_le_mul_of_nonneg_left h_step_38920 (by positivity : (0 : ℝ) ≤ N * G₀)
      linarith
    rw [h_step_17132]
    linarith
  have h_step_50900 : 2 * S ≤ sc.G := by
    have aux_sym_10106 : (6 : ℝ) ≤ 10 ^ 5 * (N * sc.T) := by linarith
    have := mul_le_mul_of_nonneg_left aux_sym_10106 (by positivity : (0 : ℝ) ≤ N * G₀)
    linarith
  have h_step_41074 : (N : ℝ) ≤ sc.G := by
    have h1 : (1 : ℝ) ≤ 10 ^ 5 * (N * sc.T) * G₀ := by
      have := mul_le_mul h_step_38920 hG₀ (by norm_num) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ N)
    linarith
  have hG : (100 : ℝ) ≤ sc.G := hT.trans h_step_41943
  have hΛ : 8 * S * N ^ 3 * aux_sym_4554 / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.fld_1990
    rw [div_le_iff₀ (by positivity), div_pow, div_pow]
    have hR : sc.G ^ 20 / sc.e ^ 20 * (sc.e ^ 3 / 2 ^ 3) = sc.G ^ 20 / (8 * sc.e ^ 17) := by
      field_simp
      ring
    rw [hR, le_div_iff₀ (by positivity)]
    have h_step_20782 : sc.e ^ 17 ≤ 1 := pow_le_one₀ hep.le (by linarith)
    have h_step_18844 : (64 : ℝ) ≤ sc.G ^ 15 :=
      calc (64 : ℝ) ≤ 100 ^ 15 := by norm_num
        _ ≤ sc.G ^ 15 := pow_le_pow_left₀ (by norm_num) hG 15
    have aux_sym_4271 : (N : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by positivity) h_step_41074 3
    have h_step_32815 : S ≤ sc.G := by linarith
    have h_step_12985 : S * N ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul h_step_32815 aux_sym_4271 (by positivity) (by linarith)
    have h_step_34918 : S * N ^ 3 * aux_sym_4554 ≤ sc.G * sc.G ^ 3 * sc.G := mul_le_mul h_step_12985 h_step_42719 h_step_21425 (by positivity)
    have hX : 0 ≤ S * N ^ 3 * aux_sym_4554 := mul_nonneg (mul_nonneg hS0 (by positivity)) h_step_21425
    have h_step_21241 : S * N ^ 3 * aux_sym_4554 * sc.e ^ 17 ≤ sc.G * sc.G ^ 3 * sc.G * 1 := mul_le_mul h_step_34918 h_step_20782 (by positivity) (by positivity)
    have aux_sym_6163 : 0 ≤ sc.G ^ 5 := by positivity
    have h_step_504 := mul_le_mul_of_nonneg_right h_step_18844 aux_sym_6163
    have e1 : 8 * S * N ^ 3 * aux_sym_4554 * (8 * sc.e ^ 17) = 64 * (S * N ^ 3 * aux_sym_4554 * sc.e ^ 17) := by ring
    have e2 : sc.G * sc.G ^ 3 * sc.G * 1 = sc.G ^ 5 := by ring
    have aux_sym_7858 : sc.G ^ 15 * sc.G ^ 5 = sc.G ^ 20 := by ring
    rw [e1]
    rw [e2] at h_step_21241
    rw [aux_sym_7858] at h_step_504
    linarith
  have h_step_46660 : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    rw [← h_step_47527, ← h_step_17132]; exact hΛ
  obtain ⟨h_step_35244, h_step_455⟩ := w.dist_log_le_of_nnreal_lem_2 s hs hN (fun i => (J i).Y (Z i)) (fun _ => 1) sc.ω
    (fun i hi => (J i).mean _ (aux_sym_5944 i hi)) (fun i hi => (J i).approx _ (aux_sym_5944 i hi)) (fun _ _ => le_rfl) hG₀
    (by linarith) he₀ h_step_14258 (by positivity) h_step_38171 h_step_46660
  simp only [one_smul] at h_step_35244 h_step_455
  rw [← h_step_47527, ← h_step_17132] at h_step_35244
  refine ⟨w.eq_zero_of_finset_lem_37 s _ fun i hi => (J i).mean _ (aux_sym_5944 i hi),
    AuxNs1686.aux_sym_49.mono (w := w) h_step_35244 h_step_50900 h_step_42719 (by nlinarith), ?_⟩
  have h_step_33781 := AuxNs26.mem_of_finset_lem_74 (ω := sc.ω) s (fun _ => ε₀)
    (fun i P => ∀ E : aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2068 sc.τ E (aux_sym_1850 (Z i)) →
      dist (w.A.auxDef_6224 P ((J i).Y (Z i))) (w.aux_decl_194 P sc.n (a (e i)) E) ≤ e₀)
    fun i hi => (J i).names (Z i) (aux_sym_5944 i hi)
  simp only [Finset.sum_const, nsmul_eq_mul] at h_step_33781
  have hsN : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have h_step_29987 : (s.card : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10 := by nlinarith
  refine AuxNs26.AuxNs6603.mono (ω := sc.ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) h_step_33781 h_step_455) h_step_29987 ?_
  rintro P _ ⟨hn, hm⟩ E hE h_step_41553
  have h_step_23314 := aux_lem_23252 hE
  rw [← w.finset_of_zmod_nnreal_lem_9 P sc.n a ha E hE s e he ha0]
  calc dist (w.A.auxDef_6224 P (aux_sym_4518 s fun i => (J i).Y (Z i))) (aux_sym_4518 s fun i => w.aux_decl_194 P sc.n (a (e i)) (E (e i)))
      ≤ dist (w.A.auxDef_6224 P (aux_sym_4518 s fun i => (J i).Y (Z i))) (aux_sym_4518 s fun i => w.A.auxDef_6224 P ((J i).Y (Z i))) +
          dist (aux_sym_4518 s fun i => w.A.auxDef_6224 P ((J i).Y (Z i)))
            (aux_sym_4518 s fun i => w.aux_decl_194 P sc.n (a (e i)) (E (e i))) := dist_triangle _ _ _
    _ ≤ (20 * N * e₀ + sc.e / 2) +
          ∑ i ∈ s, dist (w.A.auxDef_6224 P ((J i).Y (Z i))) (w.aux_decl_194 P sc.n (a (e i)) (E (e i))) :=
        add_le_add hm (dist_sum_le_of_finset_lem_2 _ _ _)
    _ ≤ (20 * N * e₀ + sc.e / 2) + ∑ i ∈ s, e₀ := by
        gcongr with i hi
        refine hn i hi (E (e i)) ⟨h_step_23314 (e i), ?_⟩
        rw [← hV i hi]
        exact h_step_41553 (e i)
    _ ≤ sc.e := by
        rw [Finset.sum_const, nsmul_eq_mul]
        nlinarith

theorem AuxNs1686.AuxNs6522.g {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0} {V : σ → aux_sym_1797 → ℤ}
    {x : w.A.M.F} (h : w.AuxNs6522 sc a V x) (ha : ∀ α, AuxNs5949 sc.n (a α)) (hV : ∀ α, Loc (V α)) (g : auxDef_4947) :
    w.AuxNs6522 sc a (fun α => aux_decl_574 g (V α)) (g • x) := by
  obtain ⟨hm, ⟨y, hy, hd⟩, hM⟩ := h
  refine ⟨?_, ⟨g • y, hy.g w.aux_sym_8186 g, ?_⟩, ?_⟩
  · rw [(aux_eq_lem_2011 g x).2]; exact hm
  · rw [_root_.dist_smul]; exact hd
  · refine AuxNs26.AuxNs6603.mono (ω := sc.ω) hM le_rfl ?_
    intro P _ hQ E hE h_step_41553
    have h_step_23314 : ∀ α, AuxNs2909 (E α) := aux_lem_23252 hE
    set E' : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n) := fun α => aux_decl_574 g⁻¹ (E α) with h_step_37010
    have h_step_42058 : AuxNs2909 fun ω α => E' α ω := hE.aux_decl_574 g⁻¹
    have h_step_5022 : ∀ α, aux_decl_574 g (E' α) = E α := fun α => aux_sym_1069.aux_eq_lem_2021 g (E α)
    have h_step_34122 : ∀ α, aux_sym_297 (fun ω => E' α ω ≠ aux_sym_4713 _ (V α) ω) ≤ sc.τ := by
      intro α
      have hloc : Loc (fun ω => E' α ω ≠ aux_sym_4713 _ (V α) ω) :=
        (Loc.aux_sym_352 ((h_step_23314 α).1.aux_decl_574 g⁻¹) ((hV α).comp fun v : ℤ => (v : ZMod ((P : ℕ) ^ sc.n)))).comp
          fun p => p.1 ≠ p.2
      rw [← aux_eq_lem_7317 g hloc]
      have e1 : aux_decl_574 g (fun ω => E' α ω ≠ aux_sym_4713 _ (V α) ω) = fun ω => aux_decl_574 g (E' α) ω ≠ aux_sym_4713 _ (aux_decl_574 g (V α)) ω := rfl
      rw [e1, h_step_5022 α]
      exact h_step_41553 α
    have h1 := hQ E' h_step_42058 h_step_34122
    have hcone : ∀ α, w.aux_decl_194 P sc.n (a α) (E α) = g • w.aux_decl_194 P sc.n (a α) (E' α) := by
      intro α
      simp only [AuxNs1686.aux_decl_194]
      split_ifs with h7
      · rw [← (w.core P).aux_sym_5140 g, (aux_sym_9833.Cone.aux_sym_460 (w.sys P h7) (ha α)).eqv g (E' α) ((h_step_23314 α).aux_decl_574 g⁻¹), h_step_5022 α]
      · exact (aux_sym_9332 g).symm
    have aux_sym_903 : (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E α)) =
        g • aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E' α) := by
      rw [eq_of_finset_lem_52]; simp only [hcone]
    rw [aux_eq_lem_8263 P g x, aux_sym_903, _root_.dist_smul]
    exact h1

theorem AuxNs1686.AuxNs6522.aux_le_lem_87 {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    {V V' : σ → aux_sym_1797 → ℤ} {x x' : w.A.M.F} (h : w.AuxNs6522 sc a V x) (h' : w.AuxNs6522 sc a V' x')
    (h_step_29830 : ∀ α, aux_sym_297 (fun ω => V α ω ≠ V' α ω) ≤ sc.τ / 2)
    (aux_sym_1041 : ∀ P ∈ sc.ω.S, ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs2909 (fun ω α => E α ω) ∧
      ∀ α, aux_sym_297 (fun ω => E α ω ≠ aux_sym_4713 _ (V α) ω) ≤ sc.τ / 4) :
    dist x x' ≤ 20 * sc.e := by
  obtain ⟨-, hA, hM⟩ := h
  obtain ⟨-, hA', hM'⟩ := h'
  have hτ := sc.aux_sym_3445
  have he := sc.aux_sym_1729
  have key : sc.ω.AuxNs6603 (1 / 10 + 1 / 10) fun P => dist (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P x') ≤ 2 * sc.e := by
    refine AuxNs26.AuxNs6603.mono (ω := sc.ω) (AuxNs26.AuxNs6603.aux_decl_400 (ω := sc.ω) hM hM') le_rfl ?_
    rintro P hP ⟨hx, hx'⟩
    obtain ⟨E, hE, h_step_41553⟩ := aux_sym_1041 P hP
    have h1 := hx E hE fun α => (h_step_41553 α).trans (by linarith)
    have h2 := hx' E hE fun α => (le_of_zmod_lem_40 (E α) (V α) (V' α)).trans (by linarith [h_step_41553 α, h_step_29830 α])
    calc dist (w.A.auxDef_6224 P x) (w.A.auxDef_6224 P x')
        ≤ dist (w.A.auxDef_6224 P x) (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E α)) +
            dist (aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P sc.n (a α) (E α)) (w.A.auxDef_6224 P x') := dist_triangle _ _ _
      _ ≤ sc.e + sc.e := add_le_add h1 (by rw [dist_comm]; exact h2)
      _ = 2 * sc.e := by ring
  have hS : sc.G + 2 * (sc.e / 4) ≤ sc.G + sc.e / 2 := by linarith
  have hS0 : 0 < sc.G + sc.e / 2 := by have := sc.aux_sym_5686; have := sc.aux_sym_10381; linarith
  have hK : 0 < 18 * sc.e ^ 2 / (sc.G + sc.e / 2) := div_pos (by positivity) hS0
  have hd := w.dist_sqrt_le_lem_4 hA hA' (by positivity : (0 : ℝ) < sc.e / 4) hS hS hK sc.ω key
    (by have := aux_lt_lem_391 sc; linarith)
  have hsq : Real.sqrt (8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2))) = 12 * sc.e := by
    rw [show 8 * (sc.G + sc.e / 2) * (18 * sc.e ^ 2 / (sc.G + sc.e / 2)) = (12 * sc.e) ^ 2 by
      rw [mul_div_assoc', div_eq_iff hS0.ne']; ring]
    exact Real.sqrt_sq (by linarith)
  rw [hsq] at hd
  linarith

end aux_sym_9833
