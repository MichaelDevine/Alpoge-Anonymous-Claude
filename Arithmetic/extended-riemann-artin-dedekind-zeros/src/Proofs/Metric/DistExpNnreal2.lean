module

public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.ZMod.ZmodNnreal3
public import Proofs.Measure.MeasureZmodPrime65
public import Proofs.Prime.PrimeLogNnrealEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249.aux_sym_1256

def _root_.aux_sym_9833.AuxStruct286.auxDef_13190 (sc : AuxStruct286) : AuxStruct286 where
  ω := sc.ω
  n := sc.n
  T := sc.T
  e := sc.e
  τ := sc.τ / 2
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  aux_sym_7862 := sc.aux_sym_7862
  aux_sym_1418 := sc.aux_sym_1418
  log_fld_46 := sc.log_fld_46
  aux_sym_5686 := sc.aux_sym_5686
  aux_sym_10381 := sc.aux_sym_10381
  aux_sym_1729 := sc.aux_sym_1729
  aux_sym_2272 := sc.aux_sym_2272
  aux_sym_3445 := by have := sc.aux_sym_3445; positivity
  fld_2523 := by have := sc.aux_sym_3445; have := sc.fld_2523; linarith
  fld_1990 := sc.fld_1990

def _root_.aux_sym_9833.AuxStruct286.auxDef_13189 (sc : AuxStruct286) : AuxStruct286 := sc.auxDef_13190.auxDef_13190

theorem AuxNs1948.aux_sym_7415 {c : ℕ} {B x : ℝ} {sc : AuxStruct286} {h : ℝ} (hs : AuxNs1948 c B x sc h) (g : aux_sym_6503)
    (hβ : g.β = h) (hK : (g.K : ℝ) ≤ sc.T) (h_step_27655 : Real.exp (g.K * g.η) ≤ sc.T) (m : ℕ) (h1 : 1 ≤ m)
    (hm : m ≤ sc.n) : AuxNs1240 c (sc.auxDef_6434 m h1 hm) g := by
  subst hβ
  exact ⟨⟨hs.aux_sym_2272, hs.fld_2017⟩, hK, h_step_27655, hs.fld_2143, hs.aux_sym_4805, hs.fld_1990, hs.fld_1650, hs.thin, hs.aux_sym_3345⟩

theorem _root_.aux_sym_9833.AuxNs1686.AuxNs3805.eq_of_nnreal_lem_451 (w : AuxNs1686) {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc q a) (m : ℕ) (h1 : 1 ≤ m) (hm : m < sc.n) (ha : AuxNs5949 m a) (hY : 4 ≤ sc.Y) :
    ∃ J' : w.AuxNs3805 (sc.auxDef_6434 m h1 hm.le).auxDef_13189 q a, J'.Y = J.Y := by
  have hτ := sc.aux_sym_3445
  have h_step_33655 : (0 : ℝ) ≤ sc.Y := by linarith
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have aux_sym_903 : 10 * sc.Y ^ sc.n ≤ sc.τ * q := J.hat
  have h_step_24934 : 4 * sc.Y ^ m ≤ sc.Y ^ sc.n := by
    obtain ⟨d, hd⟩ : ∃ d, sc.n = m + 1 + d := ⟨sc.n - m - 1, by omega⟩
    rw [hd, pow_add, pow_succ]
    have h1 : 1 ≤ sc.Y ^ d := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ sc.Y ^ m := pow_nonneg h_step_33655 m
    have h3 : 4 * sc.Y ^ m ≤ sc.Y ^ m * sc.Y := by nlinarith
    have h4 : sc.Y ^ m * sc.Y ≤ sc.Y ^ m * sc.Y * sc.Y ^ d := le_mul_of_one_le_right (mul_nonneg h2 h_step_33655) h1
    linarith
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => J.approx X hX, fun X hX => ?_⟩, ha, J.le_one, J.supp, ?_,
    J.log_fld_15⟩, rfl⟩
  · have h := J.names X hX
    refine AuxNs26.AuxNs6603.mono sc.ω h le_rfl fun P hP hQ E hE => ?_
    obtain ⟨E', h_step_42058, h_step_23599⟩ := aux_sym_10207.ZmodNnrealNs.zmod_eq_lem_182 hX P hm.le hE
    have h_step_43370 : (P : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h_step_43576 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 _
    have h_step_1806 : 2 * (sc.τ / 2 / 2) + 3 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
      have h3 : 3 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 3 * sc.τ / 10 := by
        rw [div_le_iff₀ hq]
        nlinarith
      linarith
    have h_step_311 : AuxNs2068 sc.τ E' (aux_sym_1850 X) := h_step_42058.mono h_step_1806
    have hd := hQ E' h_step_311
    have hcone : w.aux_decl_194 P sc.n a E' = w.aux_decl_194 P m a E := by
      unfold AuxNs1686.aux_decl_194
      split_ifs with h7
      · rw [(Cone.aux_eq_lem_12799 (w.sys P h7) ha hm.le h_step_311.aux_sym_4795).2]
        rw [show (aux_sym_27 (P : ℕ) m ∘ E') = E from funext h_step_23599]
      · rfl
    rw [hcone] at hd
    exact hd
  · show 10 * sc.Y ^ m ≤ sc.τ / 2 / 2 * q
    nlinarith

theorem _root_.aux_sym_9833.AuxNs1686.AuxNs3805.aux_decl_583 (w : AuxNs1686) {sc : AuxStruct286} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (J : w.AuxNs3805 (sc.auxDef_6434 m h1 hm) q a) (ha : AuxNs5949 m a)
    (aux_sym_903 : 10 * sc.Y ^ sc.n ≤ sc.τ / 2 * q) : ∃ J' : w.AuxNs3805 sc.auxDef_13190 q a, J'.Y = J.Y := by
  have hτ := sc.aux_sym_3445
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => J.approx X hX, fun X hX => ?_⟩,
    Cone.MeasureZmodNs46.of_nnreal_lem_328 ha hm, J.le_one, J.supp, aux_sym_903, J.log_fld_15⟩, rfl⟩
  have h := J.names X hX
  refine AuxNs26.AuxNs6603.mono sc.ω h le_rfl fun P hP hQ E hE => ?_
  have h_step_35869 : AuxNs2068 sc.τ (fun ω => aux_sym_27 (P : ℕ) m (E ω)) (aux_sym_1850 X) := by
    refine ⟨AuxNs4037.aux_lem_6633 hm hE.aux_sym_4795, le_trans (AuxNs325.aux_le_lem_3747 ?_) (le_trans hE.2 (by show sc.τ / 2 ≤ sc.τ; linarith))⟩
    intro ω aux_sym_8036 heq
    apply aux_sym_8036
    simp only [aux_sym_4713] at heq ⊢
    rw [heq]
    exact zmod_eq_lem_212 hm _
  have hd := hQ _ h_step_35869
  have hcone : w.aux_decl_194 P sc.n a E = w.aux_decl_194 P m a (fun ω => aux_sym_27 (P : ℕ) m (E ω)) := by
    unfold AuxNs1686.aux_decl_194
    split_ifs with h7
    · rw [(Cone.aux_eq_lem_12799 (w.sys P h7) ha hm hE.aux_sym_4795).2]
      rfl
    · rfl
  show dist (w.A.auxDef_6224 P (J.Y X)) (w.aux_decl_194 P sc.n a E) ≤ sc.e
  rw [hcone]
  exact hd


theorem AuxStruct10.aux_decl_49 {c : ℕ} {B x : ℝ} {sc : AuxStruct286} {h h' : ℝ} (hs : AuxStruct10 (c + 1) B x sc h) (hx : 1 ≤ x)
    (h_step_23650 : h / 3 ≤ h') (h_step_269 : h' ≤ h) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) :
    AuxNs1948 c B x (sc.auxDef_6434 m h1 hm).auxDef_13189 h' := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_13241 : sc.T ^ c ≤ sc.T ^ (c + 1) := pow_le_pow_right₀ aux_sym_9572 (Nat.le_succ c)
  have h_step_41466 : 0 < sc.T ^ c := by positivity
  have hh : sc.T ^ (c + 1) ≤ h := hs.fld_2143
  have h_step_3915 : (1 : ℝ) ≤ sc.T ^ (c + 1) := one_le_pow₀ aux_sym_9572
  have h_step_7459 : 0 < h := by linarith
  have h_step_48355 : 0 < h' := by linarith
  have h_step_36435 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) aux_sym_9572
  have hmono : (h' * sc.T) ^ c ≤ (h * sc.T) ^ (c + 1) :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h_step_269 (by linarith)) c).trans
      (pow_le_pow_right₀ h_step_36435 (Nat.le_succ c))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show x ^ c ≤ sc.T
    exact (pow_le_pow_right₀ hx (Nat.le_succ c)).trans hs.aux_sym_5686
  · show m ≤ ⌈x⌉₊
    exact hm.trans hs.n_eq.le
  · show sc.e ≤ (sc.T ^ c)⁻¹
    exact hs.aux_sym_2272.trans (inv_anti₀ h_step_41466 h_step_13241)
  · show h'⁻¹ ≤ sc.τ / 2 / 2
    have h3 : h'⁻¹ ≤ (h / 3)⁻¹ := inv_anti₀ (by positivity) h_step_23650
    have h4 : (h / 3)⁻¹ = 3 * h⁻¹ := by field_simp
    have h5 : 0 < h⁻¹ := inv_pos.mpr h_step_7459
    have aux_sym_10106 := hs.fld_1323
    have h7 : 100 * h⁻¹ ≤ 100 * sc.T * h⁻¹ := by nlinarith
    linarith
  · show sc.T ^ c ≤ h'
    have h7 : sc.T ^ (c + 1) = sc.T ^ c * sc.T := pow_succ _ _
    nlinarith
  · show (h' * sc.T) ^ c ≤ sc.lo
    exact hmono.trans hs.aux_sym_4805
  · show (h' * sc.T) ^ c ≤ sc.ω.Λ
    exact hmono.trans hs.fld_1990
  · exact hs.fld_1650
  · show sc.ω.AuxNs397 ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
    intro P hP
    obtain ⟨ha, hb⟩ := hs.thin P hP
    refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
    linarith [inv_anti₀ h_step_41466 h_step_13241]
  · exact hs.aux_sym_3345
  · exact hs.log_fld_51
  · show (h' * sc.T) ^ c ≤ sc.G
    exact hmono.trans hs.fld_2759
  · show sc.G ^ c ≤ sc.ω.Λ
    have hG : (1 : ℝ) ≤ sc.G := by linarith [sc.aux_sym_10381]
    exact (pow_le_pow_right₀ hG (Nat.le_succ c)).trans hs.fld_1383


theorem AuxStruct10.aux_le_lem_7635 {c : ℕ} {B x : ℝ} {sc : AuxStruct286} {h h' : ℝ} (hs : AuxStruct10 (c + 1) B x sc h)
    (h_step_23650 : h / 3 ≤ h') : sc.T * h'⁻¹ ≤ sc.τ / 2 / 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_3915 : (1 : ℝ) ≤ sc.T ^ (c + 1) := one_le_pow₀ aux_sym_9572
  have h_step_7459 : 0 < h := by linarith [hs.fld_2143]
  have h3 : h'⁻¹ ≤ (h / 3)⁻¹ := inv_anti₀ (by positivity) h_step_23650
  have h4 : (h / 3)⁻¹ = 3 * h⁻¹ := by field_simp
  have h5 : 0 < h⁻¹ := inv_pos.mpr h_step_7459
  have aux_sym_10106 := hs.fld_1323
  have h_step_21241 : sc.T * h'⁻¹ ≤ sc.T * (3 * h⁻¹) := by rw [← h4]; exact mul_le_mul_of_nonneg_left h3 (by linarith)
  nlinarith

def _root_.aux_sym_9833.AuxStruct286.aux_decl_525 (sc : AuxStruct286) (e' : ℝ) (h0 : 0 < e') (h1 : e' ≤ 1 / sc.T)
    (h2 : sc.τ ≤ (e' / sc.T) ^ 4) (h3 : (sc.G / e') ^ 20 ≤ sc.ω.Λ) : AuxStruct286 where
  ω := sc.ω
  n := sc.n
  T := sc.T
  e := e'
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  aux_sym_7862 := sc.aux_sym_7862
  aux_sym_1418 := sc.aux_sym_1418
  log_fld_46 := sc.log_fld_46
  aux_sym_5686 := sc.aux_sym_5686
  aux_sym_10381 := sc.aux_sym_10381
  aux_sym_1729 := h0
  aux_sym_2272 := h1
  aux_sym_3445 := sc.aux_sym_3445
  fld_2523 := h2
  fld_1990 := h3

theorem AuxStruct10.aux_decl_525 {c : ℕ} {B x : ℝ} {sc : AuxStruct286} {h : ℝ} (hs : AuxStruct10 c B x sc h) (e' : ℝ) (h0 : 0 < e')
    (h1 : e' ≤ 1 / sc.T) (h2 : sc.τ ≤ (e' / sc.T) ^ 4) (h3 : (sc.G / e') ^ 20 ≤ sc.ω.Λ)
    (he : e' ≤ (sc.T ^ c)⁻¹) : AuxStruct10 c B x (sc.aux_decl_525 e' h0 h1 h2 h3) h :=
  ⟨hs.aux_sym_5686, hs.n_eq, he, hs.fld_2017, hs.fld_1323, hs.fld_2143, hs.aux_sym_4805, hs.fld_1990, hs.fld_1650, hs.thin, hs.aux_sym_3345,
    hs.log_fld_51, hs.fld_2759, hs.fld_1383⟩

end aux_sym_10207
