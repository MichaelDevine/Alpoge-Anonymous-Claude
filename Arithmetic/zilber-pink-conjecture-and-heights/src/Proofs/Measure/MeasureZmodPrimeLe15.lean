module
public import Proofs.Measure.MeasureZmodPrime124
public import Proofs.Measure.MeasurePrimeEventuallyDefs2
public import Proofs.Measure.MeasureZmodPrimeLe6
public import Proofs.Measure.MeasureZmodPrimeLe70

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5947
variable [aux_sym_5167.aux_sym_2357.AuxNs34]
open aux_sym_10020 AuxNs1721
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {Γ Δ : Type} {n : ℕ}
section AuxNs1832
variable {lam η τ κ ℓ δ π : ℝ} {T : AuxStruct14 W n lam η} (ok : AuxNs149 (p ^ n) lam η τ κ ℓ) (hp : 7 ≤ p) {j : ℕ} (hj : j < n)
  {yh : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} (mid : aux_sym_7899 T j δ yh) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
  {aux_sym_7479 : W.M.F} (aux_sym_3988 : aux_sym_7479 = nnrealDef_28 (nnrealDef_214 η lam) fun v => yh (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ lam.toNNReal • T.G j E₂)
  (hπ : aux_sym_2804 (aux_sym_10645 aux_sym_7479) ≤ π)
include mid hE
include ok hp hj aux_sym_3988 hπ
end AuxNs1832
variable {s : Sc} {T : AuxStruct14 W n s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s)} {κ ℓ δ : ℝ} (ok : AuxNs149 (p ^ n) s.lam (aux_sym_5167.aux_sym_2357.aux_sym_36 s) (2 * s.J⁻¹ ^ 4) κ ℓ)
  (hp : 7 ≤ p) {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q'] (B : Box q q') (sz : AuxNs6858 s (p ^ n) q q')
  {yh : (aux_sym_1797 → ZMod (p ^ n)) → W.M.F} (mid : aux_sym_7899 T j δ yh)
include ok hj mid
omit hp in
theorem _root_.aux_sym_5167.aux_sym_2357.dist_le_of_zmod_lem_14 {E₁ E₂ E₁' E₂' : aux_sym_1797 → ZMod (p ^ n)} {V₁ V₂ : aux_sym_1797 → ℤ} (h₁ : aux_sym_7357 s E₁ V₁) (h₂ : aux_sym_7357 s E₂ V₂)
    (h₁' : aux_sym_7357 s E₁' V₁) (h₂' : aux_sym_7357 s E₂' V₂) :
    dist (yh E₁ ⊞₂ s.aux_sym_9989 • T.G j E₂) (yh E₁' ⊞₂ s.aux_sym_9989 • T.G j E₂') ≤ 2 * δ + 2 * (s.lam * κ) := by
  have := ok.aux_sym_2300.aux_sym_3679 mid.eqv mid.up h₁.1 h₁'.1 (le_of_zmod_lem_28 h₁ h₁')
  rw [ok.aux_eq_lem_12677] at this
  linarith [dist_lem_19 (yh E₁) (s.aux_sym_9989 • T.G j E₂) (yh E₁') (s.aux_sym_9989 • T.G j E₂'), aux_sym_5167.aux_sym_2357.dist_le_of_zmod_lem_7 (T := T) ok hj h₂ h₂']
include sz in
omit hp in
theorem _root_.aux_sym_5167.aux_sym_2357.dist_le_of_zmod_lem_12 {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (h₁ : aux_sym_7357 s E₁ (aux_sym_1850 B.X)) (h₂ : aux_sym_7357 s E₂ (aux_sym_1850 B.Y)) :
    ∃ z : W.M.F, aux_sym_34 (aux_sym_352 B.X B.Y) z ∧ ∀ E₁' E₂', aux_sym_7357 s E₁' (aux_sym_1850 B.X) → aux_sym_7357 s E₂' (aux_sym_1850 B.Y) →
      dist z (yh E₁' ⊞₂ s.aux_sym_9989 • T.G j E₂') ≤ 4 * δ + 4 * (s.lam * κ) := by
  have h_step_11783 := (B.aux_sym_4795 sz.two sz.aux_sym_4175).1
  refine ⟨aux_decl_921 (aux_sym_352 B.X B.Y) (yh E₁ ⊞₂ s.aux_sym_9989 • T.G j E₂), aux_lem_12094 _ _, fun E₁' E₂' h₁' h₂' => ?_⟩
  have aux_sym_3679 := dist_le_lem_79 (aux_sym_352 B.X B.Y) (yh E₁ ⊞₂ s.aux_sym_9989 • T.G j E₂) (δ := 2 * δ + 2 * (s.lam * κ)) fun g hg => by
    rw [aux_sym_5795, mid.eqv g _ h₁.1, smul_comm g, (T.aux_sym_10068 j hj.le).eqv g _ h₂.1]
    exact aux_sym_5167.aux_sym_2357.dist_le_of_zmod_lem_14 ok hj mid (of_zmod_lem_5 h₁ h_step_11783 (by aux_lem_18450) hg) (of_zmod_lem_5 h₂ h_step_11783 (by aux_lem_18450) hg) h₁ h₂
  exact (dist_triangle_left _ _ _).trans ((add_le_add aux_sym_3679 (aux_sym_5167.aux_sym_2357.dist_le_of_zmod_lem_14 ok hj mid h₁ h₂ h₁' h₂')).trans_eq (by ring))
include hp sz
theorem _root_.aux_sym_5167.aux_sym_2357.dist_le_lem_163 : ∃ z : W.M.F, aux_sym_34 (aux_sym_352 B.X B.Y) z ∧
    (∀ E₁ E₂, aux_sym_7357 s E₁ (aux_sym_1850 B.X) → aux_sym_7357 s E₂ (aux_sym_1850 B.Y) →
      dist z (yh E₁ ⊞₂ s.aux_sym_9989 • T.G j E₂) ≤ 4 * δ + 4 * (s.lam * κ)) ∧
    ∀ π e γ Q, 4 * δ + 4 * (s.lam * κ) ≤ e → aux_sym_2804 (aux_sym_10645 (aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B z)) ≤ π →
      aux_sym_2804 (aux_sym_10645 (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B z))) ≤ π →
      π + 3 * e + (3 * δ + 2 * √(20 * s.lam * ℓ * (π + 3 * e)) + 2 * s.lam * κ) ≤ γ → 2 * s.lam * √(n + 1) ≤ Q →
      ∀ E, aux_sym_7357 s E (aux_sym_1850 B.aux_sym_9640) →
        dist (aux_decl_921 B.aux_sym_9640 (aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B z)) (T.q j E) ≤ 3 * e + √(γ * (4 * Q + γ)) + 2 * s.lam * κ := by
  have uXY := B.aux_sym_4795 sz.two sz.aux_sym_4175
  obtain ⟨h_step_17328, h_step_16412, aux_sym_9517⟩ := aux_sym_3104.1 (sz.aux_lem_10075 B 6)
  have sh := sz.share
  have aux_sym_3249 := sz.aux_le_lem_1687
  obtain ⟨h_step_45231, h_step_14800, h_step_48522⟩ := sz.aux_sym_1480 _ h_step_17328
  obtain ⟨aux_sym_991, us, is, aux_sym_6886⟩ := aux_lem_16378 (V := aux_sym_4713 _ (aux_sym_1850 (aux_sym_3073 B 6))) aux_sym_9517 (fun _ _ e => by rw [aux_sym_4713, aux_sym_4713, aux_sym_1850, aux_sym_1850, e]) h_step_14800
  obtain ⟨E₀, u₀, p₀⟩ := sz.aux_sym_531 _ h_step_16412
  obtain ⟨E₂, aux_sym_2424, i₂, p₂⟩ := aux_lem_16378 (V := aux_sym_4713 _ (aux_sym_1850 B.Y)) is.symm (by aux_lem_18450) u₀
  replace aux_sym_6886 := aux_sym_6886.trans h_step_48522
  replace p₂ := p₂.trans p₀
  have h_step_27429 : Indep E₂ (aux_sym_352 aux_sym_991 (aux_sym_3073 B 6)) := aux_lem_28188 i₂ (aux_sym_10186 _ _)
  set E₁ := aux_decl_292 aux_sym_991 E₂ (-6)
  have hE : AuxNs2909 (aux_sym_352 E₁ E₂) := aux_lem_31063 (aux_lem_10183 us aux_sym_2424 (aux_lem_22720 h_step_27429 (aux_sym_10186 _ _)).symm) _
  have aux_sym_843 : aux_decl_292 E₁ E₂ 6 = aux_sym_991 := funext fun ω => by simp [E₁, aux_decl_292]
  have p₁ := sz.aux_lem_4899 B aux_sym_6886 p₂
  have h_step_4948 : aux_sym_7357 s E₂ (aux_sym_1850 B.Y) := ⟨aux_sym_2424, by linarith⟩
  have h_step_41032 : ∀ v : Fin 3, aux_sym_7357 s (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) (aux_sym_1850 (aux_sym_3073 B (aux_sym_1186 v))) := fun v =>
    ⟨(aux_sym_3104.1 (aux_lem_31063 hE _)).1, by linarith [sz.le_of_zmod_lem_77 B p₁ p₂ (aux_le_lem_6910 v)]⟩
  obtain ⟨z, aux_sym_403, aux_sym_3679⟩ := aux_sym_5167.aux_sym_2357.dist_le_of_zmod_lem_12 ok hj B sz mid ⟨(aux_sym_3104.1 hE).1, by linarith⟩ h_step_4948
  refine ⟨z, aux_sym_403, aux_sym_3679, fun π e γ Q he hπ hπ' hγ hQ E hat => ?_⟩
  set u := aux_sym_5078 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) B z
  have aux_sym_4002 : aux_sym_34 (aux_sym_352 B.X B.Y) u := of_nnreal_lem_312 hp uXY.1 (fun v => aux_lem_5130 B aux_sym_403 _) _
  set aux_sym_7479 := nnrealDef_28 (nnrealDef_214 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam) fun v => yh (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ s.aux_sym_9989 • T.G j E₂ with aux_sym_3988
  have aux_sym_10730 : ∀ v : Fin 3, aux_sym_34 (aux_sym_352 E₁ E₂) (yh (aux_decl_292 E₁ E₂ (aux_sym_1186 v)) ⊞₂ s.aux_sym_9989 • T.G j E₂) := fun v =>
    aux_sym_459 (aux_lem_27175 mid hE _) (of_nnreal_lem_478 (((T.aux_sym_10068 j hj.le).eqv.aux_sym_35 aux_sym_2424).mono (aux_sym_2975 _ _)) _)
  have close : dist aux_sym_7479 u ≤ 3 * e := by
    refine (dist_sum_le_of_nnreal_lem_6 hp hE.1 uXY.1 aux_sym_10730 (fun v => aux_lem_5130 B aux_sym_403 _) _).trans
      ((Finset.sum_le_card_nsmul _ _ e fun v _ => ?_).trans_eq (by simp))
    have := (aux_sym_3679 _ _ (sz.of_zmod_lem_56 B (h_step_41032 v)) (sz.of_zmod_lem_197 B h_step_4948 (aux_sym_1186 v))).trans he
    rwa [← _root_.dist_smul (B.g (aux_sym_1186 v)), aux_sym_5795, smul_comm (B.g _), mid.eqv _ _ ((h_step_41032 v).1.aux_decl_574 _),
      (T.aux_sym_10068 j hj.le).eqv _ _ (aux_sym_2424.aux_decl_574 _), aux_eq_lem_14362, aux_eq_lem_14362, dist_comm] at this
  have close' : dist (aux_decl_921 aux_sym_991 aux_sym_7479) (aux_decl_921 (aux_sym_3073 B 6) u) ≤ 3 * e := by
    rw [← aux_eq_lem_8637 h_step_27429 (aux_sym_10186 _ _) ((of_nnreal_lem_312 hp hE.1 aux_sym_10730 _).mono
        (aux_lem_27302 (aux_lem_12929 (aux_sym_2975 _ _) (aux_sym_10186 _ _) _) (aux_sym_10186 _ _))),
      ← aux_eq_lem_8637 is.symm (aux_sym_2975 _ _) (aux_sym_4002.mono (aux_lem_15124 B 6))]
    exact (dist_le_lem_83 _ _ _).trans close
  have h_step_52137 := (aux_le_lem_2125 _ _).trans (add_le_add hπ close)
  have low := aux_lem_27767 ok hp hj mid hE aux_sym_3988 h_step_52137 (by positivity)
  have high := aux_lem_30233 ok hp hj mid hE aux_sym_3988 h_step_52137
  rw [aux_sym_843] at low high
  have aux_sym_4185 : 0 ≤ 2 * s.lam * κ := by have := ok.aux_sym_1683; have := ok.aux_le_lem_7223; positivity
  have main := dist_le_of_nnreal_lem_22 (T.fld_474 j hj) (T.aux_sym_2672 j hj) us (aux_lem_12094 aux_sym_991 aux_sym_7479) low
    (fun E E' h => (high E E' h).trans (le_add_of_nonneg_right aux_sym_4185))
    ((add_le_add_left ((aux_le_lem_2125 _ _).trans (add_le_add hπ' close')) _).trans hγ) ((T.fld_686 j hj _ us).trans hQ)
  have last := (ok.aux_sym_2300.aux_sym_8290 (T.fld_474 j hj).eqv (T.aux_sym_2672 j hj) us hat.1
    (le_of_zmod_lem_28 ⟨us, aux_sym_6886.trans (by linarith)⟩ hat)).trans (mul_le_mul_of_nonneg_right ok.aux_sym_6003 ok.aux_le_lem_7223)
  exact (dist_triangle4 _ _ _ _).trans (add_le_add_three (dist_comm (aux_decl_921 aux_sym_991 aux_sym_7479) _ ▸ close') main last)
end aux_sym_4249.aux_sym_1256.AuxNs5947
