module

public import Proofs.Measure.MeasureGaloisNumberFieldEq30
public import Proofs.Measure.MeasureGaloisNumberFieldDefs11
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasurableMeasureIntegral93
public import Proofs.General.ExpLogLe20
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureFilterDistEq13

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs205
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L} {sc : AuxStruct286} {c : ℕ} {B : ℝ}
  (R : AuxNs205 w sc c B)

theorem aux_eq_zero_lem_2063 (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L) : aux_sym_10645 (0 : w.W.M.F) = 0 := by
  refine (aux_iff_lem_2107 (0 : w.W.M.F)).1 fun p _ => ?_
  simp [aux_sym_6129, aux_sym_2804, dist_comm]

theorem exp_lt_lem_13 : Real.exp 9 < 10 ^ 4 := by
  have h := Real.exp_one_lt_d9
  have h_step_256 : Real.exp 9 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h_step_256]
  calc Real.exp 1 ^ 9 < 2.7182818286 ^ 9 := by gcongr
    _ < 10 ^ 4 := by norm_num

theorem le_of_dist_card_lem (hc : 1 ≤ c) (aux_sym_514 : 2 ≤ c) {m q : ℕ} [NeZero q] {a : aux_sym_4209 L} {X : aux_sym_1797 → aux_sym_8728 w.D q}
    (ta : AuxNs5212 w sc c B m a) (hq : aux_sym_7570 w sc m q) (hX : AuxNs2909 X) (hd : 9 * (Fintype.card w.D : ℝ) ≤ sc.T)
    (y : w.W.M.F) (hy : dist y (R.aux_sym_3555 a q X) ≤ sc.e / sc.T ^ 2) :
    aux_sym_2804 y ≤ sc.T / 2 ∧ aux_sym_2804 (aux_sym_10645 y) ≤ 10 * (sc.e * sc.T ^ 2) := by
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have he0 := sc.aux_sym_1729
  have aux_sym_10464 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ (by linarith)
  have hx2 := R.card_le_lem_167 hc aux_sym_514 ta hq hX
  have hxn : 0 ≤ aux_sym_2804 (R.aux_sym_3555 a q X) := dist_nonneg
  have hx : aux_sym_2804 (R.aux_sym_3555 a q X) ≤ 0.48 * sc.T := by
    by_contra hh
    push_neg at hh
    nlinarith
  have h_step_35581 : aux_sym_2804 y ≤ dist y (R.aux_sym_3555 a q X) + aux_sym_2804 (R.aux_sym_3555 a q X) := dist_triangle _ _ _
  have hp0 : aux_sym_10645 (R.aux_sym_3555 a q X) = 0 := (aux_iff_lem_2107 _).1 (R.aux_sym_3123 X ta hq hX)
  have hp := AuxNs5947.aux_le_lem_2125 y (R.aux_sym_3555 a q X)
  rw [hp0] at hp
  have hz : aux_sym_2804 (0 : w.W.M.F) = 0 := dist_self _
  have he1 : sc.e ≤ 0.01 := sc.aux_sym_2272.trans (by rw [div_le_iff₀ aux_sym_4786]; linarith)
  have h_step_20843 : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he0.le aux_sym_10464
  have h_step_50545 : sc.e ≤ sc.e * sc.T ^ 2 := le_mul_of_one_le_right he0.le aux_sym_10464
  constructor
  · linarith
  · linarith

theorem aux_eq_zero_lem_1829 {m q : ℕ} [NeZero q] {b : aux_sym_4209 L} {X : aux_sym_1797 → aux_sym_8728 w.D q} (tb : AuxNs5212 w sc c B m b)
    (hq : aux_sym_7570 w sc m q) (hX : AuxNs2909 X) : (R.aux_sym_3555 b q X).aux_sym_181 = 0 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have ht := (R.fld_2934 m (fun _ : Unit => b) (fun _ => q) (fun _ => X) (fun _ => 1) (by simpa using hT)
    (fun _ => tb) (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)).1
  rwa [AuxNs2796.aux_eq_lem_3505 (Finset.mem_univ ()) (fun j _ hj => absurd (Subsingleton.elim j ()) hj), one_smul] at ht

theorem dist_le_of_alg_hom_card_lem (hc : 1 ≤ c) (aux_sym_514 : 2 ≤ c) {g : aux_sym_6503} {m q : ℕ} [NeZero q] {b : aux_sym_4209 L}
    {X : aux_sym_1797 → aux_sym_8728 w.D q} (hb : aux_sym_4209.aux_sym_7508 g m b) (tb : AuxNs5212 w sc c B m b)
    (aux_sym_8565 : AuxNs5212 w sc c B m (MeasurableMeasureNs110.nnrealDef_151 ⟨sc.e, sc.aux_sym_1729.le⟩ b)) (hq : aux_sym_7570 w sc m q) (hX : AuxNs2909 X)
    (hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T ^ 4) :
    dist (R.aux_sym_3555 b q X) (R.aux_sym_3555 (MeasurableMeasureNs110.nnrealDef_151 ⟨sc.e, sc.aux_sym_1729.le⟩ b) q X) ≤ 2 * (sc.e * sc.T ^ 2) := by
  have h1 := R.dist_le_lem_312 hc aux_sym_514 tb aux_sym_8565 hq hX
  have h2 := MeasurableMeasureNs110.alg_hom_card_le_of_nnreal_lem_3 hb (ε := ⟨sc.e, sc.aux_sym_1729.le⟩) sc.aux_sym_1729
  have h3 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (((⟨sc.e, sc.aux_sym_1729.le⟩ : ℝ≥0) : ℝ)) ^ 2 * (g.K * g.η) ≤
      (sc.e * sc.T ^ 2) ^ 2 := by
    show (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * sc.e ^ 2 * (g.K * g.η) ≤ (sc.e * sc.T ^ 2) ^ 2
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * sc.e ^ 2 * (g.K * g.η)
        = sc.e ^ 2 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η)) := by ring
      _ ≤ sc.e ^ 2 * sc.T ^ 4 := mul_le_mul_of_nonneg_left hA (sq_nonneg _)
      _ = (sc.e * sc.T ^ 2) ^ 2 := by ring
  have he0 := sc.aux_sym_1729
  have h4 : √(auxDef_1180 m b (MeasurableMeasureNs110.nnrealDef_151 ⟨sc.e, sc.aux_sym_1729.le⟩ b)) ≤ sc.e * sc.T ^ 2 := by
    calc √(auxDef_1180 m b (MeasurableMeasureNs110.nnrealDef_151 ⟨sc.e, sc.aux_sym_1729.le⟩ b)) ≤ √((sc.e * sc.T ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (h2.trans h3)
      _ = sc.e * sc.T ^ 2 := Real.sqrt_sq (by positivity)
  linarith

theorem log_card_le_lem_82 (g : aux_sym_6503) (hc : 1 ≤ c) (hY : sc.lo ≤ sc.Y) (hg : w.AuxNs3444 c sc g) {m₀ q₀ : ℕ}
    (hA₀ : aux_sym_7570 w sc m₀ q₀) :
    (g.K : ℝ) ≤ sc.T ∧ (g.K : ℝ) * g.η ≤ sc.T ∧ (sc.n : ℝ) * (c * (c + 1) * Real.log sc.T) ≤ sc.T ∧
      (sc.n : ℝ) ≤ sc.T ∧ 9 * (Fintype.card w.D : ℝ) ≤ sc.T := by
  obtain ⟨⟨⟨-, -⟩, hK, h_step_27655, h_step_49283, h_step_38957, -, -, -, -⟩, -⟩ := hg
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hlo : sc.T ^ (c * (c + 1)) ≤ sc.lo := by
    have h1 : (sc.T ^ c * sc.T) ^ c ≤ (g.β * sc.T) ^ c :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h_step_49283 aux_sym_4786.le) c
    have h2 : (sc.T ^ c * sc.T) ^ c = sc.T ^ (c * (c + 1)) := by
      rw [← pow_succ, ← pow_mul, mul_comm]
    linarith
  have h_step_11548 : 1 ≤ sc.lo := le_trans (one_le_pow₀ (by linarith)) hlo
  have h_step_54627 : 0 < sc.lo := by linarith
  have h_step_8625 : 9 ≤ 2 * Real.log sc.T := by
    have h1 : Real.exp 9 ≤ sc.T ^ 2 := by nlinarith [exp_lt_lem_13]
    have h2 := Real.log_le_log (Real.exp_pos 9) h1
    rw [Real.log_exp, Real.log_pow] at h2
    push_cast at h2
    linarith
  have hcc : (2 : ℝ) ≤ c * (c + 1) := by nlinarith
  have h_step_35126 : c * (c + 1) * Real.log sc.T ≤ Real.log sc.lo := by
    have h := Real.log_le_log (by positivity) hlo
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have h_step_31917 : 0 ≤ Real.log sc.T := by linarith
  have h_step_17969 : 9 ≤ c * (c + 1) * Real.log sc.T := by nlinarith
  have h_step_8188 : c * (c + 1) * Real.log sc.T ≤ Real.log sc.Y := h_step_35126.trans (Real.log_le_log h_step_54627 hY)
  have hn : (sc.n : ℝ) * (c * (c + 1) * Real.log sc.T) ≤ sc.T :=
    (mul_le_mul_of_nonneg_left h_step_8188 (Nat.cast_nonneg _)).trans sc.log_fld_46
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_step_29166 : (sc.n : ℝ) ≤ sc.T := by nlinarith
  have h_step_20604 : (g.K : ℝ) * g.η ≤ sc.T := by
    have := Real.log_le_log (Real.exp_pos _) h_step_27655
    rw [Real.log_exp] at this
    linarith [Real.log_le_sub_one_of_pos aux_sym_4786]
  have hd : 9 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    obtain ⟨aux_sym_1386, aux_sym_5010⟩ := hA₀
    have h_step_40752 : 1 ≤ sc.Y ^ m₀ := one_le_pow₀ (by linarith)
    have hq : sc.lo ≤ (q₀ : ℝ) := by nlinarith
    have hlq : 9 ≤ Real.log q₀ := by
      have := Real.log_le_log h_step_54627 hq
      linarith
    have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  exact ⟨hK, h_step_20604, hn, h_step_29166, hd⟩

theorem aux_lem_32519 (g : aux_sym_6503) (hc : 1 ≤ c) (aux_sym_514 : 2 ≤ c) (he : (sc.T ^ c)⁻¹ ≤ sc.e) (hY : sc.lo ≤ sc.Y) (hg : w.AuxNs3444 c sc g) (hB : g.β * sc.T ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (ℓ : ι → w.W.M.F × w.W.M.F), (Fintype.card ι : ℝ) ≤ Real.exp (sc.T ^ 4) ∧
      (∀ i, w.IsRat (ℓ i).1 sc.G sc.G ∧ w.IsRat (ℓ i).2 sc.G sc.G ∧ aux_sym_2804 (ℓ i).1 ≤ sc.T / 2 ∧ aux_sym_2804 (ℓ i).2 ≤ sc.T / 2 ∧
        aux_sym_2804 (aux_sym_10645 (ℓ i).1) ≤ 10 * (sc.e * sc.T ^ 2) ∧ aux_sym_2804 (aux_sym_10645 (ℓ i).2) ≤ 10 * (sc.e * sc.T ^ 2)) ∧
      ∀ (m q : ℕ) [NeZero q] (a a' : aux_sym_4209 L) (X : aux_sym_1797 → aux_sym_8728 w.D q), 1 ≤ m → m ≤ sc.n → aux_sym_4209.aux_sym_7508 g m a →
        aux_sym_4209.aux_sym_7508 g m a' → aux_sym_7570 w sc m q → AuxNs2909 X →
        (R.aux_sym_3555 a q X, R.aux_sym_3555 a' q X) ∈ aux_decl_482 w.toExt ℓ (10 * (sc.e * sc.T ^ 2)) := by
  classical
  by_cases hex : ∃ m q : ℕ, q ≠ 0 ∧ aux_sym_7570 w sc m q
  swap
  · refine ⟨Empty, inferInstance, Empty.elim, by simp; positivity, fun i => i.elim, ?_⟩
    intro m q _ a a' X _ _ _ _ hq _
    exact absurd ⟨m, q, NeZero.ne q, hq⟩ hex
  obtain ⟨m₀, q₀, -, hA₀⟩ := hex
  obtain ⟨hK, h_step_20604, hn, h_step_29166, hd⟩ := log_card_le_lem_82 g hc hY hg hA₀
  have hT : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have he0 := sc.aux_sym_1729
  have h_step_43967 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.aux_decl_33 1)]
  set ε : ℝ≥0 := ⟨sc.e, sc.aux_sym_1729.le⟩ with hε
  set N : ℕ := ⌊ε⁻¹⌋₊ with h_step_50861
  have hN : (N : ℝ) ≤ sc.T ^ c := by
    have h1 : (N : ℝ) ≤ ((ε⁻¹ : ℝ≥0) : ℝ) := by exact_mod_cast Nat.floor_le bot_le
    have h2 : ((ε⁻¹ : ℝ≥0) : ℝ) = sc.e⁻¹ := by rw [NNReal.coe_inv]; rfl
    have h3 : sc.e⁻¹ ≤ sc.T ^ c := by
      have := inv_anti₀ (by positivity) he
      rwa [inv_inv] at this
    linarith
  set Q : ℕ := ⌊Real.exp sc.T⌋₊ with hQ
  let C := (L ≃ₐ[ℚ] L) → Fin sc.n → Fin g.K → Fin (N + 1)
  let Spec : C × C × Fin (Q + 1) → w.W.M.F × w.W.M.F → Prop := fun i p =>
    w.IsRat p.1 sc.G sc.G ∧ w.IsRat p.2 sc.G sc.G ∧ aux_sym_2804 p.1 ≤ sc.T / 2 ∧ aux_sym_2804 p.2 ≤ sc.T / 2 ∧
      aux_sym_2804 (aux_sym_10645 p.1) ≤ 10 * (sc.e * sc.T ^ 2) ∧ aux_sym_2804 (aux_sym_10645 p.2) ≤ 10 * (sc.e * sc.T ^ 2) ∧
      ∃ (m : ℕ) (a a' : aux_sym_4209 L) (X : aux_sym_1797 → aux_sym_8728 w.D ((i.2.2 : ℕ) + 1)), 1 ≤ m ∧ m ≤ sc.n ∧ aux_sym_4209.aux_sym_7508 g m a ∧
        aux_sym_4209.aux_sym_7508 g m a' ∧ aux_sym_7570 w sc m ((i.2.2 : ℕ) + 1) ∧ AuxNs2909 X ∧ MeasurableMeasureNs110.aux_sym_293 g sc.n N ε a = i.1 ∧
        MeasurableMeasureNs110.aux_sym_293 g sc.n N ε a' = i.2.1 ∧
        dist p.1 (R.aux_sym_3555 (MeasurableMeasureNs110.nnrealDef_151 ε a) ((i.2.2 : ℕ) + 1) X) ≤ sc.e / sc.T ^ 2 ∧
        dist p.2 (R.aux_sym_3555 (MeasurableMeasureNs110.nnrealDef_151 ε a') ((i.2.2 : ℕ) + 1) X) ≤ sc.e / sc.T ^ 2
  let ℓ : C × C × Fin (Q + 1) → w.W.M.F × w.W.M.F := fun i =>
    if h : ∃ p, Spec i p then h.choose else (0, 0)
  have hℓ : ∀ i, (∃ p, Spec i p) → Spec i (ℓ i) := fun i h => by
    simp only [ℓ, dif_pos h]
    exact h.choose_spec
  have aux_sym_10464 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ (by linarith)
  have h_step_41736 : sc.e / sc.T ^ 2 ≤ sc.e * sc.T ^ 2 :=
    (div_le_self he0.le aux_sym_10464).trans (le_mul_of_one_le_right he0.le aux_sym_10464)
  refine ⟨C × C × Fin (Q + 1), inferInstance, ℓ, ?_, ?_, ?_⟩
  ·
    have hcard : Fintype.card (C × C × Fin (Q + 1)) =
        (((N + 1) ^ g.K) ^ sc.n) ^ Fintype.card (L ≃ₐ[ℚ] L) * (((N + 1) ^ g.K) ^ sc.n) ^ Fintype.card (L ≃ₐ[ℚ] L) *
          (Q + 1) := by
      simp only [C, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_assoc]
    rw [hcard]
    exact ExpLogNs42.aux_lem_451 hT hc hK (by rw [h_step_43967]; exact hd) hn hN
  · intro i
    by_cases h : ∃ p, Spec i p
    · obtain ⟨h1, h2, h3, h4, h5, aux_sym_10106, -⟩ := hℓ i h
      exact ⟨h1, h2, h3, h4, h5, aux_sym_10106⟩
    · have h0 : ℓ i = (0, 0) := by simp only [ℓ, dif_neg h]
      have hz : aux_sym_2804 (0 : w.W.M.F) = 0 := dist_self _
      have hr : w.IsRat (0 : w.W.M.F) sc.G sc.G :=
        (Ext.IsRat.aux_sym_256 (h := w.toExt)).mono (by linarith [sc.aux_sym_10381]) (by linarith [sc.aux_sym_10381])
      rw [h0]
      simp only [aux_eq_zero_lem_2063 w, hz]
      exact ⟨hr, hr, by linarith, by linarith, by positivity, by positivity⟩
  · intro m q _ a a' X hm hmn ha ha' hq hX
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne q)
    have hk : k < Q + 1 := by
      have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by
        rw [← h_step_43967]
        exact_mod_cast Fintype.card_pos
      have h0 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have hl : Real.log ((k + 1 : ℕ) : ℝ) ≤ sc.T := by
        have := hq.2
        nlinarith
      have hle : ((k + 1 : ℕ) : ℝ) ≤ Real.exp sc.T := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        exact Real.exp_le_exp.2 hl
      have : k + 1 ≤ Q := Nat.le_floor hle
      omega
    have ta : AuxNs5212 w sc c B m a := ⟨hm, hmn, g, hg, hB, ha⟩
    have h_step_11456 : AuxNs5212 w sc c B m a' := ⟨hm, hmn, g, hg, hB, ha'⟩
    have t0 : AuxNs5212 w sc c B m (MeasurableMeasureNs110.nnrealDef_151 ε a) := ⟨hm, hmn, g, hg, hB, MeasurableMeasureNs110.of_nnreal_lem_392 ε ha⟩
    have h_step_32677 : AuxNs5212 w sc c B m (MeasurableMeasureNs110.nnrealDef_151 ε a') := ⟨hm, hmn, g, hg, hB, MeasurableMeasureNs110.of_nnreal_lem_392 ε ha'⟩
    let i : C × C × Fin (Q + 1) := (MeasurableMeasureNs110.aux_sym_293 g sc.n N ε a, MeasurableMeasureNs110.aux_sym_293 g sc.n N ε a', ⟨k, hk⟩)
    have hi : ∃ p, Spec i p := by
      obtain ⟨y, hyr, h_step_33282⟩ := R.approx X t0 hq hX
      obtain ⟨y', h_step_11156, h_step_41133⟩ := R.approx X h_step_32677 hq hX
      obtain ⟨n1, p1⟩ := R.le_of_dist_card_lem hc aux_sym_514 t0 hq hX hd y h_step_33282
      obtain ⟨aux_sym_6544, p2⟩ := R.le_of_dist_card_lem hc aux_sym_514 h_step_32677 hq hX hd y' h_step_41133
      exact ⟨(y, y'), hyr, h_step_11156, n1, aux_sym_6544, p1, p2, m, a, a', X, hm, hmn, ha, ha', hq, hX, rfl, rfl, h_step_33282, h_step_41133⟩
    obtain ⟨-, -, -, -, -, -, m₁, a₁, a₁', X₁, -, hm₁, ha₁, h_step_3903, -, hX₁, hc₁, h_step_24320, hd₁, h_step_5003⟩ := hℓ i hi
    have he₁ : MeasurableMeasureNs110.nnrealDef_151 ε a₁ = MeasurableMeasureNs110.nnrealDef_151 ε a := MeasurableMeasureNs110.eq_of_nnreal_lem_368 le_rfl ha₁ ha hm₁ hmn hc₁
    have h_step_38418 : MeasurableMeasureNs110.nnrealDef_151 ε a₁' = MeasurableMeasureNs110.nnrealDef_151 ε a' :=
      MeasurableMeasureNs110.eq_of_nnreal_lem_368 le_rfl h_step_3903 ha' hm₁ hmn h_step_24320
    rw [he₁] at hd₁
    rw [h_step_38418] at h_step_5003
    obtain ⟨γ, hγ⟩ := conj' hX₁.1 hX.1 (fun x => (hX₁.2 x).trans (hX.2 x).symm)
    have h_step_27897 : γ • R.aux_sym_3555 (MeasurableMeasureNs110.nnrealDef_151 ε a) (k + 1) X₁ = R.aux_sym_3555 (MeasurableMeasureNs110.nnrealDef_151 ε a) (k + 1) X := by
      rw [R.eqv t0 hq γ X₁ hX₁, hγ]
    have h_step_29654 : γ • R.aux_sym_3555 (MeasurableMeasureNs110.nnrealDef_151 ε a') (k + 1) X₁ = R.aux_sym_3555 (MeasurableMeasureNs110.nnrealDef_151 ε a') (k + 1) X := by
      rw [R.eqv h_step_32677 hq γ X₁ hX₁, hγ]
    have hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T ^ 4 := by
      have h_step_45364 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le
      have h_step_25893 : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hmn) h_step_29166
      have h_step_53920 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
        rw [h_step_43967]
        linarith
      have h1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T * sc.T * sc.T :=
        mul_le_mul (mul_le_mul h_step_53920 h_step_25893 (Nat.cast_nonneg _) aux_sym_4786.le) h_step_20604 h_step_45364 (by positivity)
      have h2 : sc.T * sc.T * sc.T ≤ sc.T ^ 4 := by
        have : sc.T ^ 3 ≤ sc.T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        calc sc.T * sc.T * sc.T = sc.T ^ 3 := by ring
          _ ≤ sc.T ^ 4 := this
      linarith
    have hpos : 0 ≤ sc.e * sc.T ^ 2 := by positivity
    refine ⟨R.aux_eq_zero_lem_1829 ta hq hX, R.aux_eq_zero_lem_1829 h_step_11456 hq hX, i, γ, ?_, ?_⟩
    · calc dist (R.aux_sym_3555 a (k + 1) X) (γ • (ℓ i).1)
          ≤ dist (R.aux_sym_3555 a (k + 1) X) (R.aux_sym_3555 (MeasurableMeasureNs110.nnrealDef_151 ε a) (k + 1) X) +
              dist (R.aux_sym_3555 (MeasurableMeasureNs110.nnrealDef_151 ε a) (k + 1) X) (γ • (ℓ i).1) := dist_triangle _ _ _
        _ ≤ 2 * (sc.e * sc.T ^ 2) + sc.e / sc.T ^ 2 := by
          gcongr
          · exact R.dist_le_of_alg_hom_card_lem hc aux_sym_514 ha ta t0 hq hX hA
          · rw [← h_step_27897, _root_.dist_smul, dist_comm]
            exact hd₁
        _ ≤ 10 * (sc.e * sc.T ^ 2) := by linarith
    · calc dist (R.aux_sym_3555 a' (k + 1) X) (γ • (ℓ i).2)
          ≤ dist (R.aux_sym_3555 a' (k + 1) X) (R.aux_sym_3555 (MeasurableMeasureNs110.nnrealDef_151 ε a') (k + 1) X) +
              dist (R.aux_sym_3555 (MeasurableMeasureNs110.nnrealDef_151 ε a') (k + 1) X) (γ • (ℓ i).2) := dist_triangle _ _ _
        _ ≤ 2 * (sc.e * sc.T ^ 2) + sc.e / sc.T ^ 2 := by
          gcongr
          · exact R.dist_le_of_alg_hom_card_lem hc aux_sym_514 ha' h_step_11456 h_step_32677 hq hX hA
          · rw [← h_step_29654, _root_.dist_smul, dist_comm]
            exact h_step_5003
        _ ≤ 10 * (sc.e * sc.T ^ 2) := by linarith

end aux_sym_10207.AuxNs205
