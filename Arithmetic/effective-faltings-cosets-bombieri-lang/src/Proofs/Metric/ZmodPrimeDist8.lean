module
public import Proofs.ZMod.AlgHomZmodPrime2
import all Proofs.Measure.MeasureIntegrableIntegralEq
import all Proofs.Measure.MeasureZmodPrime22

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs396
open aux_sym_10020 AuxNs355 aux_sym_1256 AuxNs1557
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j} [W.IsDense]
  {O : AuxNs5555 D η l G} (h : aux_sym_1256.aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {c : ℝ≥0} {γ : ℝ → ℝ≥0} {q : aux_sym_6687 W (j + 1)}

abbrev aux_sym_4936 (p j : ℕ) : aux_sym_1797 → ZMod (p ^ (j + 1)) := aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 0)
abbrev aux_sym_7699 (p j : ℕ) : aux_sym_1797 → ZMod (p ^ (j + 1)) := aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 1)

theorem zmod_eq_lem_214 (X Y : aux_sym_1797 → ZMod (p ^ (j + 1))) : aux_sym_4010 X Y ((0 : ZMod p) : OnePoint (ZMod p)) = X := by
  simp [aux_sym_4010]
theorem zmod_eq_lem_164 (X Y : aux_sym_1797 → ZMod (p ^ (j + 1))) :
    aux_sym_4010 X Y ((1 : ZMod p) : OnePoint (ZMod p)) = fun ω => X ω + Y ω := by
  simp [aux_sym_4010, ZMod.val_one]
theorem aux_lem_15152 : aux_sym_6275 j ((0 : ZMod p) : OnePoint (ZMod p)) = zmodDef_53 (aux_sym_53 (1 : aux_sym_2902 p j) 0) := by simp [aux_sym_6275, AuxNs1557.aux_decl_102, zmodDef_303]

include h hG
theorem aux_lem_17179 (hq : O.Lift c γ q) {s : OnePoint (aux_sym_7932 p)} (hs : s ∉ auxDef_8627 p ∨ ∃ t, aux_sym_138 p t = s) :
    let z := aux_sym_8347 (q (aux_sym_4936 p j)) (q (fun ω => aux_sym_4936 p j ω + aux_sym_7699 p j ω) ⊞₂ c • G.up (j + 1) (aux_sym_7699 p j)) (q (aux_sym_7699 p j))
    aux_sym_10283 p (auxDef_8627 p) z s ∈ auxDef_14229 G 1 ∧ O.aux_sym_8744 (aux_sym_10283 p (auxDef_8627 p) z s) = zmodNnrealDef_12 O γ s ⊞₂ (c + c) • V' O 1 := by
  have mid := aux_lem_15283 h hG hq (g := 1) rfl (1 : ZMod p)
  rw [zmodDef_68, aux_sym_5829, zmod_eq_lem_164] at mid
  exact aux_sym_5632 h hG hq.aux_sym_8338 rfl (aux_lem_15152 (p := p) ▸ aux_lem_3043 h hG hq 1) mid (aux_lem_6191 h hG hq 1) (add_zero _)
    (by rw [zero_add]) hs

theorem aux_lem_16114 (hq : O.Lift c γ q) {s : OnePoint (aux_sym_7932 p)} (hs : s ∉ auxDef_8627 p ∨ ∃ t, aux_sym_138 p t = s) :
    let z := aux_sym_8347 (q (aux_sym_4936 p j) ⊞₂ c • G.up (j + 1) (aux_sym_7699 p j)) (q fun ω => aux_sym_4936 p j ω + aux_sym_7699 p j ω) (q (aux_sym_7699 p j))
    aux_sym_10283 p (auxDef_8627 p) z s ∈ auxDef_14229 G 1 ∧ O.aux_sym_8744 (aux_sym_10283 p (auxDef_8627 p) z s) = zmodNnrealDef_12 O γ s ⊞₂ (c + c) • V' O 1 := by
  obtain ⟨g, f⟩ := aux_lem_7841 (1 : aux_sym_2902 p j) (1 : ZMod p)
  have mid := aux_lem_15283 h hG hq (g := g) f.span (0 : ZMod p)
  have fst := aux_lem_3043 h hG hq g
  have snd := aux_lem_6191 h hG hq g
  rw [zmodDef_68, aux_sym_5829, zmod_eq_lem_214] at mid
  rw [f.line, f.fld_2594, zmod_eq_lem_164] at fst
  rw [f.fld_680, f.fld_2517] at snd
  exact aux_sym_5632 h hG hq.aux_sym_8338 f.span mid fst snd (add_zero _) (by rw [add_zero]) hs

theorem of_zmod_lem_175 (hq : O.Lift c γ q) (s : ZMod p) :
    let u := (q (aux_sym_4936 p j) ⊞₂ q (aux_sym_7699 p j)) ⊞₂ zmodDef_68 q (fun E => c • G.up (j + 1) E) 1 s
    u ∈ auxDef_14229 G 1 ∧
      O.aux_sym_8744 u = O.Z.F (γ + γ) (aux_sym_6275 j s) ⊞₂ O.Z.F γ (aux_sym_6275 j OnePoint.infty) ⊞₂ (c + c) • V' O 1 := by
  have flat : zmodDef_68 q q 1 (s : OnePoint (ZMod p)) = q (aux_sym_4936 p j) ⊞₂ q (aux_sym_7699 p j) := by
    simpa only [nsmul_eq_mul, zmodDef_68, aux_sym_5829, aux_sym_4010, aux_sym_8286] using
      (hq.mono h hG hq le_rfl fun _ _ => le_rfl).aux_lem_143 hq.aux_sym_2841.eqv hq.aux_sym_2841.eqv s.val (aux_lem_18254 1)
  obtain ⟨mem, aux_sym_8744⟩ := aux_eq_lem_14942 h hG hq hq 1 (s : OnePoint (ZMod p))
  obtain ⟨mem', h_step_44966⟩ := aux_eq_lem_14045 h hG hq 1 (s : OnePoint (ZMod p))
  have ind := lin_indep_zmod_lem_4 (aux_lem_21082 (1 : aux_sym_2902 p j)) (s : OnePoint (ZMod p))
  have d₀ := ind.ne_zero 0
  have d₁ := ind.ne_zero 1
  have F₀ := O.aux_lem_24441 h hG 1 hq.aux_sym_8338 d₀
  have aux_sym_8417 := (dist_eq_lem_35 (aux_eq_lem_14483 O.Z d₀) (aux_eq_lem_14483 O.Z d₁)
    (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact O.Z.aux_sym_2729 ha hb ind)
    ⟨γ, hq.aux_sym_8338, rfl⟩ ⟨γ, hq.aux_sym_8338, rfl⟩ ⟨γ, hq.aux_sym_8338, rfl⟩ (aux_eq_lem_14483 O.Z d₁).zero).2.2
  have prod := (O.of_nnreal_lem_283 h hG ((O.aux_lem_25009 h hG 1).box _ F₀ _ (O.aux_lem_24441 h hG 1 hq.aux_sym_8338 d₁)) F₀ c c c c).2
  rw [aux_sym_4274, aux_sym_4274, ← O.Z.aux_sym_8892 hq.aux_sym_8338 hq.aux_sym_8338 d₀] at aux_sym_8417
  rw [← aux_sym_7451, aux_sym_2792] at prod
  rw [← flat]
  refine ⟨AuxNs1563.aux_mem_lem_920 (mem.box h hG mem'), ?_⟩
  rw [O.aux_eq_lem_8526 h hG (AuxNs1563.aux_mem_lem_920 mem) (AuxNs1563.aux_mem_lem_920 mem'), aux_sym_8744, h_step_44966, aux_sym_7494 _ (c • V' O 1), aux_sym_7494 _ (c • V' O 1)]
  exact prod.trans ((aux_sym_7494 _ _).trans (congrArg (· ⊞₂ _) aux_sym_8417))

theorem aux_lem_21164 (s : ZMod p) :
    let γ := (lo η l).toNNReal • aux_sym_6937 η l
    dist (aux_sym_4076 O γ 1 (zmodPrimeFinsetDef_3 p) s) (O.Z.F (γ + γ) (aux_sym_6275 j s) ⊞₂ O.Z.F γ (aux_sym_6275 j OnePoint.infty)) ^ 2 ≤
      2 * (η * l) ^ 2 * aux_sym_197 η := by
  intro γ
  have hγ : aux_sym_5666 p γ := (aux_sym_9561 η l).smul _
  have eγ : ∀ μ, (γ μ : ℝ) = lo η l * (1 : ℝ≥0) * aux_sym_6937 η l μ := fun μ => by
    simp [γ, Real.coe_toNNReal _ (aux_sym_10720 h).le]
  have three : 2 * Real.exp (aux_sym_197 η) ≤ (zmodPrimeFinsetDef_3 p).card * ((1 : ℝ≥0) : ℝ) := by
    rw [card_eq_lem_22]
    push_cast
    linarith [h.aux_sym_5122.2.2, h.aux_sym_2271]
  have aux_sym_8338 := eq_zero_of_exp_nnreal_lem_2 h le_rfl three eγ
  have ind := lin_indep_zmod_lem_4 (aux_lem_21082 (1 : aux_sym_2902 p j)) (s : OnePoint (ZMod p))
  have on := aux_lem_5305 hγ (zmodPrimeFinsetDef_3 p).card
  have off := aux_lem_11750 hγ
  have size : 0 ≤ η * l := mul_nonneg h.aux_sym_5940.le (by linarith [h.aux_sym_1247])
  have aux_sym_6643 : 0 ≤ aux_sym_197 η := by linarith [h.aux_sym_5122.1, h.aux_sym_5940]
  have aux_sym_3679 : ∀ μ, |(μ - lo η l) * aux_sym_6937 η l μ| ≤ η * l * aux_sym_6937 η l μ := fun μ => by
    by_cases hw : μ ∈ aux_sym_3054 η l
    · rw [aux_eq_lem_8295 hw, NNReal.coe_one, mul_one, mul_one, abs_of_nonneg (sub_nonneg.2 hw.1.le)]
      have := hw.2
      rw [aux_sym_231] at this
      rw [lo]
      linarith
    · simp [aux_eq_zero_lem_2121 hw]
  have b₀ := dist_le_lem_59 O.Z (O.aux_decl_3 h hG) h (ind.ne_zero 0) on (hγ.add hγ) size fun μ _ => by
    refine (aux_sym_3679 μ).trans_eq' ((abs_neg _).symm.trans (congrArg _ ?_))
    rw [(aux_sym_8338 μ).2.1, Pi.add_apply, NNReal.coe_add, eγ, card_eq_lem_22]
    push_cast
    ring
  have b₁ := dist_le_lem_59 O.Z (O.aux_decl_3 h hG) h (ind.ne_zero 1) off hγ size fun μ _ => by
    refine (aux_sym_3679 μ).trans_eq' (congrArg _ ?_)
    rw [(aux_sym_8338 μ).2.2, eγ]
    push_cast
    ring
  rw [aux_sym_3310 hγ 1 _ (fun μ _ => (aux_sym_8338 μ).1)]
  refine (dist_of_lin_indep_zmod_lem O.Z ind on off (hγ.add hγ) hγ).trans_le
    ((add_le_add (pow_le_pow_left₀ dist_nonneg b₀ 2) (pow_le_pow_left₀ dist_nonneg b₁ 2)).trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt aux_sym_6643]
  ring

theorem of_zmod_lem_38 (hq : O.Lift (lo η l).toNNReal ((lo η l).toNNReal • aux_sym_6937 η l) q) (s : ZMod p) :
    let y : aux_sym_6687 W (j + 1) := fun E => (lo η l).toNNReal • G.up (j + 1) E
    dist (aux_sym_10283 p (auxDef_8627 p) (aux_sym_8347 (q (aux_sym_4936 p j)) (q (fun ω => aux_sym_4936 p j ω + aux_sym_7699 p j ω) ⊞₂ y (aux_sym_7699 p j)) (q (aux_sym_7699 p j)))
      (aux_sym_138 p s)) ((q (aux_sym_4936 p j) ⊞₂ q (aux_sym_7699 p j)) ⊞₂ zmodDef_68 q y 1 s) ^ 2 ≤ 2 * (η * l) ^ 2 * aux_sym_197 η := by
  obtain ⟨mem, aux_sym_8744⟩ := aux_lem_17179 h hG hq (.inr ⟨(s : OnePoint (ZMod p)), rfl⟩)
  obtain ⟨mem', h_step_44966⟩ := of_zmod_lem_175 h hG hq s
  have T := aux_sym_105 O h hG 1
  intro y
  rw [← O.dist_eq_lem_31 h hG mem mem', aux_sym_8744, h_step_44966, eq_of_zmod_lem_329, T.dist_lem_19 (aux_lem_1096 h hG hq.aux_sym_8338 1 _ _)
    (T.aux_lem_12636 (aux_lem_31246 O h hG 1 (hq.aux_sym_8338.add hq.aux_sym_8338) (aux_ne_zero_lem_724 _ _)) (aux_lem_31246 O h hG 1 hq.aux_sym_8338 (aux_ne_zero_lem_724 _ _)))]
  exact aux_lem_21164 h hG s

end aux_sym_4249.AuxNs4096.AuxNs396
