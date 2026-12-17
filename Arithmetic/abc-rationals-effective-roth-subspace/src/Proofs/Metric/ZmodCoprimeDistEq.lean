import Proofs.Finset.NnrealFinsetCardLe15
import Proofs.Finset.LogNnrealFinset3
import Proofs.ZMod.ZmodCoprimeNnreal2
import Proofs.General.Nnreal22
import Proofs.General.AuxLemmas1319

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4781.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

private theorem zmod_eq_lem_85 {ι : Type} {dep : ι → ℕ} {N q : ℕ}
    (hq : IsUnit (q : ZMod N)) (aux_sym_9930 : ι → ℕ) (z : ι → ℤ) (E : AuxStruct196 dep → aux_sym_1797 → ZMod N) :
    zmodDef_266 q aux_sym_9930 z E = fun α ω =>
      ((if α.2 then hq.unit ^ aux_sym_9930 (G.aux_sym_788.aux_sym_73 α.1) else 1 : (ZMod N)ˣ) : ZMod N) *
        G.auxDef_2897 (dep := dep) (fun l => (z l : ZMod N)) (fun α => E α ω) α := by
  funext ⟨β, b⟩ ω
  cases b <;> simp [zmodDef_266, G.auxDef_2897, G.aux_sym_53]

private theorem aux_le_lem_1461 {L : Type*} [aux_sym_7861 L] (w : aux_sym_6440 L) (x x' : ℝ) :
    AuxStruct315.aux_decl_247 (w.step x) (w.step x') ≤ |AuxStruct315.val (w.step x) - AuxStruct315.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [AuxStruct315.aux_eq_lem_10867, AuxStruct315.aux_eq_lem_3923 (w.anti h)]
    exact le_abs_self _
  · rw [AuxStruct315.aux_eq_lem_3923 (w.anti h), abs_sub_comm]
    exact le_abs_self _

private theorem aux_le_lem_2349 (Q : ℝ) (hQ : 100 ≤ Q) :
    8 / Q ^ 34 + 4 / Q ^ 35 ≤ 1 / Q ^ 32 := by
  have h0 : 0 < Q := by linarith
  have h_step_48140 : 8 * Q + 4 ≤ Q ^ 3 := by nlinarith [mul_le_mul hQ hQ (by norm_num) h0.le]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
    (by positivity)]
  calc (8 * Q ^ 35 + Q ^ 34 * 4) * Q ^ 32 = (8 * Q + 4) * Q ^ 66 := by ring
    _ ≤ Q ^ 3 * Q ^ 66 := by gcongr
    _ = 1 * (Q ^ 34 * Q ^ 35) := by ring

namespace AuxNs97
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : AuxNs3387 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : AuxNs97 K dep τ)

private theorem sum_le_of_nnreal_lem_17 (hs : NnrealCardStruct K dep τ) {κ : ℝ} (hκ : 0 ≤ κ)
    {s t : aux_sym_788 dep → ℝ≥0} (hw : nnrealDef_17 s t) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * aux_decl_156 (AuxStruct196 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * aux_decl_156 (AuxStruct196 dep) n κ x y * G.wt dep s t y :=
    fun x y => by
      have : 0 ≤ aux_decl_156 (AuxStruct196 dep) n κ x y := by unfold aux_decl_156; split_ifs <;> positivity
      positivity
  obtain ⟨β, hβ⟩ := hw.2
  have hj := G.aux_lt_lem_1127 (fun l => (hs.fld_103 l).2) β
  obtain ⟨x₀, hx₀, hg⟩ : ∃ x₀ : AuxStruct196 dep × Fin n, 1 / 2 ≤ G.wt (n := n) dep s t x₀ ∧
      κ ≤ aux_decl_156 (AuxStruct196 dep) n κ x₀ x₀ := by
    have hg : ∀ b, κ ≤ aux_decl_156 (AuxStruct196 dep) n κ ((β, b), ⟨_, hj⟩) ((β, b), ⟨_, hj⟩) := fun b => by
      simp [aux_decl_156]; nlinarith
    rcases hβ with hβ | hβ
    exacts [⟨((β, false), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩,
      ⟨((β, true), ⟨_, hj⟩), by simpa [G.wt] using hβ, hg _⟩]
  have hdiag := (Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ x₀)).trans
    (Finset.single_le_sum (f := fun x => ∑ y, _) (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
      (Finset.mem_univ x₀))
  have hx : (1 / 2 : ℝ) ≤ G.wt (n := n) dep s t x₀ := by exact_mod_cast hx₀
  nlinarith [mul_le_mul hx hx (by norm_num) (by linarith)]

theorem of_nnreal_lem_402 (h : K.AuxNs6394) (hs : NnrealCardStruct K dep τ) (N c : ℕ) (z : ι → ℤ)
    (s t : aux_sym_788 dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b δ : ℝ) (hN : 0 < N) (hw : nnrealDef_17 s t)
    (hy : K.AuxNs6121 (G.aux_sym_53 dep z a.frame) ((N : ℝ≥0) • G.wt dep s t) y (N * K.auxDef_10380 52) 90 c)
    (hl : |(l : ℝ) / N - b| ≤ δ) :
    a.AuxNs1308 (y.step l) (a.nnrealDef_164 z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.auxDef_482)
      (c + 2) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := aux_lem_26229
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_38920, h_step_44478, -, h_step_42370⟩ := AuxNs4896.aux_lem_22433
  obtain ⟨h_step_28517, B, hB, hT⟩ := hy
  obtain ⟨h_step_2235, aux_sym_8921⟩ := h_step_28517.aux_sym_302 h l
  have aux_sym_6910 := h.aux_lt_lem_508
  refine ⟨h_step_2235, ?_, insert a.q B, ?_, fun P hP h_step_55255 => ?_⟩
  · have h_step_40367 : (100 : ℝ) ≤ K.D₀ := by
      have := h.aux_le_lem_5181 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (h.aux_sym_1946.trans h.low.2.2.1)
    push_cast
    linarith
  · calc ((insert a.q B).card : ℝ) ≤ B.card + 1 := by exact_mod_cast Finset.card_insert_le _ _
      _ ≤ c * K.μ + 1 := by linarith
      _ ≤ ((c + 2 : ℕ) : ℝ) * K.μ := by push_cast; nlinarith [h.aux_le_lem_3133]
  rw [Finset.mem_insert, not_or] at h_step_55255
  refine ⟨h_step_55255.1, fun E hE => ?_⟩
  set E' : AuxStruct196 dep → aux_sym_1797 → ZMod ((P : ℕ) ^ n) :=
    fun α ω => G.auxDef_2897 (dep := dep) (fun l => (z l : ZMod ((P : ℕ) ^ n))) (fun α => E α ω) α
  have h_step_42058 : AuxNs2068 ((P : ℕ) ^ n) (G.aux_sym_53 dep z a.frame) E' (90 * K.π) :=
    hH _ a.frame E _ (G.aux_sym_53 dep z a.frame) (G.auxDef_2897 fun l => (z l : ZMod ((P : ℕ) ^ n))) hE
      (G.aux_surjective_lem_70 _) fun ω => by
        funext ⟨β, b⟩
        cases b <;> simp [G.auxDef_2897, G.aux_sym_53]
  have hdy :
      dist (A.auxDef_6224 P y) (K.level.aux_sym_5969 P E' ((N : ℝ≥0) • G.wt dep s t)) ≤ N * K.auxDef_10380 52 :=
    hT P hP h_step_55255.2 E' (by exact_mod_cast h_step_42058)
  have hq : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun e => h_step_55255.1 (Subtype.ext e.symm)
  have h_step_3475 : AuxNs2909 fun ω α => zmodDef_266 (a.q : ℕ) a.fld_2222 z E α ω :=
    of_zmod_lem_145 _ z E hq hE.1
  have hunit : K.level.aux_sym_5969 P (zmodDef_266 (a.q : ℕ) a.fld_2222 z E) (G.wt dep s t) =
      K.level.aux_sym_5969 P E' (G.wt dep s t) := by
    rw [zmod_eq_lem_85 hq]
    exact K.level.fld_2802 P hP E' _ _ h_step_42058.1
  set w := K.level.fld_1627 P (zmodDef_266 (a.q : ℕ) a.fld_2222 z E) (G.wt dep s t)
  have h_step_42453 : dist w (K.level.aux_sym_5969 P E' (G.wt dep s t)) ≤
      K.level.aux_sym_2535 * ∑ x, (G.wt (n := n) dep s t x : ℝ) := by
    rw [← hunit]
    exact K.level.fld_2160 P hP _ _ h_step_3475
  have aux_sym_6804 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have h_step_7190 : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with h_step_7367
  have hzs : K.level.aux_sym_5969 P E' (G.wt dep s t) =
      (N : ℝ≥0)⁻¹ • K.level.aux_sym_5969 P E' ((N : ℝ≥0) • G.wt dep s t) := by
    rw [← (K.level.fld_76 P hP).smul E' _ _ h_step_42058.1, inv_smul_smul₀ h_step_7190.ne']
  have aux_sym_1538 : dist (A.auxDef_6224 P y') (K.level.aux_sym_5969 P E' (G.wt dep s t)) ≤ K.auxDef_10380 52 := by
    rw [hzs, h_step_7367, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * dist (A.auxDef_6224 P y) (K.level.aux_sym_5969 P E' ((N : ℝ≥0) • G.wt dep s
        t))
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.auxDef_10380 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.auxDef_10380 52 := by push_cast; field_simp
  set e := K.auxDef_10380 52 + K.level.aux_sym_2535 * ∑ x, (G.wt (n := n) dep s t x : ℝ) with h_step_43349
  have aux_sym_5488 : dist (A.auxDef_6224 P y') w ≤ e := by
    linarith [dist_triangle (A.auxDef_6224 P y') (K.level.aux_sym_5969 P E' (G.wt dep s t)) w, dist_comm w
      (K.level.aux_sym_5969 P E' (G.wt dep s t))]
  have hex := K.level.isExact P hP
  have hnorm : w.aux_decl_3 = ProbabilityTheory.gaussianReal 0 (aux_sym_2804 w ^ 2).toNNReal :=
    hex.normal _ _ h_step_3475
  set v : ℝ≥0 := (aux_sym_2804 w ^ 2).toNNReal with h_step_46596
  obtain ⟨hκ₁, hκ₂, -⟩ := h.aux_sym_406
  have aux_sym_6589 : K.auxDef_482 ^ 2 / 12 ≤ (v : ℝ) := by
    obtain ⟨κ₁, l₁, hz⟩ := hex.zeta
    have h_step_8739 : aux_sym_2804 w ^ 2 = ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) *
        aux_decl_156 (AuxStruct196 dep) n K.level.κ' x y * G.wt dep s t y := by
      rw [← aux_sym_10020.aux_sym_2604]
      exact hz.gram _ _ _ h_step_3475
    rw [h_step_46596, Real.coe_toNNReal _ (sq_nonneg _), h_step_8739]
    linarith [sum_le_of_nnreal_lem_17 hs (K.level.fld_2906.trans hκ₂) hw]
  have aux_sym_10642 : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) aux_sym_6589
  have h_step_33717 : 0 < v := by exact_mod_cast aux_sym_10642
  have hsq : K.auxDef_482 / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul aux_sym_10642.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_three])
  have h_step_12763 : K.auxDef_482 / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rwa [mul_comm (2 * Real.pi), Real.sqrt_mul aux_sym_10642.le]
  have aux_sym_5024 : y'.step ((l : ℝ) / N) = y.step l := by
    rw [h_step_7367, aux_sym_6440.aux_sym_10291 (inv_ne_zero h_step_7190.ne')]
    congr 1
    push_cast
    field_simp
  have hr := h.aux_lt_lem_1327 35
  have hR := h_step_42370 A P y' w v e (K.auxDef_10380 35) ((l : ℝ) / N) h_step_33717 hr hnorm aux_sym_5488
  rw [aux_sym_5024] at hR
  have hshift : AuxStruct315.aux_decl_247 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * δ / K.auxDef_482 := by
    refine (aux_le_lem_1461 w _ _).trans ?_
    rw [h_step_44478 _ w v h_step_33717 hnorm, h_step_44478 _ w v h_step_33717 hnorm]
    refine (h_step_38920 _ _ _ (Real.sqrt_pos.2 aux_sym_10642)).trans ?_
    have hδ : 0 ≤ δ := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) aux_sym_6910]
    nlinarith [mul_le_mul_of_nonneg_left hsq hδ, mul_le_mul_of_nonneg_right hl aux_sym_6910.le]
  have he : e ≤ 2 * K.auxDef_10380 52 := by
    have h_step_42243 := (nnreal_sum_le_lem_2 h hs 1 s t hw.1).2
    have h_step_14821 : 100 * K.auxDef_10380 60 ≤ K.auxDef_10380 52 := h.aux_le_lem_731 (by norm_num)
    have hX : K.level.aux_sym_2535 * (K.Q : ℝ) ≤ K.auxDef_10380 60 :=
      le_trans (mul_le_mul_of_nonneg_left (by nlinarith [h.aux_le_lem_5674]) h.fld_1806.1) h.fld_1806.2
    have := mul_le_mul_of_nonneg_left h_step_42243 h.fld_1806.1
    rw [h_step_43349]
    linarith [(h.aux_lt_lem_1327 60).le]
  have h_step_28292 : e / K.auxDef_10380 35 ≤ 2 / (K.Q : ℝ) ^ 17 := by
    rw [div_le_div_iff₀ hr (h.aux_lt_lem_170 17)]
    have := h.aux_eq_lem_4604 (a := 17) (i := 35) (j := 52) rfl
    linarith [mul_le_mul_of_nonneg_right he (h.aux_lt_lem_170 17).le]
  have h_step_49918 : 2 * (e / K.auxDef_10380 35) ^ 2 ≤ 8 / (K.Q : ℝ) ^ 34 := by
    have he0 : 0 ≤ e / K.auxDef_10380 35 := div_nonneg (dist_nonneg.trans aux_sym_5488) hr.le
    have h1 := pow_le_pow_left₀ he0 h_step_28292 2
    rw [show (2 / (K.Q : ℝ) ^ 17) ^ 2 = 4 / (K.Q : ℝ) ^ 34 by rw [div_pow, ← pow_mul]; norm_num]
      at h1
    rw [show 8 / (K.Q : ℝ) ^ 34 = 2 * (4 / (K.Q : ℝ) ^ 34) by ring]
    linarith
  have h_step_3470 : 2 * K.auxDef_10380 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) h_step_12763) (h.aux_lt_lem_170 35)]
    have := h.aux_eq_lem_4604 (a := 35) (i := 0) (j := 35) rfl
    rw [AuxNs3387.aux_eq_lem_5984] at this
    linarith
  have h_step_41736 := aux_le_lem_2349 (K.Q : ℝ) h.aux_le_lem_8344
  calc AuxStruct315.aux_decl_247 (A.red P (y.step l)) (w.step b)
      ≤ AuxStruct315.aux_decl_247 (A.red P (y.step l)) (w.step ((l : ℝ) / N)) +
          AuxStruct315.aux_decl_247 (w.step ((l : ℝ) / N)) (w.step b) := AuxStruct315.aux_le_lem_7107 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * δ / K.auxDef_482 := by linarith

end AuxNs97

end aux_sym_4781.AuxStruct286
