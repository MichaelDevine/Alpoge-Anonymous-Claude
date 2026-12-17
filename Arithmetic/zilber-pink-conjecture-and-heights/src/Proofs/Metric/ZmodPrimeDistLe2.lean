import Proofs.Metric.ZmodPrimeDist9
import Proofs.Measure.MeasurePrimeFilterLe12

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.AuxNs5947 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense]

private theorem aux_le_lem_6676 {n j : ℕ} {l θ R : ℝ≥0} {t J : ℝ} (hN : AuxNs4519 p n l θ R t J) (hj : j ≤ n)
    {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : aux_sym_2804 (aux_sym_9505 W E) ≤ t := by
  refine (log_card_le_lem_110 aux_lem_8376 aux_lem_10197 hE).trans ?_
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have ht : (0 : ℝ) ≤ t := by linarith [hN.aux_sym_6188.2.1]
  rw [ZMod.card, Nat.cast_pow, Real.log_pow, ← Real.sqrt_sq ht]
  refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hp).trans hN.aux_sym_6188.1)

private theorem dist_le_of_zmod_log_lem_7 {n j Q : ℕ} [NeZero Q] {l θ R : ℝ≥0} {t J : ℝ} (hN : AuxNs4519 p n l θ R t J)
    (hj : j ≤ n) (hQ : Real.log Q ≤ J) {U U' : aux_sym_1797 → ZMod (p ^ j) × ZMod Q} (hU : AuxNs2909 U) (hU' : AuxNs2909 U')
    (hpr : aux_sym_297 (fun ω => U ω ≠ U' ω) ≤ J⁻¹ ^ 3) : l * dist (aux_sym_9505 W U) (aux_sym_9505 W U') ≤ 1 := by
  obtain ⟨h_step_1308, h4, htJ⟩ := hN.aux_sym_6188
  have aux_sym_5952 : 16 ≤ J := by nlinarith
  have h_step_35628 : 0 < J := by linarith
  have h_step_31128 : 0 ≤ J⁻¹ ^ 3 := by positivity
  have hτ : J⁻¹ ^ 3 ≤ 1 / 16 := by
    have : J⁻¹ ≤ 1 / 16 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) aux_sym_5952
    calc J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one (by positivity) (this.trans (by norm_num)) (by norm_num)
      _ ≤ 1 / 16 := this
  have aux_sym_3679 := dist_log_le_of_nnreal_lem_6 (x := aux_sym_9505 W) aux_lem_13833 (AuxNs1721.aux_lem_29449 aux_lem_10197) hU hU' hpr (by linarith)
  have hp : (0 : ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
  have card : Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q)) ≤ 2 * J := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by exact_mod_cast pow_ne_zero j (NeZero.ne p)) (by
      exact_mod_cast NeZero.ne Q), Nat.cast_pow, Real.log_pow]
    nlinarith [mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast hj) hp]
  have aux_sym_6188 : Real.binEntropy (J⁻¹ ^ 3) ≤ Real.binEntropy (2 * J⁻¹ ^ 3) :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨h_step_31128, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have root : √(Real.binEntropy (J⁻¹ ^ 3) + J⁻¹ ^ 3 * Real.log (Fintype.card (ZMod (p ^ j) × ZMod Q))) ≤
      √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left card h_step_31128])
  have aux_sym_2300 := hN.aux_sym_2300
  have hl : (0 : ℝ) ≤ l := l.coe_nonneg
  have hs := Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)
  calc (l : ℝ) * dist (aux_sym_9505 W U) (aux_sym_9505 W U') ≤ l * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
        refine mul_le_mul_of_nonneg_left (aux_sym_3679.trans ?_) hl
        simp only [NNReal.coe_one, mul_zero, zero_add, mul_one]
        linarith
    _ ≤ 1 := by nlinarith

private theorem aux_sym_2044 {j : ℕ} {Δ Γ : Type} {q : aux_sym_6687 W j} (hq : AuxStruct273 q) (l : ℝ≥0) {A B : aux_sym_1797 → ZMod (p ^ j)}
    {K : aux_sym_1797 → Δ} {V : aux_sym_1797 → Γ} (hAB : AuxNs2909 (aux_sym_352 A B)) (hK : Indep (aux_sym_352 A B) K) (hV : auxDef_10189 V K) {a : W.M.F}
    (ha : aux_sym_34 K a) : (q B ⊞₂ l • aux_sym_9505 W (fun ω => A ω + B ω)) ⊞₂ (a ⊞₂ l • aux_sym_9505 W V) =
      (q B ⊞₂ a) ⊞₂ l • aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) V) := by
  obtain ⟨aux_sym_9707, h_step_51756, h_step_43612⟩ := aux_sym_3104.1 hAB
  obtain ⟨uS, aux_sym_6936⟩ := AuxNs1721.shift aux_sym_9707 h_step_43612 (AuxNs1721.aux_lem_22342 B)
  have hK' : Indep (aux_sym_352 (fun ω => A ω + B ω) B) K := hK.mono (by aux_lem_18450) (AuxNs1721.aux_lem_22342 K)
  have h_step_12565 : Loc V := hK.2.1.aux_decl_1006 hV
  rw [aux_sym_7494 (q B) (l • aux_sym_9505 W _), aux_sym_7494 a (l • aux_sym_9505 W V),
    aux_eq_lem_14527 aux_sym_6936 hK' ((aux_lem_13361 uS.1).smul l) (of_nnreal_lem_478 (aux_sym_9660 uS.1) l) (hq.aux_sym_3123 B h_step_51756) (hq.eqv.aux_sym_35 h_step_51756)
      (of_nnreal_lem_478 ((aux_sym_9660 h_step_12565).mono hV) l) ha, ← aux_sym_7451, ← (aux_sym_9780 (hK'.mono (AuxNs1721.aux_sym_10186 _ _) hV)).1]

theorem aux_lem_11773 : zmodPrimeNnrealDef_9 := by
  intro p _ _ W _ n j Q _ Δ l θ R ρ t J m d ν Z x a Y q hN hj hS hY hq hρ aux_sym_5980 hm hH hν
  have aux_sym_5944 : Loc Z := hS.loc
  obtain ⟨E, aux_sym_1326, h_step_38355⟩ := aux_lem_9289 (ZMod (p ^ j)) aux_sym_5944
  obtain ⟨U, aux_sym_5034, iU⟩ := aux_lem_9289 (ZMod (p ^ j) × ZMod (p ^ j)) (aux_sym_1326.1.aux_sym_352 aux_sym_5944)
  obtain ⟨A, B, rfl⟩ : ∃ A B : aux_sym_1797 → ZMod (p ^ j), U = aux_sym_352 A B := ⟨fun ω => (U ω).1, fun ω => (U ω).2, rfl⟩
  obtain ⟨aux_sym_9707, h_step_51756, h_step_43612⟩ := aux_sym_3104.1 aux_sym_5034
  obtain ⟨aux_sym_3191, h_step_2791⟩ := AuxNs1721.shift aux_sym_9707 h_step_43612 (AuxNs1721.aux_lem_22342 B)
  obtain ⟨h_step_20892, h_step_47024⟩ := iU.aux_lem_58 h_step_38355
  have h_step_49747 : Indep (aux_sym_352 A B) Z := iU.mono (AuxNs1721.aux_lem_22342 _) (AuxNs1721.aux_sym_2975 E Z)
  obtain ⟨aux_sym_6147, h_step_43354⟩ := AuxNs1721.shift (f := A) aux_sym_1326 h_step_47024 (by aux_lem_18450)
  have h_step_54694 : Indep (aux_sym_352 A B) (aux_sym_352 Z fun ω => E ω + A ω) :=
    (h_step_43354.aux_lem_58 h_step_49747).2.mono (AuxNs1721.aux_lem_22342 _) (by aux_lem_18450)
  have h_step_12428 : Indep (aux_sym_352 A B) (aux_sym_352 Z E) := iU.mono (AuxNs1721.aux_lem_22342 _) (by aux_lem_18450)
  have h_step_38376 : Indep (fun ω => E ω + A ω) Z := h_step_43354.mono (AuxNs1721.aux_lem_22342 _) (AuxNs1721.aux_sym_2975 _ _)
  have h_step_13359 : AuxNs2909 (aux_sym_352 E A) :=
    aux_sym_3104.2 ⟨aux_sym_1326, aux_sym_9707, (iU.mono (AuxNs1721.aux_sym_10186 A B) (AuxNs1721.aux_sym_10186 E Z)).symm⟩
  have h_step_39170 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : (0 : ℝ) ≤ t := by linarith [hN.aux_sym_6188.2.1]
  set aux_sym_4166 := q B ⊞₂ l • aux_sym_9505 W (fun ω => A ω + B ω)
  have fx : aux_sym_34 (aux_sym_352 A B) aux_sym_4166 :=
    aux_sym_459 ((hq.eqv.aux_sym_35 h_step_51756).mono (AuxNs1721.aux_sym_2975 _ _)) (of_nnreal_lem_478 ((aux_sym_9660 aux_sym_3191.1).mono (by aux_lem_18450)) l)
  have aux_sym_8270 : AuxNs3846 aux_sym_4166 :=
    (aux_eq_lem_716 h_step_2791.symm (hq.aux_sym_3123 B h_step_51756) (hq.eqv.aux_sym_35 h_step_51756) (of_nnreal_lem_478 (aux_sym_9660 aux_sym_3191.1) l)).2 ((aux_lem_13361 aux_sym_3191.1).smul l)
  have hD : aux_sym_2804 aux_sym_4166 ≤ 3 * ρ * l * t := by
    have h₁ := aux_sym_5980 B h_step_51756
    have h₂ := aux_le_lem_6676 (W := W) hN hj aux_sym_3191
    have hl : (0 : ℝ) ≤ l := l.coe_nonneg
    refine (aux_le_lem_3726 _ _).trans ?_
    rw [aux_eq_lem_14871]
    nlinarith [mul_le_mul_of_nonneg_left h₂ hl, mul_le_mul_of_nonneg_right h_step_39170 (mul_nonneg hl ht)]
  have aux_sym_5495 : aux_decl_243 W l q A = aux_decl_921 A aux_sym_4166 := eq_of_nnreal_lem_159 hq.eqv l aux_sym_5034
  have key : ∀ {E' : aux_sym_1797 → ZMod (p ^ j)}, AuxNs2909 E' → Indep E' Z → Indep (aux_sym_352 A B) (aux_sym_352 Z E') →
      dist (aux_decl_921 (aux_sym_352 A E') (aux_sym_4166 ⊞₂ (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) (aux_sym_1850 E'))))) (aux_decl_243 W l q A ⊞₂ Y E') ≤
        √(6 * ρ * l * t * ν) := by
    intro E' u' i' h'
    have aux_sym_3082 : auxDef_10189 (aux_sym_76 (x ∘ Z) (aux_sym_1850 E')) (aux_sym_352 Z E') := by aux_lem_18450
    have hy : aux_sym_34 (aux_sym_352 Z E') (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) (aux_sym_1850 E'))) :=
      aux_sym_459 (hS.fix.mono (AuxNs1721.aux_sym_10186 _ _)) (of_nnreal_lem_478 ((aux_sym_9660 ((aux_sym_5944.aux_sym_352 u'.1).aux_decl_1006 aux_sym_3082)).mono aux_sym_3082) l)
    have ye : Y E' = aux_decl_921 E' (a ⊞₂ l • aux_sym_9505 W (aux_sym_76 (x ∘ Z) (aux_sym_1850 E'))) := by
      rw [hY.2 E' u' i', nnrealDef_212, aux_eq_lem_9214 (fun ω ω' e => by simp [aux_sym_1850, e]) (AuxNs1721.of_zmod_lem_250 E')]
    have := AuxNs1721.dist_le_lem_344 h' (AuxNs1721.aux_sym_10186 A B) (AuxNs1721.aux_sym_2975 Z E') fx hy aux_sym_8270 (D := 3 * ρ * l * t) (ν := ν)
      (by rw [← aux_sym_5495]; exact hm.aux_sym_3123 A aux_sym_9707) hD (by rw [← ye]; exact hν E' u')
    rwa [← aux_sym_5495, ← ye, show 2 * (3 * (ρ : ℝ) * l * t) * ν = 6 * ρ * l * t * ν by ring] at this
  let S : (ZMod (p ^ j) × ZMod (p ^ j)) × ZMod (p ^ j) → ℤ := fun v =>
    ((v.1.1 + v.1.2).val : ℤ) + (v.2.val : ℤ) - ((v.2 + v.1.1).val : ℤ)
  have h_step_50624 : ∀ ω, |(S ((aux_sym_352 (aux_sym_352 A B) E) ω) : ℝ)| ≤ m := fun ω => by
    have h₁ := AuxNs1721.le_of_zmod_lem_32 (fun ω => A ω + B ω) ω
    have h₂ := AuxNs1721.le_of_zmod_lem_32 E ω
    have h₃ := AuxNs1721.le_of_zmod_lem_32 (fun ω => E ω + A ω) ω
    have h₄ := AuxNs1721.le_of_zmod_lem_53 (fun ω => A ω + B ω) ω
    have h₅ := AuxNs1721.le_of_zmod_lem_53 E ω
    have h₆ := AuxNs1721.le_of_zmod_lem_53 (fun ω => E ω + A ω) ω
    have e : (S ((aux_sym_352 (aux_sym_352 A B) E) ω) : ℝ) = aux_sym_1850 (fun ω => A ω + B ω) ω + aux_sym_1850 E ω - aux_sym_1850 (fun ω => E ω + A ω) ω := by
      simp [S, aux_sym_352, aux_sym_1850]
    have hm' := hS.size.1
    push_cast at h₁ h₂ h₃
    rw [e, abs_le]
    constructor <;> linarith
  have hrs : aux_sym_4713 (p ^ j) (S ∘ (aux_sym_352 (aux_sym_352 A B) E)) = B := funext fun ω => by
    simp only [aux_sym_4713, S, Function.comp_apply]
    push_cast [ZMod.natCast_val, ZMod.cast_id', id]
    ring
  obtain ⟨g, ⟨aux_sym_7642, aux_sym_3776⟩, aux_sym_1573⟩ := hH (aux_sym_352 (aux_sym_352 A B) E) S h_step_20892 h_step_50624 (by rw [hrs]; exact h_step_51756)
  rw [hrs] at aux_sym_1573
  have h_step_48097 : ∀ {Γ' : Type} {V : aux_sym_1797 → Γ'}, auxDef_10189 V (aux_sym_352 (aux_sym_352 A B) E) → aux_decl_574 g V = V := fun hV => aux_eq_lem_16666 aux_sym_7642 hV
  have aux_sym_1756 : aux_decl_574 g A = A := h_step_48097 (by aux_lem_18450)
  have aux_sym_9892 : aux_decl_574 g B = B := h_step_48097 (by aux_lem_18450)
  have aux_sym_3303 : aux_decl_574 g E = E := h_step_48097 (by aux_lem_18450)
  have h_step_55385 : Indep (x ∘ Z) (aux_sym_352 (aux_sym_352 A B) E) := h_step_20892.symm.mono (fun ω ω' e => by simp [e]) (AuxNs1721.aux_lem_22342 _)
  obtain ⟨u₁, i₁⟩ := AuxNs1721.of_zmod_lem_109 (V := aux_sym_1850 fun ω => E ω + A ω) hS.aux_sym_4795 h_step_55385 (by aux_lem_18450)
  obtain ⟨u₃, i₃⟩ :=
    AuxNs1721.of_zmod_lem_109 (V := fun ω => S ((aux_sym_352 (aux_sym_352 A B) E) ω) + aux_sym_1850 (fun ω => E ω + A ω) ω) hS.aux_sym_4795 h_step_55385 (by aux_lem_18450)
  have hC : auxDef_10189 (fun ω => A ω + B ω) (aux_sym_352 (aux_sym_352 A B) E) := by aux_lem_18450
  have h_step_28422 : AuxNs2909 (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω))) :=
    aux_sym_3104.2 ⟨aux_sym_3191, u₁, (i₁.mono (AuxNs1721.aux_lem_22342 _) hC).symm⟩
  have h_step_15284 : AuxNs2909 (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) fun ω => S ((aux_sym_352 (aux_sym_352 A B) E) ω) + aux_sym_1850 (fun ω => E ω + A ω) ω)) :=
    aux_sym_3104.2 ⟨aux_sym_3191, u₃, (i₃.mono (AuxNs1721.aux_lem_22342 _) hC).symm⟩
  have hg₁ : aux_decl_574 g (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω))) =
      aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (aux_decl_574 g (x ∘ Z)) (aux_sym_1850 fun ω => E ω + A ω)) := by
    show aux_sym_352 (fun ω => aux_decl_574 g A ω + aux_decl_574 g B ω) (aux_sym_76 (aux_decl_574 g (x ∘ Z)) (aux_sym_1850 fun ω => aux_decl_574 g E ω + aux_decl_574 g A ω)) = _
    rw [aux_sym_1756, aux_sym_9892, aux_sym_3303]
  have aux_sym_3399 : (l : ℝ) * dist (aux_sym_9505 W (aux_decl_574 g (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω)))))
      (aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) fun ω => S ((aux_sym_352 (aux_sym_352 A B) E) ω) + aux_sym_1850 (fun ω => E ω + A ω) ω))) ≤ 1 := by
    refine dist_le_of_zmod_log_lem_7 hN hj hS.size.2.2 (h_step_28422.aux_decl_574 g) h_step_15284 ?_
    rw [hg₁]
    refine (AuxNs1721.aux_le_lem_3747 fun ω aux_sym_8036 e => aux_sym_8036 (Prod.ext rfl ?_)).trans aux_sym_3776
    show aux_decl_574 g (x ∘ Z) ω + _ = (x ∘ Z) ω + _
    rw [e]
    simp only [aux_sym_76, Function.comp_apply]
    push_cast
    ring
  have hV₃ : ∀ ω, aux_sym_76 (x ∘ Z) (fun ω => S ((aux_sym_352 (aux_sym_352 A B) E) ω) + aux_sym_1850 (fun ω => E ω + A ω) ω) ω =
      aux_sym_76 (x ∘ Z) (aux_sym_1850 E) ω + (((A ω + B ω).val : ℤ) : ZMod Q) := fun ω => by
    simp only [aux_sym_76, S, aux_sym_352, aux_sym_1850]
    push_cast
    ring
  have aux_sym_8653 : aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) fun ω => S ((aux_sym_352 (aux_sym_352 A B) E) ω) + aux_sym_1850 (fun ω => E ω + A ω) ω)) =
      aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 E))) := by
    refine aux_eq_lem_12077 (fun ω ω' e => ?_) (fun ω ω' e => ?_)
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₂ : aux_sym_76 (x ∘ Z) (aux_sym_1850 E) ω = aux_sym_76 (x ∘ Z) (aux_sym_1850 E) ω' := congrArg Prod.snd e
      exact Prod.ext e₁ (by
        show aux_sym_76 (x ∘ Z) (fun ω => S (aux_sym_352 (aux_sym_352 A B) E ω) + aux_sym_1850 (fun ω => E ω + A ω) ω) ω =
          aux_sym_76 (x ∘ Z) (fun ω => S (aux_sym_352 (aux_sym_352 A B) E ω) + aux_sym_1850 (fun ω => E ω + A ω) ω) ω'
        rw [hV₃, hV₃, e₂, e₁])
    · have e₁ : A ω + B ω = A ω' + B ω' := congrArg Prod.fst e
      have e₃ : aux_sym_76 (x ∘ Z) (fun ω => S ((aux_sym_352 (aux_sym_352 A B) E) ω) + aux_sym_1850 (fun ω => E ω + A ω) ω) ω =
          aux_sym_76 (x ∘ Z) (fun ω => S ((aux_sym_352 (aux_sym_352 A B) E) ω) + aux_sym_1850 (fun ω => E ω + A ω) ω) ω' := congrArg Prod.snd e
      rw [hV₃, hV₃, e₁] at e₃
      exact Prod.ext e₁ (add_right_cancel e₃)
  have aux_sym_10449 : g • ((q B ⊞₂ a) ⊞₂ l • aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω)))) =
      (q B ⊞₂ g • a) ⊞₂ l • aux_sym_9505 W (aux_decl_574 g (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω)))) := by
    rw [aux_sym_5795, aux_sym_5795, (hq.eqv.aux_sym_35 h_step_51756) g aux_sym_9892, smul_comm, aux_sym_7913 g h_step_28422.1]
  have move : dist (g • ((q B ⊞₂ a) ⊞₂ l • aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω)))))
      ((q B ⊞₂ a) ⊞₂ l • aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 E)))) ≤ d + 1 := by
    rw [aux_sym_10449, ← aux_sym_8653]
    refine (dist_lem_19 _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [aux_sym_7494 (q B), aux_sym_7494 (q B)]
      exact aux_sym_1573
    · rw [aux_sym_10020.dist_eq_of_nnreal_lem]
      exact aux_sym_3399
  have k₁ := key aux_sym_6147 h_step_38376 h_step_54694
  have k₂ := key aux_sym_1326 h_step_38355 h_step_12428
  rw [aux_sym_2044 hq l aux_sym_5034 h_step_54694 (by aux_lem_18450) (hS.fix.mono (AuxNs1721.aux_sym_10186 _ _)),
    aux_eq_lem_9214 (Z' := aux_sym_352 A E) (fun ω ω' e => by
      simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by simp [e.1, e.2]⟩) (fun ω ω' e => by
      simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (by rw [← e.1] at e; exact e.2)⟩)] at k₁
  rw [aux_sym_2044 hq l aux_sym_5034 h_step_12428 (by aux_lem_18450) (hS.fix.mono (AuxNs1721.aux_sym_10186 _ _))] at k₂
  have aux_sym_7366 := aux_lem_12094 (aux_sym_352 A E)
    ((q B ⊞₂ a) ⊞₂ l • aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω)))) g (h_step_48097 (by aux_lem_18450))
  rw [aux_eq_lem_10587, h_step_48097 (by aux_lem_18450)] at aux_sym_7366
  have mid := (dist_le_lem_83 (aux_sym_352 A E) _ _).trans move
  rw [aux_sym_7366] at mid
  refine of_dist_lem_5 hY.1 (of_nnreal_lem_163 hq.eqv l) h_step_13359 ?_
  rw [aux_sym_7494 (Y _), aux_sym_7494 (Y E)]
  rw [dist_comm] at k₁
  linarith [dist_triangle4 (aux_decl_243 W l q A ⊞₂ Y fun ω => E ω + A ω)
    (aux_decl_921 (aux_sym_352 A E) ((q B ⊞₂ a) ⊞₂ l • aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 fun ω => E ω + A ω)))))
    (aux_decl_921 (aux_sym_352 A E) ((q B ⊞₂ a) ⊞₂ l • aux_sym_9505 W (aux_sym_352 (fun ω => A ω + B ω) (aux_sym_76 (x ∘ Z) (aux_sym_1850 E)))))
    (aux_decl_243 W l q A ⊞₂ Y E)]

end aux_sym_5167.E.AuxNs6906
