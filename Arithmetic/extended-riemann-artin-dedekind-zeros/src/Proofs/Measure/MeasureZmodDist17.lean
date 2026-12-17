module

public import Proofs.Measure.MeasureZmodDistDefs2
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureLogFinsetEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs204.MeasureZmodNs102

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def auxDef_1271 (N s : ℕ) [NeZero N] [NeZero s] : ZMod (N * s) ≃ ZMod s × ZMod N where
  toFun x := (((x.val / N : ℕ) : ZMod s), ((x.val % N : ℕ) : ZMod N))
  invFun p := ((N * p.1.val + p.2.val : ℕ) : ZMod (N * s))
  left_inv x := by
    have hN : 0 < N := NeZero.pos N
    have hx : x.val < N * s := ZMod.val_lt x
    show ((N * ((x.val / N : ℕ) : ZMod s).val + ((x.val % N : ℕ) : ZMod N).val : ℕ) : ZMod (N * s)) = x
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul hx), ZMod.val_natCast_of_lt (Nat.mod_lt _ hN),
      Nat.div_add_mod, ZMod.natCast_zmod_val]
  right_inv p := by
    have hN : 0 < N := NeZero.pos N
    have h1 : p.1.val < s := ZMod.val_lt p.1
    have h2 : p.2.val < N := ZMod.val_lt p.2
    have hlt : N * p.1.val + p.2.val < N * s :=
      calc N * p.1.val + p.2.val < N * p.1.val + N := Nat.add_lt_add_left h2 _
        _ = N * (p.1.val + 1) := by ring
        _ ≤ N * s := Nat.mul_le_mul_left _ h1
    have aux_sym_6589 : ((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val = N * p.1.val + p.2.val :=
      ZMod.val_natCast_of_lt hlt
    have hd : (N * p.1.val + p.2.val) / N = p.1.val := by
      rw [Nat.mul_add_div hN, Nat.div_eq_of_lt h2, add_zero]
    have hm : (N * p.1.val + p.2.val) % N = p.2.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    show (((((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val / N : ℕ) : ZMod s),
      ((((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val % N : ℕ) : ZMod N)) = p
    rw [aux_sym_6589, hd, hm, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem eq_of_zmod_lem_33 (N s : ℕ) [NeZero N] [NeZero s] (x : ZMod (N * s)) :
    (auxDef_1271 N s x).1.val = x.val / N :=
  ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt x))

theorem eq_of_zmod_lem_355 (N s : ℕ) [NeZero N] [NeZero s] (x : ZMod (N * s)) :
    (auxDef_1271 N s x).2.val = x.val % N :=
  ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos N))

def aux_sym_2044 (N s Q Q₂ : ℕ) [NeZero N] [NeZero s] :
    (ZMod Q × ZMod (N * s)) × ZMod Q₂ ≃ (ZMod Q × ZMod s) × (ZMod Q₂ × ZMod N) where
  toFun p := ((p.1.1, (auxDef_1271 N s p.1.2).1), (p.2, (auxDef_1271 N s p.1.2).2))
  invFun q := ((q.1.1, (auxDef_1271 N s).symm (q.1.2, q.2.2)), q.2.1)
  left_inv p := by simp
  right_inv q := by simp

theorem aux_le_lem_3805 {R : Type} [CommRing R] (Q b a r : ℕ) (hb : b < Q) (hx : a + r < Q) :
    ((((b + (a + r)) % Q : ℕ)) : R) - (r : R) +
        (bif decide (b + a < Q ∧ Q ≤ b + a + r) then (Q : R) else 0) =
      ((b + a : ℕ) : R) - bif decide (Q ≤ b + a) then (Q : R) else 0 := by
  by_cases h1 : Q ≤ b + a
  · have h2 : (b + (a + r)) % Q = b + (a + r) - Q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h3 : ¬ (b + a < Q ∧ Q ≤ b + a + r) := by omega
    rw [h2, decide_eq_false h3, decide_eq_true h1, cond_false, cond_true, Nat.cast_sub (by omega)]
    push_cast; ring
  · by_cases h3 : Q ≤ b + a + r
    · have h2 : (b + (a + r)) % Q = b + (a + r) - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h4 : b + a < Q ∧ Q ≤ b + a + r := ⟨by omega, h3⟩
      rw [h2, decide_eq_true h4, decide_eq_false h1, cond_false, cond_true, Nat.cast_sub (by omega)]
      push_cast; ring
    · have h4 : ¬ (b + a < Q ∧ Q ≤ b + a + r) := by omega
      rw [Nat.mod_eq_of_lt (by omega), decide_eq_false h4, decide_eq_false h1, cond_false]
      push_cast; ring

theorem le_of_zmod_lem_51 (N : ℕ) [NeZero N] {Q s : ℕ} [NeZero Q] [NeZero s] {B : aux_sym_1797 → ZMod Q}
    {X : aux_sym_1797 → ZMod (N * s)} (h : AuxNs2909 (aux_sym_352 B X)) :
    aux_sym_297 (fun ω => (B ω).val + N * ((X ω).val / N) < Q ∧ Q ≤ (B ω).val + (X ω).val) ≤ (N : ℝ) / Q := by
  classical
  refine (aux_sym_1069.aux_eq_lem_2616 h (fun z : ZMod Q × ZMod (N * s) =>
    z.1.val + N * (z.2.val / N) < Q ∧ Q ≤ z.1.val + z.2.val)).trans_le ?_
  rw [aux_sym_10343.aux_sym_297, Fintype.card_prod, ZMod.card, ZMod.card]
  have hN : 0 < N := NeZero.pos N
  have hcard : ∀ inst : DecidablePred (fun z : ZMod Q × ZMod (N * s) =>
      z.1.val + N * (z.2.val / N) < Q ∧ Q ≤ z.1.val + z.2.val),
      (@Finset.filter _ _ inst Finset.univ).card ≤ (N * s) * N := by
    intro inst
    calc _ ≤ ((Finset.univ : Finset (ZMod (N * s))) ×ˢ Finset.range N).card := by
          refine Finset.card_le_card_of_injOn (fun z => (z.2, z.1.val + z.2.val - Q)) ?_ ?_
          · intro z hz
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz
            have hd := Nat.div_add_mod z.2.val N
            have hr := Nat.mod_lt z.2.val hN
            simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_range, Set.mem_prod, Set.mem_univ,
              Set.mem_Iio, true_and]
            omega
          · intro z hz z' hz' h_step_45611
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz hz'
            simp only [Prod.mk.injEq] at h_step_45611
            obtain ⟨h2, h1⟩ := h_step_45611
            rw [h2] at h1 hz
            have : z.1.val = z'.1.val := by omega
            exact Prod.ext (ZMod.val_injective _ this) h2
      _ = (N * s) * N := by simp [Finset.card_product]
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hpos : (0 : ℝ) < ((Q * (N * s) : ℕ) : ℝ) := by
    have : 0 < Q * (N * s) := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_div_iff₀ hpos hQ]
  calc _ ≤ ((N * s * N : ℕ) : ℝ) * Q := by gcongr; exact hcard _
    _ = _ := by push_cast; ring

theorem aux_eq_lem_5037 {e : aux_sym_1797 → Bool} (he : Loc e) : H e = Real.binEntropy (aux_sym_297 fun ω => e ω = true) := by
  have hs := aux_sym_1069.sum_eq_lem_669 he (s := Finset.univ) (fun _ => Finset.mem_univ _)
  rw [Fintype.sum_bool] at hs
  rw [H, finsum_eq_sum_of_fintype, Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    ← hs, add_sub_cancel_left]

theorem aux_eq_lem_8298 {K : Type} [Field K] (W : AuxStruct53 K) {Γ Δ : Type} [AddGroup Δ] (P : aux_sym_1797 → Γ)
    (B₂ : aux_sym_1797 → Δ) (g : Γ → Δ) : aux_sym_9505 W (aux_sym_352 P B₂) = aux_sym_9505 W (aux_sym_352 P fun o => B₂ o + g (P o)) := by
  refine aux_eq_lem_12077 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · have h1 : P ω = P ω' := congrArg Prod.fst h
    have h2 : B₂ ω + g (P ω) = B₂ ω' + g (P ω') := congrArg Prod.snd h
    rw [h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  · have h1 : P ω = P ω' := congrArg Prod.fst h
    have h2 : B₂ ω = B₂ ω' := congrArg Prod.snd h
    exact Prod.ext h1 (show B₂ ω + g (P ω) = B₂ ω' + g (P ω') by rw [h1, h2])

theorem dist_le_lem_39 {K : Type} [Field K] (W : AuxStruct53 K) {Γ Δ Θ : Type} [AddGroup Δ]
    {P : aux_sym_1797 → Γ} {M M' : aux_sym_1797 → Δ} {e : aux_sym_1797 → Θ} (hP : Loc P) (hM : Loc M) (he : Loc e) (c : Θ → Δ)
    (h : ∀ o, M' o = M o + c (e o)) :
    dist (aux_sym_9505 W (aux_sym_352 P M')) (aux_sym_9505 W (aux_sym_352 P M)) ≤ 2 * √(H e) := by
  have hM' : Loc M' := (hM.aux_sym_352 he).aux_decl_1006 fun ω ω' h' => by
    have h1 : M ω = M ω' := congrArg Prod.fst h'
    have h2 : e ω = e ω' := congrArg Prod.snd h'
    rw [h ω, h ω', h1, h2]
  have hA : Loc (aux_sym_352 P M') := hP.aux_sym_352 hM'
  have hA' : Loc (aux_sym_352 P M) := hP.aux_sym_352 hM
  have f1 : auxDef_10189 (aux_sym_352 (aux_sym_352 P M') (aux_sym_352 P M)) (aux_sym_352 (aux_sym_352 P M) e) := fun ω ω' h' => by
    have h1 : P ω = P ω' := congrArg (fun z => z.1.1) h'
    have h2 : M ω = M ω' := congrArg (fun z => z.1.2) h'
    have h3 : e ω = e ω' := congrArg Prod.snd h'
    show ((P ω, M' ω), (P ω, M ω)) = ((P ω', M' ω'), (P ω', M ω'))
    rw [h ω, h ω', h1, h2, h3]
  have f2 : auxDef_10189 (aux_sym_352 (aux_sym_352 P M') (aux_sym_352 P M)) (aux_sym_352 (aux_sym_352 P M') e) := fun ω ω' h' => by
    have h1 : P ω = P ω' := congrArg (fun z => z.1.1) h'
    have h2 : M' ω = M' ω' := congrArg (fun z => z.1.2) h'
    have h3 : e ω = e ω' := congrArg Prod.snd h'
    have h4 : M ω = M ω' := by
      rw [eq_sub_of_add_eq (h ω).symm, eq_sub_of_add_eq (h ω').symm, h2, h3]
    show ((P ω, M' ω), (P ω, M ω)) = ((P ω', M' ω'), (P ω', M ω'))
    rw [h1, h2, h4]
  have e1 : H (aux_sym_352 (aux_sym_352 P M') (aux_sym_352 P M)) - H (aux_sym_352 P M) ≤ H e := by
    have := aux_le_lem_9674 (hA'.aux_sym_352 he) f1
    have := aux_le_lem_268 hA' he
    linarith
  have e2 : H (aux_sym_352 (aux_sym_352 P M') (aux_sym_352 P M)) - H (aux_sym_352 P M') ≤ H e := by
    have := aux_le_lem_9674 (hA.aux_sym_352 he) f2
    have := aux_le_lem_268 hA he
    linarith
  calc dist (aux_sym_9505 W (aux_sym_352 P M')) (aux_sym_9505 W (aux_sym_352 P M))
      ≤ √(H (aux_sym_352 (aux_sym_352 P M') (aux_sym_352 P M)) - H (aux_sym_352 P M)) +
          √(H (aux_sym_352 (aux_sym_352 P M') (aux_sym_352 P M)) - H (aux_sym_352 P M')) := dist_le_lem_249 hA hA'
    _ ≤ √(H e) + √(H e) := add_le_add (Real.sqrt_le_sqrt e1) (Real.sqrt_le_sqrt e2)
    _ = 2 * √(H e) := by ring

theorem zmod_sqrt_le_lem (w : aux_sym_9833.AuxNs1686) {q₀ m s Q Q₂ : ℕ} [NeZero q₀] [NeZero s] [NeZero Q] [NeZero Q₂]
    (h_step_3981 : q₀ ^ m * s ≤ Q) (h2 : 2 * q₀ ^ m ≤ Q)
    {B : aux_sym_1797 → ZMod Q} {X : aux_sym_1797 → ZMod (q₀ ^ m * s)} {B₂ : aux_sym_1797 → ZMod Q₂}
    (hu : AuxNs2909 (aux_sym_352 (aux_sym_352 B X) B₂)) (U : aux_sym_1797 → ZMod s) (hU : ∀ o, (U o).val = (X o).val / q₀ ^ m)
    (X₀ : aux_sym_1797 → ZMod (q₀ ^ m)) (h_step_36059 : ∀ o, (X₀ o).val = (X o).val % q₀ ^ m) :
    ∃ M : aux_sym_1797 → ZMod Q₂, AuxNs2909 (aux_sym_352 M X₀) ∧
      (∀ o, B₂ o + ((aux_sym_76 B (aux_sym_1850 X) o).val : ZMod Q₂) = M o + ((X₀ o).val : ZMod Q₂)) ∧
      ∀ y : w.A.M.F, aux_sym_34 (fun o => B₂ o + ((aux_sym_76 B (aux_sym_1850 X) o).val : ZMod Q₂)) y →
        aux_sym_6129 y (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (aux_sym_352 B U) B₂)) ≤
          aux_sym_6129 y (aux_sym_9505 w.A.toAuxStruct53 M) + 2 * aux_sym_2804 y * Real.sqrt (Real.binEntropy ((q₀ ^ m : ℕ) / (Q : ℝ))) := by
  classical
  obtain ⟨hBX, hB₂, hi⟩ := aux_sym_3104.mp hu
  set L : aux_sym_1797 → ZMod Q₂ := fun o => B₂ o + ((aux_sym_76 B (aux_sym_1850 X) o).val : ZMod Q₂) with h_step_47527
  have hL : AuxNs2909 L ∧ Indep L (aux_sym_352 B X) :=
    Indep.aux_sym_4519 hB₂ hi.symm fun z : ZMod Q × ZMod (q₀ ^ m * s) =>
      Equiv.addRight (((z.1 + (((z.2.val : ℤ)) : ZMod Q)).val : ZMod Q₂))
  have hUX : ∀ o, auxDef_1271 (q₀ ^ m) s (X o) = (U o, X₀ o) := fun o =>
    Prod.ext (ZMod.val_injective _ ((eq_of_zmod_lem_33 _ _ _).trans (hU o).symm))
      (ZMod.val_injective _ ((eq_of_zmod_lem_355 _ _ _).trans (h_step_36059 o).symm))
  have hsplit : AuxNs2909 (aux_sym_352 (aux_sym_352 B U) (aux_sym_352 L X₀)) := by
    have h := aux_sym_1069.aux_lem_17925 (aux_sym_3104.mpr ⟨hBX, hL.1, hL.2.symm⟩)
      (aux_sym_2044 (q₀ ^ m) s Q Q₂)
    have he : (fun ω => aux_sym_2044 (q₀ ^ m) s Q Q₂ (aux_sym_352 (aux_sym_352 B X) L ω)) = aux_sym_352 (aux_sym_352 B U) (aux_sym_352 L X₀) := by
      funext o
      show ((B o, (auxDef_1271 (q₀ ^ m) s (X o)).1), (L o, (auxDef_1271 (q₀ ^ m) s (X o)).2)) = _
      rw [hUX o]
    rw [he] at h
    exact h
  obtain ⟨h_step_49234, h_step_50614, hind⟩ := aux_sym_3104.mp hsplit
  obtain ⟨h_step_8996, h_step_47121, h_step_15696⟩ := aux_sym_3104.mp h_step_50614
  set M : aux_sym_1797 → ZMod Q₂ := fun o => L o - ((X₀ o).val : ZMod Q₂) with h_step_20107
  have h_step_49221 : AuxNs2909 M ∧ Indep M X₀ :=
    Indep.aux_sym_4519 h_step_8996 h_step_15696 fun r : ZMod (q₀ ^ m) => Equiv.subRight ((r.val : ℕ) : ZMod Q₂)
  have h_step_22560 : auxDef_10189 M (aux_sym_352 L X₀) :=
    aux_sym_1069.aux_lem_24822 (aux_sym_352 L X₀) fun z => z.1 - ((z.2.val : ℕ) : ZMod Q₂)
  refine ⟨M, aux_sym_3104.mpr ⟨h_step_49221.1, h_step_47121, h_step_49221.2⟩, fun o => (sub_add_cancel (L o) _).symm, ?_⟩
  intro y hy
  set g : ZMod Q × ZMod s → ZMod Q₂ := fun p =>
    ((p.1.val + q₀ ^ m * p.2.val : ℕ) : ZMod Q₂) -
      bif decide (Q ≤ p.1.val + q₀ ^ m * p.2.val) then (Q : ZMod Q₂) else 0 with h_step_45057
  set c : Bool → ZMod Q₂ := fun b => bif b then (Q : ZMod Q₂) else 0 with h_step_47321
  set e : aux_sym_1797 → Bool := fun o => decide ((B o).val + q₀ ^ m * (U o).val < Q ∧
    Q ≤ (B o).val + q₀ ^ m * (U o).val + (X₀ o).val) with h_step_43349
  have hx : ∀ o, q₀ ^ m * (U o).val + (X₀ o).val = (X o).val := fun o => by
    rw [hU o, h_step_36059 o]; exact Nat.div_add_mod _ _
  have h_step_24407 : ∀ o, (fun o => B₂ o + g (aux_sym_352 B U o)) o = M o + c (e o) := by
    intro o
    have h_step_39617 : (X o).val < Q := lt_of_lt_of_le (ZMod.val_lt _) h_step_3981
    have hs : (aux_sym_76 B (aux_sym_1850 X) o).val = ((B o).val + (q₀ ^ m * (U o).val + (X₀ o).val)) % Q := by
      rw [hx o]
      show (B o + (((X o).val : ℤ) : ZMod Q)).val = _
      rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt h_step_39617]
    have key := aux_le_lem_3805 (R := ZMod Q₂) Q (B o).val (q₀ ^ m * (U o).val) (X₀ o).val (ZMod.val_lt _)
      (by rw [hx o]; exact h_step_39617)
    show B₂ o + ((((B o).val + q₀ ^ m * (U o).val : ℕ) : ZMod Q₂) -
        bif decide (Q ≤ (B o).val + q₀ ^ m * (U o).val) then (Q : ZMod Q₂) else 0) =
      B₂ o + (((aux_sym_76 B (aux_sym_1850 X) o).val : ℕ) : ZMod Q₂) - ((X₀ o).val : ZMod Q₂) +
        bif decide ((B o).val + q₀ ^ m * (U o).val < Q ∧
          Q ≤ (B o).val + q₀ ^ m * (U o).val + (X₀ o).val) then (Q : ZMod Q₂) else 0
    rw [hs]
    linear_combination (-1 : ZMod Q₂) * key
  have h_step_36585 : Loc e := (h_step_49234.1.aux_sym_352 h_step_47121.1).aux_decl_1006 (aux_sym_1069.aux_lem_24822 (aux_sym_352 (aux_sym_352 B U) X₀)
    fun z => decide (z.1.1.val + q₀ ^ m * z.1.2.val < Q ∧ Q ≤ z.1.1.val + q₀ ^ m * z.1.2.val + z.2.val))
  have hdist := dist_le_lem_39 w.A.toAuxStruct53 (M' := fun o => B₂ o + g (aux_sym_352 B U o)) h_step_49234.1 h_step_49221.1.1
    h_step_36585 c h_step_24407
  have hpr : aux_sym_297 (fun ω => e ω = true) ≤ ((q₀ ^ m : ℕ) : ℝ) / Q := by
    refine le_of_eq_of_le ?_ (le_of_zmod_lem_51 (q₀ ^ m) hBX)
    refine aux_sym_1069.aux_eq_lem_4678 fun ω => ?_
    simp only [h_step_43349, decide_eq_true_eq]
    rw [← hU ω, ← hx ω]
    constructor <;> intro h <;> omega
  have h_step_3798 : ((q₀ ^ m : ℕ) : ℝ) / Q ≤ 2⁻¹ := by
    have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
    rw [div_le_iff₀ hQ]
    have : ((2 * q₀ ^ m : ℕ) : ℝ) ≤ Q := by exact_mod_cast h2
    push_cast at this ⊢
    linarith
  have hp0 : 0 ≤ aux_sym_297 (fun ω => e ω = true) := aux_sym_1069.aux_sym_9130 _
  have hH : H e ≤ Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q) := by
    rw [aux_eq_lem_5037 h_step_36585]
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hpr.trans h_step_3798⟩ ⟨hp0.trans hpr, h_step_3798⟩ hpr
  have h_step_5858 : Indep (aux_sym_352 B U) M := hind.mono (aux_sym_1069.aux_lem_22342 _) h_step_22560
  have aux_sym_903 : aux_sym_6129 y (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (aux_sym_352 B U) M)) = aux_sym_6129 y (aux_sym_9505 w.A.toAuxStruct53 M) := by
    rw [(aux_sym_9780 (W := w.A.toAuxStruct53) h_step_5858).1, aux_sym_876,
      aux_sym_4366.aux_eq_lem_10659 hind (aux_lem_13361 h_step_49234.1) (aux_sym_9660 h_step_49234.1) ((aux_sym_9660 h_step_49221.1.1).mono h_step_22560)
        (hy.mono (aux_sym_1069.aux_sym_10186 L X₀)), aux_sym_876]
  have habs := aux_le_lem_3977 y (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (aux_sym_352 B U) fun o => B₂ o + g (aux_sym_352 B U o)))
    (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (aux_sym_352 B U) M))
  have hsq : √(H e) ≤ √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q)) := Real.sqrt_le_sqrt hH
  have hn := aux_sym_6881 y
  have h3 : aux_sym_2804 y * dist (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (aux_sym_352 B U) fun o => B₂ o + g (aux_sym_352 B U o)))
      (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (aux_sym_352 B U) M)) ≤
      2 * aux_sym_2804 y * √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q)) :=
    calc _ ≤ aux_sym_2804 y * (2 * √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q))) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) hn
      _ = _ := by ring
  rw [aux_eq_lem_8298 w.A.toAuxStruct53 (aux_sym_352 B U) B₂ g]
  have h1 := (abs_le.mp habs).2
  linarith

end aux_sym_10207.AuxNs204.MeasureZmodNs102
