module
public import Proofs.Measure.MeasureZmodDistDefs4
public import Proofs.Metric.DistSqrtNnrealLe2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureZmodDistLe79
public import Proofs.Metric.DistNnrealFinset23
public import Proofs.Metric.DistLogNnrealLe23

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

theorem aux_lem_26407 {q qc v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') {L : aux_sym_1797 → ZMod q} (hL : AuxNs2909 L)
    {c : aux_sym_1797 → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc) {Rx : aux_sym_1797 → Fin v'}
    (h_step_33415 : ∀ ω, (Rx ω : ℕ) = (L ω).val / qc) : AuxNs2909 (fun ω => (c ω, Rx ω)) := by
  classical
  subst hq
  have aux_sym_6589 : ∀ x : ZMod (qc * v'), x.val / qc < v' := fun x => Nat.div_lt_of_lt_mul (ZMod.val_lt x)
  let f : ZMod (qc * v') → ZMod qc × Fin v' := fun x => ((x.val : ZMod qc), ⟨x.val / qc, aux_sym_6589 x⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have h_step_48525 : x.val % qc = y.val % qc := by
      have := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    apply ZMod.val_injective
    calc x.val = qc * (x.val / qc) + x.val % qc := (Nat.div_add_mod _ _).symm
      _ = qc * (y.val / qc) + y.val % qc := by rw [h_step_48525, h2]
      _ = y.val := Nat.div_add_mod _ _
  have hcard : Fintype.card (ZMod (qc * v')) = Fintype.card (ZMod qc × Fin v') := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin]
  have heq : (fun ω => (c ω, Rx ω)) =
      fun ω => Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩) (L ω) := by
    funext ω
    rw [Equiv.ofBijective_apply]
    refine Prod.ext (ZMod.val_injective qc ?_) (Fin.ext ?_)
    · show (c ω).val = ((L ω).val : ZMod qc).val
      rw [hc ω, ZMod.val_natCast]
    · exact h_step_33415 ω
  rw [heq]
  exact aux_sym_1069.aux_lem_17925 hL _

theorem zmod_exists_lem {q qc Ω u v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') (hqc : qc = Ω * u)
    {L : aux_sym_1797 → ZMod q} (hL : AuxNs2909 L) {c : aux_sym_1797 → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc)
    {V : aux_sym_1797 → Fin (u * v')} (hV : ∀ ω, (V ω : ℕ) = (L ω).val / Ω) (m : ℕ) [NeZero m] (hm : m ≤ Ω) :
    ∃ E : aux_sym_1797 → ZMod m, AuxNs2909 E ∧ Indep E V ∧
      AuxNs2068 ((m : ℝ) / Ω) (fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod m)) (aux_sym_1850 L) ∧
      AuxNs2068 ((m : ℝ) / Ω) (fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod m)) (aux_sym_1850 c) := by
  haveI : NeZero Ω := ⟨fun h => NeZero.ne qc (by rw [hqc, h, zero_mul])⟩
  have hq' : q = Ω * (u * v') := by rw [hq, hqc, mul_assoc]
  set X₀ : aux_sym_1797 → ZMod Ω := fun ω => ((L ω).val : ZMod Ω) with h_step_36059
  have h_step_30993 : ∀ ω, (X₀ ω).val = (L ω).val % Ω := fun ω => by simp only [h_step_36059, ZMod.val_natCast]
  obtain ⟨h_step_47121, -, hind⟩ := aux_sym_3104.mp (aux_lem_26407 hq' hL (c := X₀) h_step_30993 (Rx := V) hV)
  obtain ⟨E, Q, h_step_4984, h_step_56054, hpr⟩ := aux_lem_18055 (q := Ω) (m := m) hm h_step_47121 hind
  have h_step_50981 : AuxNs2909 E := (aux_sym_3104.mp h_step_4984).1
  have h_step_53596 : Indep E V := h_step_56054.mono (fun ω ω' h => (Prod.mk.inj h).1) (fun _ _ h => h)
  have key : ∀ ω, aux_sym_1850 X₀ ω = aux_sym_1850 E ω + m * (Q ω : ℕ) → E ω = (((L ω).val % Ω : ℕ) : ZMod m) := by
    intro ω h
    have h' : (((L ω).val % Ω : ℕ) : ℤ) = ((E ω).val : ℤ) + m * (Q ω : ℕ) := by
      rw [← h_step_30993 ω]
      exact h
    have h'' := congrArg (fun z : ℤ => (z : ZMod m)) h'
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val] at h''
    exact h''.symm
  refine ⟨E, h_step_50981, h_step_53596, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (Indep.aux_sym_4519 h_step_50981 h_step_53596 fun v => Equiv.addRight (((Ω * (v : ℕ) : ℕ) : ZMod m))).1
  · refine le_trans (aux_le_lem_6681 (B := fun ω => aux_sym_1850 X₀ ω ≠ aux_sym_1850 E ω + m * (Q ω : ℕ)) fun ω aux_sym_8036 heq => aux_sym_8036 ?_) hpr
    simp only [aux_sym_4713, aux_sym_1850, Int.cast_natCast]
    rw [key ω heq, ← Nat.cast_add, hV ω, Nat.mod_add_div]
  · exact (Indep.aux_sym_4519 h_step_50981 h_step_53596 fun v => Equiv.addRight (((Ω * ((v : ℕ) % u) : ℕ) : ZMod m))).1
  · refine le_trans (aux_le_lem_6681 (B := fun ω => aux_sym_1850 X₀ ω ≠ aux_sym_1850 E ω + m * (Q ω : ℕ)) fun ω aux_sym_8036 heq => aux_sym_8036 ?_) hpr
    simp only [aux_sym_4713, aux_sym_1850, Int.cast_natCast]
    rw [key ω heq, hc ω, hqc, Nat.mod_mul, Nat.cast_add, hV ω]

theorem AuxNs1686.AuxNs3805.dist_le_of_zmod_nnreal_lem_3 {q qc Ω u v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') (hqc : qc = Ω * u)
    (hn : sc.n = 1) {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc q a) (aux_sym_1681 : w.AuxNs3805 sc qc a) {L : aux_sym_1797 → ZMod q} (hL : AuxNs2909 L)
    {c : aux_sym_1797 → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc) (h_step_54887 : 10 * sc.Y ≤ sc.τ * Ω) {r : ℝ≥0} (hr : 1 ≤ r) :
    dist (aux_sym_1681.Y c ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 fun ω => (L ω).val / Ω)
      (J.Y L ⊞₂ r • aux_sym_9505 w.A.toAuxStruct53 fun ω => (L ω).val / Ω) ≤ 50 * sc.e := by
  classical
  have h_step_49552 := sc.aux_sym_5686
  have h_step_41943 := sc.aux_sym_10381
  have he0 := sc.aux_sym_1729
  have h_step_14050 := sc.aux_sym_2272
  have h_step_31128 := sc.aux_sym_3445
  have h_step_13443 := sc.fld_2523
  have hΛ := sc.fld_1990
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_20843 : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ aux_sym_4786] at h_step_14050
  have he1 : sc.e ≤ 1 / 100 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
    nlinarith
  have aux_sym_4939 : 1 ≤ sc.G := by linarith
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; linarith
    exact h_step_13443.trans (pow_le_one₀ (div_nonneg he0.le aux_sym_4786.le) h1)
  set X := sc.G / sc.e with h_step_47152
  have h_step_49488 : 1 / sc.e ≤ X := div_le_div_of_nonneg_right aux_sym_4939 he0.le
  have hGX : sc.G ≤ X := by rw [h_step_47152, le_div_iff₀ he0]; nlinarith
  have h_step_39840 : sc.T ≤ 1 / sc.e := by rw [le_div_iff₀ he0]; linarith
  have h_step_18471 : sc.T * sc.T ≤ X := by
    calc sc.T * sc.T ≤ sc.G * (1 / sc.e) := mul_le_mul h_step_41943 h_step_39840 aux_sym_4786.le (by linarith)
      _ = X := by rw [h_step_47152]; ring
  have h_step_15949 : 10 ^ 4 ≤ X := by nlinarith
  have hX1 : 1 ≤ X := by linarith
  have h_step_1003 : sc.T ≤ X := h_step_41943.trans hGX
  have h_step_22748 : 10 * sc.T / sc.e ≤ 10 * X ^ 2 := by
    rw [div_eq_mul_one_div, mul_assoc]
    have : sc.T * (1 / sc.e) ≤ X * X := mul_le_mul h_step_1003 h_step_49488 (by positivity) (by linarith)
    calc 10 * (sc.T * (1 / sc.e)) ≤ 10 * (X * X) := by linarith
      _ = 10 * X ^ 2 := by ring
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
  have h_step_26865 : X ≤ X ^ 2 := by
    calc X = X * 1 := by ring
      _ ≤ X * X := by gcongr
      _ = X ^ 2 := by ring
  have hq' : q = Ω * (u * v') := by rw [hq, hqc, mul_assoc]
  haveI : NeZero Ω := ⟨fun h => NeZero.ne qc (by rw [hqc, h, zero_mul])⟩
  have h_step_19198 : ∀ ω, (L ω).val / Ω < u * v' := fun ω =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (L ω)) hq')
  set V : aux_sym_1797 → Fin (u * v') := fun ω => ⟨(L ω).val / Ω, h_step_19198 ω⟩ with h_step_49860
  have hV : ∀ ω, (V ω : ℕ) = (L ω).val / Ω := fun ω => rfl
  have h_step_25688 : Loc V := by
    obtain ⟨I, hI⟩ := hL.1
    refine ⟨I, ?_⟩
    intro x y h
    exact Fin.ext (show (L x).val / Ω = (L y).val / Ω by rw [hI h])
  have h_step_22935 : AuxNs2909 V := by
    have h_step_30993 : ∀ ω, (((L ω).val : ZMod Ω)).val = (L ω).val % Ω := fun ω => ZMod.val_natCast _ _
    exact (aux_sym_3104.mp (aux_lem_26407 hq' hL (c := fun ω => ((L ω).val : ZMod Ω)) h_step_30993 (Rx := V) hV)).2.1
  have huv : 0 < u * v' := Nat.pos_of_ne_zero fun h => NeZero.ne q (by rw [hq', h, mul_zero])
  have h_step_12600 : (1 : ℝ) ≤ Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Ω)
  have aux_sym_8532 : H V ≤ sc.T := by
    rw [AuxNs2909.H h_step_22935, Fintype.card_fin]
    calc Real.log ((u * v' : ℕ) : ℝ) ≤ Real.log q := by
          apply Real.log_le_log (by exact_mod_cast huv)
          rw [hq']
          push_cast
          exact le_mul_of_one_le_left (by positivity) h_step_12600
      _ ≤ sc.T := J.log_fld_15
  have h_step_43066 : ∀ ω, (L ω).val / qc < v' := fun ω =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (L ω)) hq)
  have hcu : AuxNs2909 c :=
    (aux_sym_3104.mp (aux_lem_26407 hq hL hc (Rx := fun ω => ⟨(L ω).val / qc, h_step_43066 ω⟩) fun _ => rfl)).1
  have h_step_41594 : aux_sym_9505 w.A.toAuxStruct53 (fun ω => (L ω).val / Ω) = aux_sym_9505 w.A.toAuxStruct53 V :=
    aux_eq_lem_12077 (fun ω ω' h => by rw [← hV ω, ← hV ω', h]) (fun ω ω' h => Fin.ext h)
  rw [h_step_41594]
  set F := aux_sym_9505 w.A.toAuxStruct53 V with h_step_29193
  refine le_trans (dist_nnreal_lem_4 F (aux_sym_1681.Y c) (J.Y L) hr) ?_
  show dist (aux_sym_1681.Y c ⊞₂ (1 : ℝ≥0) • F) (J.Y L ⊞₂ (1 : ℝ≥0) • F) ≤ 50 * sc.e
  rw [one_smul]
  have hN1 : 1 ≤ √sc.T := Real.one_le_sqrt.mpr (by linarith)
  have hF := aux_lem_15272 w h_step_25688 hN1 he0 (by linarith) (by rw [Real.sq_sqrt aux_sym_4786.le]; exact aux_sym_8532)
  rw [Real.sq_sqrt aux_sym_4786.le] at hF
  have hF0 : F.aux_sym_181 = 0 := (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 h_step_25688)).1
  set δ := sc.e / 10 with h_step_52427
  have aux_sym_6035 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by linarith
  have h_step_2433 : (1 : ℝ) ≤ 10 * sc.T / sc.e := by rw [le_div_iff₀ he0]; linarith
  obtain ⟨A', h_step_24815, h_step_20348⟩ := aux_sym_1681.approx c hcu
  obtain ⟨B', h_step_21817, h_step_4017⟩ := J.approx L hL
  obtain ⟨v₁, hv₁, h_step_9943, -⟩ := dist_log_le_lem_46 w h_step_24815 hF0 hF aux_sym_6035 hδ1 aux_sym_4939 h_step_2433 rfl rfl
  obtain ⟨v₂, hv₂, h_step_8423, -⟩ := dist_log_le_lem_46 w h_step_21817 hF0 hF aux_sym_6035 hδ1 aux_sym_4939 h_step_2433 rfl rfl
  have hx₁ : w.aux_sym_49 (aux_sym_1681.Y c ⊞₂ F) (2 * (sc.G + 10 * sc.T / sc.e + 4))
      (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 4) *
        Real.log (2 * (sc.G + 10 * sc.T / sc.e + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨v₁, hv₁, ?_⟩
    calc dist v₁ (aux_sym_1681.Y c ⊞₂ F) ≤ dist v₁ (A' ⊞₂ F) + dist (A' ⊞₂ F) (aux_sym_1681.Y c ⊞₂ F) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist A' (aux_sym_1681.Y c) + dist F F) := add_le_add h_step_9943 (dist_lem_19 _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hx₂ : w.aux_sym_49 (J.Y L ⊞₂ F) (2 * (sc.G + 10 * sc.T / sc.e + 4))
      (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 4) *
        Real.log (2 * (sc.G + 10 * sc.T / sc.e + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨v₂, hv₂, ?_⟩
    calc dist v₂ (J.Y L ⊞₂ F) ≤ dist v₂ (B' ⊞₂ F) + dist (B' ⊞₂ F) (J.Y L ⊞₂ F) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist B' (J.Y L) + dist F F) := add_le_add h_step_8423 (dist_lem_19 _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  set S := 20 * X ^ 2 with h_step_38171
  have hS0 : 0 < S := by positivity
  set K := sc.e ^ 2 / (800 * S) with h_step_23840
  have hK0 : 0 < K := by positivity
  have hSK : √(8 * S * K) = sc.e / 10 := by
    rw [h_step_23840, show 8 * S * (sc.e ^ 2 / (800 * S)) = (sc.e / 10) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have hSA : sc.G + 2 * δ ≤ S := by linarith
  have h_step_2522 : 10 * sc.T / sc.e + 2 * δ ≤ S := by linarith
  have aux_sym_1090 : sc.ω.AuxNs6603 sc.e _ := aux_sym_1681.names c hcu
  have M2 : sc.ω.AuxNs6603 sc.e _ := J.names L hL
  have aux_sym_7414 := w.dist_le_lem_364 (aux_sym_1681.approx c hcu) hF aux_sym_6035 hSA h_step_2522 hK0 sc.ω
  have aux_sym_9823 := w.dist_le_lem_364 (J.approx L hL) hF aux_sym_6035 hSA h_step_2522 hK0 sc.ω
  have hfin := AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω aux_sym_1090 M2) aux_sym_7414) aux_sym_9823
  replace hfin : sc.ω.AuxNs6603 (sc.e + sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) +
      (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ)) fun P => dist (w.A.auxDef_6224 P (aux_sym_1681.Y c ⊞₂ F)) (w.A.auxDef_6224 P (J.Y L ⊞₂ F)) ≤
      10 * sc.e + 16 * δ + 2 * (sc.e / 10) := by
    refine hfin.mono sc.ω le_rfl fun P h_step_32314 hP => ?_
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hP
    have h_step_43370 := (sc.aux_sym_7862 P h_step_32314).2
    haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h_step_44034 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) = P := by rw [hn, pow_one]
    have h_step_16064 : (0 : ℝ) < Ω := by linarith
    have h_step_8172 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Ω ≤ sc.τ := by
      rw [div_le_iff₀ h_step_16064, h_step_44034]
      have : (0 : ℝ) ≤ P := by positivity
      linarith
    have h_step_25953 : (P : ℕ) ^ sc.n ≤ Ω := by
      have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ Ω := by
        rw [h_step_44034]
        have : (0 : ℝ) ≤ P := by positivity
        have : sc.τ * Ω ≤ Ω := mul_le_of_le_one_left h_step_16064.le hτ1
        linarith
      exact_mod_cast this
    obtain ⟨E, h_step_50981, h_step_53596, h_step_946, h_step_15177⟩ := zmod_exists_lem hq hqc hL hc hV ((P : ℕ) ^ sc.n) h_step_25953
    have d1 := h1 _ ⟨h_step_15177.1, h_step_15177.2.trans h_step_8172⟩
    have d2 := h2 _ ⟨h_step_946.1, h_step_946.2.trans h_step_8172⟩
    have h_step_11011 : w.A.auxDef_6224 P F = aux_sym_9505 (w.A.res P) V := aux_eq_lem_6944 P h_step_25688
    have h_step_44515 := (w.eq_of_zmod_nnreal_lem_52 aux_sym_1681.aux_sym_3831 aux_sym_1681.le_one P h_step_25688 h_step_50981 h_step_53596
        fun v => ((Ω * ((v : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))).trans
      (w.eq_of_zmod_nnreal_lem_52 J.aux_sym_3831 J.le_one P h_step_25688 h_step_50981 h_step_53596
        fun v => ((Ω * (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))).symm
    have t1 := (dist_lem_19 (w.A.auxDef_6224 P (aux_sym_1681.Y c)) (aux_sym_9505 (w.A.res P) V)
      (w.aux_decl_194 P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
      (aux_sym_9505 (w.A.res P) V))
    have aux_sym_9222 := (dist_lem_19 (w.aux_decl_194 P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
      (aux_sym_9505 (w.A.res P) V) (w.A.auxDef_6224 P (J.Y L)) (aux_sym_9505 (w.A.res P) V))
    rw [dist_self] at t1 aux_sym_9222
    rw [dist_comm] at d2
    have tr := dist_triangle4 (w.A.auxDef_6224 P (aux_sym_1681.Y c) ⊞₂ aux_sym_9505 (w.A.res P) V)
      ((w.aux_decl_194 P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ aux_sym_9505 (w.A.res P) V)
      ((w.aux_decl_194 P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ aux_sym_9505 (w.A.res P) V)
      (w.A.auxDef_6224 P (J.Y L) ⊞₂ aux_sym_9505 (w.A.res P) V)
    have t2 : dist ((w.aux_decl_194 P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        aux_sym_9505 (w.A.res P) V) ((w.aux_decl_194 P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        aux_sym_9505 (w.A.res P) V) = 0 := by rw [h_step_44515, dist_self]
    have hmid : dist (w.A.auxDef_6224 P (aux_sym_1681.Y c) ⊞₂ w.A.auxDef_6224 P F) (w.A.auxDef_6224 P (J.Y L) ⊞₂ w.A.auxDef_6224 P F) ≤
        2 * sc.e := by
      rw [h_step_11011]
      linarith
    rw [hSK] at h3 h4
    rw [dist_comm] at h4
    have := dist_triangle4 (w.A.auxDef_6224 P (aux_sym_1681.Y c ⊞₂ F)) (w.A.auxDef_6224 P (aux_sym_1681.Y c) ⊞₂ w.A.auxDef_6224 P F)
      (w.A.auxDef_6224 P (J.Y L) ⊞₂ w.A.auxDef_6224 P F) (w.A.auxDef_6224 P (J.Y L ⊞₂ F))
    linarith
  have hsq : √sc.T ≤ sc.T := by
    calc √sc.T = √sc.T * 1 := by ring
      _ ≤ √sc.T * √sc.T := by gcongr
      _ = sc.T := Real.mul_self_sqrt aux_sym_4786.le
  have h_step_54948 : √sc.T + 1 ≤ 2 * X := by linarith
  have h5 : X ≤ X ^ 5 := le_self_pow₀ hX1 (by norm_num)
  have h_step_50584 : 1 / sc.e ^ 2 ≤ X ^ 2 := by
    rw [one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) h_step_49488 2
  have h_step_42263 : 2 * S / δ ≤ 400 * X ^ 3 := by
    rw [h_step_52427, div_div_eq_mul_div, show 2 * S * 10 / sc.e = 20 * S * (1 / sc.e) by ring]
    calc 20 * S * (1 / sc.e) ≤ 20 * S * X := by gcongr
      _ = 400 * X ^ 3 := by rw [h_step_38171]; ring
  have aux_sym_8664 : sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ) ≤ 2 * 10 ^ 7 * X ^ 5 := by
    have : 2000 * S * (2 * S / δ) ≤ 16 * 10 ^ 6 * X ^ 5 := by
      calc 2000 * S * (2 * S / δ) ≤ 2000 * (20 * X ^ 2) * (400 * X ^ 3) := by rw [h_step_38171]; gcongr
        _ = 16 * 10 ^ 6 * X ^ 5 := by ring
    linarith
  have h_step_11661 : (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) ≤ 1 / 10 := by
    rw [← div_div]
    refine aux_le_lem_10688 h_step_15949 ?_ hΛ
    rw [h_step_23840, div_div_eq_mul_div]
    calc _ ≤ 2 * 10 ^ 7 * X ^ 5 * (800 * S) / sc.e ^ 2 := by gcongr
      _ = 2 * 10 ^ 7 * X ^ 5 * (800 * S) * (1 / sc.e ^ 2) := by ring
      _ ≤ 2 * 10 ^ 7 * X ^ 5 * (800 * S) * X ^ 2 := by gcongr
      _ = 32 * 10 ^ 10 * X ^ 9 := by rw [h_step_38171]; ring
      _ ≤ 10 ^ 13 * X ^ 9 := by gcongr; norm_num
  set S₁ := sc.G + 10 * sc.T / sc.e + 4 with hS₁
  have h_step_18572 : S₁ ≤ 15 * X ^ 2 := by linarith
  have h_step_5934 : 4 ≤ S₁ := by
    have : 0 ≤ 10 * sc.T / sc.e := by positivity
    linarith
  set S' := 40 * X ^ 2 with h_step_9936
  have h_step_39601 : 0 < S' := by positivity
  set K' := sc.e ^ 2 / (800 * S') with h_step_46889
  have h_step_21553 : 0 < K' := by positivity
  have h_step_25254 : √(8 * S' * K') = sc.e / 10 := by
    rw [h_step_46889, show 8 * S' * (sc.e ^ 2 / (800 * S')) = (sc.e / 10) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have h_step_37866 : 2 * S₁ + 2 * δ ≤ S' := by linarith
  have h_step_28299 : 1 ≤ 2 * S₁ / δ := by rw [le_div_iff₀ aux_sym_6035]; linarith
  have aux_sym_5417 : Real.log (2 * S₁ / δ) ≤ 2 * S₁ / δ :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_step_46413 : 0 ≤ Real.log (2 * S₁ / δ) := Real.log_nonneg h_step_28299
  have h_step_41468 : 2 * S₁ / δ ≤ 300 * X ^ 3 := by
    rw [h_step_52427, div_div_eq_mul_div, show 2 * S₁ * 10 / sc.e = 20 * S₁ * (1 / sc.e) by ring]
    calc 20 * S₁ * (1 / sc.e) ≤ 20 * (15 * X ^ 2) * X := by gcongr
      _ = 300 * X ^ 3 := by ring
  have hB₁ : sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) ≤ 10 ^ 7 * X ^ 5 := by
    have : 2000 * S₁ * Real.log (2 * S₁ / δ) ≤ 2000 * (15 * X ^ 2) * (300 * X ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h_step_18572 (by norm_num)) (aux_sym_5417.trans h_step_41468) h_step_46413 (by positivity)
    have h_step_256 : 2000 * (15 * X ^ 2) * (300 * X ^ 3) = 9 * 10 ^ 6 * X ^ 5 := by ring
    linarith
  have h_step_8866 : 2 * S' / δ ≤ 800 * X ^ 3 := by
    rw [h_step_52427, div_div_eq_mul_div, show 2 * S' * 10 / sc.e = 20 * S' * (1 / sc.e) by ring]
    calc 20 * S' * (1 / sc.e) ≤ 20 * S' * X := by gcongr
      _ = 800 * X ^ 3 := by rw [h_step_9936]; ring
  have h_step_55810 : (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) +
      (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ)) + 2000 * S' * (2 * S' / δ)) /
      (K' * sc.ω.Λ) ≤ 1 / 10 := by
    rw [← div_div]
    refine aux_le_lem_10688 h_step_15949 ?_ hΛ
    have hnum : sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) +
        (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ)) + 2000 * S' * (2 * S' / δ) ≤
        10 ^ 8 * X ^ 5 := by
      have : 2000 * S' * (2 * S' / δ) ≤ 64 * 10 ^ 6 * X ^ 5 := by
        calc 2000 * S' * (2 * S' / δ) ≤ 2000 * (40 * X ^ 2) * (800 * X ^ 3) := by rw [h_step_9936]; gcongr
          _ = 64 * 10 ^ 6 * X ^ 5 := by ring
      linarith
    rw [h_step_46889, div_div_eq_mul_div]
    calc _ ≤ 10 ^ 8 * X ^ 5 * (800 * S') / sc.e ^ 2 := by gcongr
      _ = 10 ^ 8 * X ^ 5 * (800 * S') * (1 / sc.e ^ 2) := by ring
      _ ≤ 10 ^ 8 * X ^ 5 * (800 * S') * X ^ 2 := by gcongr
      _ = 32 * 10 ^ 11 * X ^ 9 := by rw [h_step_9936]; ring
      _ ≤ 10 ^ 13 * X ^ 9 := by gcongr; norm_num
  have hdist := w.dist_sqrt_le_lem_4 hx₁ hx₂ aux_sym_6035 h_step_37866 h_step_37866 h_step_21553 sc.ω hfin (by linarith)
  rw [h_step_25254] at hdist
  linarith

end aux_sym_9833
