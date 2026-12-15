module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsNs810
public import Proofs.LinearRecurrence.LinearRecurrenceNs150ComputableEq286

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open PolynomialRingsNs810 LinearRecurrenceNs150

private theorem core_arithmetic_eq_lem_19590 : Primrec PolynomialRingsNs964.polynomialRingsDef_394 :=
  Primrec.of_equiv (e := PolynomialRingsNs964.polynomialRingsDef_394)

private theorem core_arithmetic_eq_lem_20352 : Primrec fun s : PolynomialRingsNs964 => (PolynomialRingsNs964.polynomialRingsDef_394 s).2.2 :=
  Primrec.snd.comp (Primrec.snd.comp core_arithmetic_eq_lem_19590)

private theorem core_arithmetic_eq_lem_382 : Primrec PolynomialRingsNs964.mvpolyPolyDef_320 :=
  (Primrec.fst.comp core_arithmetic_eq_lem_19590).of_eq fun _ => rfl

private theorem deg_eq_lem_114 : Primrec PolynomialRingsNs964.others :=
  (Primrec.fst.comp (Primrec.snd.comp core_arithmetic_eq_lem_19590)).of_eq fun _ => rfl

private theorem deg_eq_lem_24 : Primrec PolynomialRingsNs964.degree :=
  ((linear_recurrence_prop_lem_12 _ _ fun _ => rfl).comp (linear_recurrence_prop_lem_116.comp
    (core_arithmetic_eq_lem_20352))).of_eq fun _ => rfl

private theorem core_arithmetic_eq_lem_16858 : Primrec PolynomialRingsNs964.leading :=
  ((linear_recurrence_prop_lem_12 _ _ fun _ => rfl).comp (linear_recurrence_prop_lem_116.comp
    (linear_recurrence_prop_lem_122.comp (core_arithmetic_eq_lem_20352)))).of_eq fun _ => rfl

private theorem core_arithmetic_eq_lem_17388 : Primrec PolynomialRingsNs964.remainder :=
  ((linear_recurrence_prop_lem_12 _ _ fun _ => rfl).comp (linear_recurrence_prop_lem_116.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (core_arithmetic_eq_lem_20352))))).of_eq fun _ => rfl

private theorem core_arithmetic_eq_lem_11220 : Primrec PolynomialRingsNs964.denominator :=
  ((linear_recurrence_prop_lem_12 _ _ fun _ => rfl).comp (linear_recurrence_prop_lem_116.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (core_arithmetic_eq_lem_20352)))))).of_eq fun _ => rfl

private theorem core_arithmetic_eq_lem_1224 : Primrec PolynomialRingsNs964.val_fld_4702 :=
  ((linear_recurrence_prop_lem_12 _ _ fun _ => rfl).comp (linear_recurrence_prop_lem_116.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (core_arithmetic_eq_lem_20352))))))).of_eq fun _ => rfl

private theorem discr_eq_lem_20 : Primrec PolynomialRingsNs964.delta :=
  ((linear_recurrence_prop_lem_12 _ _ fun _ => rfl).comp (linear_recurrence_prop_lem_116.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (core_arithmetic_eq_lem_20352)))))))).of_eq fun _ => rfl

private theorem discr_eq_lem_18 : Primrec PolynomialRingsNs964.discriminant :=
  ((linear_recurrence_prop_lem_12 _ _ fun _ => rfl).comp (linear_recurrence_prop_lem_116.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (core_arithmetic_eq_lem_20352))))))))).of_eq fun _ => rfl

private theorem core_arithmetic_eq_lem_7986 : Primrec PolynomialRingsNs964.artin_galois_eq_lem_1140 :=
  ((linear_recurrence_prop_lem_12 _ _ fun _ => rfl).comp (linear_recurrence_prop_lem_116.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (core_arithmetic_eq_lem_20352)))))))))).of_eq fun _ => rfl

private theorem core_arithmetic_eq_lem_9246 : Primrec PolynomialRingsNs964.artinGaloisDef_70 :=
  ((linear_recurrence_prop_lem_12 _ _ fun _ => rfl).comp (linear_recurrence_prop_lem_116.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (core_arithmetic_eq_lem_20352))))))))))).of_eq fun _ => rfl

private theorem core_arithmetic_eq_lem_6096 : Primrec PolynomialRingsNs964.membership :=
  ((linear_recurrence_prop_lem_12 _ _ fun _ => rfl).comp (linear_recurrence_prop_lem_116.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (core_arithmetic_eq_lem_20352)))))))))))).of_eq fun _ => rfl

private theorem core_arithmetic_eq_lem_17042 : Primrec PolynomialRingsNs964.val_fld_1352 :=
  ((linear_recurrence_prop_lem_12 _ _ fun _ => rfl).comp (linear_recurrence_prop_lem_116.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (core_arithmetic_eq_lem_20352))))))))))))).of_eq fun _ => rfl

private theorem core_arithmetic_eq_lem_13348 : Primrec PolynomialRingsNs964.cover :=
  ((linear_recurrence_prop_lem_12 _ _ fun _ => rfl).comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp (linear_recurrence_prop_lem_122.comp
    (linear_recurrence_prop_lem_122.comp (core_arithmetic_eq_lem_20352))))))))))))).of_eq fun _ => rfl

private theorem core_arithmetic_eq_lem_16814 (n : ℕ) (s : PolynomialRingsNs964) :
    s.polynomialRingsDef_1224 n = fun i => !((n :: s.others).contains i) := by
  funext i
  by_cases hi : i = n <;> simp [PolynomialRingsNs964.polynomialRingsDef_1224, hi]

private theorem abs_eq_lem_266 (n : ℕ) (s : PolynomialRingsNs964) :
    (fun i => s.polynomialRingsDef_1224 n i || i == n) =
      fun i => !((s.others.filter fun a => decide (¬ a = n)).contains i) := by
  funext i
  rw [Bool.eq_iff_iff]
  by_cases hi : i = n
  · subst hi
    simp [PolynomialRingsNs964.polynomialRingsDef_1224]
  · simp [PolynomialRingsNs964.polynomialRingsDef_1224, hi]

private theorem computable_eq_lem_892 (h : IsComputableEqPred110) {α : Type*} [Primcodable α]
    {N : α → ℕ} {S : α → PolynomialRingsNs964} {F : α → PolynomialRingsNs810} (hN : Computable N)
    (hS : Computable S) (hF : Computable F) :
    Computable fun a => absDef_58 (N a + 1) ((S a).polynomialRingsDef_1224 (N a)) (F a) := by
  have hu := h.2.2.2.2.2.2.2.2.2.2.2.1
  refine (hu.comp ((Primrec.nat_add.to_comp.comp hN (Computable.const 1)).pair
    ((Primrec.list_cons.to_comp.comp hN
    (deg_eq_lem_114.to_comp.comp hS)).pair hF))).of_eq fun a => ?_
  simp only [core_arithmetic_eq_lem_16814]

private theorem computable_abs_eq_lem_6 (h : IsComputableEqPred110) {α : Type*} [Primcodable α]
    {N : α → ℕ} {S : α → PolynomialRingsNs964} {F : α → PolynomialRingsNs810} (hN : Computable N)
    (hS : Computable S) (hF : Computable F) :
    Computable fun a => absDef_58 (N a + 1) (fun i => (S a).polynomialRingsDef_1224 (N a) i || i == N a) (F a) := by
  have hu := h.2.2.2.2.2.2.2.2.2.2.2.1
  have h_eq_hyp_1016 : Computable fun a => (S a).others.filter fun b => decide (¬ b = N a) :=
    (PrimrecRel.listFilter Primrec.eq.not).to_comp.comp (deg_eq_lem_114.to_comp.comp hS) hN
  refine (hu.comp ((Primrec.nat_add.to_comp.comp hN (Computable.const 1)).pair
    (h_eq_hyp_1016.pair hF))).of_eq fun a => ?_
  simp only [abs_eq_lem_266]

private theorem core_arithmetic_eq_of_computable_lem_20 (h : IsComputableEqPred110) :
    Computable fun p : ℕ × PolynomialRingsNs964 => p.2.degDef_2 p.1 := by
  obtain ⟨matrix_linear_le_lem_250, -, hmul, deriv_coeff_nat_deg_le_lem_6, -, h_step_hyp_20834, -⟩ := h
  exact matrix_linear_le_lem_250.comp (hmul.comp (core_arithmetic_eq_lem_16858.to_comp.comp Computable.snd)
    (deriv_coeff_nat_deg_le_lem_6.comp (h_step_hyp_20834.comp Computable.fst) (deg_eq_lem_24.to_comp.comp Computable.snd)))
    (core_arithmetic_eq_lem_17388.to_comp.comp Computable.snd)

private theorem core_arithmetic_eq_of_computable_lem_50 (h : IsComputableEqPred110) :
    Computable fun p : ℕ × PolynomialRingsNs964 => p.2.equations p.1 := by
  have hG := core_arithmetic_eq_of_computable_lem_20 h
  obtain ⟨matrix_linear_le_lem_250, hneg, hmul, -, -, h_step_hyp_20834, -⟩ := h
  have hg : Computable₂ fun (p : ℕ × PolynomialRingsNs964) (x : ℕ × PolynomialRingsNs810) =>
      core_arithmetic_prop_lem_12 (mul p.2.denominator (polynomialRingsDef_42 x.1)) x.2 :=
    matrix_linear_le_lem_250.comp (hmul.comp (core_arithmetic_eq_lem_11220.to_comp.comp (Computable.snd.comp Computable.fst))
      (h_step_hyp_20834.comp (Computable.fst.comp Computable.snd)))
      (hneg.comp (Computable.snd.comp Computable.snd))
  exact Primrec.list_cons.to_comp.comp hG (computable_eq_lem_304
    (linear_recurrence_prop_lem_120.to_comp.comp (deg_eq_lem_114.to_comp.comp Computable.snd)
      (core_arithmetic_eq_lem_1224.to_comp.comp Computable.snd)) hg)

private theorem deg_abs_lt_of_computable_lem (h : IsComputableEqPred110) :
    Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 =>
      (x.2.1.mvpolyPolyDef_320.length == x.1 && decide x.2.1.others.Nodup &&
        x.2.1.others.all (· < x.1) && decide (0 < x.2.1.degree) &&
        x.2.1.val_fld_4702.length == x.2.1.others.length &&
        absDef_58 (x.1 + 1) (x.2.1.polynomialRingsDef_1224 x.1) x.2.1.leading &&
        absDef_58 (x.1 + 1) (fun i => x.2.1.polynomialRingsDef_1224 x.1 i || i == x.1) x.2.1.remainder &&
        x.2.1.remainder.all (fun t => t.1.getD x.1 0 < x.2.1.degree) &&
        absDef_58 (x.1 + 1) (x.2.1.polynomialRingsDef_1224 x.1) x.2.1.denominator &&
        x.2.1.val_fld_4702.all (absDef_58 (x.1 + 1) fun i => x.2.1.polynomialRingsDef_1224 x.1 i || i == x.1) &&
        absDef_58 (x.1 + 1) (x.2.1.polynomialRingsDef_1224 x.1) x.2.1.discriminant) := by
  have hn : Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 => x.2.1 :=
    Computable.fst.comp Computable.snd
  refine computable_eq_lem_456 (computable_eq_lem_456 (computable_eq_lem_456 (computable_eq_lem_456 (computable_eq_lem_456
    (computable_eq_lem_456 (computable_eq_lem_456 (computable_eq_lem_456 (computable_eq_lem_456 (computable_eq_lem_456 ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (core_arithmetic_eq_lem_382.to_comp.comp hs)) hn
  · exact computable_le_lem_24.comp (deg_eq_lem_114.to_comp.comp hs)
  · exact computable_eq_lem_554
      (p := fun (x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810) (i : ℕ) => decide (i < x.1))
      (deg_eq_lem_114.to_comp.comp hs)
      (Primrec.nat_lt.decide.to_comp.comp Computable.snd (hn.comp Computable.fst))
  · exact Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
      (deg_eq_lem_24.to_comp.comp hs)
  · exact Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (core_arithmetic_eq_lem_1224.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp (deg_eq_lem_114.to_comp.comp hs))
  · exact computable_eq_lem_892 h hn hs (core_arithmetic_eq_lem_16858.to_comp.comp hs)
  · exact computable_abs_eq_lem_6 h hn hs (core_arithmetic_eq_lem_17388.to_comp.comp hs)
  · exact computable_eq_lem_554 (p := fun (x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810)
        (t : List ℕ × ℤ) => decide (t.1.getD x.1 0 < x.2.1.degree))
      (core_arithmetic_eq_lem_17388.to_comp.comp hs)
      (Primrec.nat_lt.decide.to_comp.comp ((Primrec.list_getD 0).to_comp.comp
        (Computable.fst.comp Computable.snd) (hn.comp Computable.fst))
        (deg_eq_lem_24.to_comp.comp (hs.comp Computable.fst)))
  · exact computable_eq_lem_892 h hn hs (core_arithmetic_eq_lem_11220.to_comp.comp hs)
  · exact computable_eq_lem_554 (core_arithmetic_eq_lem_1224.to_comp.comp hs)
      (computable_abs_eq_lem_6 h (hn.comp Computable.fst) (hs.comp Computable.fst)
        Computable.snd)
  · exact computable_eq_lem_892 h hn hs (discr_eq_lem_18.to_comp.comp hs)

private theorem discr_eq_of_computable_lem (h : IsComputableEqPred110) :
    Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 =>
      (polynomialRingsDef_572 (x.1 + 1) (add (mul x.2.1.artin_galois_eq_lem_1140.1 (x.2.1.degDef_2 x.1))
          (mul x.2.1.artin_galois_eq_lem_1140.2 (mvpoly_poly_eq_of_computable_lem x.1 (x.2.1.degDef_2 x.1)))) x.2.1.discriminant &&
        polynomialRingsDef_572 (x.1 + 1) (mul x.2.1.leading x.2.1.artinGaloisDef_70.1) x.2.1.delta &&
        polynomialRingsDef_572 (x.1 + 1) (mul x.2.1.denominator x.2.1.artinGaloisDef_70.2.1) x.2.1.delta &&
        polynomialRingsDef_572 (x.1 + 1) (mul x.2.1.discriminant x.2.1.artinGaloisDef_70.2.2.1) x.2.1.delta &&
        polynomialRingsDef_572 (x.1 + 1) (mul (mul (mvpoly_poly_eq_of_computable_lem x.1 (x.2.1.degDef_2 x.1))
          (pow x.2.1.denominator x.2.1.others.length)) x.2.1.artinGaloisDef_70.2.2.2) x.2.1.delta) := by
  have hn : Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hG := (core_arithmetic_eq_of_computable_lem_20 h).comp (hn.pair hs)
  obtain ⟨matrix_linear_le_lem_250, -, hmul, deriv_coeff_nat_deg_le_lem_6, -, -, hpd, -, -, -, heq, -⟩ := h
  have hm := Primrec.nat_add.to_comp.comp hn (Computable.const 1)
  have h_eq_hyp_496 := discr_eq_lem_20.to_comp.comp hs
  have hq := core_arithmetic_eq_lem_9246.to_comp.comp hs
  have h_le_hyp_6002 := hpd.comp hn hG
  refine computable_eq_lem_456 (computable_eq_lem_456 (computable_eq_lem_456 (computable_eq_lem_456 ?_ ?_) ?_) ?_) ?_
  · exact (heq.comp (hm.pair ((matrix_linear_le_lem_250.comp
      (hmul.comp (Computable.fst.comp (core_arithmetic_eq_lem_7986.to_comp.comp hs)) hG)
      (hmul.comp (Computable.snd.comp (core_arithmetic_eq_lem_7986.to_comp.comp hs)) h_le_hyp_6002)).pair
      (discr_eq_lem_18.to_comp.comp hs)))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (core_arithmetic_eq_lem_16858.to_comp.comp hs)
      (Computable.fst.comp hq)).pair h_eq_hyp_496))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (core_arithmetic_eq_lem_11220.to_comp.comp hs)
      (Computable.fst.comp (Computable.snd.comp hq))).pair h_eq_hyp_496))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (discr_eq_lem_18.to_comp.comp hs)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hq)))).pair h_eq_hyp_496))).of_eq
      fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (hmul.comp h_le_hyp_6002
      (deriv_coeff_nat_deg_le_lem_6.comp (core_arithmetic_eq_lem_11220.to_comp.comp hs)
        (Primrec.list_length.to_comp.comp (deg_eq_lem_114.to_comp.comp hs))))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hq)))).pair h_eq_hyp_496))).of_eq
      fun _ => rfl

private theorem core_arithmetic_eq_of_computable_lem_96 (h : IsComputableEqPred110) :
    Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 =>
      (x.2.1.membership.length == x.2.2.1.length &&
        ((x.2.2.1.map (trunc x.1)).zip x.2.1.membership).all (fun y =>
          y.2.length == (x.2.1.equations x.1).length &&
            polynomialRingsDef_572 (x.1 + 1) (mul x.2.1.delta y.1) (polynomialRingsDef_58 (y.2.zip (x.2.1.equations x.1))))) := by
  have hn : Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hρ : Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have heqs := (core_arithmetic_eq_of_computable_lem_50 h).comp (hn.pair hs)
  obtain ⟨-, -, hmul, -, -, -, -, matrix_linear_mem_lem_1702, mvpoly_poly_submodule_exists_lem_6, -, heq, -⟩ := h
  have h_step_hyp_2966 : Computable₂ fun (x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810)
      (p : PolynomialRingsNs810) => trunc x.1 p := by
    have hT := matrix_linear_mem_lem_1702.comp (hn.comp Computable.fst) Computable.snd
    exact hT
  have mvpoly_poly_coeff_eq_lem_106 := computable_eq_lem_304 hρ h_step_hyp_2966
  have h_step_hyp_52066 : Computable₂ fun (x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810)
      (y : PolynomialRingsNs810 × List PolynomialRingsNs810) =>
      (y.2.length == (x.2.1.equations x.1).length &&
        polynomialRingsDef_572 (x.1 + 1) (mul x.2.1.delta y.1) (polynomialRingsDef_58 (y.2.zip (x.2.1.equations x.1)))) := by
    have hT := computable_eq_lem_456 (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))
        (Primrec.list_length.to_comp.comp (heqs.comp Computable.fst)))
      (heq.comp ((Primrec.nat_add.to_comp.comp (hn.comp Computable.fst) (Computable.const 1)).pair
        ((hmul.comp (discr_eq_lem_20.to_comp.comp (hs.comp Computable.fst))
          (Computable.fst.comp Computable.snd)).pair
        (mvpoly_poly_submodule_exists_lem_6.comp (linear_recurrence_prop_lem_120.to_comp.comp (Computable.snd.comp Computable.snd)
          (heqs.comp Computable.fst))))))
    exact hT
  refine computable_eq_lem_456 ?_ ?_
  · exact (Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (core_arithmetic_eq_lem_6096.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp hρ)).of_eq fun _ => rfl
  · exact (computable_eq_lem_554
      (linear_recurrence_prop_lem_120.to_comp.comp mvpoly_poly_coeff_eq_lem_106 (core_arithmetic_eq_lem_6096.to_comp.comp hs)) h_step_hyp_52066).of_eq
      fun _ => rfl

private theorem core_arithmetic_eq_of_computable_lem_78 (h : IsComputableEqPred110) :
    Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 =>
      (x.2.1.cover.length == (x.2.1.equations x.1).length &&
        ((x.2.1.equations x.1).zip x.2.1.cover).all (fun y =>
          y.2.1.length == x.2.2.1.length && y.2.2.length == x.2.2.2.length &&
            polynomialRingsDef_572 x.1 (mul (pow (polynomialRingsDef_478 x.1 x.2.1.mvpolyPolyDef_320 x.2.1.delta) x.2.1.val_fld_1352)
                    (pow (polynomialRingsDef_478 x.1 x.2.1.mvpolyPolyDef_320 y.1) x.2.1.val_fld_1352))
              (add (polynomialRingsDef_58 (y.2.1.zip x.2.2.1)) (polynomialRingsDef_58 (y.2.2.zip x.2.2.2))))) := by
  have hn : Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hρ : Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have he : Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have heqs := (core_arithmetic_eq_of_computable_lem_50 h).comp (hn.pair hs)
  obtain ⟨matrix_linear_le_lem_250, -, hmul, deriv_coeff_nat_deg_le_lem_6, -, -, -, -, mvpoly_poly_submodule_exists_lem_6, hsub, heq, -⟩ := h
  have hx : Computable fun q : (ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810) ×
      (PolynomialRingsNs810 × (List PolynomialRingsNs810 × List PolynomialRingsNs810)) => q.1 := Computable.fst
  have hy : Computable fun q : (ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810) ×
      (PolynomialRingsNs810 × (List PolynomialRingsNs810 × List PolynomialRingsNs810)) => q.2 := Computable.snd
  have h_step_hyp_21978 : ∀ {F : (ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810) ×
      (PolynomialRingsNs810 × (List PolynomialRingsNs810 × List PolynomialRingsNs810)) → PolynomialRingsNs810}, Computable F →
      Computable fun q => polynomialRingsDef_478 q.1.1 q.1.2.1.mvpolyPolyDef_320 (F q) := fun hF =>
    (hsub.comp ((hn.comp hx).pair ((core_arithmetic_eq_lem_382.to_comp.comp (hs.comp hx)).pair hF))).of_eq
      fun _ => rfl
  have hce := core_arithmetic_eq_lem_17042.to_comp.comp (hs.comp hx)
  have h_step_hyp_52066 : Computable₂ fun (x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810)
      (y : PolynomialRingsNs810 × (List PolynomialRingsNs810 × List PolynomialRingsNs810)) =>
      (y.2.1.length == x.2.2.1.length && y.2.2.length == x.2.2.2.length &&
        polynomialRingsDef_572 x.1 (mul (pow (polynomialRingsDef_478 x.1 x.2.1.mvpolyPolyDef_320 x.2.1.delta) x.2.1.val_fld_1352)
                (pow (polynomialRingsDef_478 x.1 x.2.1.mvpolyPolyDef_320 y.1) x.2.1.val_fld_1352))
          (add (polynomialRingsDef_58 (y.2.1.zip x.2.2.1)) (polynomialRingsDef_58 (y.2.2.zip x.2.2.2)))) := by
    have hT := computable_eq_lem_456 (computable_eq_lem_456
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.fst.comp (Computable.snd.comp hy)))
        (Primrec.list_length.to_comp.comp (hρ.comp hx)))
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp (Computable.snd.comp hy)))
        (Primrec.list_length.to_comp.comp (he.comp hx))))
      (heq.comp ((hn.comp hx).pair ((hmul.comp
          (deriv_coeff_nat_deg_le_lem_6.comp (h_step_hyp_21978 (discr_eq_lem_20.to_comp.comp (hs.comp hx))) hce)
          (deriv_coeff_nat_deg_le_lem_6.comp (h_step_hyp_21978 (Computable.fst.comp hy)) hce)).pair
        (matrix_linear_le_lem_250.comp
          (mvpoly_poly_submodule_exists_lem_6.comp (linear_recurrence_prop_lem_120.to_comp.comp (Computable.fst.comp (Computable.snd.comp hy))
            (hρ.comp hx)))
          (mvpoly_poly_submodule_exists_lem_6.comp (linear_recurrence_prop_lem_120.to_comp.comp (Computable.snd.comp (Computable.snd.comp hy))
            (he.comp hx)))))))
    exact hT
  refine computable_eq_lem_456 ?_ ?_
  · exact (Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (core_arithmetic_eq_lem_13348.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp heqs)).of_eq fun _ => rfl
  · exact (computable_eq_lem_554
      (linear_recurrence_prop_lem_120.to_comp.comp heqs (core_arithmetic_eq_lem_13348.to_comp.comp hs)) h_step_hyp_52066).of_eq
      fun _ => rfl

private theorem core_arithmetic_eq_of_computable_lem_44 (h : IsComputableEqPred110) :
    Computable fun x : ℕ × PolynomialRingsNs964 × List PolynomialRingsNs810 × List PolynomialRingsNs810 =>
      x.2.1.check x.1 x.2.2.1 x.2.2.2 := by
  have hA := deg_abs_lt_of_computable_lem h
  have hB := discr_eq_of_computable_lem h
  have hC := core_arithmetic_eq_of_computable_lem_96 h
  have hD := core_arithmetic_eq_of_computable_lem_78 h
  refine (computable_eq_lem_456 (computable_eq_lem_456 (computable_eq_lem_456 hA hB) hC) hD).of_eq fun x => ?_
  simp only [PolynomialRingsNs964.check, Bool.and_assoc]

private theorem core_arithmetic_eq_of_computable_lem_22 (h : IsComputableEqPred110) :
    Computable fun p : ℕ × PolynomialRingsNs964 => p.2.size p.1 := by
  have heqs := core_arithmetic_eq_of_computable_lem_50 h
  have hsize := h.2.2.2.2.2.2.2.2.2.2.2.2
  have hl := computable_eq_lem_386 (computable_eq_lem_304 (g := fun (_ : ℕ × PolynomialRingsNs964) (z : ℤ) =>
    z.natAbs) (core_arithmetic_eq_lem_382.to_comp.comp Computable.snd)
    (linear_recurrence_eq_lem_612.to_comp.comp Computable.snd))
  have hp := computable_eq_lem_386 (computable_eq_lem_304
    (g := fun (p : ℕ × PolynomialRingsNs964) (q : PolynomialRingsNs810) => PolynomialRingsNs810.size (p.1 + 1) q)
    (Primrec.list_cons.to_comp.comp (discr_eq_lem_20.to_comp.comp Computable.snd) heqs)
    (hsize.comp (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.const 1)) Computable.snd))
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 1)) hl) hp

theorem core_arithmetic_eq_lem_24740 : IsPolynomialRingsEqPred432 := by
  intro h
  have h_eq_hyp_7828 := core_arithmetic_eq_of_computable_lem_44 h
  have artin_galois_eq_lem_3870 := core_arithmetic_eq_of_computable_lem_22 h
  obtain ⟨matrix_linear_le_lem_250, -, -, -, hconst, -, -, -, mvpoly_poly_submodule_exists_lem_6, hsub, heq, -⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [polynomialRingsDef_890]
    have hn : Computable fun y : ℕ × List PolynomialRingsNs810 × polynomialRingsDef_492 => y.1 := Computable.fst
    have hρ : Computable fun y : ℕ × List PolynomialRingsNs810 × polynomialRingsDef_492 => y.2.1 :=
      Computable.fst.comp Computable.snd
    have hS : Computable fun y : ℕ × List PolynomialRingsNs810 × polynomialRingsDef_492 => y.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hA : Computable fun y : ℕ × List PolynomialRingsNs810 × polynomialRingsDef_492 => y.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have hB : Computable fun y : ℕ × List PolynomialRingsNs810 × polynomialRingsDef_492 => y.2.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
    have hz : Computable fun y : ℕ × List PolynomialRingsNs810 × polynomialRingsDef_492 => y.2.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
    have hg : Computable₂ fun (y : ℕ × List PolynomialRingsNs810 × polynomialRingsDef_492) (s : PolynomialRingsNs964) =>
        s.polynomialRingsDef_624 y.1 := by
      have hT := hsub.comp ((hn.comp Computable.fst).pair
        ((core_arithmetic_eq_lem_382.to_comp.comp Computable.snd).pair
          (discr_eq_lem_20.to_comp.comp Computable.snd)))
      exact hT
    have h_step_hyp_28732 := computable_eq_lem_304 hS hg
    have h_step_hyp_52066 : Computable₂ fun (y : ℕ × List PolynomialRingsNs810 × polynomialRingsDef_492) (t : ℕ) =>
        (y.2.2.1.getD t default).check y.1 y.2.1
          ((y.2.2.1.map (PolynomialRingsNs964.polynomialRingsDef_624 y.1)).take t) := by
      have hT := h_eq_hyp_7828.comp ((hn.comp Computable.fst).pair
        (((Primrec.list_getD default).to_comp.comp (hS.comp Computable.fst) Computable.snd).pair
          ((hρ.comp Computable.fst).pair
            (Primrec.list_take.to_comp.comp Computable.snd (h_step_hyp_28732.comp Computable.fst)))))
      exact hT
    refine computable_eq_lem_456 (computable_eq_lem_456 (computable_eq_lem_456 (computable_eq_lem_456 ?_ ?_) ?_) ?_) ?_
    · exact (Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp hz (Computable.const 0))).of_eq
        fun _ => rfl
    · exact (Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hA)
        (Primrec.list_length.to_comp.comp hρ)).of_eq fun _ => rfl
    · exact (Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hB)
        (Primrec.list_length.to_comp.comp hS)).of_eq fun _ => rfl
    · exact (heq.comp (hn.pair ((matrix_linear_le_lem_250.comp (mvpoly_poly_submodule_exists_lem_6.comp (linear_recurrence_prop_lem_120.to_comp.comp hA hρ))
        (mvpoly_poly_submodule_exists_lem_6.comp (linear_recurrence_prop_lem_120.to_comp.comp hB h_step_hyp_28732))).pair (hconst.comp hz)))).of_eq
        fun _ => rfl
    · exact (computable_eq_lem_554 (Primrec.list_range.to_comp.comp
        (Primrec.list_length.to_comp.comp hS)) h_step_hyp_52066).of_eq fun _ => rfl
  · have hS : Computable fun y : ℕ × polynomialRingsDef_492 => y.2.1 := Computable.fst.comp Computable.snd
    have hg : Computable₂ fun (y : ℕ × polynomialRingsDef_492) (s : PolynomialRingsNs964) => s.size y.1 := by
      have hp : Computable fun p : (ℕ × polynomialRingsDef_492) × PolynomialRingsNs964 => (p.1.1, p.2) :=
        (Computable.fst.comp Computable.fst).pair Computable.snd
      have hT := artin_galois_eq_lem_3870.comp hp
      exact hT
    have hsum := computable_eq_lem_386 (computable_eq_lem_304 hS hg)
    exact (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hsum Computable.fst)
      (Computable.const 1)).of_eq fun y => rfl

end Arithmetic2.AbelianHeights
