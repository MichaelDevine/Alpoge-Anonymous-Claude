import Proofs.CoreArithmetic.WittSubspaceNs696PolynomialRings700
import Proofs.CoreArithmetic.Arithmetic2CalculusMvpolyPolyDerivPart2
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696
open Arithmetic2 Arithmetic2.Roth.Subspace2
section Calculus
variable {α : Type} [Primcodable α]

theorem computable_eq_lem_16 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computable_eq_lem_46 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

theorem witt_subspace_eq_lem_2106 (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

theorem computable_eq_lem_1294 {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial :=
  (Computable.nat_rec (σ := ℕ) (h := fun _ p => (p.1 + 1) * p.2) hf (Computable.const 1)
    (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (Computable.fst.comp Computable.snd) (computable_eq_lem_58 1))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a => (witt_subspace_eq_lem_2106 (f a)).symm

theorem sum_mem_lem_1504 (F : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, F k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + F y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem sum_mem_lem_1866 {m : α → ℕ} {F : α → ℕ → ℕ} (hm : Computable m) (hF : Computable₂ F) :
    Computable fun a => ∑ k ∈ Finset.range (m a), F a k :=
  (Computable.nat_rec (σ := ℕ) (h := fun a p => p.2 + F a p.1) hm (Computable.const 0)
    (mvpoly_poly_deriv_exists_lem_52 (Computable.snd.comp Computable.snd)
      (hF.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq
    fun a => (sum_mem_lem_1504 (F a) (m a)).symm

theorem computable_eq_lem_714 {C : ℕ → ℕ → ℕ → ℕ} (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2)
    {a b c : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c) :
    Computable fun x => C (a x) (b x) (c x) :=
  hC.comp (ha.pair (hb.pair hc))

theorem computable_eq_lem_198 {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2)
    {a b c e : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) : Computable fun x => C (a x) (b x) (c x) (e x) :=
  hC.comp (ha.pair (hb.pair (hc.pair he)))

theorem computable_eq_lem_986 {C : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    {a b c e f : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) (hf : Computable f) : Computable fun x => C (a x) (b x) (c x) (e x) (f x) :=
  hC.comp (ha.pair (hb.pair (hc.pair (he.pair hf))))

end Calculus

variable {IsArtinGaloisEqPred2136 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ h_step_hyp_4840 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {h_step_hyp_44312 h_step_hyp_45746 : ℕ → ℕ}

theorem computable_eq_lem_206 {α : Type} [Primcodable α]
    (h_le_hyp_2816 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsArtinGaloisEqPred2136 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_hyp_88 : Computable fun p : ℕ × ℕ × ℕ => h_step_hyp_4840 p.1 p.2.1 p.2.2)
    {n R d s u : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (hs : Computable s) (hu : Computable u) :
    Computable fun a => kappa37 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 (n a) (R a) (d a) (s a) (u a) := by
  have hsum : Computable fun a => ∑ k ∈ Finset.range (n a),
      IsArtinGaloisEqPred2136 ((n a).choose k) (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a) := by
    have hF : Computable fun p : α × ℕ =>
        IsArtinGaloisEqPred2136 ((n p.1).factorial / (p.2.factorial * (n p.1 - p.2).factorial)) (R p.1 ^ n p.1) (d p.1)
          (2 * (n p.1 + R p.1 + 1) * (s p.1 + 1) - 1) (u p.1) :=
      computable_eq_lem_986 h_le_hyp_2816
        (computable_eq_lem_46 (computable_eq_lem_1294 (hn.comp Computable.fst))
          (matrix_det_eq_zero_lem_2 (computable_eq_lem_1294 Computable.snd)
            (computable_eq_lem_1294 (computable_eq_lem_16 (hn.comp Computable.fst) Computable.snd))))
        (computable_eq_lem (hR.comp Computable.fst) (hn.comp Computable.fst)) (hd.comp Computable.fst)
        (computable_eq_lem_16 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (hn.comp Computable.fst) (hR.comp
            Computable.fst))
          (computable_eq_lem_58 1))) (mvpoly_poly_deriv_exists_lem_52 (hs.comp Computable.fst) (computable_eq_lem_58 1))) (computable_eq_lem_58 1))
        (hu.comp Computable.fst)
    refine (sum_mem_lem_1866 (F := fun a k => IsArtinGaloisEqPred2136 ((n a).factorial / (k.factorial * (n a - k).factorial))
      (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a)) hn hF).of_eq fun a => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt (Finset.mem_range.1 hk))]
  unfold kappa37
  exact matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_714 h₃ hn hR hd) (computable_eq_lem_714 h_computable_hyp_88 hn hR hd))
    (computable_eq_lem_58 1)) (computable_eq_lem (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hn hR) (computable_eq_lem_58 2)) (computable_eq_lem_58 2))) (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 1)))
    (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_1294 hn) (computable_eq_lem_58 1))) (mvpoly_poly_deriv_exists_lem_52 hs (computable_eq_lem_58 1))) (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_58 1) hsum)

theorem combinatorics_graph_prop_of_computable_lem_4 {α : Type} [Primcodable α]
    (h_le_hyp_2816 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsArtinGaloisEqPred2136 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_hyp_88 : Computable fun p : ℕ × ℕ × ℕ => h_step_hyp_4840 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_computable_hyp_14 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_hyp_38 : Computable h_step_hyp_44312)
    {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (ht : Computable t) :
    Computable fun a => polynomialRingsDef_700 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312 (n a) (R a) (d a) (t a) := by
  unfold polynomialRingsDef_700 kappa38
  have hG := computable_eq_lem_206 h_le_hyp_2816 h₃ h_computable_hyp_88 hn hR hd
    (computable_eq_lem_16 (matrix_det_eq_zero_lem_2 (computable_eq_lem hn (computable_eq_lem_58 2)) (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 1))) (computable_eq_lem_58 1))
    (computable_eq_lem_16 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (computable_eq_lem hR hn)) (computable_eq_lem hn (computable_eq_lem_58 2)))
      (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hn hR) (computable_eq_lem_58 1))) (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 1))) (computable_eq_lem_58 1))
  exact mvpoly_poly_deriv_exists_lem_52
    (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 8) (computable_eq_lem hn (computable_eq_lem_58 2))) (mvpoly_poly_deriv_exists_lem_52 ht (computable_eq_lem_58 1)))
      (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_714 h₃ hn hR hd) (computable_eq_lem_714 h₇ hn hR hd))
        (h_computable_hyp_38.comp hd)) (computable_eq_lem_58 1)) (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_714 h_computable_hyp_14 hn hR hd) (computable_eq_lem_58 1)))
        (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 hn hR) (computable_eq_lem_58 1))) (mvpoly_poly_deriv_exists_lem_52 hd (computable_eq_lem_58 1))) (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem hR hn) (computable_eq_lem_58 1))))
      (mvpoly_poly_deriv_exists_lem_52 hG (computable_eq_lem_58 1)))
    (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem (computable_eq_lem_58 4) hn) hn) (mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (computable_eq_lem_58 2) (computable_eq_lem_714 h_computable_hyp_14 hn hR hd)) hn)
        (computable_eq_lem_58 1)))

theorem combinatorics_graph_prop_of_computable_lem_2 {α : Type} [Primcodable α]
    (h_le_hyp_2816 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsArtinGaloisEqPred2136 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_hyp_88 : Computable fun p : ℕ × ℕ × ℕ => h_step_hyp_4840 p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_computable_hyp_14 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_hyp_38 : Computable h_step_hyp_44312)
    (h_computable_hyp_82 : Computable h_step_hyp_45746) {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R)
    (hd : Computable d) (ht : Computable t) :
    Computable fun a => coreArithmeticDef_312 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312 h_step_hyp_45746 (n a) (R a) (d a) (t a) := by
  unfold coreArithmeticDef_312 sumDef_204
  have hsum : Computable fun a => ∑ e ∈ Finset.range ((d a).factorial + 1),
      polynomialRingsDef_700 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312 (n a) (R a * e) e (t a) := by
    have hF : Computable fun p : α × ℕ => polynomialRingsDef_700 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312 (n p.1) (R p.1 * p.2) p.2 (t p.1) :=
      combinatorics_graph_prop_of_computable_lem_4 h_le_hyp_2816 h₃ h_computable_hyp_88 h₇ h_computable_hyp_14 h_computable_hyp_38 (hn.comp Computable.fst)
        (matrix_det_eq_zero_lem_2 (hR.comp Computable.fst) Computable.snd) Computable.snd (ht.comp Computable.fst)
    exact sum_mem_lem_1866 (F := fun a e => polynomialRingsDef_700 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312 (n a) (R a * e) e (t a))
      (mvpoly_poly_deriv_exists_lem_52 (computable_eq_lem_1294 hd) (computable_eq_lem_58 1)) hF
  exact mvpoly_poly_deriv_exists_lem_52 (mvpoly_poly_deriv_exists_lem_52 (matrix_det_eq_zero_lem_2 (matrix_det_eq_zero_lem_2 (computable_eq_lem_1294 hd) (mvpoly_poly_deriv_exists_lem_52 (h_computable_hyp_82.comp hd) (computable_eq_lem_58 1))) hsum)
    (computable_eq_lem_1294 hd)) (computable_eq_lem_58 1)

theorem combinatorics_graph_prop_of_computable_lem_10
    (h_computable_hyp_4 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsArtinGaloisEqPred2136 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_hyp_34 : Computable fun p : ℕ × ℕ × ℕ => h_step_hyp_4840 p.1 p.2.1 p.2.2)
    (h_le_hyp_1694 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_computable_hyp_12 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_hyp_48 : Computable h_step_hyp_44312)
    (hH : IsInfPlaceFinPlaceFinrankNeZeroPred6 IsArtinGaloisEqPred2136) (h_le_hyp_930 : IsWittSubspaceEqPred276) (h_step_hyp_52572 : IsWittSubspaceEqPred614) (h₁ :
        IsInfPlaceFinPlaceExistsPred) (h₃ : IsInfPlaceFinPlaceFinrankLePred14 C₃)
    (h₄ : IsInfPlaceFinPlaceFinrankLePred6 h_step_hyp_4840) (hCB : MatrixStruct78) (h_step_hyp_44440 : MatrixDetProdStruct10) (h_step_hyp_40914 :
        MatrixDetProdStruct6)
    (h_log_height_hyp_58 : LinIndepCardStruct2) (h₇ : IsInfPlaceFinPlaceFinrankLePred C₇) (h_step_hyp_3308 : IsSubmoduleLePred6) (hN :
        IsSubmoduleExistsPred44) (hS : IsFinrankLogExistsPred2 Cₛ)
    (hP : IsInfPlaceFinPlaceDiscrExistsPred4 h_step_hyp_44312) : IsComputableExistsPred50 :=
  ⟨fun p => polynomialRingsDef_700 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312 p.1 p.2.1 p.2.2.1 p.2.2.2,
    combinatorics_graph_prop_of_computable_lem_4 h_computable_hyp_4 c₃ h_computable_hyp_34 h_le_hyp_1694 h_computable_hyp_12 h_computable_hyp_48 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    core_arithmetic_prop_lem_2054 hH h_le_hyp_930 h_step_hyp_52572 h₁ h₃ h₄ hCB h_step_hyp_44440 h_step_hyp_40914 h_log_height_hyp_58 h₇ h_step_hyp_3308 hN hS hP⟩

theorem combinatorics_graph_prop_of_computable_lem_12
    (h_computable_hyp_4 : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => IsArtinGaloisEqPred2136 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h_computable_hyp_34 : Computable fun p : ℕ × ℕ × ℕ => h_step_hyp_4840 p.1 p.2.1 p.2.2)
    (h_le_hyp_1694 : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (h_computable_hyp_12 : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (h_computable_hyp_48 : Computable h_step_hyp_44312)
    (h_computable_hyp_18 : Computable h_step_hyp_45746)
    (hH : IsInfPlaceFinPlaceFinrankNeZeroPred6 IsArtinGaloisEqPred2136) (h_le_hyp_930 : IsWittSubspaceEqPred276) (h_step_hyp_52572 : IsWittSubspaceEqPred614) (h₁ :
        IsInfPlaceFinPlaceExistsPred) (h₃ : IsInfPlaceFinPlaceFinrankLePred14 C₃)
    (h₄ : IsInfPlaceFinPlaceFinrankLePred6 h_step_hyp_4840) (hCB : MatrixStruct78) (h_step_hyp_44440 : MatrixDetProdStruct10) (h_step_hyp_40914 :
        MatrixDetProdStruct6)
    (h_log_height_hyp_58 : LinIndepCardStruct2) (h₇ : IsInfPlaceFinPlaceFinrankLePred C₇) (h_step_hyp_3308 : IsSubmoduleLePred6) (hN :
        IsSubmoduleExistsPred44) (hS : IsFinrankLogExistsPred2 Cₛ)
    (hP : IsInfPlaceFinPlaceDiscrExistsPred4 h_step_hyp_44312) (hQ : IsWittSubspaceEqPred1364) (hG : IsGaloisDiscrFinrankExistsPred2 h_step_hyp_45746) (hB :
        WittSubspaceStruct24)
    (hGH : WittSubspaceStruct334) (hT : FinrankLogStruct2) : IsComputableExistsPred176 :=
  ⟨fun p => coreArithmeticDef_312 IsArtinGaloisEqPred2136 C₃ h_step_hyp_4840 C₇ Cₛ h_step_hyp_44312 h_step_hyp_45746 p.1 p.2.1 p.2.2.1 p.2.2.2,
    combinatorics_graph_prop_of_computable_lem_2 h_computable_hyp_4 c₃ h_computable_hyp_34 h_le_hyp_1694 h_computable_hyp_12 h_computable_hyp_48 h_computable_hyp_18 Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    core_arithmetic_prop_lem_3820 hH h_le_hyp_930 h_step_hyp_52572 h₁ h₃ h₄ hCB h_step_hyp_44440 h_step_hyp_40914 h_log_height_hyp_58 h₇ h_step_hyp_3308 hN hS hP hQ hG hB hGH hT⟩

end ExplicitBounds.WittSubspaceNs696
