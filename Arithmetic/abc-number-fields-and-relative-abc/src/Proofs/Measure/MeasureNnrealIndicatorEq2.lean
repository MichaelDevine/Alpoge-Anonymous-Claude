import Proofs.NumberField.NumberFieldDistLog3

open MeasureTheory
open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs937

theorem eq_of_nnreal_lem_485 (A : AuxStruct6) (T : A.M.Sub Unit) (x : ℝ≥0) :
    A.D (x • aux_sym_6440.aux_sym_294 T) = -(x * A.aux_sym_377 T) := by
  have h := A.aux_sym_2338 x 0 (aux_sym_6440.aux_sym_294 T)
  rw [aux_sym_6440.aux_eq_lem_6083, A.aux_eq_lem_1792] at h
  rw [h, mul_neg]

theorem aux_eq_lem_4639 (A : AuxStruct6) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (h0 : (A.aux_sym_68 q).aux_sym_10069 n = 0) :
    (A.aux_sym_68 q).b (aux_sym_6440.aux_sym_294 T) n = A.B.aux_sym_7820 q T n := by
  rw [(A.aux_sym_68 q).integral_eq_lem_105 _ (AuxNs6445.aux_lem_22064 T) n h0]
  have htop : (A.aux_sym_68 q).T.aux_sym_6907 ((A.aux_sym_68 q).aux_sym_2528 ⊤) n.pt.1 = 0 := by
    have h := (A.aux_sym_68 q).T.card_eq_lem_13 (ι := Unit) n.pt.2
    rw [AuxStruct26.Sub.aux_eq_lem_16223] at h
    rw [(A.aux_sym_68 q).aux_eq_lem_9487, h, show (A.aux_sym_68 q).T.toAuxStruct262.aux_sym_10069 n.pt.1 = 0 from h0, mul_zero]
  have hbot : (A.aux_sym_68 q).T.aux_sym_6907 ((A.aux_sym_68 q).aux_sym_2528 ⊥) n.pt.1 = 0 := by
    rw [(A.aux_sym_68 q).aux_eq_lem_7196]
    exact (A.aux_sym_68 q).T.aux_eq_zero_lem_1671 n.pt.2
  have e : (fun β => (A.aux_sym_68 q).T.aux_sym_6907 ((A.aux_sym_68 q).aux_sym_2528 ((aux_sym_6440.aux_sym_294 T).step β)) n.pt.1) =
      (Set.Ioc 0 1).indicator fun _ => (A.aux_sym_68 q).T.aux_sym_6907 ((A.aux_sym_68 q).aux_sym_2528 T) n.pt.1 := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [aux_sym_6440.aux_eq_lem_13615 T h₀, htop, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [aux_sym_6440.aux_eq_lem_7326 T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [aux_sym_6440.aux_eq_lem_12890 T h₁, hbot, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [e, integral_indicator_const _ measurableSet_Ioc]
  simp [AuxNs4244.aux_sym_7820, A.B.fld_2772]

end AuxNs937

theorem aux_lem_25184 : AuxNs937 := by
  intro A q n T x h0
  have hb := (A.aux_sym_68 q).aux_sym_1544 x 0 (aux_sym_6440.aux_sym_294 T) n
  rw [aux_sym_6440.aux_eq_lem_6083] at hb
  rw [AuxStruct6.logDef_120, AuxStruct6.AuxNs3026, AuxNs937.eq_of_nnreal_lem_485, hb, AuxNs937.aux_eq_lem_4639 A q n T h0]
  ring

end aux_sym_5167.aux_sym_10058.AuxNs263
