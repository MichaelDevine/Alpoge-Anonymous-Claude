import Proofs.CoreArithmetic.CoreArithmeticNs3350CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3350CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs3350MatrixLinearExists

set_option autoImplicit false
namespace PolynomialRingsNs1080.CoreArithmeticNs3350
open PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.MatrixLinearNs1998.InjTypeclass

theorem core_arithmetic_eq_of_abs_lem_64 (b : ℕ) : ∀ l : List ℤ, (∀ x ∈ l, cd x < b) → Encodable.encode l ≤ CoreArithmeticNs3350.top b l.length
  | [], _ => le_rfl
  | x :: l, h => by
    rw [Encodable.encode_list_cons, List.length_cons, CoreArithmeticNs3350.top, Function.iterate_succ_apply']
    exact Nat.succ_le_succ (abs_le_lem_1560 (h x List.mem_cons_self) (core_arithmetic_eq_of_abs_lem_64 b l fun y m => h y (List.mem_cons_of_mem _ m))).le
theorem combinatorics_graph_le_lem_722 {Γ : CoreArithmeticNs2664} {N : Γ.α → ℕ} (hN : PolynomialRingsNs1072 Γ N) (P : Γ.α → ℕ → Prop) (h : PolynomialRingsNs1076 (Γ.primeDef_258 fun _ => ℕ) fun z => P z.1 z.2) : PolynomialRingsNs1076 Γ fun a => ∃ n ≤ N a, P a n := by
  obtain ⟨g, hg, e⟩ := hN
  obtain ⟨R, r, q⟩ := h
  refine ⟨_, Γ.L.not _ (Γ.L.core_arithmetic_lt_lem_330 _ _ (Γ.L.not _ r) (Primrec.succ.comp hg)), fun a => ⟨fun ⟨n, l, p⟩ H => H n (Nat.lt_succ_of_le (l.trans_eq (e a))) ((q ⟨a, n⟩).1 p),
    fun H => not_not.1 fun c => H fun n l p => c ⟨n, (Nat.le_of_lt_succ l).trans_eq (e a).symm, (q ⟨a, n⟩).2 p⟩⟩⟩

theorem core_arithmetic_eq_lem_244 : PolynomialRingsNs1080.MatrixLinearNs1998.IsPolynomialRingsExistsPred34 := by
  intro Γ ι _ _ T N hN
  refine ⟨combinatorics_graph_le_lem_722 hN, fun P h => ?_⟩
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨g, hg, e⟩ := hN
  have u1 : ∀ x y : ℕ, (x.pair y).unpair.1 = x := fun x y => congrArg Prod.fst (Nat.unpair_pair x y)
  have core_arithmetic_eq_lem_20322 : ∀ x y : ℕ, (x.pair y).unpair.2 = y := fun x y => congrArg Prod.snd (Nat.unpair_pair x y)
  have h_step_hyp_8054 : ∀ x y z : ℕ, x = ((x.pair y).pair z).unpair.1.unpair.1 := fun x y z => by rw [u1, u1]
  have h_step_hyp_52986 : ∀ x y z : ℕ, y = ((x.pair y).pair z).unpair.1.unpair.2 := fun x y z => by rw [u1, core_arithmetic_eq_lem_20322]
  have T' : SchemesCurvesNs588 (Γ.primeDef_258 fun _ => ℕ) fun z => ι z.1 := ⟨fun k => b k.unpair.1, fun k => m k.unpair.1, hb.comp core_arithmetic_eq_lem_16976, hm.comp (core_arithmetic_eq_lem_16976.comp Primrec.fst) Primrec.snd, fun z => by
    have := H z.1
    rw [← u1 (Γ.enc z.1) z.2] at this
    exact this⟩
  have n1 : PolynomialRingsNs280 ((Γ.primeDef_258 fun _ => ℕ).primeDef_258 fun z => ι z.1) fun w => mvpoly_poly_tot_deg_le_lem_236 w.1.2 w.2 := ⟨_, core_arithmetic_eq_lem_5328 (core_arithmetic_eq_lem_2014.comp core_arithmetic_eq_lem_16976) core_arithmetic_eq_lem_2014, fun w =>
    congrArg₂ (fun x y => Encodable.encode ((Denumerable.ofNat (List ℤ) x).getD y 0)) (h_step_hyp_52986 _ _ _) (core_arithmetic_eq_lem_20322 _ _).symm⟩
  have polynomial_rings_not_lem_24 : PolynomialRingsNs1072 ((Γ.primeDef_258 fun _ => ℕ).primeDef_258 fun z => ι z.1) fun w => N w.1.1 := ⟨_, hg.comp (core_arithmetic_eq_lem_16976.comp core_arithmetic_eq_lem_16976), fun w => (e _).trans (congrArg g (h_step_hyp_8054 _ _ _))⟩
  have convexMeasureDef_106 := core_arithmetic_eq_lem_10052 (core_arithmetic_eq_lem_25322 n1) polynomial_rings_not_lem_24 (· ≤ ·) Primrec.nat_le
  obtain ⟨q, hq, s⟩ := core_arithmetic_eq_lem_3704 T' (fun z i => (mvpoly_poly_tot_deg_le_lem_236 z.2 i).natAbs ≤ N z.1) convexMeasureDef_106
  refine core_arithmetic_eq_lem_12426 (combinatorics_graph_le_lem_722 (N := fun a => CoreArithmeticNs3350.top (2 * g (Γ.enc a) + 1) (b (Γ.enc a))) ⟨_, core_arithmetic_le_lem_4570.comp (core_arithmetic_eq_lem_22458 hg) hb, fun _ => rfl⟩
    (fun a A => (∀ i : ι a, (mvpoly_poly_tot_deg_le_lem_236 A i).natAbs ≤ N a) ∧ P a (mvpoly_poly_tot_deg_le_lem_236 A)) (core_arithmetic_eq_lem_15652 ⟨_, Γ.L.nat q hq, s⟩ h)) fun a => ⟨fun ⟨c, l, p⟩ => ?_, fun ⟨A, _, p⟩ => ⟨_, p⟩⟩
  have d : mvpoly_poly_tot_deg_le_lem_236 (Encodable.encode ((List.range (b (Γ.enc a))).map (Function.extend cd c 0))) = c := funext fun i => by
    have z : ∀ l : List ℤ, Denumerable.ofNat (List ℤ) (Encodable.encode l) = l := fun l => Denumerable.ofNat_encode l
    rw [mvpoly_poly_tot_deg_le_lem_236, z, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ((H a).1 i), Option.map_some, Option.getD_some, inj.extend_apply]
  refine ⟨_, (core_arithmetic_eq_of_abs_lem_64 (2 * g (Γ.enc a) + 1) ((List.range (b (Γ.enc a))).map (Function.extend cd c 0)) fun x hx => ?_).trans_eq
    (congrArg _ ((List.length_map _).trans List.length_range)), (congrArg (fun c : ι a → ℤ => (∀ i, (c i).natAbs ≤ N a) ∧ P a c) d).mpr ⟨l, p⟩⟩
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
  have : (Function.extend cd c 0 n).natAbs ≤ g (Γ.enc a) := by
    by_cases z : ∃ i : ι a, cd i = n
    · obtain ⟨i, rfl⟩ := z
      rw [inj.extend_apply]
      exact (l i).trans_eq (e a)
    · rw [Function.extend_apply' _ _ _ z]
      exact Nat.zero_le _
  rw [abs_sum_mem_lem_22] at this
  omega
end PolynomialRingsNs1080.CoreArithmeticNs3350
