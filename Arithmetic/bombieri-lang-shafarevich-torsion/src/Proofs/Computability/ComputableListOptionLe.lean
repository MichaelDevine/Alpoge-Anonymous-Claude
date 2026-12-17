import Proofs.Computability.ComputableFinsetSumEq
import Proofs.Complex.ComplexComputableEq
import Proofs.Computability.ComputableListOption

set_option autoImplicit false
namespace aux_sym_4970.AuxNs5714
open aux_sym_4970.AuxStruct245 aux_sym_4970.AuxStruct245.aux_decl_845

theorem computable_list_le_lem (b : ℕ) : ∀ l : List ℤ, (∀ x ∈ l, cd x < b) → Encodable.encode l ≤ AuxNs5714.top b l.length
  | [], _ => le_rfl
  | x :: l, h => by
    rw [Encodable.encode_list_cons, List.length_cons, AuxNs5714.top, Function.iterate_succ_apply']
    exact Nat.succ_le_succ (aux_lt_lem_864 (h x List.mem_cons_self) (computable_list_le_lem b l fun y m => h y (List.mem_cons_of_mem _ m))).le
theorem aux_lem_7908 {Γ : AuxStruct232} {N : Γ.α → ℕ} (hN : aux_sym_4937 Γ N) (P : Γ.α → ℕ → Prop) (h : aux_sym_4950 (Γ.aux_sym_9982 fun _ => ℕ) fun z => P z.1 z.2) : aux_sym_4950 Γ fun a => ∃ n ≤ N a, P a n := by
  obtain ⟨g, hg, e⟩ := hN
  obtain ⟨R, r, q⟩ := h
  refine ⟨_, Γ.L.not _ (Γ.L.aux_sym_4440 _ _ (Γ.L.not _ r) (Primrec.succ.comp hg)), fun a => ⟨fun ⟨n, l, p⟩ H => H n (Nat.lt_succ_of_le (l.trans_eq (e a))) ((q ⟨a, n⟩).1 p),
    fun H => not_not.1 fun c => H fun n l p => c ⟨n, (Nat.le_of_lt_succ l).trans_eq (e a).symm, (q ⟨a, n⟩).2 p⟩⟩⟩

theorem aux_decl_379 : aux_sym_4970.AuxStruct245.auxDef_691 := by
  intro Γ ι _ _ T N hN
  refine ⟨aux_lem_7908 hN, fun P h => ?_⟩
  obtain ⟨b, m, hb, hm, H⟩ := T
  obtain ⟨g, hg, e⟩ := hN
  have u1 : ∀ x y : ℕ, (x.pair y).unpair.1 = x := fun x y => congrArg Prod.fst (Nat.unpair_pair x y)
  have aux_sym_8753 : ∀ x y : ℕ, (x.pair y).unpair.2 = y := fun x y => congrArg Prod.snd (Nat.unpair_pair x y)
  have h_step_7077 : ∀ x y z : ℕ, x = ((x.pair y).pair z).unpair.1.unpair.1 := fun x y z => by rw [u1, u1]
  have h_step_46914 : ∀ x y z : ℕ, y = ((x.pair y).pair z).unpair.1.unpair.2 := fun x y z => by rw [u1, aux_sym_8753]
  have T' : aux_sym_6522 (Γ.aux_sym_9982 fun _ => ℕ) fun z => ι z.1 := ⟨fun k => b k.unpair.1, fun k => m k.unpair.1, hb.comp computable_lem_563, hm.comp (computable_lem_563.comp Primrec.fst) Primrec.snd, fun z => by
    have := H z.1
    rw [← u1 (Γ.enc z.1) z.2] at this
    exact this⟩
  have n1 : AuxStruct54 ((Γ.aux_sym_9982 fun _ => ℕ).aux_sym_9982 fun z => ι z.1) fun w => aux_sym_9322 w.1.2 w.2 := ⟨_, computable_list_lem_6 (computable_lem_68.comp computable_lem_563) computable_lem_68, fun w =>
    congrArg₂ (fun x y => Encodable.encode ((Denumerable.ofNat (List ℤ) x).getD y 0)) (h_step_46914 _ _ _) (aux_sym_8753 _ _).symm⟩
  have aux_sym_6544 : aux_sym_4937 ((Γ.aux_sym_9982 fun _ => ℕ).aux_sym_9982 fun z => ι z.1) fun w => N w.1.1 := ⟨_, hg.comp (computable_lem_563.comp computable_lem_563), fun w => (e _).trans (congrArg g (h_step_7077 _ _ _))⟩
  have aux_sym_1186 := aux_lem_13003 (aux_lem_32816 n1) aux_sym_6544 (· ≤ ·) Primrec.nat_le
  obtain ⟨q, hq, s⟩ := aux_lem_4826 T' (fun z i => (aux_sym_9322 z.2 i).natAbs ≤ N z.1) aux_sym_1186
  refine aux_lem_16132 (aux_lem_7908 (N := fun a => AuxNs5714.top (2 * g (Γ.enc a) + 1) (b (Γ.enc a))) ⟨_, computable_lem_568.comp (computable_lem_773 hg) hb, fun _ => rfl⟩
    (fun a A => (∀ i : ι a, (aux_sym_9322 A i).natAbs ≤ N a) ∧ P a (aux_sym_9322 A)) (aux_lem_20236 ⟨_, Γ.L.nat q hq, s⟩ h)) fun a => ⟨fun ⟨c, l, p⟩ => ?_, fun ⟨A, _, p⟩ => ⟨_, p⟩⟩
  have d : aux_sym_9322 (Encodable.encode ((List.range (b (Γ.enc a))).map (Function.extend cd c 0))) = c := funext fun i => by
    have z : ∀ l : List ℤ, Denumerable.ofNat (List ℤ) (Encodable.encode l) = l := fun l => Denumerable.ofNat_encode l
    rw [aux_sym_9322, z, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range ((H a).1 i), Option.map_some, Option.getD_some, inj.extend_apply]
  refine ⟨_, (computable_list_le_lem (2 * g (Γ.enc a) + 1) ((List.range (b (Γ.enc a))).map (Function.extend cd c 0)) fun x hx => ?_).trans_eq
    (congrArg _ ((List.length_map _).trans List.length_range)), (congrArg (fun c : ι a → ℤ => (∀ i, (c i).natAbs ≤ N a) ∧ P a c) d).mpr ⟨l, p⟩⟩
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 hx
  have : (Function.extend cd c 0 n).natAbs ≤ g (Γ.enc a) := by
    by_cases z : ∃ i : ι a, cd i = n
    · obtain ⟨i, rfl⟩ := z
      rw [inj.extend_apply]
      exact (l i).trans_eq (e a)
    · rw [Function.extend_apply' _ _ _ z]
      exact Nat.zero_le _
  rw [aux_lem_17837] at this
  omega
end aux_sym_4970.AuxNs5714
