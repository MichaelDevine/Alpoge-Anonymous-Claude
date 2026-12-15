import Mathlib

set_option autoImplicit false
namespace PolynomialRingsNs1080.CoreArithmeticNs1282
open Primrec Encodable
variable {α : Type} {e n : α → ℕ} {ι κ : α → Type} {c : ∀ a, ι a → ℕ} {c' : ∀ a, κ a → ℕ}
def CoreArithmeticNs428 (e : α → ℕ) (c : ∀ a, ι a → ℕ) : Prop := ∃ l : ℕ → List ℕ, Primrec l ∧ ∀ a m, m ∈ l (e a) ↔ ∃ i, c a i = m
theorem core_arithmetic_iff_lem_652 : (∃ (b : ℕ → ℕ) (m : ℕ → ℕ → Prop), Primrec b ∧ PrimrecRel m ∧ ∀ a, (∀ i, c a i < b (e a)) ∧ ∀ k, m (e a) k ↔ ∃ i, c a i = k) ↔ CoreArithmeticNs428 e c := by
  classical
  refine ⟨fun ⟨b, m, hb, hm, h⟩ => ⟨_, list_flatMap (list_range.comp hb) (g := fun k j => if m k j then [j] else [])
    (Primrec.ite hm (list_cons.comp snd (const [])) (const [])), fun a k => ?_⟩, fun ⟨l, hl, h⟩ =>
    ⟨_, fun k j => ∃ x ∈ l k, x = j, succ.comp (list_foldr hl (const 0) (h := fun _ p => p.1 + p.2) (nat_add.comp (fst.comp snd) (snd.comp snd))),
      Primrec.eq.exists_mem_list.comp (hl.comp fst) snd, fun a => ⟨fun i => Nat.lt_succ_of_le
        (List.single_le_sum (fun _ _ => Nat.zero_le _) _ ((h a _).2 ⟨i, rfl⟩)), fun k => exists_eq_right.trans (h a k)⟩⟩⟩
  simp only [List.mem_flatMap, List.mem_range, List.mem_ite_nil_right, List.mem_singleton, (h a).2]
  exact ⟨fun ⟨_, _, p, q⟩ => q ▸ p, fun ⟨i, q⟩ => ⟨k, q ▸ (h a).1 i, ⟨i, q⟩, rfl⟩⟩
theorem core_arithmetic_exists_lem_436 : CoreArithmeticNs428 e fun _ (_ : Unit) => 0 := ⟨_, const [0], fun _ _ => by simp [eq_comm]⟩
theorem core_arithmetic_eq_lem_15446 (h : ∃ g, Primrec g ∧ ∀ a, n a = g (e a)) : CoreArithmeticNs428 e fun a (i : Fin (n a)) => i.1 :=
  let ⟨_, hg, h⟩ := h
  ⟨_, list_range.comp hg, fun a m => by rw [List.mem_range, ← h]; exact ⟨fun p => ⟨⟨m, p⟩, rfl⟩, fun ⟨i, q⟩ => q ▸ i.2⟩⟩
theorem CoreArithmeticNs428.opt (h : CoreArithmeticNs428 e c) : CoreArithmeticNs428 e fun a (o : Option (ι a)) => encode (o.map (c a)) :=
  let ⟨_, hl, h⟩ := h
  ⟨_, list_cons.comp (const 0) (list_map hl (g := fun _ x => Nat.succ x) (succ.comp snd)), fun a m => by simp [h, Option.exists, eq_comm]⟩
theorem CoreArithmeticNs428.sum_prod_mem_of_mvpoly_poly_lem (h : CoreArithmeticNs428 e c) (h' : CoreArithmeticNs428 e c') : CoreArithmeticNs428 e fun a (p : ι a × κ a) => encode (p.map (c a) (c' a)) :=
  let ⟨_, hl, h⟩ := h
  let ⟨l', hl', h'⟩ := h'
  ⟨_, list_flatMap hl (g := fun k x => (l' k).map (Nat.pair x)) (list_map (hl'.comp fst) (Primrec₂.natPair.comp (snd.comp fst) snd)), fun a m => by simp [h, h']⟩
theorem CoreArithmeticNs428.core_arithmetic_prop_lem_8 (h : CoreArithmeticNs428 e c) (h' : CoreArithmeticNs428 e c') : CoreArithmeticNs428 e fun a (p : ι a ⊕ κ a) => encode (p.map (c a) (c' a)) :=
  let ⟨_, hl, h⟩ := h
  let ⟨_, hl', h'⟩ := h'
  ⟨_, list_append.comp (list_map hl (g := fun _ x => encode (Sum.inl x : ℕ ⊕ ℕ)) (Primrec.encode.comp (sumInl.comp snd)))
    (list_map hl' (g := fun _ x => encode (Sum.inr x : ℕ ⊕ ℕ)) (Primrec.encode.comp (sumInr.comp snd))), fun a m => by simp [h, h']⟩
theorem CoreArithmeticNs428.polynomial_rings_eq_lem_74 (h : CoreArithmeticNs428 e c) (hn : ∃ g, Primrec g ∧ ∀ a, n a = g (e a)) : CoreArithmeticNs428 e fun a (w : Fin (n a) → ι a) => encode (List.ofFn (c a ∘ w)) := by
  obtain ⟨l, hl, h⟩ := h
  obtain ⟨g, hg, hn⟩ := hn
  refine ⟨_, nat_iterate hg (const [0]) (h := fun k L => (l k).flatMap fun x => L.map fun y => Nat.pair x y + 1)
    (list_flatMap (hl.comp fst) (list_map (snd.comp fst) (succ.comp (Primrec₂.natPair.comp (snd.comp fst) snd)))), fun a => ?_⟩
  rw [← hn]
  beta_reduce
  induction n a with
  | zero => simp [eq_comm]
  | succ j ih =>
    intro m
    simp only [Function.iterate_succ_apply', List.mem_flatMap, List.mem_map, h, ih, Fin.exists_fin_succ_pi, List.ofFn_succ, encode_list_cons]
    exact ⟨fun ⟨_, ⟨i, p⟩, _, ⟨w, q⟩, r⟩ => ⟨i, w, by rw [← r, ← p, ← q]; rfl⟩, fun ⟨i, w, r⟩ => ⟨_, ⟨i, rfl⟩, _, ⟨w, rfl⟩, r⟩⟩
theorem core_arithmetic_eq_lem_8710 {β : Type} [Denumerable β] (d : β) : Primrec₂ fun A i => (Denumerable.ofNat (List β) A).getD i d :=
  (list_getD d).comp (((option_getD.comp Primrec.decode (const [])).of_eq fun k => congrArg (·.getD []) (Denumerable.decode_eq_ofNat (List β) k)).comp fst) snd
theorem core_arithmetic_exists_lem_24 {k : ℕ} (w : Fin k → ℕ) (i : Fin k) : w i = (Denumerable.ofNat (List ℕ) (encode (List.ofFn w))).getD i 0 := by
  rw [show Denumerable.ofNat (List ℕ) (encode (List.ofFn w)) = List.ofFn w from Denumerable.ofNat_encode _]
  simp
theorem convexMeasureDef_34 {u : α → ℕ} {φ : ℕ → ℕ} (p : Primrec φ) (h : ∃ g, Primrec g ∧ ∀ a, u a = g (e a)) : ∃ g, Primrec g ∧ ∀ a, φ (u a) = g (e a) :=
  let ⟨_, hg, h⟩ := h; ⟨_, p.comp hg, fun a => congrArg φ (h a)⟩
theorem deriv_eq_lem_18 {u v : α → ℕ} {φ : ℕ → ℕ → ℕ} (p : Primrec₂ φ) (h : ∃ g, Primrec g ∧ ∀ a, u a = g (e a)) (h' : ∃ g, Primrec g ∧ ∀ a, v a = g (e a)) :
    ∃ g, Primrec g ∧ ∀ a, φ (u a) (v a) = g (e a) :=
  let ⟨_, hg, h⟩ := h; let ⟨_, hg', h'⟩ := h'; ⟨_, p.comp hg hg', fun a => congrArg₂ φ (h a) (h' a)⟩
theorem derivDef {u v : α → ℕ} : (∃ g, Primrec g ∧ ∀ a, encode (u a, v a) = g (e a)) ↔ (∃ g, Primrec g ∧ ∀ a, u a = g (e a)) ∧ ∃ g, Primrec g ∧ ∀ a, v a = g (e a) :=
  ⟨fun h => ⟨by simpa using convexMeasureDef_34 (fst.comp unpair) h, by simpa using convexMeasureDef_34 (snd.comp unpair) h⟩, fun h => deriv_eq_lem_18 Primrec₂.natPair h.1 h.2⟩
theorem mvpoly_poly_coeff_ne_zero_lem : Primrec fun x : ℕ => encode (Sum.inl x : ℕ ⊕ ℕ) := Primrec.encode.comp sumInl
theorem card_abs_prod_le_lem : Primrec fun x : ℕ => encode (Sum.inr x : ℕ ⊕ ℕ) := Primrec.encode.comp sumInr
theorem core_arithmetic_eq_zero_lem_70 : Primrec₂ fun A i => encode ((Denumerable.ofNat (List ℤ) A).getD i 0) := Primrec.encode.comp (core_arithmetic_eq_lem_8710 0)

end PolynomialRingsNs1080.CoreArithmeticNs1282
