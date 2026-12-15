import Mathlib

set_option autoImplicit false
namespace PolynomialRingsNs1080.CoreArithmeticNs3350
open Encodable

def matrix_linear_exists_lem_22 (j : ℕ) : List ℕ := (decode (α := List ℕ) j).getD []
theorem core_arithmetic_eq_lem_8688 (l : List ℕ) : matrix_linear_exists_lem_22 (encode l) = l := by rw [matrix_linear_exists_lem_22, encodek, Option.getD_some]
theorem core_arithmetic_eq_lem_7354 : Primrec matrix_linear_exists_lem_22 := Primrec.option_getD.comp Primrec.decode (Primrec.const [])
theorem core_arithmetic_eq_lem_20700 : Primrec (Denumerable.ofNat (List ℤ)) := Primrec.ofNat _
def top (b n : ℕ) : ℕ := (fun x => (b.pair x).succ)^[n] 0
theorem core_arithmetic_le_lem_4570 : Primrec₂ top :=
  Primrec.nat_iterate Primrec.snd (Primrec.const 0) (Primrec.succ.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
theorem abs_le_lem_1560 {x y b c : ℕ} (h : x < b) (h' : y ≤ c) : x.pair y < b.pair c :=
  h'.eq_or_lt.elim (fun e => e ▸ Nat.pair_lt_pair_left _ h) fun l => (Nat.pair_lt_pair_left _ h).trans (Nat.pair_lt_pair_right _ l)
theorem core_arithmetic_mem_of_abs_lem_10 (b : ℕ) : ∀ l : List ℕ, (∀ x ∈ l, x < b) → encode l ≤ top b l.length
  | [], _ => le_rfl
  | x :: l, h => by
    rw [encode_list_cons, List.length_cons, top, Function.iterate_succ_apply']
    exact Nat.succ_le_succ (abs_le_lem_1560 (h x List.mem_cons_self) (core_arithmetic_mem_of_abs_lem_10 b l fun y m => h y (List.mem_cons_of_mem _ m))).le
theorem core_arithmetic_mem_lem_1080 {m : ℕ → ℕ → Prop} {g : ℕ → ℕ} (hm : PrimrecRel m) (hg : Primrec g) :
    PrimrecRel fun k j => encode (matrix_linear_exists_lem_22 j) = j ∧ (matrix_linear_exists_lem_22 j).length = g k ∧ ∀ x ∈ matrix_linear_exists_lem_22 j, m k x :=
  (Primrec.eq.comp (Primrec.encode.comp (core_arithmetic_eq_lem_7354.comp Primrec.snd)) Primrec.snd).and
    ((Primrec.eq.comp (Primrec.list_length.comp (core_arithmetic_eq_lem_7354.comp Primrec.snd)) (hg.comp Primrec.fst)).and
      ((PrimrecRel.forall_mem_list (R := fun x k => m k x) (hm.comp Primrec.snd Primrec.fst)).comp (core_arithmetic_eq_lem_7354.comp Primrec.snd) Primrec.fst))
theorem matrix_linear_eq_zero_lem_982 {T : Type} (c : T → ℕ) (n j : ℕ) :
    (encode (matrix_linear_exists_lem_22 j) = j ∧ (matrix_linear_exists_lem_22 j).length = n ∧ ∀ x ∈ matrix_linear_exists_lem_22 j, ∃ i, c i = x) ↔ ∃ w : Fin n → T, encode (List.ofFn (c ∘ w)) = j := by
  constructor
  · rintro ⟨e, rfl, h⟩
    choose f hf using fun i : Fin (matrix_linear_exists_lem_22 j).length => h _ (List.get_mem _ i)
    exact ⟨f, by rw [show c ∘ f = (matrix_linear_exists_lem_22 j).get from funext hf, List.ofFn_get, e]⟩
  · rintro ⟨w, rfl⟩
    rw [core_arithmetic_eq_lem_8688]
    exact ⟨rfl, List.length_ofFn, fun x h => let ⟨i, e⟩ := List.mem_ofFn.1 h; ⟨w i, e⟩⟩
theorem core_arithmetic_eq_zero_lem_962 {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : (matrix_linear_exists_lem_22 (encode (List.ofFn f))).getD i 0 = f i := by
  simp [core_arithmetic_eq_lem_8688]
theorem core_arithmetic_eq_zero_lem_60 {m : ℕ → ℕ → Prop} (hm : PrimrecRel m) : PrimrecRel fun k j => j = 0 ∨ m k j.pred :=
  (Primrec.eq.comp Primrec.snd (Primrec.const 0)).or (hm.comp Primrec.fst (Primrec.pred.comp Primrec.snd))
theorem core_arithmetic_eq_zero_lem_370 {m m' : ℕ → ℕ → Prop} (hm : PrimrecRel m) (hm' : PrimrecRel m') : PrimrecRel fun k j : ℕ => m k j.unpair.1 ∧ m' k j.unpair.2 :=
  (hm.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))).and (hm'.comp Primrec.fst (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
theorem core_arithmetic_eq_zero_lem_990 {m m' : ℕ → ℕ → Prop} (hm : PrimrecRel m) (hm' : PrimrecRel m') :
    PrimrecRel fun k j : ℕ => j % 2 = 0 ∧ m k (j / 2) ∨ j % 2 = 1 ∧ m' k (j / 2) :=
  have a : Primrec fun p : ℕ × ℕ => p.2 % 2 := Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)
  have b : Primrec fun p : ℕ × ℕ => p.2 / 2 := Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  ((Primrec.eq.comp a (Primrec.const 0)).and (hm.comp Primrec.fst b)).or ((Primrec.eq.comp a (Primrec.const 1)).and (hm'.comp Primrec.fst b))
theorem core_arithmetic_eq_lem_5328 {g g' : ℕ → ℕ} (h : Primrec g) (h' : Primrec g') : Primrec fun k => encode ((Denumerable.ofNat (List ℤ) (g k)).getD (g' k) 0) :=
  Primrec.encode.comp ((Primrec.list_getD 0).comp (core_arithmetic_eq_lem_20700.comp h) h')
end PolynomialRingsNs1080.CoreArithmeticNs3350
