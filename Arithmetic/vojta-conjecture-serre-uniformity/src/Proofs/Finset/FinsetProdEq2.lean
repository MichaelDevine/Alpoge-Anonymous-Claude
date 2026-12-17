module

public import Proofs.Finset.FinsetMod15
public import Proofs.Finset.ExpLogFinsetLe4

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4959
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset auxDef_9505} {E : Finset ℝ} {j n : ℕ}
  {s : aux_sym_10109 auxDef_9505 ρ κ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem aux_lem_12168 {r r' : ρ} {i i' : κ} {ω ω' : aux_sym_8238 I j}
    (h : aux_sym_3773 s I E j r i ω = aux_sym_3773 s I E j r' i' ω') : r = r' ∧ i = i' ∧ ω = ω' := by
  have ho := congrFun h (.inl false)
  have ht := congrFun h (.inl true)
  simp only [aux_sym_3773, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at ho ht
  exact ⟨ht.1, ho.1, aux_sym_8238.aux_injective_lem_363 ho.2⟩

theorem aux_eq_lem_7946 (r : ρ) (i : κ) (ω : aux_sym_8238 I j) : aux_sym_2084 s I E j (aux_sym_3773 s I E j r i ω) = s.v r i := by
  rw [aux_sym_2084, sum_eq_single r, sum_eq_single i, sum_eq_single ω, ite_eq_left rfl]
  · exact fun ω' _ h => ite_eq_right fun e => h (aux_lem_12168 e).2.2.symm
  · simp
  · exact fun i' _ h => sum_eq_zero fun _ _ => ite_eq_right fun e => h (aux_lem_12168 e).2.1.symm
  · simp
  · exact fun r' _ h => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      ite_eq_right fun e => h (aux_lem_12168 e).1.symm
  · simp

theorem aux_ne_zero_lem_88 {z : finsetDef_450 E → finsetDef_84 ρ κ I j} (h : aux_sym_2084 s I E j z ≠ 0) :
    ∃ r i ω, z = aux_sym_3773 s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  exact ⟨r, i, ω, by simpa using h3⟩

theorem aux_lem_27102 : Integral (aux_sym_2084 s I E j) := fun z => by
  rcases eq_or_ne (aux_sym_2084 s I E j z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, rfl, -⟩ := aux_ne_zero_lem_88 h
    exact ⟨s.v r i, aux_eq_lem_7946 r i ω⟩

def aux_sym_204 (r : ρ) (i : κ) : finsetDef_450 E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i

omit [Fintype ρ] [Fintype κ] in
theorem aux_eq_lem_12993 (r : ρ) (i : κ) (ω : aux_sym_8238 I j) (v : finsetDef_450 E) :
    (aux_sym_3773 s I E j r i ω v).1 = aux_sym_204 r i v := by
  rcases v with (_ | _) | _ <;> rfl

def aux_sym_201 (s : aux_sym_10109 auxDef_9505 ρ κ) (E : Finset ℝ) (r : Fin n → ρ) (i : Fin n → κ) (ω : Fin n → aux_sym_8238 I j) (v : finsetDef_450 E)
    (k : Fin n) : finsetDef_84 ρ κ I j :=
  aux_sym_3773 s I E j (r k) (i k) (ω k) v

structure AuxNs2533 (s : aux_sym_10109 auxDef_9505 ρ κ) (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) (r : Fin n → ρ) (i : Fin n → κ) : Prop where
  type : ∀ v, aux_sym_4293 (fun a => a) (fun k => aux_sym_204 (r k) (i k) v) = τ v
  ne : ∀ k, s.v (r k) (i k) ≠ 0

variable {r : Fin n → ρ} {i : Fin n → κ}

omit [Fintype ρ] [Fintype κ] in
theorem aux_eq_lem_10475 (ω : Fin n → aux_sym_8238 I j) (v : finsetDef_450 E) :
    aux_sym_4293 (fun a => a.1) (aux_sym_201 s E r i ω v) = aux_sym_4293 (fun a => a) fun k => aux_sym_204 (r k) (i k) v :=
  funext fun _ => aux_eq_lem_12276 fun k => by rw [aux_sym_201, aux_eq_lem_12993]

theorem AuxNs2533.prod_eq_lem_48 (h : AuxNs2533 s τ r i) (ω : Fin n → aux_sym_8238 I j) :
    aux_sym_1848 s I E j n τ (aux_sym_201 s E r i ω) = ∏ k, (s.v (r k) (i k) : ℚ) := by
  rw [aux_sym_1848, aux_eq_lem_1556 _ _ fun v => (aux_eq_lem_10475 ω v).trans (h.type v)]
  exact prod_congr rfl fun k _ => aux_eq_lem_7946 (r k) (i k) (ω k)

theorem AuxNs2533.aux_ne_zero_lem_1191 (h : AuxNs2533 s τ r i) (ω : Fin n → aux_sym_8238 I j) :
    aux_sym_1848 s I E j n τ (aux_sym_201 s E r i ω) ≠ 0 := by
  rw [h.prod_eq_lem_48]
  exact prod_ne_zero_iff.2 fun k _ => Int.cast_ne_zero.2 (h.ne k)

theorem aux_eq_lem_6876 {z : finsetDef_450 E → Fin n → finsetDef_84 ρ κ I j} (h : aux_sym_1848 s I E j n τ z ≠ 0) :
    ∃ r i ω, AuxNs2533 s τ r i ∧ z = aux_sym_201 s E r i ω := by
  choose r i ω hz aux_sym_6589 using fun k =>
    aux_ne_zero_lem_88 (prod_ne_zero_iff.1 (aux_ne_zero_lem_833 h) k (mem_univ k))
  obtain rfl : z = aux_sym_201 s E r i ω := funext fun v => funext fun k => congrFun (hz k) v
  exact ⟨r, i, ω, ⟨fun v => (aux_eq_lem_10475 ω v).symm.trans (aux_eq_lem_15171 h v), aux_sym_6589⟩, rfl⟩

theorem aux_exists_lem_334 (h : aux_sym_1848 s I E j n τ ≠ 0) :
    ∃ (r : Fin n → ρ) (i : Fin n → κ) (_ : Fin n → aux_sym_8238 I j), AuxNs2533 s τ r i := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  obtain ⟨r, i, ω, ho, -⟩ := aux_eq_lem_6876 hz
  exact ⟨r, i, ω, ho⟩

theorem aux_lem_31506 : Integral (aux_sym_1848 s I E j n τ) := fun z => by
  rcases eq_or_ne (aux_sym_1848 s I E j n τ z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, ho, rfl⟩ := aux_eq_lem_6876 h
    exact ⟨∏ k, s.v (r k) (i k), by rw [ho.prod_eq_lem_48, Int.cast_prod]⟩

omit [Fintype ρ] [Fintype κ] in
theorem AuxNs2533.aux_sym_139 (h : AuxNs2533 s τ r i) : aux_sym_4293 (fun a => a) i = auxDef_4518 τ := by
  funext c
  rw [auxDef_4518, ← h.type]
  exact aux_eq_lem_12276 fun _ => Sum.inl_injective.eq_iff.symm

omit [Fintype ρ] [Fintype κ] in
theorem AuxNs2533.row (h : AuxNs2533 s τ r i) : aux_sym_4293 (fun a => a) r = auxDef_1875 τ := by
  funext c
  rw [auxDef_1875, ← h.type]
  exact aux_eq_lem_12276 fun _ => Sum.inr_injective.eq_iff.symm

end aux_sym_4249.AuxNs65.AuxNs4959
