module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.Measure.MeasureRingHomZmod2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureNumberFieldNs5
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

def auxDef_363 {ι D : Type} (q : ι → ℕ) (a b : ℕ) :
    ((∀ i : ι, aux_sym_8728 D (q i)) × ((ι → aux_sym_8728 D a) × (ι → aux_sym_8728 D b))) ≃
      ((∀ i : ι, aux_sym_8728 D (q i)) × ((ι → aux_sym_8728 D a) × (ι → aux_sym_8728 D b))) where
  toFun z := (fun i => z.1 i - fun j => (((z.2.1 i j).val : ℕ) : ZMod (q i)), z.2)
  invFun z := (fun i => z.1 i + fun j => (((z.2.1 i j).val : ℕ) : ZMod (q i)), z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem aux_lem_15142 {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D] {q : ι → ℕ}
    [∀ i, NeZero (q i)] {a b : ℕ} [NeZero a] [NeZero b] (X : ∀ i, aux_sym_1797 → aux_sym_8728 D (q i)) (Dg : ∀ i, aux_sym_1797 → aux_sym_8728 D a)
    (H : ∀ i, aux_sym_1797 → aux_sym_8728 D b)
    (h : AuxNs2909 (fun ω => ((fun i : ι => X i ω), (fun i : ι => Dg i ω), (fun i : ι => H i ω)))) :
    AuxNs2909 (aux_sym_352 (fun ω (i : ι) => X i ω - fun j => (((Dg i ω j).val : ℕ) : ZMod (q i)))
      (aux_sym_352 (fun ω (i : ι) => Dg i ω) (fun ω (i : ι) => H i ω))) :=
  aux_sym_1069.aux_lem_17925 h (auxDef_363 q a b)

def aux_sym_1611 (a b N : ℕ) (z : ZMod a × ZMod b) : ZMod N := (((z.1.val + a * z.2.val : ℕ)) : ZMod N)

theorem aux_bijective_lem_46 {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) : Function.Bijective (aux_sym_1611 a b N) := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have hb : 0 < b := Nat.pos_of_ne_zero (NeZero.ne b)
  have hlt : ∀ z : ZMod a × ZMod b, z.1.val + a * z.2.val < a * b := by
    intro z
    have h1 := ZMod.val_lt z.1
    have h2 := ZMod.val_lt z.2
    calc z.1.val + a * z.2.val < a + a * z.2.val := by omega
      _ = a * (z.2.val + 1) := by ring
      _ ≤ a * b := Nat.mul_le_mul_left _ (by omega)
  have : NeZero (a * b) := ⟨(Nat.mul_pos ha hb).ne'⟩
  have hinj : Function.Injective (aux_sym_1611 a b (a * b)) := by
    intro z z' h
    have h' : z.1.val + a * z.2.val = z'.1.val + a * z'.2.val := by
      have := congrArg ZMod.val h
      simp only [aux_sym_1611, ZMod.val_natCast] at this
      rwa [Nat.mod_eq_of_lt (hlt z), Nat.mod_eq_of_lt (hlt z')] at this
    have hm := congrArg (· % a) h'
    have hd := congrArg (· / a) h'
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add] at hd
    exact Prod.ext (ZMod.val_injective _ hm) (ZMod.val_injective _ hd)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, ?_⟩
  simp [ZMod.card]

def zmodDef_55 {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) : ZMod a × ZMod b ≃ ZMod N :=
  Equiv.ofBijective _ (aux_bijective_lem_46 hN)

def auxDef_13613 {ι D : Type} (q : ι → ℕ) {a b N : ℕ} [NeZero a] [NeZero b] (hN : N = a * b) :
    ((∀ i : ι, aux_sym_8728 D (q i)) × ((ι → aux_sym_8728 D a) × (ι → aux_sym_8728 D b))) ≃
      ((ι → aux_sym_8728 D N) × (∀ i : ι, aux_sym_8728 D (q i))) where
  toFun z := (fun i j => zmodDef_55 hN (z.2.1 i j, z.2.2 i j), z.1)
  invFun y := (y.2, (fun i j => ((zmodDef_55 hN).symm (y.1 i j)).1, fun i j => ((zmodDef_55 hN).symm (y.1 i j)).2))
  left_inv z := by ext <;> simp
  right_inv y := by ext <;> simp

def zmodDef_3 {ι D : Type} (q : ι → ℕ) (N : ℕ) :
    ((ι → aux_sym_8728 D N) × (∀ i : ι, aux_sym_8728 D (q i))) ≃ ((∀ i : ι, aux_sym_8728 D (q i)) × (ι → aux_sym_8728 D N)) where
  toFun y := (y.2, fun i j => y.1 i j + (((y.2 i j).val : ℕ) : ZMod N))
  invFun z := (fun i j => z.2 i j - (((z.1 i j).val : ℕ) : ZMod N), z.1)
  left_inv y := by ext <;> simp
  right_inv z := by ext <;> simp

theorem aux_eq_lem_1317 {O D : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q]
    (x : aux_sym_8728 D q) (j : D) : zmodDef_268 b q (aux_sym_1850 b x) j = x j := by
  rw [aux_sym_9833.Field.aux_eq_lem_2846 b x]

theorem aux_le_lem_1090 {O D : Type} [CommRing O] [Fintype D] (b : Module.Basis D ℤ O) {n : ℕ} [NeZero n]
    (x : aux_sym_8728 D n) : finsetDef_86 b (aux_sym_1850 b x) ≤ n := by
  unfold finsetDef_86
  refine Finset.sup_le fun j _ => ?_
  rw [aux_sym_9833.Field.aux_eq_lem_9834, Int.natAbs_natCast]
  exact (ZMod.val_lt (x j)).le

theorem zmod_card_le_lem {O D : Type} [CommRing O] [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ O)
    {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {N : σ → ℕ} [∀ α, NeZero (N α)]
    {Y : aux_sym_1797 → (α : σ) → aux_sym_8728 D (N α)} {X' : aux_sym_1797 → (α : σ) → aux_sym_8728 D (q α)} (h : AuxNs2909 (aux_sym_352 Y X')) (α : σ) :
    aux_sym_297 (fun o => aux_sym_1850 b (fun j => Y o α j + (((X' o α j).val : ℕ) : ZMod (N α))) ≠ aux_sym_1850 b (Y o α) + aux_sym_1850 b (X' o α)) ≤
      Fintype.card D * q α / N α := by
  obtain ⟨h_step_33655, -, h_step_36578⟩ := aux_sym_3104.1 h
  have h_step_46113 : AuxNs2909 fun o => Y o α := ((aux_iff_lem_1763 (E := fun α o => Y o α)).1 h_step_33655).1 α
  have h_step_23585 : aux_sym_4249.aux_sym_1256.Indep (fun o => Y o α) (fun o => aux_sym_1850 b (X' o α)) :=
    h_step_36578.mono (fun o o' e => congrFun e α) fun o o' e => by rw [e]
  have hw := aux_sym_9833.Field.card_le_lem_85 b h_step_46113 h_step_23585 (B := q α) fun o => aux_le_lem_1090 b (X' o α)
  have e : ∀ o, auxDef_3892 b (Y o α) (aux_sym_1850 b (X' o α)) = fun j => Y o α j + (((X' o α j).val : ℕ) : ZMod (N α)) := by
    intro o
    funext j
    simp [auxDef_3892, zmodDef_268, aux_sym_9833.Field.aux_eq_lem_9834]
  simp only [e] at hw
  exact_mod_cast hw

theorem aux_le_lem_857 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono (fun o ho => h o ho)

theorem aux_le_lem_7950 {A B : aux_sym_1797 → Prop} {a c : ℝ} (ha : aux_sym_297 A ≤ a) (hc : aux_sym_297 B ≤ c) :
    aux_sym_297 (fun o => A o ∨ B o) ≤ a + c := by
  have h : aux_sym_297 (fun o => A o ∨ B o) ≤ aux_sym_297 A + aux_sym_297 B := by
    simp only [aux_sym_297, Set.setOf_or]
    exact measureReal_union_le _ _
  linarith

theorem zmod_eq_lem_77 {m N : ℕ} [NeZero N] (hm : m ∣ N) (n : ℕ) :
    ((((n : ZMod N).val : ℕ) : ℤ) : ZMod m) = (n : ZMod m) := by
  rw [Int.cast_natCast, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff']
  exact Nat.mod_mod_of_dvd n hm

end aux_sym_10207.AuxNs3964.MeasureNumberFieldNs5

end
