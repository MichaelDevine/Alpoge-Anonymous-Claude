module
public import Proofs.Measure.MeasureZmodNnrealEq11
public import Proofs.Measure.MeasureIntegrableIntegralEq77
public import Proofs.Measure.MeasureLogNnreal21
public import Proofs.Measure.MeasureZmodDistLe78
public import Proofs.Measure.MeasurableMeasureIntegral124
public import Proofs.Measure.MeasurableMeasureZmod59
public import Proofs.Measure.MeasureFilterContinuousEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem aux_lem_26925 (n : ℕ) : AuxNs5949 n 0 :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem aux_le_lem_6681 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B :=
  measureReal_mono fun o ho => h o ho

theorem aux_lem_2270 {τ : Type} [Fintype τ] [DecidableEq τ] {m : ℕ} [NeZero m] {i : τ → σ}
    (hi : Function.Injective i) {E : σ → aux_sym_1797 → ZMod m} (hE : AuxNs2909 fun o α => E α o) :
    AuxNs2909 fun o β => E (i β) o := by
  let f : (σ → ZMod m) →+ (τ → ZMod m) :=
    { toFun := fun x β => x (i β), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y =>
    ⟨Function.extend i y 0, funext fun β => hi.extend_apply y 0 β⟩
  exact hE.comp (aux_lem_30302 f hf)

theorem aux_lem_9280 {m : ℕ} [NeZero m] {E : σ → aux_sym_1797 → ZMod m} (hE : AuxNs2909 fun o α => E α o) (α : σ) :
    AuxNs2909 (E α) :=
  (aux_iff_lem_1763.mp hE).1 α

theorem zmod_eq_lem_170 {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (x : ZMod ((P : ℕ) ^ n)) :
    aux_sym_27 (P : ℕ) j x = ZMod.castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j)) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]; rfl

theorem zmod_eq_lem_212 {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) (z : ℤ) :
    aux_sym_27 (P : ℕ) j ((z : ZMod ((P : ℕ) ^ n))) = (z : ZMod ((P : ℕ) ^ j)) := by
  rw [zmod_eq_lem_170 hjn, map_intCast]

theorem aux_lem_6633 {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    (hE : AuxNs2909 fun o α => E α o) : AuxNs2909 fun o α => aux_sym_27 (P : ℕ) j (E α o) := by
  let g := ZMod.castHom (pow_dvd_pow (P : ℕ) hjn) (ZMod ((P : ℕ) ^ j))
  let f : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ j)) :=
    { toFun := fun x α => g (x α), map_zero' := by ext; simp, map_add' := fun _ _ => by ext; simp }
  have hf : Function.Surjective f := fun y =>
    ⟨fun α => (ZMod.ringHom_surjective g (y α)).choose,
      funext fun α => (ZMod.ringHom_surjective g (y α)).choose_spec⟩
  have := hE.comp (aux_lem_30302 f hf)
  have e : (fun o α => aux_sym_27 (P : ℕ) j (E α o)) = f ∘ fun o α => E α o := by
    funext o α; exact zmod_eq_lem_170 hjn _
  rw [e]; exact this

theorem AuxNs1163.aux_sym_27 {P : Nat.Primes} {j n : ℕ} (hjn : j ≤ n) {t : ℝ} {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)}
    {V : σ → aux_sym_1797 → ℤ} (h : AuxNs1163 t E V) : AuxNs1163 t (fun α o => aux_sym_27 (P : ℕ) j (E α o)) V := by
  refine ⟨aux_lem_6633 hjn h.1, fun α => le_trans ?_ (h.2 α)⟩
  refine aux_le_lem_6681 fun o hA hB => hA ?_
  simp only [aux_sym_4713] at hB ⊢
  rw [hB]; exact zmod_eq_lem_212 hjn _

theorem AuxNs1686.eq_of_zmod_nnreal_lem_76 (w : AuxNs1686) (P : Nat.Primes) {j n : ℕ} (hjn : j ≤ n) {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, AuxNs5949 j (a α)) {E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 fun o α => E α o) :
    w.aux_decl_413 P n a E = w.aux_decl_413 P j a (fun α o => aux_sym_27 (P : ℕ) j (E α o)) := by
  unfold AuxNs1686.aux_decl_413
  congr 1
  funext α
  unfold AuxNs1686.aux_decl_194
  split_ifs with h
  · exact congrArg _ (Cone.aux_eq_lem_12799 (w.sys P h) (ha α) hjn (aux_lem_9280 hE α)).2
  · rfl

end aux_sym_9833
