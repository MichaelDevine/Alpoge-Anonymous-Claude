import Proofs.AbelianHeights.AbelianHeightsStateNsStateSubmoduleMem284

namespace Arithmetic2.AbelianHeightsStateNs

namespace ComputableBounds

theorem computable_eq_lem_818 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

theorem computable_eq_lem_1218 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

theorem computable_eq_lem_1184 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

theorem computable_eq_lem_188 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

theorem core_arithmetic_eq_lem_5614 (f : ℕ → ℕ) (n j : ℕ) :
    f^[j] n = Nat.rec (motive := fun _ => ℕ) n (fun _ value => f value) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih]

theorem core_arithmetic_eq_lem_23534 (g : ℕ → ℕ) (n : ℕ) :
    (Finset.range (n + 1)).sup g = Nat.rec (motive := fun _ => ℕ) (g 0) (fun k value => max (g (k + 1)) value) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.range_add_one, Finset.sup_insert, ih]

theorem witt_subspace_eq_of_computable_lem_4 {α : Type} [Primcodable α] {g : α → ℕ → ℕ} {n : α → ℕ} (hg : Computable₂ g)
    (hn : Computable n) : Computable fun a => (Finset.range (n a + 1)).sup (g a) := by
  have step : Computable₂ fun (a : α) (q : ℕ × ℕ) => max (g a (q.1 + 1)) q.2 :=
    computable_eq_lem_188 (hg.comp Computable.fst (computable_eq_lem_818 (Computable.fst.comp Computable.snd) (Computable.const 1)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec hn (hg.comp Computable.id (Computable.const 0)) step).of_eq fun a =>
    (core_arithmetic_eq_lem_23534 (g a) (n a)).symm

theorem computable_eq_lem_62 {e : ℕ → ℕ} (he : Computable e) : Computable (submodule_mem_lem_284 e) := by
  have next : Computable fun n => e n + 1 := computable_eq_lem_818 he (Computable.const 1)
  exact (computable_eq_lem_818 Computable.id (computable_eq_lem_1184 next next)).of_eq fun n => rfl

theorem computable_eq_lem_674 {e : ℕ → ℕ} (he : Computable e) : Computable₂ (abelianHeightsDef_772 e) := by
  have step : Computable₂ fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => submodule_mem_lem_284 e q.2 :=
    (computable_eq_lem_62 he).comp (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.snd Computable.fst step).of_eq fun p =>
    (core_arithmetic_eq_lem_5614 (submodule_mem_lem_284 e) p.1 p.2).symm

theorem computable_eq_lem_258 : Computable abelianHeightsDef_302 := by
  have three : Computable fun n : ℕ => n + 3 := computable_eq_lem_818 Computable.id (Computable.const 3)
  have four : Computable fun n : ℕ => n + 4 := computable_eq_lem_818 Computable.id (Computable.const 4)
  exact (computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_1218 three (computable_eq_lem_1184 four three)) Computable.id)
    (Computable.const 4)).of_eq fun n => rfl

theorem computable_eq_lem_572 : Computable abelianHeightsDef_638 := by
  have two : Computable fun n : ℕ => n + 2 := computable_eq_lem_818 Computable.id (Computable.const 2)
  exact (computable_eq_lem_1184 two (computable_eq_lem_1218 (Computable.const 2) (computable_eq_lem_1184 two (Computable.const 2)))).of_eq
    fun n => rfl

theorem computable_eq_lem_908 : Computable fun n => abelianHeightsDef_808 3 (n + 2) := by
  have two : Computable fun n : ℕ => n + 2 := computable_eq_lem_818 Computable.id (Computable.const 2)
  have null : Computable fun n : ℕ => IsFinrankNeZeroPred 3 (n + 2) :=
    (computable_eq_lem_818 (computable_eq_lem_1218 (Computable.const 3) (computable_eq_lem_1184 two (Computable.const (2 ^ 3))))
      (Computable.const 1)).of_eq fun n => rfl
  exact (computable_eq_lem_1184 (computable_eq_lem_818 null (Computable.const 1)) (Computable.const (2 * 3))).of_eq fun n => rfl

theorem computable_eq_lem_248 {e : ℕ → ℕ} (he : Computable e) : Computable (MatrixLinearNs108 e) := by
  have one : Computable fun n : ℕ => n + 1 := computable_eq_lem_818 Computable.id (Computable.const 1)
  have size : Computable fun n => abelianHeightsDef_772 e (abelianHeightsDef_302 n) (abelianHeightsDef_302 n) :=
    (computable_eq_lem_674 he).comp computable_eq_lem_258 computable_eq_lem_258
  exact (computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_818
    (computable_eq_lem_1218 one (computable_eq_lem_572.comp size)) computable_eq_lem_258) (Computable.const 1))
    (computable_eq_lem_1218 (Computable.const 8) (computable_eq_lem_1184 one (Computable.const 3))))
    (computable_eq_lem_1218 computable_eq_lem_908 one)).of_eq fun n => rfl

theorem computable_prop_lem_118 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (lift e C) := by
  have family : Computable₂ fun (p : ℕ × ℕ) (j : ℕ) => C (abelianHeightsDef_772 e (abelianHeightsDef_302 p.1) j) p.2 :=
    hC.comp ((computable_eq_lem_674 he).comp (computable_eq_lem_258.comp (Computable.fst.comp Computable.fst))
      Computable.snd) (Computable.snd.comp Computable.fst)
  exact (witt_subspace_eq_of_computable_lem_4 family (computable_eq_lem_258.comp Computable.fst)).of_eq fun p => rfl

end ComputableBounds

open ComputableBounds in
theorem core_arithmetic_eq_lem_4654 : ComputableBounds := fun _ _ he hC => ⟨computable_eq_lem_248 he, computable_prop_lem_118 he hC⟩

end Arithmetic2.AbelianHeightsStateNs
