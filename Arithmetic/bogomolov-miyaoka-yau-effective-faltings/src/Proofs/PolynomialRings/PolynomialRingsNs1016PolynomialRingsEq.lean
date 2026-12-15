import Proofs.ArtinGalois.EffectiveFormCoreArithmeticNs156
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsNs1016
open MvPolynomial V.SchemeSetting SearchHeights Encodable
open scoped Classical

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem polynomial_rings_eq_lem_6914 {R S : α → (ℕ → ℂ) → Prop} (h : LinearRecurrenceNs10 R) (e : ∀ a x, S a x ↔ R a x) : LinearRecurrenceNs10 S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem matrix_linear_eq_of_matrix_det_lem_120 {R S : α → (ℕ → ℂ) → Prop} (h : SchemesCurvesNs14 R) (e : ∀ a x, S a x ↔ R a x) :
    SchemesCurvesNs14 S :=
  ⟨polynomial_rings_eq_lem_6914 h.1 e, polynomial_rings_eq_lem_6914 h.2 fun a x => not_congr (e a x)⟩

theorem core_arithmetic_eq_lem_2612 {φ ψ : α → (ℕ → ℂ) → ℂ} (h : LinearRecurrenceNs8 φ) (e : ∀ a x, ψ a x = φ a x) : LinearRecurrenceNs8 ψ := by
  have : ψ = φ := funext fun a => funext fun x => e a x
  rw [this]
  exact h

theorem computable_iff_lem_32 (C : EffectiveForm.MvpolyPolyFinrankStruct) {R : α → (ℕ → ℂ) → Prop} (h : LinearRecurrenceNs10 R) : SchemesCurvesNs14 R :=
  ⟨h, C α R h⟩

theorem polynomial_rings_prop_of_computable_lem_10 (T : PolynomialRingsNs54) {R : β → (ℕ → ℂ) → Prop} {S : α → (ℕ → ℂ) → Prop} (h : LinearRecurrenceNs10 R) {f : α → β}
    {v : α × ℕ → ℕ} (hf : Computable f) (core_arithmetic_eq_lem_15176 : Computable v)
    (e : ∀ a x, S a x ↔ R (f a) fun i => x (v (a, i))) : LinearRecurrenceNs10 S :=
  polynomial_rings_eq_lem_6914 (T.val_fld_5320.comp h hf core_arithmetic_eq_lem_15176) e

@[simp] theorem core_arithmetic_eq_lem_16074 (x y : ℕ → ℂ) (i : ℕ) : coreArithmeticDef_1216 x y (2 * i) = x i := by
  simp [coreArithmeticDef_1216]

@[simp] theorem core_arithmetic_eq_zero_lem_388 (x y : ℕ → ℂ) (i : ℕ) : coreArithmeticDef_1216 x y (2 * i + 1) = y i := by
  have : (2 * i + 1) / 2 = i := by omega
  simp [coreArithmeticDef_1216, this, Nat.add_mod]

@[simp] theorem linear_recurrence_eq_lem_822 (x y : ℕ → ℂ) : coreArithmeticDef_1216 x y 0 = x 0 := core_arithmetic_eq_lem_16074 x y 0

@[simp] theorem zmod_exists_lem_20 (x y : ℕ → ℂ) : coreArithmeticDef_1216 x y 1 = y 0 := core_arithmetic_eq_zero_lem_388 x y 0

theorem polynomial_rings_iff_lem_500 (w : ℕ → ℂ) : coreArithmeticDef_1216 (fun i => w (2 * i)) (fun i => w (2 * i + 1)) = w := by
  funext i
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩ <;> simp

theorem polynomial_rings_exists_lem_334 {P : ℂ → Prop} : (∃ τ, P τ) ↔ ∃ y : ℕ → ℂ, P (y 0) :=
  ⟨fun ⟨τ, h⟩ => ⟨fun _ => τ, h⟩, fun ⟨y, h⟩ => ⟨y 0, h⟩⟩

theorem polynomial_rings_exists_lem_748 (T : PolynomialRingsNs54) {R : α → (ℕ → ℂ) → Prop} (h : LinearRecurrenceNs10 R) :
    LinearRecurrenceNs10 fun a x => ∃ y, R a (coreArithmeticDef_1216 x y) :=
  T.val_fld_5320.ex (R := fun a x y => R a (coreArithmeticDef_1216 x y)) (polynomial_rings_eq_lem_6914 h fun a z => by rw [polynomial_rings_iff_lem_500])

theorem computable_eq_lem_882 : LinearRecurrenceNs10 fun (E : List SearchProcedure) x => IsLinearRecurrenceExistsPred2 E x := ⟨id, Computable.id, fun _ _ => Iff.rfl⟩

theorem polynomial_rings_eq_lem_22 (T : PolynomialRingsNs54) : LinearRecurrenceNs8 fun (_ : α) (_ : ℕ → ℂ) => (0 : ℂ) :=
  core_arithmetic_eq_lem_2612 (T.term.int (f := fun _ => (0 : ℤ)) (Computable.const 0)) fun _ _ => by simp

theorem polynomial_rings_eq_lem_6974 (T : PolynomialRingsNs54) : LinearRecurrenceNs8 fun (_ : α) (_ : ℕ → ℂ) => (1 : ℂ) :=
  core_arithmetic_eq_lem_2612 (T.term.int (f := fun _ => (1 : ℤ)) (Computable.const 1)) fun _ _ => by simp

theorem polynomial_rings_eq_of_computable_lem_4 (T : PolynomialRingsNs54) {n : α → ℕ} (hn : Computable n) : LinearRecurrenceNs8 fun a (_ : ℕ → ℂ) => (n a : ℂ) :=
  core_arithmetic_eq_lem_2612 (T.term.sum (β := ℕ) (φ := fun _ _ => (1 : ℂ)) (l := fun a => List.range (n a)) (polynomial_rings_eq_lem_6974 T)
    (Primrec.list_range.to_comp.comp hn)) fun a _ => by simp

theorem polynomial_rings_eq_zero_lem_376 (T : PolynomialRingsNs54) {φ : α → (ℕ → ℂ) → ℂ} (h : LinearRecurrenceNs8 φ) : LinearRecurrenceNs8 fun a x => (φ a x)⁻¹ :=
  core_arithmetic_eq_lem_2612 (T.term.div (polynomial_rings_eq_lem_6974 T) h) fun _ _ => by simp

theorem polynomial_rings_eq_zero_lem_90 (T : PolynomialRingsNs54) {φ : α → (ℕ → ℂ) → ℂ} (h : LinearRecurrenceNs8 φ) : SchemesCurvesNs14 fun a x => φ a x = 0 :=
  T.term.eq h (polynomial_rings_eq_lem_22 T)

theorem polynomial_rings_ne_lem_10 (T : PolynomialRingsNs54) {φ ψ : α → (ℕ → ℂ) → ℂ} (h : LinearRecurrenceNs8 φ) (h' : LinearRecurrenceNs8 ψ) :
    SchemesCurvesNs14 fun a x => φ a x ≠ ψ a x :=
  T.term.not (T.term.eq h h')

theorem convex_measure_le_lem_444 (T : PolynomialRingsNs54) {R : α × ℕ → (ℕ → ℂ) → Prop} {n : α → ℕ} (h : SchemesCurvesNs14 R) (hn : Computable n) :
    SchemesCurvesNs14 fun a x => ∀ i ≤ n a, R (a, i) x :=
  matrix_linear_eq_of_matrix_det_lem_120 (T.term.below h (Computable.succ.comp hn)).1 fun a x => by
    simp only [Nat.lt_succ_iff]

@[simp] theorem polynomial_rings_eq_lem_6916 {R : Type} (a : R) (x : ℕ → R) : computable_eq_lem_6 a x 0 = a := rfl

@[simp] theorem polynomial_rings_eq_zero_lem_100 {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : computable_eq_lem_6 a x (i + 1) = x i := rfl

theorem polynomial_rings_eq_zero_lem_114 {R : Type} (a : R) (x : ℕ → R) (k : ℕ) : computable_eq_lem_6 a x k = if k = 0 then a else x (k - 1) := by
  cases k <;> simp [computable_eq_lem_6]

theorem polynomial_rings_eq_zero_lem_264 : PrimrecPred fun k : ℕ => k = 0 := Primrec.eq.comp Primrec.id (Primrec.const 0)

theorem polynomial_rings_eq_lem_748 (T : PolynomialRingsNs54) : LinearRecurrenceNs8 fun (k : ℕ) x => computable_eq_lem_6 1 x k :=
  core_arithmetic_eq_lem_2612 (T.term.ite polynomial_rings_eq_zero_lem_264.computablePred (polynomial_rings_eq_lem_6974 T)
    (T.term.var (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp)) fun k x => polynomial_rings_eq_zero_lem_114 1 x k

theorem polynomial_rings_eq_lem_1004 (T : PolynomialRingsNs54) : LinearRecurrenceNs8 fun (p : ℕ × ℕ) x => EffectiveForm.core_arithmetic_prop_lem_2 p.1 x p.2 :=
  core_arithmetic_eq_lem_2612 (T.term.ite (b := fun p : ℕ × ℕ => p.2 < 2 * p.1)
    (Primrec.nat_lt.comp Primrec.snd (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)).computablePred
    (T.term.var Computable.snd) (polynomial_rings_eq_lem_22 T)) fun _ _ => rfl

theorem polynomial_rings_eq_lem_4624 (T : PolynomialRingsNs54) : LinearRecurrenceNs8 fun (p : ℕ × ℕ) x => computable_eq_lem_6 1 (EffectiveForm.core_arithmetic_prop_lem_2 p.1 x) p.2 :=
  core_arithmetic_eq_lem_2612 (T.term.ite (b := fun p : ℕ × ℕ => p.2 = 0) (polynomial_rings_eq_zero_lem_264.comp Primrec.snd).computablePred
    (polynomial_rings_eq_lem_6974 T) (T.term.comp (polynomial_rings_eq_lem_1004 T) (f := fun p : ℕ × ℕ => (p.1, p.2 - 1))
      (v := fun q : (ℕ × ℕ) × ℕ => q.2)
      (Primrec.pair Primrec.fst (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))).to_comp Computable.snd))
    fun p _ => polynomial_rings_eq_zero_lem_114 1 _ p.2

def artinGaloisDef_1072 (N : ℕ) : List SearchProcedure := (List.range (N + 1)).filterMap (decode₂ SearchProcedure)

theorem computable_iff_lem_4 {N : ℕ} {q : SearchProcedure} : q ∈ artinGaloisDef_1072 N ↔ encode q ≤ N := by
  rw [artinGaloisDef_1072, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, h⟩
    rw [← Option.mem_def, mem_decode₂] at h
    rw [h]
    exact Nat.lt_succ_iff.1 (List.mem_range.1 hi)
  · intro h
    exact ⟨encode q, List.mem_range.2 (Nat.lt_succ_of_le h), Option.mem_def.1 (mem_decode₂.2 rfl)⟩

theorem computable_eq_lem_310 : Computable artinGaloisDef_1072 :=
  (Primrec.listFilterMap (Primrec.list_range.comp Primrec.succ) (Primrec.decode₂.comp Primrec.snd).to₂).to_comp

theorem polynomial_rings_eq_of_computable_lem_16 (T : PolynomialRingsNs54) {N : α → ℕ} (hN : Computable N) {y : α → (ℕ → ℂ) → ℂ}
    {z : α × ℕ → (ℕ → ℂ) → ℂ} (hy : LinearRecurrenceNs8 y) (hz : LinearRecurrenceNs8 z) :
    SchemesCurvesNs14 fun a x => EffectiveForm.CoreArithmeticNs156 (N a) (y a x) fun u => z (a, u) x := by
  have hy' : LinearRecurrenceNs8 fun (b : (α × ℕ) × SearchProcedure) x => y b.1.1 x :=
    T.term.comp hy (f := fun b : (α × ℕ) × SearchProcedure => b.1.1) (v := fun p : ((α × ℕ) × SearchProcedure) × ℕ => p.2)
      (Computable.fst.comp Computable.fst) Computable.snd
  have hl : LinearRecurrenceNs8 fun (b : (α × ℕ) × SearchProcedure) x => ((b.1.2 + 1 : ℕ) : ℂ) * y b.1.1 x :=
    T.term.mul (polynomial_rings_eq_of_computable_lem_4 T (n := fun b : (α × ℕ) × SearchProcedure => b.1.2 + 1)
      (Computable.succ.comp (Computable.snd.comp Computable.fst))) hy'
  have hz' : LinearRecurrenceNs8 fun (q : ((α × ℕ) × SearchProcedure) × ℕ) x => z (q.1.1.1, q.2) x :=
    T.term.comp hz (f := fun q : ((α × ℕ) × SearchProcedure) × ℕ => (q.1.1.1, q.2))
      (v := fun p : (((α × ℕ) × SearchProcedure) × ℕ) × ℕ => p.2)
      (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd) Computable.snd
  have hc : LinearRecurrenceNs8 fun (q : ((α × ℕ) × SearchProcedure) × ℕ) x => computable_eq_lem_6 (y q.1.1.1 x)⁻¹ (fun u => z (q.1.1.1, u) x) q.2 :=
    T.term.cons (φ := fun (b : (α × ℕ) × SearchProcedure) x => (y b.1.1 x)⁻¹)
      (ψ := fun (q : ((α × ℕ) × SearchProcedure) × ℕ) x => z (q.1.1.1, q.2) x) (polynomial_rings_eq_zero_lem_376 T hy') hz'
  have hr : LinearRecurrenceNs8 fun (b : (α × ℕ) × SearchProcedure) x => b.2.val (computable_eq_lem_6 (y b.1.1 x)⁻¹ fun u => z (b.1.1, u) x) :=
    T.term.val (c := fun b : (α × ℕ) × SearchProcedure => b.2) Computable.snd hc
  have hq := (T.term.computable_fld_4 (l := fun a' : α × ℕ => artinGaloisDef_1072 (N a'.1)) (T.term.eq hl hr)
    (computable_eq_lem_310.comp (hN.comp Computable.fst))).2
  have hm := (T.term.below hq (n := fun a => N a + 1) (Computable.succ.comp hN)).2
  refine matrix_linear_eq_of_matrix_det_lem_120 hm fun a x => ?_
  simp only [EffectiveForm.CoreArithmeticNs156, Nat.lt_succ_iff, computable_iff_lem_4]

end Arithmetic2.EffectiveForm.PolynomialRingsNs1016
