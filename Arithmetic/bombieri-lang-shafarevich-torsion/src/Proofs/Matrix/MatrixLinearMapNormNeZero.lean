import Proofs.General.AuxModule57
import Proofs.MvPolynomial.MvpolyMatrix
import Proofs.Matrix.MatrixRingHomPrimeDefs
import Proofs.Matrix.MatrixRingHomAlgHom6
import Proofs.Norm.RingHomPrimeNorm2
import Proofs.NumberField.NumberFieldValuationPadicEq
import Proofs.MvPolynomial.MvpolyRingHomComplexMem
import Proofs.Polynomial.PolyMatrixRingHom4
import Proofs.MvPolynomial.MvpolyMatrixRingHom7
import Proofs.NumberField.NumberFieldMod12
import Proofs.Matrix.MatrixLinearMapFinsetEq

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : aux_sym_9092 n → k} {a a' b b' : aux_sym_9092 n}
open aux_sym_1701.MvpolyMatrixNs4

theorem aux_ne_zero_lem_628 {G : Type} [AddCommGroup G] {z z' : G → k} {w : k}
    (H : ∀ a b c d γ, a + b + c + d = 2 • γ → z a * z b * z c * z d = w * (z' a * z' b * z' c * z' d))
    (s : ∀ β, ∃ γ, z (β + 2 • γ) ≠ 0) : ∃ (c : k) (χ : G → k), c ≠ 0 ∧ χ 0 = 1 ∧
      (∀ x y, χ (x + y) = χ x * χ y) ∧ (∀ x, χ x ^ 2 = 1) ∧ ∀ β, z β = c * χ β * z' β := by
  choose γ s using s
  have e := fun β => H _ _ _ _ (2 • (β + 2 • γ β)) (show β + 2 • γ β + (β + 2 • γ β) + (β + 2 • γ β) +
    (β + 2 • γ β) = _ by module)
  have s' : ∀ β, z' (β + 2 • γ β) ≠ 0 := fun β o => by simpa [o, s β] using e β
  obtain ⟨ρ, r⟩ : ∃ ρ : G → k, ∀ β, z (β + 2 • γ β) = ρ β * z' (β + 2 • γ β) :=
    ⟨_, fun β => (div_mul_cancel₀ _ (s' β)).symm⟩
  have r₀ : ∀ β, ρ β ≠ 0 := fun β => left_ne_zero_of_mul (r β ▸ s β)
  have q : ∀ a b c d δ, a + b + c + d = 2 • δ → ρ a * ρ b * ρ c * ρ d = w := fun a b c d δ u => by
    have := H _ _ _ _ (δ + γ a + γ b + γ c + γ d) (show a + 2 • γ a + (b + 2 • γ b) + (c + 2 • γ c) +
      (d + 2 • γ d) = _ by linear_combination (norm := module) u)
    simp only [r] at this
    refine mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (s' a) (s' b)) (s' c)) (s' d)) ?_
    linear_combination this
  have o := r₀ 0
  refine ⟨ρ 0, fun x => ρ x / ρ 0, o, div_self o, fun x y => ?_, fun x => ?_, fun β => ?_⟩
  · field_simp
    refine mul_right_cancel₀ (mul_ne_zero (r₀ (x + y)) o) ?_
    linear_combination q (x + y) (x + y) 0 0 (x + y) (by module) - q x y (x + y) 0 (x + y) (by module)
  · field_simp
    refine mul_right_cancel₀ (mul_ne_zero o o) ?_
    linear_combination q x x 0 0 x (by module) - q 0 0 0 0 0 (by module)
  · have := H _ _ _ _ (2 • β + 3 • γ β) (show β + 2 • γ β + (β + 2 • γ β) + (β + 2 • γ β) + β = _ by
      module)
    rw [r, ← q β β β β (2 • β) (by module)] at this
    rw [mul_div_cancel₀ _ o]
    refine mul_right_cancel₀ (pow_ne_zero 3 (mul_ne_zero (r₀ β) (s' β))) ?_
    linear_combination this

theorem aux_eq_lem_15850 (x y : (n → ℤ) × (n → ℤ)) : aux_sym_7502 (x + y) = aux_sym_7502 x + aux_sym_7502 y := by ext i <;> simp [aux_sym_7502]

theorem aux_mem_lem_2371 (x : (n → ℤ) × (n → ℤ)) : aux_sym_7502 x ∈ AuxStruct291 n := aux_iff_lem_550.2 ⟨x, rfl⟩

theorem aux_eq_lem_6428 (l : (n → ℤ) × (n → ℤ)) (i : n) : aux_sym_4960 (aux_sym_7502 (Pi.single i 1, 0)) (aux_sym_7502 l) = l.2 i ∧
    aux_sym_4960 (aux_sym_7502 (0, Pi.single i 1)) (aux_sym_7502 l) = (-l.1 i : ℤ) := by
  simp [aux_sym_4960, aux_sym_7502, dotProduct, Pi.single_apply]

theorem aux_eq_lem_10678 (h : AuxNs5024 2 E θ) {χ : (n → ℤ) × (n → ℤ) → k} (h₀ : χ 0 = 1)
    (h₁ : ∀ x y, χ (x + y) = χ x * χ y) (h₂ : ∀ x, χ x ^ 2 = 1) :
    ∃ l, ∀ x, χ x = E (aux_sym_4960 (aux_sym_7502 x) (aux_sym_7502 l)) := by
  classical
  let l : (n → ℤ) × (n → ℤ) := (fun i => if χ (0, Pi.single i 1) = 1 then 0 else -1,
    fun i => if χ (Pi.single i 1, 0) = 1 then 0 else 1)
  have ad : ∀ x y, E (aux_sym_4960 (aux_sym_7502 (x + y)) (aux_sym_7502 l)) = E (aux_sym_4960 (aux_sym_7502 x) (aux_sym_7502 l)) * E (aux_sym_4960 (aux_sym_7502 y) (aux_sym_7502 l)) :=
    fun x y => by rw [← h.add, aux_eq_lem_15850, aux_eq_lem_9959, aux_eq_lem_9959, aux_eq_lem_9959, map_add, LinearMap.add_apply]
  have z : E (aux_sym_4960 (aux_sym_7502 0) (aux_sym_7502 l)) = 1 := by simp [aux_sym_4960, aux_sym_7502, dotProduct, aux_sym_3256 h]
  let P : AddSubgroup ((n → ℤ) × (n → ℤ)) :=
    { carrier := {x | χ x = E (aux_sym_4960 (aux_sym_7502 x) (aux_sym_7502 l))}
      zero_mem' := h₀.trans z.symm
      add_mem' := fun {x y} a b => (h₁ x y).trans (by rw [ad, ← a, ← b])
      neg_mem' := fun {x} a => mul_left_cancel₀ (aux_ne_zero_lem_626 h (aux_sym_4960 (aux_sym_7502 x) (aux_sym_7502 l))) (by
        rw [← ad, ← a, ← h₁, add_neg_cancel, h₀, z]) }
  have u : ∀ x, χ x = E (if χ x = 1 then 0 else 1) := fun x => by
    split_ifs with c
    · rw [c, aux_sym_3256 h]
    · rw [h.one, (sq_eq_one_iff.1 (h₂ x)).resolve_left c]
  refine ⟨l, fun x => show x ∈ P from ?_⟩
  rw [show x = ∑ i, x.1 i • (Pi.single i 1, 0) + ∑ i, x.2 i • (0, Pi.single i 1) by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]]
  refine add_mem (sum_mem fun i _ => zsmul_mem ((u _).trans (congrArg E ?_)) _)
    (sum_mem fun i _ => zsmul_mem ((u _).trans (congrArg E ?_)) _)
  · rw [(aux_eq_lem_6428 l i).1]
    simp [l]
  · rw [(aux_eq_lem_6428 l i).2]
    split_ifs with c <;> simp [l, c]

theorem aux_eq_lem_12205 (h : AuxNs5024 2 E θ) (A β : aux_sym_9092 n) {l} (hl : l ∈ AuxStruct291 n) :
    T E θ A (β + l) = E (l.1 ⬝ᵥ l.2 + aux_sym_4960 β l) * T E θ A β ∧
      T E θ (A + l) β = E (l.1 ⬝ᵥ l.2 + aux_sym_4960 A l) * E (2 * aux_sym_4960 β l) * T E θ A β := by
  rw [T, T, T, ← add_assoc, add_right_comm A l, h.aux_sym_5201 _ l hl]
  simp only [← mul_assoc, ← h.add, aux_eq_lem_9959, map_add, LinearMap.add_apply, aux_eq_lem_6906 l A]
  constructor <;> congr 2 <;> ring

theorem aux_iff_lem_1666 (h : aux_sym_4644 E θ) (h' : aux_sym_4644 E θ') : aux_sym_7730 E θ θ' a a' ↔ ∃ c, c ≠ 0 ∧
    ∀ β, 4 • β ∈ AuxStruct291 n → T E θ (4 • a) β = c * T E θ' (4 • a') β := by
  refine exists_congr fun c => and_congr_right' ?_
  refine ⟨fun e β m => ?_, fun e => funext fun b => e _ (aux_mem_lem_1292 four_ne_zero b)⟩
  obtain ⟨z, hz⟩ := aux_iff_lem_550.1 m
  obtain ⟨b, l, -⟩ := aux_lem_30983 four_ne_zero hz
  rw [← add_sub_cancel (aux_sym_9366 b) β, (aux_eq_lem_12205 h.aux_sym_2332 _ _ l).1, (aux_eq_lem_12205 h'.aux_sym_2332 _ _ l).1, mul_left_comm]
  exact congrArg _ (congrFun e b)

theorem aux_sym_7730.aux_sym_169 : aux_sym_7730 E θ θ a a := ⟨1, one_ne_zero, (one_smul _ _).symm⟩

theorem aux_sym_7730.symm (p : aux_sym_7730 E θ θ' a a') : aux_sym_7730 E θ' θ a' a :=
  let ⟨c, u, v⟩ := p
  ⟨(c⁻¹ : k), inv_ne_zero u, by rw [v, inv_smul_smul₀ u]⟩

theorem aux_sym_7730.trans {h_step_28066} (p : aux_sym_7730 E θ θ' a a') (q : aux_sym_7730 E θ' h_step_28066 a' b) : aux_sym_7730 E θ h_step_28066 a b :=
  let ⟨c, u, v⟩ := p
  let ⟨d, x, y⟩ := q
  ⟨c * d, mul_ne_zero u x, by rw [v, y, smul_smul]⟩

theorem aux_mem_lem_2568 {i j : ℕ} (h : 2 ^ i • a ∈ AuxStruct291 n) (l : i ≤ j) : 2 ^ j • a ∈ AuxStruct291 n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add, mul_comm, mul_smul]
  exact nsmul_mem h _

theorem aux_sym_2073.add (h : aux_sym_2073 a) (h' : aux_sym_2073 b) : aux_sym_2073 (a + b) :=
  let ⟨i, u⟩ := h
  let ⟨j, v⟩ := h'
  ⟨i + j, by rw [smul_add]; exact add_mem (aux_mem_lem_2568 u le_self_add) (aux_mem_lem_2568 v le_add_self)⟩

theorem aux_sym_2073.aux_sym_191 (h : aux_sym_2073 a) : aux_sym_2073 (-a) := h.imp fun _ u => by rw [smul_neg]; exact neg_mem u

theorem aux_sym_2073.smul (h : aux_sym_2073 a) (m : ℕ) : aux_sym_2073 (m • a) :=
  h.imp fun _ u => by rw [smul_comm]; exact nsmul_mem u m

theorem aux_ne_zero_lem_1090 (h : aux_sym_4644 E θ) (s : aux_sym_5458 θ) (d : aux_sym_2073 a) (x : (n → ℤ) × (n → ℤ)) :
    ∃ y, T E θ a ((4 : ℚ)⁻¹ • aux_sym_7502 (x + 2 • y)) ≠ 0 := by
  obtain ⟨b, u, v⟩ := s (a + (4 : ℚ)⁻¹ • aux_sym_7502 x) (d.add ⟨2, by
    convert aux_mem_lem_2371 x using 1
    module⟩)
  obtain ⟨y, hy⟩ := aux_iff_lem_550.1 u
  refine ⟨y, mul_ne_zero (aux_ne_zero_lem_626 h.aux_sym_2332 _) ?_⟩
  convert v using 2
  rw [two_smul, aux_eq_lem_15850, aux_eq_lem_15850, ← hy]
  module

theorem aux_mem_lem_36 (x : (n → ℤ) × (n → ℤ)) : 4 • (4 : ℚ)⁻¹ • aux_sym_7502 x ∈ AuxStruct291 n := by
  convert aux_mem_lem_2371 x using 1
  module

theorem aux_ne_zero_lem_414 (h : AuxNs5024 2 E θ) (A : aux_sym_9092 n) (l : (n → ℤ) × (n → ℤ)) : ∃ c, c ≠ 0 ∧ ∀ x,
    T E θ (A + 2 • aux_sym_7502 l) ((4 : ℚ)⁻¹ • aux_sym_7502 x) = c * E (aux_sym_4960 (aux_sym_7502 x) (aux_sym_7502 l)) * T E θ A ((4 : ℚ)⁻¹ • aux_sym_7502 x) := by
  refine ⟨_, aux_ne_zero_lem_626 h ((2 • aux_sym_7502 l).1 ⬝ᵥ (2 • aux_sym_7502 l).2 + aux_sym_4960 A (2 • aux_sym_7502 l)), fun x => (aux_eq_lem_12205 h _ _ (nsmul_mem (aux_mem_lem_2371 l) 2)).2.trans ?_⟩
  congr 3
  simp only [aux_eq_lem_9959, map_smul, two_smul, map_add, LinearMap.smul_apply, smul_eq_mul]
  ring

theorem aux_eq_lem_8240 (h : aux_sym_4644 E θ) (h' : aux_sym_4644 E θ') (t : (2 : k) ≠ 0) {c c₀ : k} {x y z w : aux_sym_9092 n}
    (p : ∀ b : aux_sym_6119 n 4, T E θ (4 • (-(2 • a : aux_sym_9092 n))) (aux_sym_9366 b) = c * T E θ' (4 • (-(2 • a' : aux_sym_9092 n))) (aux_sym_9366 b))
    (o : ∀ b : aux_sym_6119 n 4, T E θ 0 (aux_sym_9366 b) = c₀ * T E θ' 0 (aux_sym_9366 b)) (hx : 4 • x ∈ AuxStruct291 n) (hy : 4 • y ∈ AuxStruct291 n)
    (hz : 4 • z ∈ AuxStruct291 n) (hw : 4 • w ∈ AuxStruct291 n) (q : 2 • (x + y + z + -w) ∈ AuxStruct291 n) :
    T E θ (4 • a) x * T E θ (4 • a) y * T E θ (4 • a) z * T E θ (4 • a) w = c₀ ^ 3 * c *
      (T E θ' (4 • a') x * T E θ' (4 • a') y * T E θ' (4 • a') z * T E θ' (4 • a') w) := by
  obtain ⟨κ, ι, r⟩ := aux_sym_4782 E ![x, y, z, -w] (fun j => by
    fin_cases j
    exacts [hx, hy, hz, show 4 • -w ∈ _ by rw [smul_neg]; exact neg_mem hw])
    (by rw [Fin.sum_univ_four]; exact q)
  have m : ∀ A : aux_sym_9092 n, ∑ j, ![A, A, A, -A] j = 2 • A := fun A => by
    rw [Fin.sum_univ_four]
    change A + A + A + -A = _
    module
  have g : ∀ A : aux_sym_9092 n, 4 • (-(2 • A : aux_sym_9092 n)) = -(4 • A : aux_sym_9092 n) - 4 • A := fun A => by module
  rw [g, g] at p
  generalize 4 • a = A at p ⊢
  generalize 4 • a' = A' at p ⊢
  have r₁ := r θ h _ _ (m A)
  have r₂ := r θ' h' _ _ (m A')
  simp only [Fin.prod_univ_four, cons_val, aux_eq_lem_11060 h.aux_sym_2332, aux_eq_lem_11060 h'.aux_sym_2332, sub_self, p, o] at r₁ r₂
  refine mul_left_cancel₀ (pow_ne_zero (Fintype.card n) t) ?_
  rw [r₁, mul_left_comm, r₂, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

variable (h : aux_sym_4644 E θ) (h' : aux_sym_4644 E θ') (t : (2 : k) ≠ 0) (s : aux_sym_5458 θ) (s' : aux_sym_5458 θ') (o : aux_sym_7730 E θ θ' 0 0)
include h t s

theorem aux_sym_7730.inj (d : aux_sym_2073 a) (p : aux_sym_7730 E θ θ a 0) : a ∈ AuxStruct291 n := by
  obtain ⟨j, hj⟩ := d
  induction j generalizing a with
  | zero => simpa using hj
  | succ j ih =>
  obtain ⟨l, hl⟩ := aux_iff_lem_550.1 (ih (a := a + a) (by
    simpa using aux_sym_7730.add h h t s s .aux_sym_169 ⟨_, hj⟩ ⟨_, hj⟩ p p) (by rwa [← two_smul ℕ, smul_smul]))
  obtain ⟨c, -, p⟩ := (aux_iff_lem_1666 h h).1 p
  obtain ⟨d, d₀, q⟩ := aux_ne_zero_lem_414 h.aux_sym_2332 0 l
  rw [show 4 • a = 0 + 2 • aux_sym_7502 l by rw [← hl]; module, smul_zero] at p
  have ev : ∀ x, d * E (aux_sym_4960 (aux_sym_7502 x) (aux_sym_7502 l)) = c := fun x => by
    obtain ⟨y, u⟩ := aux_ne_zero_lem_1090 h s (a := 0) ⟨0, by simp⟩ x
    rw [← mul_right_cancel₀ u ((q _).symm.trans (p _ (aux_mem_lem_36 _))), show aux_sym_4960 (aux_sym_7502 (x + 2 • y)) (aux_sym_7502 l) =
      aux_sym_4960 (aux_sym_7502 x) (aux_sym_7502 l) + 2 * (y.1 ⬝ᵥ l.2 - y.2 ⬝ᵥ l.1 : ℤ) by
        simp [aux_sym_4960, aux_sym_7502, dotProduct, add_mul, Finset.sum_add_distrib, mul_sub, Finset.mul_sum, mul_assoc]
        ring, h.aux_sym_2332.add, aux_eq_lem_5100 h.aux_sym_2332, mul_one]
  have one : ∀ x (z : ℤ), aux_sym_4960 (aux_sym_7502 x) (aux_sym_7502 l) = z → 2 ∣ z := fun x z e => by_contra fun u => by
    have := mul_left_cancel₀ d₀ ((ev x).trans (ev 0).symm)
    obtain ⟨w, rfl⟩ : ∃ w, z = 2 * w + 1 := ⟨z / 2, by omega⟩
    rw [e, show aux_sym_4960 (aux_sym_7502 0) (aux_sym_7502 l) = 0 by simp [aux_sym_4960, aux_sym_7502, dotProduct], aux_sym_3256 h.aux_sym_2332] at this
    push_cast at this
    rw [h.aux_sym_2332.add, aux_eq_lem_5100 h.aux_sym_2332, h.aux_sym_2332.one] at this
    exact t (by linear_combination -this)
  choose u hu using fun i => one (0, Pi.single i (-1)) (l.1 i) (by
    simp [aux_sym_4960, aux_sym_7502, dotProduct, Pi.single_apply])
  choose v aux_sym_6589 using fun i => one (Pi.single i 1, 0) (l.2 i) (by
    simp [aux_sym_4960, aux_sym_7502, dotProduct, Pi.single_apply])
  refine aux_iff_lem_550.2 ⟨(u, v), ?_⟩
  ext i
  · have := congrFun (congrArg Prod.fst hl) i
    simp [aux_sym_7502, hu] at this ⊢
    linarith
  · have := congrFun (congrArg Prod.snd hl) i
    simp [aux_sym_7502, aux_sym_6589] at this ⊢
    linarith

include h' s' o

theorem aux_sym_7730.aux_sym_8482 (d : aux_sym_2073 a) (p : aux_sym_7730 E θ θ' (2 • a) (2 • a')) :
    ∃ l, 2 • l ∈ AuxStruct291 n ∧ aux_sym_7730 E θ θ' a (a' + l) := by
  obtain ⟨c, -, p⟩ := p.aux_sym_191 h h'
  obtain ⟨c₀, -, o⟩ := o
  obtain ⟨e, χ, e₀, χ₀, χ₁, χ₂, u⟩ := aux_ne_zero_lem_628 (w := c₀ ^ 3 * c)
    (z := fun x => T E θ (4 • a) ((4 : ℚ)⁻¹ • aux_sym_7502 x)) (z' := fun x => T E θ' (4 • a') ((4 : ℚ)⁻¹ • aux_sym_7502 x))
    (fun x y z w γ q => aux_eq_lem_8240 h h' t (congrFun p) (fun b => by
      simpa only [aux_sym_10744, T, smul_zero, Pi.smul_apply, smul_eq_mul] using congrFun o b) (aux_mem_lem_36 x) (aux_mem_lem_36 y) (aux_mem_lem_36 z) (aux_mem_lem_36 w) (by
      have := congrArg aux_sym_7502 q
      rw [two_smul] at this
      simp only [aux_eq_lem_15850] at this
      convert sub_mem (aux_mem_lem_2371 γ) (aux_mem_lem_2371 w) using 1
      linear_combination (norm := module) (2 : ℚ)⁻¹ • this)) (aux_ne_zero_lem_1090 h s (d.smul 4))
  obtain ⟨l, hl⟩ := aux_eq_lem_10678 h.aux_sym_2332 χ₀ χ₁ χ₂
  obtain ⟨f, f₀, q⟩ := aux_ne_zero_lem_414 h'.aux_sym_2332 (4 • a') l
  refine ⟨(2 : ℚ)⁻¹ • aux_sym_7502 l, by
    rw [show 2 • (2 : ℚ)⁻¹ • aux_sym_7502 l = aux_sym_7502 l by module]; exact aux_mem_lem_2371 l, (aux_iff_lem_1666 h h').2
    ⟨e / f, div_ne_zero e₀ f₀, fun β m => ?_⟩⟩
  obtain ⟨x, hx⟩ := aux_iff_lem_550.1 m
  obtain rfl : β = (4 : ℚ)⁻¹ • aux_sym_7502 x := by rw [← hx]; module
  rw [show 4 • (a' + (2 : ℚ)⁻¹ • aux_sym_7502 l) = 4 • a' + 2 • aux_sym_7502 l by module, q, ← hl]
  refine (u x).trans ?_
  field_simp

theorem aux_mem_lem_913 (j : ℕ) : ∀ a : aux_sym_9092 n, 2 ^ j • a ∈ AuxStruct291 n → ∃ a', 2 ^ j • a' ∈ AuxStruct291 n ∧ aux_sym_7730 E θ θ' a a' := by
  induction j with
  | zero => exact fun a m => ⟨0, by simp, o.aux_sym_5201 h h' (by simpa using m) (by simp)⟩
  | succ j ih =>
    intro a m
    obtain ⟨b, u, v⟩ := ih (2 • a) (by rwa [smul_smul])
    obtain ⟨b, rfl⟩ : ∃ b', b = 2 • b' := ⟨(2 : ℚ)⁻¹ • b, by module⟩
    obtain ⟨l, x, y⟩ := aux_sym_7730.aux_sym_8482 h h' t s s' o ⟨_, m⟩ v
    refine ⟨_, ?_, y⟩
    rw [pow_succ, mul_smul, smul_add, smul_add]
    exact add_mem u (nsmul_mem x _)

theorem aux_mem_lem_285 (d : aux_sym_2073 a) (d' : aux_sym_2073 a') (d'' : aux_sym_2073 b') (p : aux_sym_7730 E θ θ' a a') (q : aux_sym_7730 E θ θ' a b') :
    a' - b' ∈ AuxStruct291 n := by
  have := aux_sym_7730.add h h' t s s' o d d.aux_sym_191 p (q.aux_sym_191 h h')
  rw [add_neg_cancel] at this
  rw [sub_eq_add_neg]
  exact (this.symm.trans o).inj h' t s' (d'.add d''.aux_sym_191)

theorem matrix_mem_lem (j : ℕ) : ∃ A : Matrix (n ⊕ n) (n ⊕ n) ℤ, ∀ a : aux_sym_9092 n, 2 ^ j • a ∈ AuxStruct291 n →
    2 ^ j • aux_sym_3042 A a ∈ AuxStruct291 n ∧ aux_sym_7730 E θ θ' a (aux_sym_3042 A a) := by
  let Γ : AddSubgroup (aux_sym_9092 n × aux_sym_9092 n) :=
    { carrier := {x | 2 ^ j • x.1 ∈ AuxStruct291 n ∧ 2 ^ j • x.2 ∈ AuxStruct291 n ∧ aux_sym_7730 E θ θ' x.1 x.2}
      zero_mem' := ⟨by simp, by simp, o⟩
      add_mem' := fun u v => ⟨by simpa using add_mem u.1 v.1, by simpa using add_mem u.2.1 v.2.1,
        aux_sym_7730.add h h' t s s' o ⟨_, u.1⟩ ⟨_, v.1⟩ u.2.2 v.2.2⟩
      neg_mem' := fun u => ⟨by simpa using u.1, by simpa using u.2.1, u.2.2.aux_sym_191 h h'⟩ }
  let ε : n ⊕ n → (n → ℤ) × (n → ℤ) := Sum.elim (fun i => (Pi.single i 1, 0)) fun i => (0, Pi.single i 1)
  have aux_sym_3308 : ∀ {a : aux_sym_9092 n}, 2 ^ j • a ∈ AuxStruct291 n ↔ ∃ x, a = ((2 : ℚ) ^ j)⁻¹ • aux_sym_7502 x := fun {a} =>
    aux_iff_lem_550.trans (exists_congr fun x => by
      rw [eq_inv_smul_iff₀ (by positivity), ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow, Nat.cast_ofNat])
  choose b b₁ b₂ using fun i => aux_mem_lem_913 h h' t s s' o j _ (aux_sym_3308.2 ⟨ε i, rfl⟩)
  choose z hz using fun i => aux_sym_3308.1 (b₁ i)
  refine ⟨of fun i i' => Sum.elim (z i').1 (z i').2 i, fun a m => ?_⟩
  obtain ⟨x, rfl⟩ := aux_sym_3308.1 m
  have := Γ.sum_mem (t := Finset.univ) fun i _ => Γ.zsmul_mem
    (x := (((2 : ℚ) ^ j)⁻¹ • aux_sym_7502 (ε i), b i)) ⟨aux_sym_3308.2 ⟨_, rfl⟩, b₁ i, b₂ i⟩ (Sum.elim x.1 x.2 i)
  refine And.right (show (_, _) ∈ Γ from ?_)
  convert this using 1
  ext i <;> simp [Prod.fst_sum, Prod.snd_sum, aux_sym_7502, ε, aux_sym_3042, hz, mulVec, dotProduct, Pi.single_apply,
    mul_comm, mul_left_comm, mul_assoc]

theorem aux_sym_2534 (j : ℕ) : ∃ A B : Matrix (n ⊕ n) (n ⊕ n) ℤ, ∀ a : aux_sym_9092 n, 2 ^ j • a ∈ AuxStruct291 n →
    aux_sym_3042 B (aux_sym_3042 A a) - a ∈ AuxStruct291 n ∧ ∀ a', aux_sym_2073 a' → (aux_sym_7730 E θ θ' a a' ↔ a' - aux_sym_3042 A a ∈ AuxStruct291 n) := by
  obtain ⟨A, hA⟩ := matrix_mem_lem h h' t s s' o j
  obtain ⟨B, hB⟩ := matrix_mem_lem h' h t s' s o.symm j
  refine ⟨A, B, fun a m => ?_⟩
  obtain ⟨u, v⟩ := hA a m
  obtain ⟨x, y⟩ := hB _ u
  exact ⟨aux_mem_lem_285 h' h t s' s o.symm ⟨_, u⟩ ⟨_, x⟩ ⟨_, m⟩ y v.symm, fun a' d =>
    ⟨fun p => aux_mem_lem_285 h h' t s s' o ⟨_, m⟩ d ⟨_, u⟩ p v, fun l => v.aux_sym_5201 h h' (by simp) l⟩⟩

end aux_sym_4240.K

end
