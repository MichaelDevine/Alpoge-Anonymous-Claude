import Proofs.PolynomialRings.SearchHeightsComputabilityCoreArithmeticEq

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial V.SchemeSetting Encodable

namespace PolynomialRingsComputabilityNs

def polynomialRingsDef_542 (v : ℕ → ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then 2 * v (j / 2) else j

def polynomialRingsDef_320 (e : ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then j else 2 * Nat.pair e (j / 2) + 1

def polynomialRingsDef_718 (e : ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then j else 2 * (1 + Nat.pair e (j / 2 + 1)) + 1

def polynomialRingsDef_976 (e : ℕ) : ℕ := 2 * (1 + Nat.pair e 0) + 1

def polynomialRingsDef_960 : ℕ → ℕ := fun j => if j % 4 = 0 then j / 2 else if j % 4 = 2 then j - 1 else 2 * j + 1

def polynomialRingsDef_242 (E : List SearchProcedure) (e : ℕ) : List SearchProcedure := E.map fun c => pre (polynomialRingsDef_976 e) (core_arithmetic_eq_lem_22754 (polynomialRingsDef_718 e) c)

def polynomialRingsDef_656 (l : List ℕ) : SearchProcedure := (l.map fun e => (false, [1, polynomialRingsDef_976 e])) ++ [(true, [])]

theorem zmod_exists_lem_20 (x y : ℕ → ℂ) : coreArithmeticDef_1216 x y 1 = y 0 := core_arithmetic_eq_zero_lem_388 x y 0

theorem abs_eq_lem_904 (v : ℕ → ℕ) (x y : ℕ → ℂ) : coreArithmeticDef_1216 x y ∘ polynomialRingsDef_542 v = coreArithmeticDef_1216 (fun i => x (v i)) y := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have e : 2 * k / 2 = k := by omega
    have h : polynomialRingsDef_542 v (2 * k) = 2 * v k := by simp only [polynomialRingsDef_542, e]; split_ifs <;> omega
    simp only [Function.comp_apply, h, core_arithmetic_eq_lem_16074]
  · have h : polynomialRingsDef_542 v (2 * k + 1) = 2 * k + 1 := by simp only [polynomialRingsDef_542]; split_ifs <;> omega
    simp only [Function.comp_apply, h, core_arithmetic_eq_zero_lem_388]

theorem abs_eq_lem_718 (e : ℕ) (x y : ℕ → ℂ) : coreArithmeticDef_1216 x y ∘ polynomialRingsDef_320 e = coreArithmeticDef_1216 x fun j => y (Nat.pair e j) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h : polynomialRingsDef_320 e (2 * k) = 2 * k := by simp only [polynomialRingsDef_320]; split_ifs <;> omega
    simp only [Function.comp_apply, h, core_arithmetic_eq_lem_16074]
  · have d : (2 * k + 1) / 2 = k := by omega
    have h : polynomialRingsDef_320 e (2 * k + 1) = 2 * Nat.pair e k + 1 := by simp only [polynomialRingsDef_320, d]; split_ifs <;> omega
    simp only [Function.comp_apply, h, core_arithmetic_eq_zero_lem_388]

theorem polynomial_rings_eq_lem_1306 (e : ℕ) (x y : ℕ → ℂ) :
    coreArithmeticDef_1216 x y ∘ polynomialRingsDef_718 e = coreArithmeticDef_1216 x fun j => y (1 + Nat.pair e (j + 1)) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h : polynomialRingsDef_718 e (2 * k) = 2 * k := by simp only [polynomialRingsDef_718]; split_ifs <;> omega
    simp only [Function.comp_apply, h, core_arithmetic_eq_lem_16074]
  · have d : (2 * k + 1) / 2 = k := by omega
    have h : polynomialRingsDef_718 e (2 * k + 1) = 2 * (1 + Nat.pair e (k + 1)) + 1 := by
      simp only [polynomialRingsDef_718, d]; split_ifs <;> omega
    simp only [Function.comp_apply, h, core_arithmetic_eq_zero_lem_388]

theorem polynomial_rings_eq_lem_6500 (e : ℕ) (x y : ℕ → ℂ) : coreArithmeticDef_1216 x y (polynomialRingsDef_976 e) = y (1 + Nat.pair e 0) := core_arithmetic_eq_zero_lem_388 _ _ _

theorem abs_eq_lem_1086 (x y w : ℕ → ℂ) : coreArithmeticDef_1216 x (coreArithmeticDef_1216 y w) ∘ polynomialRingsDef_960 = coreArithmeticDef_1216 (coreArithmeticDef_1216 x y) w := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have h : polynomialRingsDef_960 (2 * (2 * i)) = 2 * i := by simp only [polynomialRingsDef_960]; split_ifs <;> omega
      simp only [Function.comp_apply, h, core_arithmetic_eq_lem_16074]
    · have h : polynomialRingsDef_960 (2 * (2 * i + 1)) = 2 * (2 * i) + 1 := by simp only [polynomialRingsDef_960]; split_ifs <;> omega
      simp only [Function.comp_apply, h, core_arithmetic_eq_lem_16074, core_arithmetic_eq_zero_lem_388]
  · have h : polynomialRingsDef_960 (2 * k + 1) = 2 * (2 * k + 1) + 1 := by simp only [polynomialRingsDef_960]; split_ifs <;> omega
    simp only [Function.comp_apply, h, core_arithmetic_eq_zero_lem_388]

theorem polynomial_rings_iff_lem_182 (E : List SearchProcedure) (e : ℕ) (z : ℕ → ℂ) :
    IsSaturated (polynomialRingsDef_242 E e) z ↔ ∀ c ∈ E, z (polynomialRingsDef_976 e) * c.val (z ∘ polynomialRingsDef_718 e) = 0 := by
  simp only [IsSaturated, polynomialRingsDef_242, List.forall_mem_map, polynomial_rings_eq_lem_6414, polynomial_rings_eq_lem_3810]

theorem polynomial_rings_eq_lem_2420 (l : List ℕ) (z : ℕ → ℂ) :
    (polynomialRingsDef_656 l).val z = z 1 * (l.map fun e => z (polynomialRingsDef_976 e)).sum - 1 := by
  induction l with
  | nil => simp [polynomialRingsDef_656, SearchProcedure.val]
  | cons e l ih =>
    simp only [polynomialRingsDef_656, SearchProcedure.val, List.map_cons, List.cons_append, List.sum_cons] at ih ⊢
    rw [ih]; simp; ring

theorem polynomial_rings_eq_lem_1366 {β : Type} (l : List β) (b : β) {d : ∀ b', Decidable (b' = b)} :
    (l.map fun b' => @ite ℂ (b' = b) (d b') 1 0).sum = ((l.filter fun b' => @decide (b' = b) (d b')).length : ℂ) := by
  induction l with
  | nil => simp
  | cons h t ih =>
    by_cases hb : h = b
    · simp [hb, ih]; ring
    · simp [hb, ih]

theorem polynomial_rings_prop_lem_1352 {α : Type} [Primcodable α] {R S : α → (ℕ → ℂ) → Prop} (hR : LinearRecurrenceNs10 R)
    (h : ∀ a x, R a x ↔ S a x) : LinearRecurrenceNs10 S := by
  obtain ⟨E, hE, h_le_hyp_1800⟩ := hR
  exact ⟨E, hE, fun a x => (h a x).symm.trans (h_le_hyp_1800 a x)⟩

section Computability

variable {γ : Type} [Primcodable γ]

theorem polynomial_rings_eq_of_computable_lem_2 {v : γ × ℕ → ℕ} (core_arithmetic_eq_lem_15176 : Computable v) :
    Computable fun p : γ × ℕ => polynomialRingsDef_542 (fun i => v (p.1, i)) p.2 := by
  simp only [polynomialRingsDef_542]
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_590 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computable_eq_lem_696 {k : γ → ℕ} (hk : Computable k) : Computable fun p : γ × ℕ => polynomialRingsDef_320 (k p.1) p.2 := by
  simp only [polynomialRingsDef_320]
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_590 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computable_eq_lem_1008 {k : γ → ℕ} (hk : Computable k) : Computable fun p : γ × ℕ => polynomialRingsDef_718 (k p.1) p.2 := by
  simp only [polynomialRingsDef_718]
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_590 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem polynomial_rings_eq_of_computable_lem_10 : Computable fun p : γ × ℕ => polynomialRingsDef_960 p.2 := by
  simp only [polynomialRingsDef_960]
  exact LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_590 (by fun_prop) (by fun_prop)) (by fun_prop)
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_590 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))

end Computability

end PolynomialRingsComputabilityNs

end Arithmetic2.SearchHeights
