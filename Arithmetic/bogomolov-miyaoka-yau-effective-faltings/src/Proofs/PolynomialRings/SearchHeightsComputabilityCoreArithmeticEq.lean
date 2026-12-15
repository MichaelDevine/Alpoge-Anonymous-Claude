import Proofs.LinearRecurrence.SearchHeightsLinearRecurrenceNat
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatIdPart2

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial V.SchemeSetting

namespace PolynomialRingsComputabilityNs

def core_arithmetic_eq_lem_22754 (ρ : ℕ → ℕ) (c : SearchProcedure) : SearchProcedure := c.map fun m => (m.1, m.2.map ρ)

def pre (t : ℕ) (c : SearchProcedure) : SearchProcedure := c.map fun m => (m.1, t :: m.2)

def mvpoly_poly_eq_lem : SearchProcedure := [(false, [])]

def IsSaturated (E : List SearchProcedure) (z : ℕ → ℂ) : Prop := ∀ c ∈ E, c.val z = 0

theorem polynomial_rings_eq_lem_3810 {R : Type} [CommRing R] (ρ : ℕ → ℕ) (c : SearchProcedure) (z : ℕ → R) :
    (core_arithmetic_eq_lem_22754 ρ c).val z = c.val (z ∘ ρ) := by
  simp [core_arithmetic_eq_lem_22754, SearchProcedure.val, Function.comp_def]

theorem polynomial_rings_eq_lem_6414 {R : Type} [CommRing R] (t : ℕ) (c : SearchProcedure) (z : ℕ → R) :
    (pre t c).val z = z t * c.val z := by
  induction c with
  | nil => simp [pre, SearchProcedure.val]
  | cons m c ih =>
    simp only [pre, SearchProcedure.val, List.map_cons, List.sum_cons, List.prod_cons] at ih ⊢
    rw [ih]; ring

theorem matrix_linear_eq_lem_12576 {R : Type} [CommRing R] (p q : SearchProcedure) (z : ℕ → R) :
    (p ++ q).val z = p.val z + q.val z := by
  simp [SearchProcedure.val]

theorem tensor_liouville_eq_zero_lem_2 {R : Type} [CommRing R] (z : ℕ → R) : mvpoly_poly_eq_lem.val z = 1 := by
  simp [mvpoly_poly_eq_lem, SearchProcedure.val]

theorem polynomial_rings_eq_lem_1862 {R : Type} [CommRing R] (z : ℕ → R) : SearchProcedure.val z [(true, [])] = -1 := by
  simp [SearchProcedure.val]

theorem convex_measure_eq_lem_6240 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : SearchProcedure) (z : ℕ → R) :
    f (c.val z) = c.val (f ∘ z) := by
  simp [SearchProcedure.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem mvpoly_poly_eq_lem_386 (c : SearchProcedure) (x : ℕ → ℂ) : aeval x (c.val (X : ℕ → MvPolynomial ℕ ℤ)) = c.val x := by
  have h := convex_measure_eq_lem_6240 (R := MvPolynomial ℕ ℤ) (S := ℂ) (aeval (R := ℤ) x).toRingHom c X
  simpa [Function.comp_def] using h

theorem core_arithmetic_eq_lem_16074 (x y : ℕ → ℂ) (k : ℕ) : coreArithmeticDef_1216 x y (2 * k) = x k := by
  unfold coreArithmeticDef_1216; split_ifs with h
  · congr 1; omega
  · omega

theorem core_arithmetic_eq_zero_lem_388 (x y : ℕ → ℂ) (k : ℕ) : coreArithmeticDef_1216 x y (2 * k + 1) = y k := by
  unfold coreArithmeticDef_1216; split_ifs with h
  · omega
  · congr 1; omega

theorem polynomial_rings_iff_lem_500 (u : ℕ → ℂ) : coreArithmeticDef_1216 (fun i => u (2 * i)) (fun i => u (2 * i + 1)) = u := by
  funext j; unfold coreArithmeticDef_1216; split_ifs with h <;> dsimp only <;> congr 1 <;> omega

theorem polynomial_rings_lt_lem_224 (σ : ℂ →+* ℂ) (x y : ℕ → ℂ) : coreArithmeticDef_1216 (σ ∘ x) (σ ∘ y) = σ ∘ coreArithmeticDef_1216 x y := by
  funext j; unfold coreArithmeticDef_1216; simp only [Function.comp]; split_ifs <;> rfl

theorem polynomial_rings_iff_lem_184 (z : ℕ → ℂ) : IsSaturated [] z := by simp [IsSaturated]

theorem polynomial_rings_iff_lem_524 (c : SearchProcedure) (z : ℕ → ℂ) : IsSaturated [c] z ↔ c.val z = 0 := by simp [IsSaturated]

theorem linear_recurrence_iff_lem_98 (c : SearchProcedure) (E : List SearchProcedure) (z : ℕ → ℂ) : IsSaturated (c :: E) z ↔ c.val z = 0 ∧ IsSaturated E z := by
  simp [IsSaturated]

theorem polynomial_rings_iff_lem_70 (ρ : ℕ → ℕ) (E : List SearchProcedure) (z : ℕ → ℂ) : IsSaturated (E.map (core_arithmetic_eq_lem_22754 ρ)) z ↔ IsSaturated E (z ∘ ρ) := by
  simp only [IsSaturated, List.forall_mem_map, polynomial_rings_eq_lem_3810]

theorem polynomial_rings_iff_lem_216 {β : Type} (l : List β) (g : β → List SearchProcedure) (z : ℕ → ℂ) :
    IsSaturated (l.flatMap g) z ↔ ∀ b ∈ l, IsSaturated (g b) z :=
  ⟨fun h b hb c hc => h c (List.mem_flatMap.2 ⟨b, hb, hc⟩), fun h c hc => by
    obtain ⟨b, hb, hc⟩ := List.mem_flatMap.1 hc; exact h b hb c hc⟩

section Computability

variable {α : Type} [Primcodable α]

theorem computable_eq_lem_902 {ρ : α × ℕ → ℕ} {c : α → SearchProcedure} (hρ : Computable ρ) (hc : Computable c) :
    Computable fun a => core_arithmetic_eq_lem_22754 (fun j => ρ (a, j)) (c a) :=
  LinearRecurrenceNs142.LinearRecurrenceNatNs8.map hc (h := fun a m => (m.1, m.2.map fun j => ρ (a, j)))
    ((Computable.fst.comp Computable.snd).pair (LinearRecurrenceNs142.LinearRecurrenceNatNs8.map (Computable.snd.comp Computable.snd)
      (h := fun x j => ρ (x.1, j)) (hρ.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))))

theorem computable_eq_lem_120 {ρ : α × ℕ → ℕ} {E : α → List SearchProcedure} (hρ : Computable ρ) (hE : Computable E) :
    Computable fun a => (E a).map (core_arithmetic_eq_lem_22754 fun j => ρ (a, j)) :=
  LinearRecurrenceNs142.LinearRecurrenceNatNs8.map hE (h := fun a c => core_arithmetic_eq_lem_22754 (fun j => ρ (a, j)) c)
    (computable_eq_lem_902 (ρ := fun p : (α × SearchProcedure) × ℕ => ρ (p.1.1, p.2))
      (hρ.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)) Computable.snd)

theorem computable_eq_lem_1062 {t : ℕ} {c : α → SearchProcedure} (hc : Computable c) : Computable fun a => pre t (c a) :=
  LinearRecurrenceNs142.LinearRecurrenceNatNs8.map hc (h := fun _ m => (m.1, t :: m.2))
    ((Computable.fst.comp Computable.snd).pair
      (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_6 (Computable.snd.comp Computable.snd) (Computable.const t)))

end Computability

end PolynomialRingsComputabilityNs

end Arithmetic2.SearchHeights
