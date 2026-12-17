import Proofs.MvPolynomial.MvpolyRingHomComplex13

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial V.aux_sym_956 Encodable

namespace AuxNs3870

def auxDef_5968 (v : ℕ → ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then 2 * v (j / 2) else j

def auxDef_3394 (e : ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then j else 2 * Nat.pair e (j / 2) + 1

def auxDef_8015 (e : ℕ) : ℕ → ℕ := fun j => if j % 2 = 0 then j else 2 * (1 + Nat.pair e (j / 2 + 1)) + 1

def auxDef_10972 (e : ℕ) : ℕ := 2 * (1 + Nat.pair e 0) + 1

def auxDef_10807 : ℕ → ℕ := fun j => if j % 4 = 0 then j / 2 else if j % 4 = 2 then j - 1 else 2 * j + 1

def listDef_21 (E : List AuxNs44) (e : ℕ) : List AuxNs44 := E.map fun c => pre (auxDef_10972 e) (aux_sym_9758 (auxDef_8015 e) c)

def listDef_55 (l : List ℕ) : AuxNs44 := (l.map fun e => (false, [1, auxDef_10972 e])) ++ [(true, [])]

theorem aux_eq_lem_4154 (x y : ℕ → ℂ) : aux_sym_4646 x y 1 = y 0 := eq_of_complex_lem_369 x y 0

theorem eq_of_complex_lem_639 (v : ℕ → ℕ) (x y : ℕ → ℂ) : aux_sym_4646 x y ∘ auxDef_5968 v = aux_sym_4646 (fun i => x (v i)) y := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have e : 2 * k / 2 = k := by omega
    have h : auxDef_5968 v (2 * k) = 2 * v k := by simp only [auxDef_5968, e]; split_ifs <;> omega
    simp only [Function.comp_apply, h, eq_of_complex_lem_674]
  · have h : auxDef_5968 v (2 * k + 1) = 2 * k + 1 := by simp only [auxDef_5968]; split_ifs <;> omega
    simp only [Function.comp_apply, h, eq_of_complex_lem_369]

theorem eq_of_complex_lem_499 (e : ℕ) (x y : ℕ → ℂ) : aux_sym_4646 x y ∘ auxDef_3394 e = aux_sym_4646 x fun j => y (Nat.pair e j) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h : auxDef_3394 e (2 * k) = 2 * k := by simp only [auxDef_3394]; split_ifs <;> omega
    simp only [Function.comp_apply, h, eq_of_complex_lem_674]
  · have d : (2 * k + 1) / 2 = k := by omega
    have h : auxDef_3394 e (2 * k + 1) = 2 * Nat.pair e k + 1 := by simp only [auxDef_3394, d]; split_ifs <;> omega
    simp only [Function.comp_apply, h, eq_of_complex_lem_369]

theorem eq_of_complex_lem_196 (e : ℕ) (x y : ℕ → ℂ) :
    aux_sym_4646 x y ∘ auxDef_8015 e = aux_sym_4646 x fun j => y (1 + Nat.pair e (j + 1)) := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · have h : auxDef_8015 e (2 * k) = 2 * k := by simp only [auxDef_8015]; split_ifs <;> omega
    simp only [Function.comp_apply, h, eq_of_complex_lem_674]
  · have d : (2 * k + 1) / 2 = k := by omega
    have h : auxDef_8015 e (2 * k + 1) = 2 * (1 + Nat.pair e (k + 1)) + 1 := by
      simp only [auxDef_8015, d]; split_ifs <;> omega
    simp only [Function.comp_apply, h, eq_of_complex_lem_369]

theorem eq_of_complex_lem_979 (e : ℕ) (x y : ℕ → ℂ) : aux_sym_4646 x y (auxDef_10972 e) = y (1 + Nat.pair e 0) := eq_of_complex_lem_369 _ _ _

theorem eq_of_complex_lem_778 (x y w : ℕ → ℂ) : aux_sym_4646 x (aux_sym_4646 y w) ∘ auxDef_10807 = aux_sym_4646 (aux_sym_4646 x y) w := by
  funext j
  rcases Nat.even_or_odd' j with ⟨k, rfl | rfl⟩
  · rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
    · have h : auxDef_10807 (2 * (2 * i)) = 2 * i := by simp only [auxDef_10807]; split_ifs <;> omega
      simp only [Function.comp_apply, h, eq_of_complex_lem_674]
    · have h : auxDef_10807 (2 * (2 * i + 1)) = 2 * (2 * i) + 1 := by simp only [auxDef_10807]; split_ifs <;> omega
      simp only [Function.comp_apply, h, eq_of_complex_lem_674, eq_of_complex_lem_369]
  · have h : auxDef_10807 (2 * k + 1) = 2 * (2 * k + 1) + 1 := by simp only [auxDef_10807]; split_ifs <;> omega
    simp only [Function.comp_apply, h, eq_of_complex_lem_369]

theorem iff_of_complex_list_lem_3 (E : List AuxNs44) (e : ℕ) (z : ℕ → ℂ) :
    aux_sym_305 (listDef_21 E e) z ↔ ∀ c ∈ E, z (auxDef_10972 e) * c.val (z ∘ auxDef_8015 e) = 0 := by
  simp only [aux_sym_305, listDef_21, List.forall_mem_map, aux_eq_lem_14286, aux_eq_lem_8541]

theorem sum_eq_of_complex_list_lem_2 (l : List ℕ) (z : ℕ → ℂ) :
    (listDef_55 l).val z = z 1 * (l.map fun e => z (auxDef_10972 e)).sum - 1 := by
  induction l with
  | nil => simp [listDef_55, AuxNs44.val]
  | cons e l ih =>
    simp only [listDef_55, AuxNs44.val, List.map_cons, List.cons_append, List.sum_cons] at ih ⊢
    rw [ih]; simp; ring

theorem complex_sum_eq_of_list_lem {β : Type} (l : List β) (b : β) {d : ∀ b', Decidable (b' = b)} :
    (l.map fun b' => @ite ℂ (b' = b) (d b') 1 0).sum = ((l.filter fun b' => @decide (b' = b) (d b')).length : ℂ) := by
  induction l with
  | nil => simp
  | cons h t ih =>
    by_cases hb : h = b
    · simp [hb, ih]; ring
    · simp [hb, ih]

theorem of_complex_lem_615 {α : Type} [Primcodable α] {R S : α → (ℕ → ℂ) → Prop} (hR : AuxNs344 R)
    (h : ∀ a x, R a x ↔ S a x) : AuxNs344 S := by
  obtain ⟨E, hE, h_step_6700⟩ := hR
  exact ⟨E, hE, fun a x => (h a x).symm.trans (h_step_6700 a x)⟩

section Computability

variable {γ : Type} [Primcodable γ]

theorem computable_lem_69 {v : γ × ℕ → ℕ} (aux_sym_6589 : Computable v) :
    Computable fun p : γ × ℕ => auxDef_5968 (fun i => v (p.1, i)) p.2 := by
  simp only [auxDef_5968]
  exact aux_sym_9224.aux_sym_7783.aux_lem_591 (aux_sym_9224.aux_sym_7783.aux_eq_lem_7371 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computable_lem_449 {k : γ → ℕ} (hk : Computable k) : Computable fun p : γ × ℕ => auxDef_3394 (k p.1) p.2 := by
  simp only [auxDef_3394]
  exact aux_sym_9224.aux_sym_7783.aux_lem_591 (aux_sym_9224.aux_sym_7783.aux_eq_lem_7371 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computable_lem_646 {k : γ → ℕ} (hk : Computable k) : Computable fun p : γ × ℕ => auxDef_8015 (k p.1) p.2 := by
  simp only [auxDef_8015]
  exact aux_sym_9224.aux_sym_7783.aux_lem_591 (aux_sym_9224.aux_sym_7783.aux_eq_lem_7371 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)

theorem computable_lem_177 : Computable fun p : γ × ℕ => auxDef_10807 p.2 := by
  simp only [auxDef_10807]
  exact aux_sym_9224.aux_sym_7783.aux_lem_591 (aux_sym_9224.aux_sym_7783.aux_eq_lem_7371 (by fun_prop) (by fun_prop)) (by fun_prop)
    (aux_sym_9224.aux_sym_7783.aux_lem_591 (aux_sym_9224.aux_sym_7783.aux_eq_lem_7371 (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))

end Computability

end AuxNs3870

end aux_sym_5167.AuxNs5782
