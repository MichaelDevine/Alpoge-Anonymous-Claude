import Proofs.MvPolynomial.MvpolyMatrixDet136
import Proofs.Computability.PrimeComputableFinset2

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial V.aux_sym_956

namespace AuxNs3870

def aux_sym_9758 (ρ : ℕ → ℕ) (c : AuxNs44) : AuxNs44 := c.map fun m => (m.1, m.2.map ρ)

def pre (t : ℕ) (c : AuxNs44) : AuxNs44 := c.map fun m => (m.1, t :: m.2)

def aux_sym_62 : AuxNs44 := [(false, [])]

def aux_sym_305 (E : List AuxNs44) (z : ℕ → ℂ) : Prop := ∀ c ∈ E, c.val z = 0

theorem aux_eq_lem_8541 {R : Type} [CommRing R] (ρ : ℕ → ℕ) (c : AuxNs44) (z : ℕ → R) :
    (aux_sym_9758 ρ c).val z = c.val (z ∘ ρ) := by
  simp [aux_sym_9758, AuxNs44.val, Function.comp_def]

theorem aux_eq_lem_14286 {R : Type} [CommRing R] (t : ℕ) (c : AuxNs44) (z : ℕ → R) :
    (pre t c).val z = z t * c.val z := by
  induction c with
  | nil => simp [pre, AuxNs44.val]
  | cons m c ih =>
    simp only [pre, AuxNs44.val, List.map_cons, List.sum_cons, List.prod_cons] at ih ⊢
    rw [ih]; ring

theorem aux_eq_lem_14841 {R : Type} [CommRing R] (p q : AuxNs44) (z : ℕ → R) :
    (p ++ q).val z = p.val z + q.val z := by
  simp [AuxNs44.val]

theorem aux_lem_319 {R : Type} [CommRing R] (z : ℕ → R) : aux_sym_62.val z = 1 := by
  simp [aux_sym_62, AuxNs44.val]

theorem aux_eq_lem_4384 {R : Type} [CommRing R] (z : ℕ → R) : AuxNs44.val z [(true, [])] = -1 := by
  simp [AuxNs44.val]

theorem aux_lem_27178 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (c : AuxNs44) (z : ℕ → R) :
    f (c.val z) = c.val (f ∘ z) := by
  simp [AuxNs44.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem aeval_eq_lem_17 (c : AuxNs44) (x : ℕ → ℂ) : aeval x (c.val (X : ℕ → MvPolynomial ℕ ℤ)) = c.val x := by
  have h := aux_lem_27178 (R := MvPolynomial ℕ ℤ) (S := ℂ) (aeval (R := ℤ) x).toRingHom c X
  simpa [Function.comp_def] using h

theorem eq_of_complex_lem_674 (x y : ℕ → ℂ) (k : ℕ) : aux_sym_4646 x y (2 * k) = x k := by
  unfold aux_sym_4646; split_ifs with h
  · congr 1; omega
  · omega

theorem eq_of_complex_lem_369 (x y : ℕ → ℂ) (k : ℕ) : aux_sym_4646 x y (2 * k + 1) = y k := by
  unfold aux_sym_4646; split_ifs with h
  · omega
  · congr 1; omega

theorem eq_of_complex_lem_990 (u : ℕ → ℂ) : aux_sym_4646 (fun i => u (2 * i)) (fun i => u (2 * i + 1)) = u := by
  funext j; unfold aux_sym_4646; split_ifs with h <;> dsimp only <;> congr 1 <;> omega

theorem eq_of_ring_hom_complex_lem_87 (σ : ℂ →+* ℂ) (x y : ℕ → ℂ) : aux_sym_4646 (σ ∘ x) (σ ∘ y) = σ ∘ aux_sym_4646 x y := by
  funext j; unfold aux_sym_4646; simp only [Function.comp]; split_ifs <;> rfl

theorem of_complex_lem_289 (z : ℕ → ℂ) : aux_sym_305 [] z := by simp [aux_sym_305]

theorem iff_of_complex_lem_119 (c : AuxNs44) (z : ℕ → ℂ) : aux_sym_305 [c] z ↔ c.val z = 0 := by simp [aux_sym_305]

theorem iff_of_list_lem_7 (c : AuxNs44) (E : List AuxNs44) (z : ℕ → ℂ) : aux_sym_305 (c :: E) z ↔ c.val z = 0 ∧ aux_sym_305 E z := by
  simp [aux_sym_305]

theorem iff_of_complex_list_lem (ρ : ℕ → ℕ) (E : List AuxNs44) (z : ℕ → ℂ) : aux_sym_305 (E.map (aux_sym_9758 ρ)) z ↔ aux_sym_305 E (z ∘ ρ) := by
  simp only [aux_sym_305, List.forall_mem_map, aux_eq_lem_8541]

theorem iff_of_complex_list_lem_4 {β : Type} (l : List β) (g : β → List AuxNs44) (z : ℕ → ℂ) :
    aux_sym_305 (l.flatMap g) z ↔ ∀ b ∈ l, aux_sym_305 (g b) z :=
  ⟨fun h b hb c hc => h c (List.mem_flatMap.2 ⟨b, hb, hc⟩), fun h c hc => by
    obtain ⟨b, hb, hc⟩ := List.mem_flatMap.1 hc; exact h b hb c hc⟩

section Computability

variable {α : Type} [Primcodable α]

theorem computable_lem_578 {ρ : α × ℕ → ℕ} {c : α → AuxNs44} (hρ : Computable ρ) (hc : Computable c) :
    Computable fun a => aux_sym_9758 (fun j => ρ (a, j)) (c a) :=
  aux_sym_9224.aux_sym_7783.map hc (h := fun a m => (m.1, m.2.map fun j => ρ (a, j)))
    ((Computable.fst.comp Computable.snd).pair (aux_sym_9224.aux_sym_7783.map (Computable.snd.comp Computable.snd)
      (h := fun x j => ρ (x.1, j)) (hρ.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))))

theorem computable_of_list_lem_3 {ρ : α × ℕ → ℕ} {E : α → List AuxNs44} (hρ : Computable ρ) (hE : Computable E) :
    Computable fun a => (E a).map (aux_sym_9758 fun j => ρ (a, j)) :=
  aux_sym_9224.aux_sym_7783.map hE (h := fun a c => aux_sym_9758 (fun j => ρ (a, j)) c)
    (computable_lem_578 (ρ := fun p : (α × AuxNs44) × ℕ => ρ (p.1.1, p.2))
      (hρ.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)) Computable.snd)

theorem computable_lem_691 {t : ℕ} {c : α → AuxNs44} (hc : Computable c) : Computable fun a => pre t (c a) :=
  aux_sym_9224.aux_sym_7783.map hc (h := fun _ m => (m.1, t :: m.2))
    ((Computable.fst.comp Computable.snd).pair
      (aux_sym_9224.aux_sym_7783.aux_decl_83 (Computable.snd.comp Computable.snd) (Computable.const t)))

end Computability

end AuxNs3870

end aux_sym_5167.AuxNs5782
