import Proofs.NumberField.NumberFieldMvpolyPoly119

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
namespace AuxNs609
open aux_sym_5167.V.AuxNs5038.AuxNs609
open MvPolynomial aux_sym_5167.V.aux_sym_7037

namespace AuxNs4875

def aux_sym_6938 (g : ℕ) : ℕ := (4 * g + 1) ^ 2

theorem aux_mono_lem_115 : Monotone aux_sym_6938 := fun _ _ h => Nat.pow_le_pow_left (by omega) 2

theorem aux_le_lem_3391 (g : ℕ) : g ≤ aux_sym_6938 g := by
  unfold aux_sym_6938
  nlinarith

theorem aux_le_lem_2651 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : aux_sym_6938 b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold aux_sym_6938
  rcases Nat.lt_or_ge b 2 with h | h
  · interval_cases b <;> norm_num
  · calc (4 * b + 1) ^ 2 ≤ ((b + 2) ^ 2) ^ 2 := Nat.pow_le_pow_left (by nlinarith) 2
      _ = (b + 2) ^ 4 := by ring
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem aux_le_lem_7861 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {k g : ℕ} (hk : k ≤ g) :
    aux_sym_6938^[k] g ≤ aux_sym_1727 G g := by
  have aux_sym_8526 : id ≤ G := fun b => le_trans (aux_le_lem_3391 b) (aux_le_lem_2651 hG b)
  have h_step_46925 : k ≤ G^[99] g := le_trans hk (Function.id_le_iterate_of_id_le aux_sym_8526 99 g)
  calc aux_sym_6938^[k] g ≤ G^[k] g := Monotone.iterate_le_of_le aux_mono_lem_115 (aux_le_lem_2651 hG) k g
    _ ≤ G^[G^[99] g] g := Function.monotone_iterate_of_id_le aux_sym_8526 h_step_46925 g
    _ = aux_sym_1727 G g := rfl

theorem prod_eq_lem_149 {M : Type} [CommMonoid M] {d k : ℕ} (f : (Fin (k + 1) → Fin d) → M) :
    ∏ s, f s = ∏ s : Fin k → Fin d, ∏ a, f (Fin.cons a s) := by
  rw [← Fintype.prod_equiv (Fin.consEquiv fun _ => Fin d) (fun p => f (Fin.cons p.1 p.2)) f
      (fun _ => rfl),
    Fintype.prod_prod_type, Finset.prod_comm]

theorem mvpoly_aeval_le_lem_20 (aux_sym_8186 : AuxNs3435) (roots : AuxNs609.mvpolyOptionAevalDef_8) (k : ℕ) :
    ∀ (g d : ℕ) (τ : Type) (u : Fin d → τ) (H : MvPolynomial (Fin k ⊕ τ) ℤ),
        d + k ≤ g → aux_sym_388 g H →
      ∃ R : MvPolynomial τ ℤ, aux_sym_388 (aux_sym_6938^[k] g) R ∧ ∀ (A : Type) [CommRing A]
          (z : Fin d → A) (y : τ → A),
        y ∘ u = AuxNs609.aux_decl_325 z → aeval y R = ∏ s : Fin k → Fin d, aeval (Sum.elim (z ∘ s) y) H := by
  induction k with
  | zero =>
    intro g d τ u H _ hH
    refine ⟨rename (Sum.elim Fin.elim0 id) H,
        (aux_sym_8186 (Fin 0 ⊕ τ) τ g g H H).2.2.2.2.2.2.2.2.2.1 hH _, ?_⟩
    intro A _ z y _
    rw [Fintype.prod_unique, aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · exact i.elim0
    · rfl
  | succ k ih =>
    intro g d τ u H hdk hH
    let ρ : Fin (k + 1) ⊕ τ → Option (Fin k ⊕ τ) :=
      Sum.elim (Fin.cases none fun i => some (Sum.inl i)) fun t => some (Sum.inr t)
    obtain ⟨R₁, hR₁, hv₁⟩ := roots g d (Fin k ⊕ τ) (Sum.inr ∘ u) (rename ρ H)
      ((aux_sym_8186 (Fin (k + 1) ⊕ τ) (Option (Fin k ⊕ τ)) g g H H).2.2.2.2.2.2.2.2.2.1 hH ρ)
    have hR₁' : aux_sym_388 (aux_sym_6938 g) R₁ :=
      (aux_sym_8186 (Fin k ⊕ τ) (Fin k ⊕ τ) _ _ R₁ R₁).1 (Nat.pow_le_pow_left (by omega) 2) hR₁
    obtain ⟨R, hR, aux_sym_6589⟩ := ih (aux_sym_6938 g) d τ u R₁ (by have := aux_le_lem_3391 g; omega) hR₁'
    refine ⟨R, hR, ?_⟩
    intro A _ z y hy
    rw [aux_sym_6589 A z y hy, prod_eq_lem_149]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [hv₁ A z (Sum.elim (z ∘ s) y) (by rw [← hy]; rfl)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [aeval_rename]
    refine congrArg (fun v => aeval v H) ?_
    funext i
    rcases i with i | t
    · cases i using Fin.cases <;> rfl
    · rfl

end AuxNs4875

theorem aux_lem_10477 : AuxNs609.AuxNs4875 := by
  intro aux_sym_8186 roots G G' aux_sym_5952 g d k τ u H hdk hH
  obtain ⟨R, hR, aux_sym_6589⟩ := AuxNs4875.mvpoly_aeval_le_lem_20 aux_sym_8186 roots k g d τ u H hdk hH
  refine ⟨R, (aux_sym_8186 τ τ _ _ R R).1 ?_ hR, aux_sym_6589⟩
  calc AuxNs4875.aux_sym_6938^[k] g ≤ aux_sym_1727 G g :=
        AuxNs4875.aux_le_lem_7861 aux_sym_5952.1 (by omega)
    _ ≤ G' g := aux_sym_5952.2 g

end aux_sym_4781.aux_sym_2335.AuxNs609
