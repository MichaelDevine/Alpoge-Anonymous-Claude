module
public import Proofs.NumberField.NumberFieldFinrankAlgHom8
public import Proofs.NumberField.NumberFieldFinrank17
public import Proofs.NumberField.NumberFieldMvpolyFinrank111

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs1893

open NumberField Module aux_sym_4157 aux_sym_5167.V.aux_sym_7037

def auxDef_2296 (G : ℕ → ℕ) : Prop := numberFieldMvpolyFinrankDef_14 G fun g d => G (g + d)

def numberFieldFinsetCardDef_15 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (L : Type) [Field L] [NumberField L] (N : ℕ) (e : Fin N → L) (A : Finset (Fin N)),
    N ≤ g → (∀ a, ht (e a) ≤ g) → Set.InjOn e A → ∀ x : L, (∀ a ∈ A, x ≠ e a) →
      ((A.card : ℝ) - 1) * ht x ≤ AuxNs1254.finrankDef_6 (WeierstrassNumberFieldNs.finsetDef_316 A e x) + G g

def auxDef_444 : Prop := ∀ G G', Lift G G' → auxDef_2526 → numberFieldFinsetCardDef_15 G'

def auxDef_9453 : Prop :=
  ∀ G G', Lift G G' → auxDef_2526 → numberFieldFinsetCardDef_2 → numberFieldPolyFinrankDef_58 G → numberFieldFinsetCardDef_15 G →
    auxDef_2296 G → AuxNs2880 G'

def auxDef_1631 : Prop := ∃ g S p, euclideanDef_5 g S p

theorem aux_lem_7501 {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : aux_sym_6190 e t)
    (he : e ≤ e') : aux_sym_6190 e' t := by
  obtain ⟨H, h₀, hb, aux_sym_6589⟩ := h
  exact ⟨H, h₀, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, aux_sym_6589⟩

theorem aux_lem_14403 {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : numberFieldMvpolyFinrankDef_14 B C)
    {G : ℕ → ℕ} (hG : ∀ b, auxDef_780 (fun e _ d _ => B e + C e d) b ≤ G b) : auxDef_2296 G := by
  intro g N k m P I hN hP hB S hS L _ _ e x hz hf hx
  refine (h g N k m P I hN hP hB S hS L e x hz hf hx).imp (fun h₁ => aux_lem_7501 h₁ ?_)
    fun h₂ => h₂.trans ?_
  · exact (Nat.le_add_right _ _).trans ((aux_le_lem_1401 (fun e _ d _ => B e + C e d) le_rfl le_rfl
      le_rfl le_rfl).trans (hG g))
  · have h₃ := (Nat.le_add_left _ _).trans ((aux_le_lem_1401 (fun e _ d _ => B e + C e d)
      (Nat.le_add_right g (finrank ℚ L)) le_rfl (Nat.le_add_left _ g) le_rfl).trans (hG _))
    have h₄ : 0 ≤ Real.log |(discr L : ℝ)| := by
      rw [← Int.cast_abs]
      exact Real.log_intCast_nonneg _
    gcongr

theorem aux_lem_13595 (h_step_51114 : numberFieldDef_94) (h_step_10038 : numberFieldFinsetCardDef_2)
    (h_step_9039 : auxDef_5397) (h_step_34541 : auxDef_3515)
    (h_step_48920 : auxDef_14063) (h_step_32770 : auxDef_2526)
    (h_step_5016 : auxDef_444) (h_step_35527 : auxDef_9453)
    (h_step_53246 : auxDef_9246)
    (h_step_22347 : auxDef_1452) (h_step_44559 : auxDef_12387)
    (h_step_30281 : auxDef_6655)
    {B : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : numberFieldMvpolyFinrankDef_14 B C) :
    AuxNs2494 (aux_sym_10775 fun e _ d _ => B e + C e d) := by
  have hG := aux_lem_23927 fun e _ d _ => B e + C e d
  have l₀ := aux_lem_6491 hG (by norm_num : 0 < 1)
  have l₁ := aux_lem_6491 hG (by norm_num : 1 < 2)
  have l₂ := aux_lem_6491 hG (by norm_num : 2 < 3)
  have a₂ := h_step_35527 _ _ l₁ h_step_32770 h_step_10038 (h_step_9039 _ _ l₀)
    (h_step_5016 _ _ l₀ h_step_32770)
    (aux_lem_14403 h (aux_le_lem_4703 hG 1))
  exact h_step_30281 _ _ (aux_lem_6491 hG (by norm_num : 3 < 12)) h_step_51114
    (h_step_22347 _ _ l₂ a₂ (h_step_53246 _ _ l₁ h_step_10038))
    (h_step_44559 _ _ l₂ h_step_51114 (h_step_34541 _ _ l₁)
      (h_step_48920 _ _ l₁))

end AuxNs3019.AuxNs1893
