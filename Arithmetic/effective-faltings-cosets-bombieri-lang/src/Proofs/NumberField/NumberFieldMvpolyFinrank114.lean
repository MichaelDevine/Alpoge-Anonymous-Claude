import Proofs.General.AuxLemmas1192
import Proofs.MvPolynomial.MvpolySubgroupFinsetDefs

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial AuxNs3019.AuxNs3294

def AuxNs6036.AuxNs6103.mvpolyAlgHomEvalDef_2 {F : aux_decl_563} {A : AuxNs6036 F} {r : ℕ} (c : A.AuxNs6103 (r + 1)) (e : ℕ)
    (S : Set (A.AuxStruct13 (algebraMap F aux_sym_335))) : Prop :=
  ∃ (κ : Type) (τ : κ → MvPolynomial (Fin (r + 1)) aux_sym_335), AuxNs70 τ ∧ (∀ i, (τ i).totalDegree ≤ e) ∧
    ∀ y : Fin (r + 1) → aux_sym_335, y ≠ 0 → ((∀ i, eval y (τ i) = 0) ↔ ∃ b ∈ S, c.AuxNs5668 b y)

def OffCutCosetsWithInternal (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : aux_decl_563) [NumberField F] (A : AuxNs6036 F) (r : ℕ) (c : A.AuxNs6103 (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), AuxNs70 σ →
    (∀ y : Fin (r + 1) → aux_sym_335, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.AuxNs5668 P y ∧ Set.range P.left ⊆ X)) → c.mvpolyAlgHomAevalDef_36 X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.AuxStruct13 (algebraMap F aux_sym_335)) (z : Fin (r + 1) → F), c.AuxNs5668 P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.AuxStruct13 (algebraMap F aux_sym_335)), Infinite H ∧ c.mvpolyAlgHomEvalDef_2 (e g) H ∧
        c.mvpolyAlgHomEvalDef_2 (e g) ((P * ·) '' H) ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, aux_decl_970 (σ i) + ∑ j, ∑ l, aux_decl_970 (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem of_mvpoly_lem_321 {k κ L : Type} [Field k] [Field L] [Algebra k L] {r : ℕ}
    {ρ : κ → MvPolynomial (Fin (r + 1)) k} (T : AuxNs3260 ρ) (all : ∀ j, T.AuxStruct170 j) :
    aux_sym_5167.AuxNs3359.aux_decl_704 fun (P : T.aux_sym_3628 L) x => T.AuxNs346 P x where
  ne_zero := fun ⟨j, hj, _⟩ h => hj (congrFun h j)
  smul := fun {P x t} ⟨j, hj, h⟩ ht => ⟨j, mul_ne_zero ht hj, by
    rwa [Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ht, _root_.one_mul]⟩
  fld_2793 := fun {P x y} ⟨j, _, h⟩ ⟨i, hi, h'⟩ => ⟨y i * (((y i)⁻¹ • y) j * (x j)⁻¹), by
    rw [mul_smul, mul_smul, ← T.fld_2793 h' h, smul_smul, mul_inv_cancel₀ hi, one_smul]⟩
  ext := fun {P Q x} ⟨j, hj, h⟩ ⟨i, hi, h'⟩ => by
    have := T.smul (u := (x j)⁻¹ * x i) (all j) h' (by rw [Pi.smul_apply, smul_eq_mul]; field_simp)
    rw [smul_smul, mul_inv_cancel_right₀ hi] at this
    exact T.ext h this
  cover := fun P => by
    obtain ⟨j, x, h⟩ := T.cover P
    have one := (T.aux_sym_4737 h).1
    exact ⟨x, j, by rw [one]; exact one_ne_zero, by rwa [one, inv_one, one_smul]⟩

theorem aux_lem_3647 (aux_sym_3527 : AuxNs2792) {a : ℕ → ℕ} {B : ℕ → ℕ → ℕ} (h : OffCosetsWithInternal a B) :
    OffCutCosetsWithInternal a B fun g => (g + 2) ^ (2 * (g + 2) ^ 2) := by
  intro g F _ A r c V m n σ law hσ cut h_step_25479 size h_step_24457 h_step_1109 P z hz hP
  refine (h g F A r c V m n σ law hσ cut h_step_25479 size h_step_24457 h_step_1109 P z hz hP).imp_left fun ⟨H, inf, hH⟩ => ?_
  obtain ⟨n₀, ρ, T, e, -, all, aux_sym_10975⟩ := aux_sym_3527 F A r c
  have t := of_mvpoly_lem_321 (L := aux_sym_335) T all
  have co : aux_sym_5167.AuxNs3359.aux_decl_704 fun Q y => c.AuxNs5668 Q y :=
    { ne_zero := fun h => t.ne_zero ((aux_sym_10975 _ _).2 h)
      smul := fun h ht => (aux_sym_10975 _ _).1 (t.smul ((aux_sym_10975 _ _).2 h) ht)
      fld_2793 := fun h h' => t.fld_2793 ((aux_sym_10975 _ _).2 h) ((aux_sym_10975 _ _).2 h')
      ext := fun h h' => Additive.ofMul.injective (e.injective (t.ext ((aux_sym_10975 _ _).2 h) ((aux_sym_10975 _ _).2 h')))
      cover := fun Q => (t.cover _).imp fun _ h => (aux_sym_10975 Q _).1 h }
  have comm (Q R : A.AuxStruct13 (algebraMap F aux_sym_335)) : Q * R = R * Q :=
    Additive.ofMul.injective (e.injective (by rw [ofMul_mul, ofMul_mul, map_add, map_add, add_comm]))
  have one {τ : Type} (p : MvPolynomial τ F) (hp : p.totalDegree ≤ g) (f : τ → MvPolynomial (Fin (r + 1)) aux_sym_335)
      (hf : ∀ i, (f i).totalDegree ≤ 1) : (aeval f p).totalDegree ≤ g :=
    (aux_sym_5167.AuxNs3359.mvpoly_aeval_le_lem_16 p f hf).trans (by omega)
  obtain ⟨H', le, sub, sep, aux_sym_10556⟩ := @aux_sym_5167.AuxNs3359.subgroup_card_le_of_mvpoly_lem aux_sym_335 (Fin (r + 1))
    (A.AuxStruct13 (algebraMap F aux_sym_335)) _ _ (Fin m) (Fin n) {Q | Set.range Q.left ⊆ V}
    (fun i => aeval X (σ i)) g _ _ _ _ _ _
    { (inferInstance : Group (A.AuxStruct13 (algebraMap F aux_sym_335))) with mul_comm := comm } co
    (fun i => one _ (h_step_24457 i) _ fun l => (totalDegree_X l).le)
    (fun y hy => by
      simp only [aux_sym_5167.AuxNs3359.aux_sym_4309, eval_X]
      exact (cut y hy).trans (exists_congr fun Q => and_comm))
    (fun w hw => by
      obtain ⟨x, hx⟩ := co.cover w
      refine ⟨fun j l => aeval (Sum.elim X fun i => C (x i)) (law j l), fun j l => one _ (h_step_1109 j l) _ ?_,
        fun Q hQ y hy => ?_⟩
      · rintro (i | i) <;> simp
      · have : (fun i => eval y (Sum.elim X (fun i => C (x i)) i)) = Sum.elim y x := by
          funext i
          rcases i with i | i <;> simp
        simp only [aux_sym_5167.AuxNs3359.aux_sym_4309, this]
        exact h_step_25479 Q w y x hQ hw hy hx)
    (fun w hw => by
      obtain ⟨x, hx⟩ := co.cover w
      refine ⟨fun j l => aeval (Sum.elim (fun i => C (x i)) X) (law j l), fun j l => one _ (h_step_1109 j l) _ ?_,
        fun Q hQ y hy => ?_⟩
      · rintro (i | i) <;> simp
      · have : (fun i => eval y (Sum.elim (fun i => C (x i)) X i)) = Sum.elim x y := by
          funext i
          rcases i with i | i <;> simp
        simp only [aux_sym_5167.AuxNs3359.aux_sym_4309, this]
        exact h_step_25479 w Q x y hw hQ hx hy)
    P H hH
  have bound := aux_sym_5167.AuxNs3359.aux_le_lem_3899 (show r ≤ g by omega)
  rw [Fintype.card_fin] at sep aux_sym_10556
  exact ⟨H', Infinite.of_injective _ (Subgroup.inclusion_injective le),
    sep.aux_sym_4531 co ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans bound),
    aux_sym_10556.aux_sym_4531 co ((Nat.mul_le_mul_left _ (Nat.le_add_right g 2)).trans bound), sub⟩

theorem offCutCosets : OffCutCosetsWithInternal (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))
    fun g => (g + 2) ^ (2 * (g + 2) ^ 2) :=
  aux_lem_3647 aux_lem_7870 offCosetsWith_ack

end AuxNs4536
