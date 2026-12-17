import Proofs.Scheme.SchemeNumberFieldFinrank2
import Proofs.NumberField.NumberFieldMvpolyFinrank85
import Proofs.Integration.IntegralIntermediateFieldNumberField

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open Module NumberField IsDedekindDomain AuxNs2369 AuxNs6225 AuxNs6225.aux_sym_956

def AuxNs5901 (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : AuxNs2369 F) S (a : ℝ), 2 ≤ C.aux_sym_2928 →
  C.finsetDef_191 S → finrank ℚ F * A (C.aux_sym_2928 + finrank ℚ F) ≤ a → ∃ (z : Fin 2 → C.field) (G : MvPolynomial (Fin 2) F),
    Irreducible G ∧ AuxNs3650 (8 * C.aux_sym_2928 - 8) z G ∧ numberFieldMvpolyCoeffDef G ≤ bound S a a a

theorem AuxNs5901.mono {A : ℕ → ℕ} (c : Computable A) (h : AuxNs5901 A) :
    ∃ B, Computable B ∧ Monotone B ∧ AuxNs5901 B := by
  obtain ⟨B, aux_sym_519, aux_sym_8287, le⟩ := AuxNs5212.of_computable_lem_20 c
  refine ⟨B, aux_sym_519, aux_sym_8287, fun F _ _ C S a two good ha => h F C S a two good (le_trans ?_ ha)⟩
  have : A (C.aux_sym_2928 + finrank ℚ F) ≤ B (C.aux_sym_2928 + finrank ℚ F) := le _
  gcongr

theorem AuxNs5901.of_computable_lem_16 {A : ℕ → ℕ} (c : Computable A) (h : AuxNs5901 A) : numberFieldMvpolyFinrankDef_83 := by
  obtain ⟨B, aux_sym_519, aux_sym_8287, h⟩ := h.mono c
  have aux_sym_1948 := AuxNs5212.of_computable_lem_20 aux_sym_519
  refine ⟨fun p => 8 * p.1 - 8, fun p => p.2 * B (p.1 + p.2), by fun_prop, by fun_prop, fun g d two =>
    ⟨_, _, rfl, rfl, fun F _ _ C S deg gen good => ?_⟩⟩
  subst gen
  obtain ⟨z, G, -, h1, h2⟩ := h F C S (d * B (C.aux_sym_2928 + d)) two good (by
    have := aux_sym_8287 (Nat.add_le_add_left deg C.aux_sym_2928)
    gcongr)
  exact ⟨z, G, h1, h2⟩

variable {F : Type} [Field F] [NumberField F]

theorem log_le_lem_395 : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))

theorem sum_le_lem_377 {ι : Type} {P : ι → Prop} (h : {l | P l}.Finite) {f g : ι → ℝ} (le : ∀ l, f l ≤ g l) :
    ∑ᶠ (l) (_ : P l), f l ≤ ∑ᶠ (l) (_ : P l), g l :=
  ((finsum_mem_eq_finite_toFinset_sum f h).trans_le (Finset.sum_le_sum fun l _ => le l)).trans_eq
    (finsum_mem_eq_finite_toFinset_sum g h).symm

theorem aux_lem_19111 {g d : ℕ} {ε ε' A : ℝ} (le : ε ≤ ε') (h : finrankIdealLogDef_2 g d ε A) : finrankIdealLogDef_2 g d ε' A := by
  intro F E _ _ _ _ _ C C' p 𝒳 f i hp deg gen st n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N f₁ f₂ e₁ e₂ e₃ e₄
  obtain ⟨fin, h₁, h₂, h₃, h₄⟩ := h F E C C' p 𝒳 f i hp deg gen st n₁ n₂ ξ₁ ξ₂ s₁ s₂ t₁ t₂ κ δ Δ N f₁ f₂ e₁ e₂ e₃ e₄
  have D : 0 ≤ Δ := e₃ ▸ log_le_lem_395
  have n (l) : 0 ≤ N l := e₄ l ▸ Real.log_natCast_nonneg _
  have a : 0 ≤ ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * aux_sym_344 C l)).toNat * N l :=
    finsum_nonneg fun l => mul_nonneg (Nat.cast_nonneg _) (n l)
  have b : 0 ≤ ∑ᶠ (l) (_ : aux_sym_344 C l ≠ 0), N l := finsum_nonneg fun l => finsum_nonneg fun _ => n l
  refine ⟨fin, h₁.trans (by gcongr), h₂.trans (by gcongr), h₃.trans ?_, h₄.trans ?_⟩ <;>
    exact add_le_add (add_le_add (by gcongr) (sum_le_lem_377 fin fun l => by have := n l; gcongr)) le_rfl

theorem aux_lem_6039 (s : auxDef_559) (f : numberFieldDef_9) (h : AuxNs2938) : AuxNs5328 := by
  obtain ⟨A, c, h⟩ := h
  refine ⟨A, c, fun g d n ε two le => aux_lem_19111 le (s f g d _ _ two fun F _ _ C Δ N deg gen e e' => ?_)⟩
  obtain rfl : N = _ := funext e'
  subst e
  have := h g d n F C two deg gen
  exact ⟨this.nodal, this.aux_sym_4823, this.aux_sym_8070, this.aux_sym_9133⟩

theorem aux_lem_24341 (e : schemeNumberFieldSumDef) (f : numberFieldDef_9) (h : numberFieldFinrankIdealDef_44) {A : ℕ → ℕ} (c : Computable A)
    (p : AuxNs5901 A) : numberFieldMvpolyFinrankDef_106 := by
  obtain ⟨B, aux_sym_519, aux_sym_8287, p⟩ := p.mono c
  obtain ⟨A, c, h⟩ := h
  refine ⟨fun q => (q.2 * B (q.1 + q.2) + 1) * (A q + 1), Primrec.nat_mul.to_comp.comp (Computable.succ.comp
    (Primrec.nat_mul.to_comp.comp Computable.snd (aux_sym_519.comp (Primrec.nat_add.to_comp.comp Computable.fst
      Computable.snd)))) (Computable.succ.comp c), fun g d m F _ _ C two deg gen hm aux_sym_5344 => ?_⟩
  have e1 : aux_sym_344 C = aux_decl_114 C := funext fun l => (e F C l).1.symm
  rw [e1] at aux_sym_5344 ⊢
  have fin := (f F C).1
  have h := h g d m F C two deg gen hm fun l hl => ((e F C l).2.2.1 m).2 (aux_sym_5344 l hl)
  have D := log_le_lem_395 (F := F)
  have a0 : (0 : ℝ) ≤ A (g, d) := Nat.cast_nonneg _
  have aux_sym_3389 : (0 : ℝ) ≤ d * B (g + d) := by positivity
  subst gen
  obtain ⟨z, G, h0, h1, h2⟩ := p F C fin.toFinset (d * B (C.aux_sym_2928 + d)) two
    (fun l hl => ((f F C).2 l).1 (by_contra fun hb => hl (fin.mem_toFinset.2 hb))) (by
      have := aux_sym_8287 (Nat.add_le_add_left deg C.aux_sym_2928)
      gcongr)
  refine ⟨fin, h.trans ?_, z, G, h0, h1, h2.trans ?_⟩
  · push_cast
    gcongr
    nlinarith [mul_nonneg a0 aux_sym_3389]
  · have := mul_le_mul_of_nonneg_left ((finsum_mem_eq_finite_toFinset_sum _ fin).symm.trans_le h) aux_sym_3389
    unfold bound
    push_cast
    nlinarith [mul_nonneg a0 D]

end aux_sym_5167.aux_sym_7037
