import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace78
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation38
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly74
import Proofs.MvPolynomial.MvpolyPolyMatrix83
import Proofs.General.AuxLeLemmas21

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial AuxNs3019.AuxNs3294 aux_sym_5167.V.aux_sym_7037

namespace NumberFieldMvpolyNs36

theorem aeval_eq_of_mvpoly_lem_114 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem aeval_iff_of_mvpoly_lem_12 {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : AuxNs3590 ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {P : ω.AuxStruct13 L}
    {x : Fin (r + 1) → L} (h : P.AuxNs346 x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 h (AuxNs3590.AuxStruct13.aux_lem_21389 P)
  rw [hx, aeval_eq_of_mvpoly_lem_114 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

theorem aux_lem_20031 {k : Type} [Field k] {r g g' : ℕ} {θ : k} {p : MvPolynomial (Fin (r + 1)) k} (h : g ≤ g')
    (hp : AuxNs302 g θ p) : AuxNs302 g' θ p := by
  obtain ⟨q, hq, rfl⟩ := hp
  exact ⟨q, aux_sym_6714 h hq, rfl⟩

theorem of_mvpoly_lem_123 {k : Type} [Field k] {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) k}
    {ω : AuxNs3590 ρ} {G : ω.AuxNs4382} {g g' : ℕ} {θ : k} (h : g ≤ g') (hG : G.mvpolyOptionAevalDef_20 g θ) :
    G.mvpolyOptionAevalDef_20 g' θ := fun j l => by
  obtain ⟨q, hq, e⟩ := hG j l
  exact ⟨q, aux_sym_6714 h hq, e⟩

theorem aux_le_lem_22 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (g : ℕ) : g ≤ G g := (aux_sym_5952.1.aux_sym_117 g).le

theorem aux_le_lem_8629 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  (AuxNs156.lift (i := 0) aux_sym_5952).le (i := 2) le_rfl (by norm_num)

theorem aux_le_lem_939 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (g d : ℕ) : G (G g + d) ≤ G' (g + d) := by
  have hG := aux_sym_5952.1
  have h1 : G g ≤ G^[1] (g + d) := hG.1 (Nat.le_add_right g d)
  have h2 : d ≤ G^[1] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  exact (AuxNs156.lift (i := 0) aux_sym_5952).le (hG.aux_le_lem_6 (hG.aux_sym_266 h1 h2)) (by norm_num)

theorem aux_le_lem_5920 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (g d : ℕ) : d * G (G g + d) ≤ G' (g + d) := by
  have hG := aux_sym_5952.1
  have h1 : G g ≤ G^[1] (g + d) := hG.1 (Nat.le_add_right g d)
  have h2 : d ≤ G^[1] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  have h3 : G (G g + d) ≤ G^[3] (g + d) := hG.aux_le_lem_6 (hG.aux_sym_266 h1 h2)
  have h4 : d ≤ G^[3] (g + d) := hG.up (i := 0) (Nat.le_add_left d g) (by norm_num)
  exact (AuxNs156.lift (i := 0) aux_sym_5952).le (hG.aux_sym_351 h4 h3) (by norm_num)

variable {K : aux_decl_563} {A : AuxNs6036 K} {r : ℕ} {c : A.AuxNs6103 (r + 1)}

theorem aux_lem_27 (aux_sym_3527 : AuxNs2792) (presentation : AuxNs426) (aux_sym_7210 : AuxNs4989)
    {G : ℕ → ℕ} (resize : intermediateFieldMvpolyOptionDef G) [NumberField K] {g : ℕ} {θ : K} (hc : c.AuxNs3915 g θ) :
    ∃ (m : ℕ) (ρ : Fin m → MvPolynomial (Fin (r + 1)) K) (ω : AuxNs3590 ρ) (G₁ : ω.AuxNs4382)
      (f : Additive (A.AuxStruct13 (algebraMap K aux_sym_335)) ≃+ G₁.AuxStruct13 aux_sym_335) (L : Type) (_ : Field L)
      (_ : Algebra K L) (o : Fin (r + 1)) (ζ : Fin (r + 1) → L), AuxNs70 ρ ∧ ω.aux_decl_392 ∧ ω.aux_sym_223 ∧
      (∀ b, ω.Λ b = ∅) ∧ AuxNs4373 (G g) θ ρ ω ∧ G₁.mvpolyOptionAevalDef_20 g θ ∧ ω.intermediateFieldMvpolyAevalDef o ζ ∧
      ∀ P x, (f (.ofMul P)).AuxNs346 x ↔ c.AuxNs5668 P x := by
  obtain ⟨hadj, h_step_36500, m, n, ρ, law, hsize, hρ, h_step_38953, h_step_36311, h_step_25479, h_step_45035⟩ := hc
  obtain ⟨n₀, ρ₀, h_step_36316, G₀, f₀, h_step_8417, h_step_28683, h_step_46462, h_step_46987, hf₀⟩ :=
    AuxNs5806.mvpoly_iff_lem_5 aux_sym_3527 presentation c
  have hirr := AuxNs5287.aux_lem_18445 aux_sym_7210 h_step_8417 h_step_46987 hf₀
  obtain ⟨L, _, _, o, ζ, h_step_16860, h_step_52930, h_step_25337, hζ⟩ := AuxNs5287.aux_lem_9777 (E := aux_sym_335) h_step_8417 hirr
  have hgen : h_step_36316.intermediateFieldMvpolyAevalDef o ζ := AuxNs5287.aux_lem_33333 h_step_8417 h_step_46987 h_step_16860 h_step_52930 h_step_25337
    fun q m hq => AuxNs5287.aeval_iff_of_mvpoly_lem_18 h_step_8417 hirr h_step_16860 hζ hq
  haveI : IsAlgClosure K aux_sym_335 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  let S : AuxNs1802 := @AuxNs1802.mk K _ _ r (Fin n₀) ρ₀ h_step_8417 h_step_36316 G₀ h_step_28683 h_step_46462 aux_sym_335 _ _ _
  have h_step_14939 : ∀ (p : G₀.AuxStruct13 aux_sym_335) x, p.AuxNs346 x → c.AuxNs5668 (f₀.symm p).toMul x := fun p x hp =>
    (hf₀ _ x).1 (by rw [ofMul_toMul, AddEquiv.apply_symm_apply]; exact hp)
  have h_step_616 : S.mvpolyIdealAevalDef_7 ρ := fun q e hq => by
    rw [← h_step_45035 q e hq]
    constructor
    · intro h P y hy
      exact (aeval_iff_of_mvpoly_lem_12 ((hf₀ P y).2 hy) hq).1 (h _)
    · intro h p
      exact h _ _ (h_step_14939 p _ (AuxNs3590.AuxStruct13.aux_lem_21389 p))
  have h_step_53332 : ∀ (P Q : S.G.AuxStruct13 S.E) x y, P.AuxNs346 x → Q.AuxNs346 y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).AuxNs346 fun l => aeval (Sum.elim x y) (law j l) := by
    intro P Q x y hP hQ
    obtain ⟨h1, h2⟩ := h_step_25479 _ _ x y (Set.subset_univ _) (Set.subset_univ _) (h_step_14939 P x hP) (h_step_14939 Q y hQ)
    refine ⟨h1, fun j l hjl => ?_⟩
    have h3 := (hf₀ _ _).2 (h2 j l hjl)
    rwa [ofMul_mul, ofMul_inv, map_add, map_neg, ofMul_toMul, ofMul_toMul, AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply, ← sub_eq_add_neg] at h3
  obtain ⟨ω₁, G₁, e, aux_sym_3587, h_step_43320, h_step_23900, h_step_15124, h_step_19515, h_step_6172, he⟩ :=
    resize S h_step_46987 L o ζ hgen g m n θ ρ law hadj h_step_36500 hsize hρ h_step_616 h_step_38953 h_step_36311 h_step_53332
  exact ⟨m, ρ, ω₁, G₁, f₀.trans e, L, inferInstance, inferInstance, o, ζ, hρ, aux_sym_3587, h_step_43320, h_step_23900, h_step_15124, h_step_19515,
    h_step_6172, fun P x => (he _ x).trans (hf₀ P x)⟩

end NumberFieldMvpolyNs36

end AuxNs4536
