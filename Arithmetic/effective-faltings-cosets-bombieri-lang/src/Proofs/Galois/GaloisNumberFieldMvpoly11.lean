module
public import Proofs.Galois.GaloisNumberFieldMvpoly5
public import Proofs.NumberField.NumberFieldPolyAlgHom10
public import Proofs.Galois.GaloisNumberFieldPoly
public import Proofs.NumberField.NumberFieldMvpolyPolyEq37
public import Proofs.NumberField.NumberFieldMvpolyPolyEq34

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc
open Polynomial NumberField aux_sym_5167.aux_sym_10678.Core

def galoisNumberFieldPolyDef_6 (δ k₁ k₂ cN : ℕ) : Prop :=
  ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : AuxNs2220 ℚ η ζ)
    (S : 𝒞.AuxNs4126 (algebraMap ℚ L) A E) (a₀ : A) (aux_sym_6848 : Bool) (Ps : Finset ℕ) (w : ℕ → aux_sym_7730 L) (aux_sym_4879 : ℕ → ℕ),
    Nat.card (L ≃ₐ[ℚ] L) ≤ δ → Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → 𝒞.D ≠ 0 →
    let v : ℚ[X] → L → L := fun a x => aeval x a / (𝒞.D : L)
    (∀ q ∈ Ps, Over (w q) q ∧ aux_sym_388 S.Θ (w q) q (aux_sym_4879 q) ∧ (∀ i, aux_sym_388 (S.ρ i) (w q) q (aux_sym_4879 q)) ∧
      (∀ a, aux_sym_10637 (w q) q (-aux_sym_4879 q) (v 𝒞.be (S.Θ a)) ∧ ∀ j, aux_sym_10637 (w q) q (-aux_sym_4879 q) (v (𝒞.y j) (S.Θ a))) ∧
      (∀ i σ, aux_sym_10637 (w q) q (-aux_sym_4879 q) (v (𝒞.aux_sym_5578 i) (S.ρ i σ))) ∧
      (∀ j, aux_sym_10637 (w q) q 0 (v (𝒞.y j) (S.Θ a₀))) ∧ (∀ i, aux_sym_10637 (w q) q 0 (v (𝒞.aux_sym_5578 i) (S.ρ i (S.s i a₀)))) ∧
      (w q).valuation L ((q : L) ^ aux_sym_4879 q) ≤ (w q).valuation L (v 𝒞.be (S.Θ a₀)) ∧
      (aux_sym_6848 = false → δ < q ∧ ∀ i, AuxNs4222 (w q) (S.ρ i (S.s i a₀)))) →
    ∃ θ e' e vp β, aux_sym_270 δ (cN * (1 + ∑ q ∈ Ps, (aux_sym_4879 q + 1) * Real.log q)) θ e' e vp β ∧
      (S.aux_sym_84 θ e' e vp β).AuxStruct27 k₂ ∧ ∀ q ∈ Ps,
        (∀ T, (S.aux_sym_84 θ e' e vp β).AuxNs1035 T → T.AuxNs149 k₁ k₂ → ∀ t ∈ T.aux_sym_4531, aux_sym_10637 (w q) q 0 t) ∧
        aux_sym_7136 (w q) q (v 𝒞.be (S.Θ a₀)) - 1 - aux_sym_905 δ aux_sym_6848 * (k₁ + 1) ≤ padicValRat q β

def galoisNumberFieldPolyDef_5 (δ k₁ k₂ c cN : ℕ) : Prop :=
  ∀ (L η ζ A : Type) (E : ζ → Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (𝒞 : AuxNs2220 ℚ η ζ)
    (S : 𝒞.AuxNs4126 (algebraMap ℚ L) A E) (a₀ : A) (τ : L →+* ℂ) (B h : ℝ),
    Fintype.card A ≤ δ → (∀ i, Fintype.card (E i) ≤ δ) → Fintype.card η + Fintype.card ζ ≤ c → 𝒞.D ≠ 0 →
    0 ≤ B → 0 ≤ h →
    let v : ℚ[X] → L → ℝ := fun a x => ‖τ (aeval x a / (𝒞.D : L))‖
    (∀ a, ‖τ (S.Θ a)‖ ≤ Real.exp B ∧ v 𝒞.be (S.Θ a) ≤ Real.exp B ∧ (∀ j, v (𝒞.y j) (S.Θ a) ≤ Real.exp B) ∧
      ∀ a' ≠ a, Real.exp (-B) ≤ ‖τ (S.Θ a - S.Θ a')‖) →
    (∀ i σ, ‖τ (S.ρ i σ)‖ ≤ Real.exp B ∧ v (𝒞.aux_sym_5578 i) (S.ρ i σ) ≤ Real.exp B ∧
      ∀ σ' ≠ σ, Real.exp (-B) ≤ ‖τ (S.ρ i σ - S.ρ i σ')‖) →
    Real.exp (-B) ≤ v 𝒞.be (S.Θ a₀) → (∀ j, v (𝒞.y j) (S.Θ a₀) ≤ Real.exp h) →
    (∀ i, v (𝒞.aux_sym_5578 i) (S.ρ i (S.s i a₀)) ≤ Real.exp h) →
    ∃ θ e' e vp β, aux_sym_270 δ (cN * (B + 1)) θ e' e vp β ∧ (S.aux_sym_84 θ e' e vp β).AuxStruct27 k₂ ∧
      (∀ T, (S.aux_sym_84 θ e' e vp β).AuxNs1035 T → T.AuxNs149 k₁ k₂ → ∀ t ∈ T.aux_sym_4531, ‖τ t‖ ≤ Real.exp (cN * (h + 1))) ∧
      |(β : ℝ)| ≤ 2 * v 𝒞.be (S.Θ a₀)

open NumberFieldPolyNs3 in
theorem aux_lem_15006 (h_step_37007 : auxDef_5240) (h_step_7988 : galoisNumberFieldPolyDef) (h_step_45705 : galoisNumberFieldPolyDef_3) (h_step_35960 : numberFieldPolyLogDef) (δ k₁ : ℕ) {k₂ : ℕ}
    (hk₂ : 0 < k₂) : galoisNumberFieldPolyDef_6 δ k₁ k₂ (auxDef_4294 δ k₁) := by
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ aux_sym_6848 Ps w B hn hA hE hD v h
  have hδ : 0 < δ := (Fintype.card_pos_iff.2 ⟨a₀⟩).trans_le hA
  have hs : ∀ q ∈ Ps, q.Prime := fun q hq => (h q hq).1.1
  have hDL : algebraMap ℚ L 𝒞.D ≠ 0 := (_root_.map_ne_zero _).2 hD
  obtain ⟨C₀, hC, hC₁, hC₂⟩ : ∃ C₀ : ℕ, (C₀ = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨ C₀ = 0 ∧ aux_sym_6848 = false) ∧
      C₀ ≤ (δ + 1) ^ 4 ∧ δ * C₀ ≤ aux_sym_905 δ aux_sym_6848 := by
    cases aux_sym_6848
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨_, Or.inl rfl, by gcongr, by rw [aux_sym_905, if_pos rfl]; gcongr⟩
  have ha : ∀ q ∈ Ps, δ ≤ aux_sym_905 δ aux_sym_6848 ∨ δ < q := fun q hq => by
    rcases Bool.eq_false_or_eq_true aux_sym_6848 with hc | hc
    · exact Or.inl (by rw [aux_sym_905, if_pos hc]; exact Nat.le_mul_of_pos_right _ (by positivity))
    · exact Or.inr ((h q hq).2.2.2.2.2.2.2.2 hc).1
  have hsep : ∀ i q, C₀ + 1 + Fintype.card (E i) ^ 2 * (2 * B q + 1) ≤ auxDef_13810 δ (B q) := fun i q => by
    have := hE i
    rw [auxDef_13810]
    gcongr
  choose θ h_step_44774 h_step_10994 _ h_step_20762 hθ using fun i => poly_log_ne_zero_of_alg_hom_lem h_step_7988 h_step_37007 h_step_35960 (S.auxDef_11414 i (S.s i a₀)) Ps w B
    (fun _ => C₀) fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i, hC.imp_right fun hc =>
      ⟨hc.1, hn.trans_lt ((h q hq).2.2.2.2.2.2.2.2 hc.2).1, ((h q hq).2.2.2.2.2.2.2.2 hc.2).2 i⟩⟩
  choose e' hed h_step_47748 he0 aux_sym_7719 using fun i => poly_log_ne_zero_of_finset_lem h_step_45705 h_step_35960 (S.auxDef_11414 i (S.s i a₀)) Ps w B
    fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i⟩
  have psum := fun (e : ℚ[X]) q hq => sum_of_card_lem_5 (h q hq).1 (fun a => aeval (S.Θ a) e)
    ((S.auxDef_3160 a₀).aux_sym_7087 (w q)) (a₀ := a₀) ⟨AlgEquiv.refl, fun _ => rfl, rfl⟩ (N := auxDef_11393 δ (B q)) hA
    (by rw [auxDef_11393]; omega) (ha q hq) hk₂
  obtain ⟨e, hd, hh, aux_sym_8036, he⟩ : ∃ e : ℚ[X], e.degree < δ ∧
      (∀ k, Height.logHeight₁ (e.coeff k) ≤ auxDef_4294 δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q)) ∧
      ∑ a, aeval (S.Θ a) e ^ k₂ ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, aux_sym_10637 (w q) q 0 (aeval (S.Θ a) e) ∧
        ((S.auxDef_3160 a₀).aux_sym_7087 (w q) a → aux_sym_10637 (w q) q (auxDef_11393 δ (B q)) (aeval (S.Θ a) e - 1)) ∧
        (¬ (S.auxDef_3160 a₀).aux_sym_7087 (w q) a → aux_sym_10637 (w q) q (auxDef_11393 δ (B q)) (aeval (S.Θ a) e)) := by
    rcases Ps.eq_empty_or_nonempty with hP | ⟨q, hq⟩
    · refine ⟨1, by rw [degree_one]; exact_mod_cast hδ, fun k => ?_, ?_, by simp [hP]⟩
      · rw [coeff_one, hP]
        split_ifs <;> simp
      · simpa using (Fintype.card_pos_iff.2 ⟨a₀⟩).ne'
    · obtain ⟨e, hd, hh, he⟩ := poly_log_lt_of_finset_lem h_step_45705 h_step_35960 (S.auxDef_3160 a₀) Ps w B (fun q => auxDef_11393 δ (B q))
        fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩
      exact ⟨e, hd.trans_le (by exact_mod_cast hA), coeff_sum_le_of_poly_lem_3 k₁ hA (fun _ => le_rfl) hh,
        (psum e q hq (he q hq)).aux_sym_356 (h q hq).1, he⟩
  let m : ℕ → ℤ := fun q => ⌊aux_sym_7136 (w q) q (v 𝒞.be (S.Θ a₀))⌋
  have hm : ∀ q ∈ Ps, aux_sym_10637 (w q) q (m q) (v 𝒞.be (S.Θ a₀)) ∧ -(B q : ℤ) ≤ m q ∧ m q ≤ B q := fun q hq => by
    have h1 : AuxNs4527 (w q) q (B q) (v 𝒞.be (S.Θ a₀)) := by
      rw [AuxNs4527, zpow_natCast, ← map_pow]
      exact (h q hq).2.2.2.2.2.2.2.1
    have h2 := aux_le_lem_10319 (h q hq).1 (h1.aux_sym_356 (h q hq).1)
    refine ⟨aux_iff_lem_29.2 h2, aux_le_lem_3753 (h q hq).1 (h1.aux_sym_356 (h q hq).1) ((h q hq).2.2.2.1 a₀).1, ?_⟩
    by_contra hlt
    exact (aux_lt_lem_461 (aux_ne_zero_lem_513 (h q hq).1) (aux_lt_lem_1058 (h q hq).1)
      (not_le.1 hlt)).not_ge (le_trans h1 h2)
  have hK : (aux_sym_905 δ aux_sym_6848 : ℤ) * (k₁ + 1) + 1 ≤ auxDef_4294 δ k₁ := by exact_mod_cast aux_le_lem_790 δ k₁ aux_sym_6848
  have ha0 : (0 : ℤ) ≤ aux_sym_905 δ aux_sym_6848 := Int.natCast_nonneg _
  have hak : (0 : ℤ) ≤ aux_sym_905 δ aux_sym_6848 * k₁ := by positivity
  have h_step_41356 : ∀ q, (B q : ℤ) ≤ auxDef_4294 δ k₁ * B q := fun q =>
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by linarith)
  have hP0 := fun n => (_root_.map_ne_zero (algebraMap ℚ L)).2 (ne_zero_of_finset_lem_15 (fun q hq => (hs q hq).ne_zero) n)
  refine ⟨θ, e', e, auxDef_1093 Ps fun _ => aux_sym_905 δ aux_sym_6848, auxDef_1093 Ps fun q => m q - aux_sym_905 δ aux_sym_6848 * (k₁ + 1),
    ⟨?_, log_sum_le_of_prime_lem_8 hs fun q _ => ?_, log_sum_le_of_prime_lem_8 hs fun q hq => ?_⟩,
    ⟨hDL, hP0 _, hP0 _, h_step_20762, he0, aux_sym_8036⟩, fun q hq => ⟨fun T hF hT => ?_, ?_⟩⟩
  · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · exact ⟨(h_step_44774 i).trans_le (by exact_mod_cast hE i), coeff_sum_le_of_poly_lem_3 k₁ (hE i) (fun q => (hsep i q).trans (by
        have := Nat.le_mul_of_pos_left (auxDef_13810 δ (B q)) hδ
        rw [auxDef_11393]
        omega)) (h_step_10994 i)⟩
    · exact ⟨(hed i).trans_le (by exact_mod_cast hE i), coeff_sum_le_of_poly_lem_3 k₁ (hE i) (fun q => by
        rw [auxDef_11393]
        omega) (h_step_47748 i)⟩
    · exact ⟨hd, hh⟩
  · rw [abs_of_nonneg ha0]
    linarith [h_step_41356 q, Int.natCast_nonneg (B q)]
  · obtain ⟨-, h1, h2⟩ := hm q hq
    rw [abs_le]
    constructor <;> linarith [h_step_41356 q]
  · obtain ⟨hq', -, -, hb, h_step_45611, hy₀, hz₀, -⟩ := h q hq
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := hF
    have div : ∀ {x y : L}, algebraMap ℚ L 𝒞.D * x = y → x = y / (𝒞.D : L) := fun hxy => by
      rw [← hxy, ← eq_ratCast (algebraMap ℚ L), mul_div_cancel_left₀ _ hDL]
    have h_step_17984 : ∀ i σ, T.aux_sym_5344 i σ = aeval (S.ρ i σ) (θ i) := fun i σ => (f₄ i σ).1
    have h_step_50844 : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => (f₄ i σ).2.1
    have aux_sym_3994 : ∀ i σ, T.z i σ = v (𝒞.aux_sym_5578 i) (S.ρ i σ) := fun i σ => div (f₄ i σ).2.2
    have h_step_22775 : ∀ a, T.aux_sym_2 a = aeval (S.Θ a) e := fun a => (f₅ a).1
    have h_step_39200 : ∀ a, T.be a = v 𝒞.be (S.Θ a) := fun a => div (f₅ a).2.1
    have aux_sym_5223 : ∀ j a, T.y j a = v (𝒞.y j) (S.Θ a) := fun j a => div ((f₅ a).2.2 j)
    have aux_sym_10826 : (w q).valuation L T.vp = (w q).valuation L (q : L) ^ (aux_sym_905 δ aux_sym_6848 : ℤ) :=
      f₂ ▸ alg_hom_eq_of_prime_finset_lem hs _ hq' hq
    have eβ : (w q).valuation L T.β = (w q).valuation L (q : L) ^ (m q - aux_sym_905 δ aux_sym_6848 * (k₁ + 1)) :=
      f₃ ▸ alg_hom_eq_of_prime_finset_lem hs _ hq' hq
    refine aux_lem_15647 T hq' hT (a := aux_sym_905 δ aux_sym_6848) (B := B q) (G := δ * auxDef_13810 δ (B q))
      (N := auxDef_11393 δ (B q)) (m := m q) ((S.auxDef_3160 a₀).aux_sym_7087 (w q)) (fun i => (S.auxDef_11414 i (S.s i a₀)).aux_sym_7087 (w q))
      (fun i a ha => by rw [f₁]; exact S.aux_lem_24303 ha i) (by rw [auxDef_11393]; omega) (hm q hq).2.2
      (fun i σ => h_step_17984 i σ ▸ (hθ i q hq).1 σ) (fun i σ => h_step_50844 i σ ▸ aux_sym_7719 i q hq σ)
      (fun i σ => aux_sym_3994 i σ ▸ ⟨fun hn => aeval_of_poly_lem_5 _ hn _ _ (hz₀ i), h_step_45611 i σ⟩) (fun i σ => ⟨fun hn => ?_, ?_⟩)
      (fun a => h_step_22775 a ▸ ⟨(he q hq a).1, (he q hq a).2.2⟩)
      (fun j a => aux_sym_5223 j a ▸ ⟨fun hn => aeval_of_poly_lem_5 _ hn _ _ (hy₀ j), (hb a).2 j⟩)
      (fun a => h_step_39200 a ▸ ⟨fun hn => aeval_of_poly_lem_5 _ hn _ _ (hm q hq).1, (hb a).1⟩) (aux_iff_lem_29.2 aux_sym_10826.le) ?_ ?_
    · refine finset_prod_mem_of_card_lem hq' _ σ (hE i) hC₂ fun j hj => ?_
      rw [h_step_17984, h_step_17984]
      exact aeval_of_poly_lem_2 _ hn hj _ (hθ i q hq).2.2
    · refine finset_prod_mem_of_card_lem hq' _ σ (hE i) (Nat.mul_le_mul_left δ (hsep i q)) fun j hj => ?_
      rw [h_step_17984, h_step_17984]
      exact (not_le.1 (mt aux_iff_lem_29.2 ((hθ i q hq).2.1 σ j hj.symm))).le
    · rw [AuxNs4527, map_mul, map_pow, aux_sym_10826, eβ, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (aux_ne_zero_lem_513 hq')]
      exact aux_le_lem_2801 hq' (by push_cast; omega)
    · simp only [h_step_22775]
      exact psum e q hq (he q hq)
  · rw [eq_of_prime_finset_lem_6 hs _ hq]
    push_cast
    linarith [Int.sub_one_lt_floor (aux_sym_7136 (w q) q (v 𝒞.be (S.Θ a₀)))]

variable {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ] {𝒜 : aux_sym_9507 γ (σ ⊕ ν) η ζ φ} {δ k k₁ k₂ M N : ℕ}
  {D' : MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ} {b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ aux_sym_4414 ν ζ φ δ)) ℤ}

theorem of_card_lem_66 {aux_sym_4847 cN : ℕ} (aux_sym_2136 : galoisNumberFieldPolyDef_8 𝒜 δ k 𝒜.inf aux_sym_4847) (h_step_7475 : galoisNumberFieldPolyDef_5 δ k₁ k₂ (Fintype.card η + Fintype.card ζ) cN)
    (h_step_18872 : auxDef_1961 (mvpolyOptionSumDef_2 𝒜 δ none) k₁ k₂ D' N b) : galoisNumberFieldMvpolyDef_2 𝒜 δ k N D' b (cN * (aux_sym_4847 + 1)) := by
  intro J c t L _ _ _ ϑ τ h aux_sym_2202 hh hy hz
  obtain ⟨A, E, _, _, _, S, a₀, _, hΘ, hA, hE, -, -, -, hτ⟩ := aux_sym_2136 J c t L ϑ aux_sym_2202
  obtain ⟨h_step_32575, h_step_31378, h_step_21909⟩ := hτ τ
  have aux_sym_5952 : 1 ≤ J := aux_sym_2202.size.1
  have hD : (aux_decl_542 𝒜 𝒜.inf c t).D ≠ 0 := aux_sym_2202.aux_sym_8590.2.1
  have hxi : ∀ i, S.ρ i (S.s i a₀) = 𝒜.aux_sym_1878 c t ϑ 𝒜.inf i := by
    intro i
    rw [← S.aux_sym_5344 i a₀, hΘ]
    exact alg_hom_eval_eq_of_mvpoly_lem_6 c t _ ϑ
  have aux_sym_1515 : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (x : L),
      aeval x (P.map (aux_sym_3563 c t)) / (((aux_decl_542 𝒜 𝒜.inf c t).D : ℚ) : L) =
        aux_sym_7206 c (aux_sym_9507.aux_sym_283 t L) x P / aux_sym_3563 c (aux_sym_9507.aux_sym_283 t L) 𝒜.D := fun P x =>
    congrArg₂ (· / ·) (by rw [aeval_def]; exact alg_hom_eval_eq_of_mvpoly_lem_6 c t P x) (eq_of_number_field_mvpoly_lem c t 𝒜.D)
  have aux_sym_10926 : ∀ j, ‖τ (aeval (S.Θ a₀) ((aux_decl_542 𝒜 𝒜.inf c t).y j) / (((aux_decl_542 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤
      Real.exp h := fun j => by
    rw [hΘ]; exact (congrArg (fun z => ‖τ z‖) (aux_sym_1515 _ ϑ)).le.trans (hy j)
  have aux_sym_5491 : ∀ i, ‖τ (aeval (S.ρ i (S.s i a₀)) ((aux_decl_542 𝒜 𝒜.inf c t).aux_sym_5578 i) /
      (((aux_decl_542 𝒜 𝒜.inf c t).D : ℚ) : L))‖ ≤ Real.exp h := fun i => by
    rw [hxi i]; exact (congrArg (fun z => ‖τ z‖) (aux_sym_1515 _ _)).le.trans (hz i)
  have hbe : aeval (S.Θ a₀) (aux_decl_542 𝒜 𝒜.inf c t).be / (((aux_decl_542 𝒜 𝒜.inf c t).D : ℚ) : L) =
      𝒜.aux_decl_460 c t ϑ 𝒜.inf := by
    rw [hΘ]; exact aux_sym_1515 _ ϑ
  obtain ⟨θ, e', e, vp, β, h_step_11312, h_step_17875, h_step_5138, hβ⟩ :=
    h_step_7475 L η ζ A E (aux_decl_542 𝒜 𝒜.inf c t) S a₀ τ (aux_sym_4847 * J) h hA hE le_rfl hD
      (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hh h_step_32575 h_step_31378 h_step_21909 aux_sym_10926 aux_sym_5491
  have aux_sym_8921 : ∀ p ∈ Set.range θ ∪ Set.range e' ∪ {e}, p.degree < δ := fun p hp => (h_step_11312.1 p hp).1
  have key : (cN : ℝ) * (aux_sym_4847 * J + 1) ≤ ((cN * (aux_sym_4847 + 1) : ℕ) : ℝ) * J := by
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg aux_sym_4847 : (0 : ℝ) ≤ aux_sym_4847)]
  have h_step_45916 : β ≠ 0 := fun h0 => h_step_17875.2.2.1 (by
    change algebraMap ℚ L β = 0
    rw [h0, map_zero])
  refine ⟨polyCoeffDef_6 θ e' e vp β, fun v => ?_, by simpa [polyCoeffDef_6] using h_step_45916, ?_, fun t' aux_sym_6193 h_step_32090 => ?_⟩
  · rcases v with ⟨i, j, l⟩ | l | j
    · simp only [polyCoeffDef_6]
      split_ifs
      · exact ((h_step_11312.1 (θ i) (by simp)).2 l).trans key
      · exact ((h_step_11312.1 (e' i) (by simp)).2 l).trans key
    · exact ((h_step_11312.1 e (by simp)).2 l).trans key
    · simp only [polyCoeffDef_6]
      split_ifs
      · exact h_step_11312.2.1.trans key
      · exact h_step_11312.2.2.trans key
  · have : |(β : ℝ)| ≤ 2 * ‖τ (𝒜.aux_decl_460 c t ϑ 𝒜.inf)‖ := by rw [← hbe]; exact hβ
    simpa [polyCoeffDef_6] using this
  · have h_step_30175 := alg_hom_of_number_field_poly_lem (L := L) 𝒜 δ c t θ e' e vp β
      (fun i => aux_sym_8921 _ (by simp)) (fun i => aux_sym_8921 _ (by simp)) (aux_sym_8921 _ (by simp)) t' aux_sym_6193 h_step_32090
    obtain ⟨-, hCS⟩ := h_step_18872 L (aux_sym_3563 c fun l => (t' l : L))
    obtain ⟨h_step_2626, hunit⟩ := hCS A E (h_step_30175.aux_sym_9828 (S.aux_sym_84 θ e' e vp β))
    have h_step_19620 : aux_sym_3563 c (fun l => (t' l : L)) D' ≠ 0 := h_step_2626 ((h_step_30175.aux_iff_lem_112 _ k₂).2 h_step_17875)
    refine ⟨fun h0 => h_step_19620 (by rw [← eq_of_number_field_mvpoly_lem, h0, Rat.cast_zero]), fun a => ?_⟩
    obtain ⟨T, r, h_step_34073, h_step_6258, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.2 h_step_19620)
    have h_step_16153 : r a ∈ T.aux_sym_4531 := hrange ▸ Set.mem_range_self a
    have hb := h_step_5138 T ((h_step_30175.aux_iff_lem_434 _ T).1 h_step_34073) h_step_6258 (r a) h_step_16153
    have hra : ((aux_sym_3563 c t' (b a) / aux_sym_3563 c t' D' ^ N : ℚ) : L) = r a := by
      rw [Rat.cast_div, Rat.cast_pow, eq_of_number_field_mvpoly_lem, eq_of_number_field_mvpoly_lem, ← hr a]
      exact mul_div_cancel_left₀ _ (pow_ne_zero _ h_step_19620)
    have hnorm : ∀ x : ℚ, ‖τ (x : L)‖ = |(x : ℝ)| := fun x => by
      rw [map_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]
    rw [← hnorm, hra]
    refine hb.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (by linarith)))
    push_cast
    nlinarith [(Nat.cast_nonneg cN : (0 : ℝ) ≤ cN), (Nat.cast_nonneg aux_sym_4847 : (0 : ℝ) ≤ aux_sym_4847)]

namespace AuxNs302

theorem alg_hom_eq_lem_177 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ) :
    (algebraMap ℚ L).comp (aux_sym_3563 c t) = aux_sym_3563 c (fun l => (t l : L)) := by
  rw [eq_of_ring_hom_lem_392]; congr 1

theorem alg_hom_eval_eq_of_mvpoly_lem_6 {γ ι L : Type} [Field L] [NumberField L] (c : γ → ℤ) (t : ι → ℚ)
    (P : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (x : L) :
    (P.map (aux_sym_3563 c t)).eval₂ (algebraMap ℚ L) x = aux_sym_7206 c (fun l => (t l : L)) x P := by
  rw [eval₂_map, alg_hom_eq_lem_177]; rfl

theorem mvpoly_lem_187 {γ σ ν ζ φ L : Type} [Field L] [NumberField L] {δ : ℕ} (c : γ → ℤ)
    (t : σ ⊕ ν → ℚ) (t' : σ ⊕ aux_sym_4414 ν ζ φ δ → ℚ) (ht : t' ∘ aux_sym_6542 = t) :
    (aux_sym_3563 c fun l => (t' l : L)).comp
        (MvPolynomial.rename (R := ℤ) (Sum.map id (aux_sym_6542 (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom =
      (algebraMap ℚ L).comp (aux_sym_3563 c t) := by
  subst ht
  rw [alg_hom_eq_lem_177]
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [aux_sym_3563]
  · rcases i with g | l <;> simp [aux_sym_3563, aux_sym_6542]

theorem aux_lem_18947 (h_step_44278 : aux_sym_2669) (h_step_25451 : numberFieldDef_230) {g : φ} {aux_sym_5370 cN : ℕ} (hS : galoisNumberFieldPolyDef_8 𝒜 δ k g aux_sym_5370)
    (hN : galoisNumberFieldPolyDef_6 δ k₁ k₂ cN) (h_step_18872 : auxDef_1961 (mvpolyOptionSumDef_2 𝒜 δ (some g)) k₁ k₂ D' N b) :
    galoisNumberFieldMvpolyDef 𝒜 δ k k₁ N g D' b (cN * (1 + aux_sym_5370 + k)) := by
  intro J c t L _ _ _ ϑ Ps w aux_sym_2202 h_step_4334 hPs
  obtain ⟨A, E, _, _, _, S, a₀, V, hΘ, hA, hE, hV0, h_step_16585, hfin, -⟩ := hS J c t L ϑ aux_sym_2202
  obtain ⟨w', hw'⟩ : ∃ w' : ℕ → aux_sym_7730 L, ∀ p : Nat.Primes, w' p = w p :=
    ⟨fun n => if h : n.Prime then w ⟨n, h⟩ else w ⟨2, Nat.prime_two⟩, fun p => dite_eq_left p.2⟩
  have hx : ∀ i, S.ρ i (S.s i a₀) = 𝒜.aux_sym_1878 c t ϑ g i := fun i => by
    rw [← S.aux_sym_5344 i a₀, hΘ]; exact alg_hom_eval_eq_of_mvpoly_lem_6 c t (𝒜.aux_sym_5344 g i) ϑ
  obtain ⟨θ, e', e, vp, β, h_step_50624, h_step_17875, hq⟩ := hN L η ζ A E (aux_decl_542 𝒜 g c t) S a₀ (𝒜.aux_sym_6848 g)
    (Ps.image fun p : Nat.Primes => (p : ℕ)) w' (fun q => padicValNat q V) aux_sym_2202.field.1 hA hE
    aux_sym_2202.aux_sym_8590.2.1 (by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨h_step_24275, hyv, aux_sym_6080, h_step_36781⟩ := hPs p hp
      obtain ⟨h1, h2, h3, h4, h5⟩ := hfin (w p) p h_step_24275
      rw [hw' p]
      refine ⟨h_step_24275, h1, h2, h3, h4, fun j => ?_, fun i => ?_, h5, fun hc => ⟨(h_step_36781 hc).1, fun i => ?_⟩⟩
      · show (w p).valuation L (aeval (S.Θ a₀) ((𝒜.y g j).map (aux_sym_3563 c t)) / ((aux_sym_3563 c t 𝒜.D : ℚ) : L)) ≤
          (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hΘ, aeval_of_number_field_mvpoly_lem, zpow_zero, map_one]; exact hyv j
      · show (w p).valuation L (aeval (S.ρ i (S.s i a₀)) ((𝒜.aux_sym_5578 g i).map (aux_sym_3563 c t)) /
          ((aux_sym_3563 c t 𝒜.D : ℚ) : L)) ≤ (w p).valuation L (((p : ℕ) : L) ^ (0 : ℤ))
        rw [hx i, aeval_of_number_field_mvpoly_lem, zpow_zero, map_one]; exact aux_sym_6080 i
      · rw [hx i]; exact (h_step_36781 hc).2 i)
  have hH : (cN : ℝ) * (1 + ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)),
      ((padicValNat q V : ℝ) + 1) * Real.log q) ≤ ((cN * (1 + aux_sym_5370 + k) : ℕ) : ℝ) * J := by
    have h_step_8232 := h_step_44278 V (Ps.image fun p : Nat.Primes => (p : ℕ)) hV0 fun q hq => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq; exact p.2
    have hsum : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q ≤ k * J := by
      rw [Finset.sum_image (g := fun p : Nat.Primes => (p : ℕ)) fun a _ b _ h => Subtype.ext h]; exact h_step_4334
    rw [← sub_nonneg]
    have aux_sym_5952 := aux_sym_2202.size.1
    have h_step_7475 : (0 : ℝ) ≤ cN := Nat.cast_nonneg _
    have hsplit : ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), ((padicValNat q V : ℝ) + 1) * Real.log q =
        ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), (padicValNat q V : ℝ) * Real.log q +
          ∑ q ∈ Ps.image (fun p : Nat.Primes => (p : ℕ)), Real.log q := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [hsplit]; push_cast
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add (h_step_8232.trans h_step_16585) hsum) h_step_7475,
      mul_le_mul_of_nonneg_left aux_sym_5952 h_step_7475]
  refine ⟨polyCoeffDef_51 δ θ e' e vp β, fun v => ?_,
    fun h0 => h_step_17875.2.2.1 (by show algebraMap ℚ L β = 0; rw [show β = 0 from h0, map_zero]),
    fun p hp => ?_, fun t' ht hY => ?_⟩
  · rcases v with ⟨i, j, k⟩ | k | j
    · fin_cases j
      · exact ((h_step_50624.1 (θ i) (by simp)).2 k).trans hH
      · exact ((h_step_50624.1 (e' i) (by simp)).2 k).trans hH
    · exact ((h_step_50624.1 e (by simp)).2 k).trans hH
    · fin_cases j
      · exact h_step_50624.2.1.trans hH
      · exact h_step_50624.2.2.trans hH
  · have hbv : aeval (S.Θ a₀) ((𝒜.be g).map (aux_sym_3563 c t)) / ((aux_sym_3563 c t 𝒜.D : ℚ) : L) = 𝒜.aux_decl_460 c t ϑ g := by
      rw [hΘ]; exact aeval_of_number_field_mvpoly_lem c t (𝒜.be g) 𝒜.D ϑ
    have h_step_18509 := (hq p (Finset.mem_image_of_mem _ hp)).2
    rw [hw' p] at h_step_18509
    rw [← hbv]; exact h_step_18509
  · have aux_sym_8921 : ∀ a ∈ Set.range θ ∪ Set.range e' ∪ {e}, a.degree < δ := fun a ha => (h_step_50624.1 a ha).1
    have hSI : (mvpolyOptionSumDef_2 𝒜 δ (some g)).RingHomStruct2 (aux_sym_3563 c fun l => (t' l : L))
        ((aux_decl_542 𝒜 g c t).aux_sym_84 θ e' e vp β) (algebraMap ℚ L) :=
      { D := RingHom.congr_fun (mvpoly_lem_187 c t t' ht) 𝒜.D
        vp := (mvpoly_alg_hom_eq_of_number_field_lem_2 c t' (some g) (.inr (.inr 0))).trans (by rw [hY]; rfl)
        β := (mvpoly_alg_hom_eq_of_number_field_lem_2 c t' (some g) (.inr (.inr 1))).trans (by rw [hY]; rfl)
        W := mvpoly_alg_hom_eq_of_number_field_lem c t t' ht 𝒜.W
        be := mvpoly_alg_hom_eq_of_number_field_lem c t t' ht (𝒜.be g)
        e := sum_eq_of_poly_ring_hom_lem _ _ (fun k => MvPolynomial.X (Sum.inr (aux_sym_2944 (σ := σ) (some g) (.inr (.inl k)))))
          e (aux_sym_8921 e (by simp)) fun k => (mvpoly_alg_hom_eq_of_number_field_lem_2 c t' (some g) (.inr (.inl k))).trans (by rw [hY]; rfl)
        y := fun j => mvpoly_alg_hom_eq_of_number_field_lem c t t' ht (𝒜.y g j)
        aux_sym_5344 := fun i => mvpoly_alg_hom_eq_of_number_field_lem c t t' ht (𝒜.aux_sym_5344 g i)
        aux_sym_7331 := fun i => mvpoly_alg_hom_eq_of_number_field_lem c t t' ht (𝒜.aux_sym_7331 g i)
        aux_sym_5578 := fun i => mvpoly_alg_hom_eq_of_number_field_lem c t t' ht (𝒜.aux_sym_5578 g i)
        θ := fun i => sum_eq_of_poly_ring_hom_lem _ _
          (fun k => MvPolynomial.X (Sum.inr (aux_sym_2944 (σ := σ) (some g) (.inl (i, 0, k))))) (θ i) (aux_sym_8921 _ (by simp))
          fun k => (mvpoly_alg_hom_eq_of_number_field_lem_2 c t' (some g) (.inl (i, 0, k))).trans (by rw [hY]; rfl)
        e' := fun i => sum_eq_of_poly_ring_hom_lem _ _
          (fun k => MvPolynomial.X (Sum.inr (aux_sym_2944 (σ := σ) (some g) (.inl (i, 1, k))))) (e' i) (aux_sym_8921 _ (by simp))
          fun k => (mvpoly_alg_hom_eq_of_number_field_lem_2 c t' (some g) (.inl (i, 1, k))).trans (by rw [hY]; rfl) }
    obtain ⟨-, hC⟩ := h_step_18872 L (aux_sym_3563 c fun l => (t' l : L))
    obtain ⟨hgen, hunit⟩ := hC A E ((S.aux_sym_84 θ e' e vp β).auxDef_5739 hSI)
    have h_step_47401 := hgen (AuxNs2220.AuxNs4126.aux_lem_1899 hSI _ h_step_17875)
    have hχ : ∀ P, aux_sym_3563 c (fun l => (t' l : L)) P = ((aux_sym_3563 c t' P : ℚ) : L) := fun P => by
      rw [← alg_hom_eq_of_number_field_mvpoly_lem_2, eq_ratCast]
    have h_step_485 : aux_sym_3563 c t' D' ≠ 0 := fun h => h_step_47401 (by rw [hχ, h, Rat.cast_zero])
    obtain ⟨T, r, h_step_20527, h_step_1921, hr, hrange⟩ := hunit (isUnit_iff_ne_zero.mpr h_step_47401)
    refine ⟨h_step_485, fun p hp a => ?_⟩
    have h_step_23409 := (hq p (Finset.mem_image_of_mem _ hp)).1 T (AuxNs2220.AuxNs4126.aux_lem_16809 hSI _ h_step_20527) h_step_1921 (r a)
      (by rw [← hrange]; exact Set.mem_range_self a)
    rw [hw' p] at h_step_23409
    have hra : r a = ((aux_sym_3563 c t' (b a) / aux_sym_3563 c t' D' ^ N : ℚ) : L) := by
      have h1 := hr a
      rw [hχ, hχ] at h1
      rw [Rat.cast_div, Rat.cast_pow, eq_div_iff (pow_ne_zero _ (by exact_mod_cast h_step_485)), mul_comm]
      exact h1
    rw [hra] at h_step_23409
    by_cases hx0 : aux_sym_3563 c t' (b a) / aux_sym_3563 c t' D' ^ N = 0
    · simp [hx0]
    · exact (h_step_25451 L (w p) p 0 _ (hPs p hp).1 hx0).mp h_step_23409

def auxDef_12701 (e : ℕ → ℕ) (G : ℕ) : ℕ := auxDef_4294 G G * (1 + e G + G)
def auxDef_8702 (e : ℕ → ℕ) (G : ℕ) : ℕ := auxDef_13072 G G G * (e G + 1)

theorem aux_lem_32425 (h_step_44278 : aux_sym_2669) (h_step_25451 : numberFieldDef_230) (h_step_37007 : auxDef_5240) (h_step_7988 : galoisNumberFieldPolyDef) (h_step_45705 : galoisNumberFieldPolyDef_3)
    (h_step_35960 : numberFieldPolyLogDef) {e : ℕ → ℕ} (hS : cardDef_114 e) : mvpolyCardDef (auxDef_12701 e) := by
  intro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N G g D' b hA hG hk₂ h_step_18872 J c t L _ _ _ ϑ Ps w aux_sym_2202 hsum hPs
  obtain ⟨Y, h₁, h₂⟩ := aux_lem_18947 h_step_44278 h_step_25451 (hS γ σ ν η ζ φ 𝒜 δ k G g hA (by omega))
    (aux_lem_15006 h_step_37007 h_step_7988 h_step_45705 h_step_35960 δ k₁ hk₂) h_step_18872 J c t L ϑ Ps w aux_sym_2202 hsum hPs
  refine ⟨Y, fun v => (h₁ v).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (zero_le_one.trans aux_sym_2202.size.1)), h₂⟩
  unfold auxDef_12701 auxDef_4294
  gcongr <;> omega

theorem aux_lem_27013 (h_step_10155 : numberFieldPolyRingHomDef) {e : ℕ → ℕ} (hS : cardDef_114 e) : mvpolyCardDef_19 (auxDef_8702 e) := by
  intro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k k₁ k₂ M N G D' b hA hG hk₂ h_step_18872 J c t L _ _ _ ϑ τ h aux_sym_2202 hh hy hz
  obtain ⟨Y, h₁, h₂, h₃, h₄⟩ := of_card_lem_66 (hS γ σ ν η ζ φ 𝒜 δ k G _ hA (by omega)) (galois_number_field_ne_zero_lem h_step_10155 δ k₁ k₂ _ hk₂) h_step_18872
    J c t L ϑ τ h aux_sym_2202 hh hy hz
  have le : ((auxDef_13072 δ k₂ (Fintype.card η + Fintype.card ζ) * (e G + 1) : ℕ) : ℝ) ≤ auxDef_8702 e G := by
    refine Nat.cast_le.2 ?_
    unfold auxDef_8702 auxDef_13072
    gcongr <;> omega
  exact ⟨Y, fun v => (h₁ v).trans (mul_le_mul_of_nonneg_right le (zero_le_one.trans aux_sym_2202.size.1)), h₂, h₃, fun t' a a' =>
    ⟨(h₄ t' a a').1, fun i => ((h₄ t' a a').2 i).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right le (by positivity)))⟩⟩

end AuxNs302
end aux_sym_5167.aux_sym_10678.Loc
