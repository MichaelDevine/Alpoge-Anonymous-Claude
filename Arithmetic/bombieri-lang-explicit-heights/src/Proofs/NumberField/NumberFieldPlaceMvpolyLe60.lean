import Proofs.NumberField.NumberFieldPlaceMvpoly35
import Proofs.NumberField.NumberFieldMvpolyMatrix47

noncomputable section
namespace aux_sym_5167.AuxNs409
open AuxNs2565 NumberField Height MvPolynomial Module V V.AuxNs417 V.AuxNs417.NumberFieldMvpolyNs31

namespace AuxNs1869

theorem log_le_lem_384 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  exact_mod_cast h

theorem le_of_number_field_lem_13 {F ι B : Type} [Field F] [NumberField F] (β : ι → B) (Λ : Set ι) (x : ι → F) :
    0 ≤ numberFieldIdealLogDef_6 β Λ x := by
  unfold numberFieldIdealLogDef_6
  refine finsum_nonneg fun w => ?_
  split_ifs
  · exact Real.log_natCast_nonneg _
  · exact le_rfl

theorem eq_of_number_field_lem_35 {F ι B : Type} [Field F] [NumberField F] (β : ι → B) (Λ : Set ι) (x : ι → F) {c : B → F}
    (hc : ∀ b, c b ≠ 0) : numberFieldIdealLogDef_6 β Λ (fun l => c (β l) * x l) = numberFieldIdealLogDef_6 β Λ x := by
  have key : ∀ (w : FinitePlace F) (l l' : ι), β l' = β l →
      (w (c (β l) * x l) < w (c (β l') * x l') ↔ w (x l) < w (x l')) := by
    intro w l l' h
    rw [h, map_mul, map_mul]
    exact mul_lt_mul_iff_of_pos_left (FinitePlace.pos_iff.mpr (hc _))
  classical
  unfold numberFieldIdealLogDef_6
  refine finsum_congr fun w => if_congr ?_ rfl rfl
  exact exists_congr fun l => and_congr_right fun _ => exists_congr fun l' => and_congr_right fun h => key w l l' h

theorem eq_of_number_field_lem_55 (S : System) {F : Type} [Field F] [NumberField F] {c : S.B → F} (hc : ∀ b, c b ≠ 0)
    (x : S.σ ⊕ S.ν → F) (b : S.B) : numberFieldDef_113 S.β (fun l => c (S.β l) * x l) b = numberFieldDef_113 S.β x b := by
  simp only [numberFieldDef_113]
  rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
    funext fun l => by simp [l.2]]
  exact logHeight_smul_eq_logHeight _ (hc b)

theorem aux_lem_4320 (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] {c : S.B → F} (hc : ∀ b, c b ≠ 0)
    (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) {I J : S.σ → S.σ ⊕ S.ν}
    (hI : S.β ∘ I = S.β ∘ Sum.inl) (aux_sym_5952 : S.β ∘ J = S.β ∘ Sum.inl) :
    matrixDef_211 Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) I J =
      matrixDef_211 Λ x v I J := by
  have aux_sym_6395 : (Matrix.of fun s t => c (S.β (I t)) / c (S.β (.inl s)) * v s (I t)).det =
      (Matrix.of fun s t => v s (I t)).det := by
    have hM : (Matrix.of fun s t => c (S.β (I t)) / c (S.β (.inl s)) * v s (I t)) =
        Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I t)) *
          Matrix.diagonal (fun t => c (S.β (.inl t))) := by
      ext s t
      have h_step_55217 : S.β (I t) = S.β (.inl t) := congrFun hI t
      simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, h_step_55217]
      ring
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm, ← mul_assoc,
      ← Finset.prod_mul_distrib]
    simp [hc]
  simp only [matrixDef_211]
  rw [aux_sym_6395]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs
  · have h_step_55217 : S.β (I t) = S.β (.inl t) := congrFun hI t
    have hJt : S.β (J t) = S.β (.inl t) := congrFun aux_sym_5952 t
    rw [h_step_55217, hJt, mul_div_mul_left _ _ (hc _)]
  · rfl

theorem of_number_field_lem_4 (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] [NumberField F] {c : S.B → F}
    (hc : ∀ b, c b ≠ 0) (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) :
    auxDef_7287 S Λ (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) =
      auxDef_7287 S Λ x v := by
  unfold auxDef_7287
  congr 1
  funext p
  exact aux_lem_4320 S Λ hc x v p.2.1 p.2.2

theorem aux_sym_10269 (S : System) {F : Type} [Field F] {c : S.B → F} (hc : ∀ b, c b ≠ 0) {x : S.σ ⊕ S.ν → F}
    {v : S.σ → S.σ ⊕ S.ν → F} (hx : S.AuxNs327 x v) :
    S.AuxNs327 (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
  choose k hk using S.homogeneous
  have aux_sym_2511 : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (prodDef_30 c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (mvpoly_aeval_eq_lem_39 (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · rw [aeval_eq_of_mvpoly_lem_13 (hk i), h1, mul_zero]
  · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
        Matrix.diagonal (fun i => prodDef_30 c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
          Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, aux_sym_2511]
      ring
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => aux_ne_zero_lem_1187 hc _) h2)
      (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
  · beta_reduce
    rw [h3]
    split_ifs with h
    · subst h
      simp [hc]
    · simp
  · beta_reduce
    have h_step_12338 : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
        ((c (S.β (.inl s)))⁻¹ * prodDef_30 c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
      rw [aux_sym_2511]
      have := hc (S.β l)
      field_simp
    rw [Finset.sum_congr rfl fun l _ => h_step_12338 l, ← Finset.mul_sum, h4, mul_zero]

theorem aux_lem_31031 (S : System) {F : Type} [Field F] {c : S.B → F} (hc : ∀ b, c b ≠ 0) {e e' : ℕ}
    (he : e ≤ e') {x : S.σ ⊕ S.ν → F} (h : S.aux_sym_6190 e (fun l => c (S.β l) * x l)) : S.aux_sym_6190 e' x := by
  obtain ⟨H, h_step_8519, hHs, h_step_21811⟩ := h
  refine ⟨H, h_step_8519, aux_lem_12409 he hHs, ?_⟩
  obtain ⟨aux_sym_1369, h_step_6777⟩ := hHs.1
  have hs := aeval_eq_of_mvpoly_lem_13 (β := S.β ∘ Sum.inl) h_step_6777 c (x ∘ Sum.inl)
  have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = prodDef_30 c aux_sym_1369 * aeval (x ∘ Sum.inl) H := hs
  rw [h_step_21811] at hs'
  exact (mul_eq_zero.mp hs'.symm).resolve_left (aux_ne_zero_lem_1187 hc _)

end AuxNs1869

open AuxNs1869

theorem aux_lem_1934 : AuxNs1869 := by
  intro S Λ 𝒟 a b ε hε hN
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, fun _ => 0, fun F _ _ x v _ _ _ _ => Or.inr ?_⟩
    have : Subsingleton {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) //
        S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} :=
      ⟨fun p q => Subtype.ext (Prod.ext (funext fun s => (hσ.false s).elim) (funext fun s => (hσ.false s).elim))⟩
    rw [auxDef_7287, logHeight_eq_zero_of_subsingleton]
    have h1 := le_of_number_field_lem_13 S.β Λ x
    have h2 : 0 ≤ (a : ℝ) * Real.log |(discr F : ℝ)| := mul_nonneg (Nat.cast_nonneg _) (log_le_lem_384 F)
    have h3 : 0 ≤ ε * ∑ k, numberFieldDef_113 S.β x k := mul_nonneg hε.le (Finset.sum_nonneg fun k _ => logHeight_nonneg _)
    have h4 : 0 ≤ ∑ s, numberFieldDef_113 S.β x (S.β (.inl s)) := Finset.sum_nonneg fun s _ => logHeight_nonneg _
    simp only [zero_mul, add_zero]
    linarith
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ k, ∃ s, (∃ t, S.β (.inl t) = k) → S.β (.inl s) = k := fun k => by
    by_cases h : ∃ t, S.β (.inl t) = k
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.auxDef_12805 lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := hN lead hL
  refine ⟨max e 1, C, fun F _ _ x v hd hΛ hx _ => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, aux_lem_12292 _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun k => (x (.inl (lead k)))⁻¹ with h_step_12036
  have hc : ∀ k, c k ≠ 0 := fun k => inv_ne_zero (hz _)
  have h_step_51424 : S.auxDef_3065 lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, h_step_12036]
    exact inv_mul_cancel₀ (hz _)
  have h_step_46660 : ∀ l ∈ Λ, c (S.β l) * x l ≠ 0 := fun l hl => mul_ne_zero (hc _) (hΛ l hl)
  rcases hB F _ _ hd h_step_46660 (aux_sym_10269 S hc hx) h_step_51424 with hE | hle
  · exact Or.inl (aux_lem_31031 S hc (le_max_left e 1) hE)
  · right
    simp only [of_number_field_lem_4 S Λ hc x v, eq_of_number_field_lem_55 S hc x, eq_of_number_field_lem_35 S.β Λ x hc] at hle
    exact hle

end aux_sym_5167.AuxNs409
