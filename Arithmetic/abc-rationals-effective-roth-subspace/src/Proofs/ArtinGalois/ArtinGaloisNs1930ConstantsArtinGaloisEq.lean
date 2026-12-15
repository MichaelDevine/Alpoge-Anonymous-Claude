import Proofs.ArtinGalois.ArtinGaloisNs1930ModelCoreArithmeticNs2430
import Proofs.ArtinGalois.VArtinGaloisIff

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

section Constants
variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]

private lemma artin_galois_eq_zero_lem_432 (v : Place Ω) (a : AlgebraicNumbers) : v.1 (algebraMap AlgebraicNumbers Ω a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · exact (v.2.2 a h).le

private lemma val_eq_lem_12 (v : Place Ω) {n : ℕ} (hn : n ≠ 0) : v.1 (n : Ω) = 1 := by
  rw [← map_natCast (algebraMap AlgebraicNumbers Ω)]
  exact v.2.2 _ (Nat.cast_ne_zero.2 hn)

private lemma artin_galois_ne_zero_lem_8 (v : Place Ω) {n : ℤ} (hn : n ≠ 0) : v.1 (n : Ω) = 1 := by
  rw [← map_intCast (algebraMap AlgebraicNumbers Ω)]
  exact v.2.2 _ (Int.cast_ne_zero.2 hn)

private lemma artin_galois_eq_lem_8292 {v : Place Ω} {e : ℕ} {j : ℤ} {s g : Ω} (he : e ≠ 0)
    (hs : v.1 s = exp (-e : ℤ)) (h : v.1 (e * s * g) = exp (-j)) : v.1 g = exp (e - j) := by
  rw [map_mul, map_mul, val_eq_lem_12 v he, one_mul, hs] at h
  calc v.1 g = exp (e : ℤ) * (exp (-e : ℤ) * v.1 g) := by
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ = exp (e - j) := by rw [h, ← exp_add, sub_eq_add_neg]

end Constants

private lemma artin_galois_eq_lem_1578 {α β : Type} [Add α] (f : α → β → α)
    (hf : ∀ u u' p, f (u + u') p = f u p + f u' p)
    (l : List β) (w w' : α) : l.foldl f (w + w') = l.foldl f w + l.foldl f w' := by
  induction l generalizing w w' with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, hf, ih]

private lemma artin_galois_eq_lem_4532 {α β γ : Type} [SMul γ α] (f : α → β → α) (a : γ)
    (hf : ∀ u p, f (a • u) p = a • f u p) (l : List β) (w : α) :
    l.foldl f (a • w) = a • l.foldl f w := by
  induction l generalizing w with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, hf, ih]

namespace CoreArithmeticNs2430
variable {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω)

def IsAbsExistsPred328 : Set (Place Ω) := {v | ∃ b e, C.Over v b e ∧ 2 ≤ e}

theorem artin_galois_eq_lem_1496 (ρ : Ω) (N M : ℕ) (w w' : Ω) :
    C.matrix_linear_eq_zero_of_det_lem ρ N M (w + w') = C.matrix_linear_eq_zero_of_det_lem ρ N M w + C.matrix_linear_eq_zero_of_det_lem ρ N M w' := by
  refine artin_galois_eq_lem_1578 _ (fun u u' p => ?_) _ w w'
  rw [map_add]
  ring

theorem artin_galois_le_lem_750 (ρ : Ω) (N M : ℕ) (a : AlgebraicNumbers) (w : Ω) :
    C.matrix_linear_eq_zero_of_det_lem ρ N M (a • w) = a • C.matrix_linear_eq_zero_of_det_lem ρ N M w := by
  refine artin_galois_eq_lem_4532 _ a (fun u p => ?_) _ w
  rw [C.d.map_smul]
  simp only [Algebra.smul_def]
  ring

theorem val_le_of_prime_spectrum_lem_26 {v : Place Ω} (core_arithmetic_eq_lem_15176 : v.1 C.t ≤ 1) {f : Ω}
    (hf : IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) f) : v.1 f ≤ 1 := by
  have hA : ∀ x ∈ Algebra.adjoin AlgebraicNumbers {C.t}, v.1 x ≤ 1 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h => rw [Set.mem_singleton_iff.1 h]; exact core_arithmetic_eq_lem_15176
    | algebraMap r => exact artin_galois_eq_zero_lem_432 v r
    | add x y _ _ hx hy => exact v.1.map_add_le hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy
  let φ : Algebra.adjoin AlgebraicNumbers {C.t} →+* v.1.integer :=
    { toFun := fun x => ⟨x, hA x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact (Valuation.integer.integers v.1).mem_of_integral (hf.map_of_comp_eq φ (RingHom.id Ω) rfl)

theorem artin_galois_le_lem_448 (h_le_hyp_1704 : ArtinGaloisStruct418) {v : Place Ω} {b : AlgebraicNumbers} {e : ℕ}
    (core_arithmetic_eq_lem_15176 : C.Over v b e) {f : Ω} (hf : v.1 f ≤ 1) : v.1 (C.d f) ≤ exp (e - 1 : ℤ) := by
  have : ArtinGaloisNs1868.V.CoreArithmeticNs2252 AlgebraicNumbers Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  obtain ⟨a, ha⟩ := ArtinGaloisNs1868.V.artin_galois_lt_lem_138 (k := AlgebraicNumbers) (F := Ω) v hf
  have h_deg_hyp_22 : C.d (f - algebraMap AlgebraicNumbers Ω a) = C.d f := by rw [map_sub, C.d.map_algebraMap, sub_zero]
  rcases eq_or_ne (f - algebraMap AlgebraicNumbers Ω a) 0 with h0 | h0
  · rw [← h_deg_hyp_22, h0, map_zero, map_zero]
    exact zero_le
  obtain ⟨j, hj⟩ : ∃ j : ℤ, v.1 (f - algebraMap AlgebraicNumbers Ω a) = exp (-j) :=
    ⟨-log (v.1 (f - algebraMap AlgebraicNumbers Ω a)), by rw [neg_neg, exp_log ((_root_.map_ne_zero _).2 h0)]⟩
  have hj1 : 1 ≤ j := by
    have h := ha
    rw [hj, ← exp_zero, exp_lt_exp] at h
    omega
  have h_step_hyp_29518 : v.1 ((j : Ω) * (f - algebraMap AlgebraicNumbers Ω a)) = v.1 (f - algebraMap AlgebraicNumbers Ω a) := by
    rw [map_mul, artin_galois_ne_zero_lem_8 v (by omega), one_mul]
  have h2 : v.1 (e * (C.t - algebraMap AlgebraicNumbers Ω b) * C.d (f - algebraMap AlgebraicNumbers Ω a)) = exp (-j) := by
    rw [← hj, ← h_step_hyp_29518]
    apply Valuation.map_eq_of_sub_lt
    rw [h_step_hyp_29518]
    exact h_le_hyp_1704 Ω C v b e j _ core_arithmetic_eq_lem_15176 hj
  rw [h_deg_hyp_22] at h2
  rw [artin_galois_eq_lem_8292 core_arithmetic_eq_lem_15176.1.ne' core_arithmetic_eq_lem_15176.2 h2, exp_le_exp]
  omega

theorem artin_galois_eq_lem_1012 (h_le_hyp_1704 : ArtinGaloisStruct418) {v : Place Ω} {b : AlgebraicNumbers} {e : ℕ}
    (core_arithmetic_eq_lem_15176 : C.Over v b e) {f : Ω} (hf : v.1 f = exp (-1 : ℤ)) :
    v.1 (C.d f) = exp (e - 1 : ℤ) := by
  have h_step_hyp_29518 : v.1 (((1 : ℤ) : Ω) * f) = v.1 f := by rw [Int.cast_one, one_mul]
  have h2 : v.1 (e * (C.t - algebraMap AlgebraicNumbers Ω b) * C.d f) = exp (-1 : ℤ) := by
    rw [← hf, ← h_step_hyp_29518]
    apply Valuation.map_eq_of_sub_lt
    rw [h_step_hyp_29518]
    exact h_le_hyp_1704 Ω C v b e 1 f core_arithmetic_eq_lem_15176 hf
  exact artin_galois_eq_lem_8292 core_arithmetic_eq_lem_15176.1.ne' core_arithmetic_eq_lem_15176.2 h2
end CoreArithmeticNs2430

theorem abs_lt_lem_550 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (v : Place Ω)
    (x z : Ω) (k : ℤ) (hx : v.1 x = exp k) : {c : AlgebraicNumbers | v.1 (x + c • z) < exp k}.Subsingleton := by
  intro c₁ h₁ c₂ h₂
  have h₁' : v.1 (x + c₁ • z) < exp k := h₁
  have h₂' : v.1 (x + c₂ • z) < exp k := h₂
  by_contra coeff_ne_zero_of_val_lem
  have hz : v.1 z < exp k := by
    have h := Valuation.map_sub_lt v.1 h₁' h₂'
    rwa [add_sub_add_left_eq_sub, ← sub_smul, Algebra.smul_def, map_mul,
      v.2.2 _ (sub_ne_zero.2 coeff_ne_zero_of_val_lem), one_mul] at h
  have hc : v.1 (c₁ • z) < exp k := by
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (artin_galois_eq_zero_lem_432 v c₁)).trans_lt hz
  have h := Valuation.map_sub_lt v.1 h₁' hc
  rw [add_sub_cancel_right, hx] at h
  exact lt_irrefl _ h

section
variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : ArtinGaloisNs80 K δ Λ) (i : K →+* AlgebraicNumbers)
  {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) (y : Ω)

theorem ArtinGaloisNs80.schemes_curves_prop_lem_1572 (hg : M.ArtinGaloisNs1996 i C y) :
    IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) y := by
  let φ : 𝓞 K →+* Algebra.adjoin AlgebraicNumbers {C.t} :=
    (algebraMap AlgebraicNumbers (Algebra.adjoin AlgebraicNumbers {C.t})).comp (i.comp (algebraMap (𝓞 K) K))
  let ψ : (𝓞 K)[X] →+* Algebra.adjoin AlgebraicNumbers {C.t} :=
    eval₂RingHom φ ⟨C.t, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hψ : (algebraMap (Algebra.adjoin AlgebraicNumbers {C.t}) Ω).comp ψ =
      eval₂RingHom (((algebraMap AlgebraicNumbers Ω).comp i).comp (algebraMap (𝓞 K) K)) C.t :=
    Polynomial.ringHom_ext (fun a => by simp [ψ, φ]) (by simp [ψ])
  refine ⟨M.g.map ψ, M.monic.map ψ, ?_⟩
  rw [eval₂_map, hψ]
  exact hg.1

theorem ArtinGaloisNs80.artin_galois_le_lem_2798 (hg : M.ArtinGaloisNs1996 i C y) : 1 ≤ C.degree_2 ∧ C.degree_2 ≤ δ := by
  obtain ⟨h0, -, hd⟩ := hg
  refine ⟨?_, hd ▸ M.degree⟩
  rw [hd, Nat.one_le_iff_ne_zero]
  intro h
  rw [eq_one_of_monic_natDegree_zero M.monic h] at h0
  simp [value_2] at h0

theorem ArtinGaloisNs80.ncard_le_lem_88 (h_step_hyp_56518 : NcardAbsStruct32) (hU : ArtinGaloisNs3092) (hg : M.ArtinGaloisNs1996 i C y) :
    C.IsAbsExistsPred328.Finite ∧ C.IsAbsExistsPred328.ncard ≤ 2 * δ ^ 4 := by
  classical
  have hφ : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp RingOfIntegers.coe_injective
  have hP : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 M.ne_zero
  set S := (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).roots.toFinset with h_step_hyp_43226
  have hS : S.card ≤ 2 * δ ^ 3 := by
    have hΔ : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (M.sized.2.2.1.2 0).1
    calc S.card ≤ Multiset.card (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).roots :=
          Multiset.toFinset_card_le _
      _ ≤ (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).natDegree := card_roots' _
      _ ≤ M.Δ.natDegree := natDegree_map_le
      _ ≤ 2 * δ ^ 3 := hΔ
  have hsub : C.IsAbsExistsPred328 ⊆ ⋃ b ∈ S, {v | ∃ e, C.Over v b e} := by
    rintro v ⟨b, e, core_arithmetic_eq_lem_15176, he⟩
    have hb := (hU K δ Λ M i Ω C y v b e hg core_arithmetic_eq_lem_15176 he).1
    refine Set.mem_biUnion (x := b) ?_ ⟨e, core_arithmetic_eq_lem_15176⟩
    rw [h_step_hyp_43226, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, eval_map]
    simpa [value_2] using hb
  have h_step_hyp_26934 : ∀ b, {v | ∃ e, C.Over v b e}.encard ≤ δ := fun b =>
    ((h_step_hyp_56518 Ω C).2.2.1 b).trans (by exact_mod_cast (M.artin_galois_le_lem_2798 i C y hg).2)
  have h_step_hyp_16682 : C.IsAbsExistsPred328.encard ≤ (2 * δ ^ 4 : ℕ) :=
    calc C.IsAbsExistsPred328.encard ≤ (⋃ b ∈ S, {v | ∃ e, C.Over v b e}).encard := Set.encard_le_encard hsub
      _ ≤ ∑ b ∈ S, {v | ∃ e, C.Over v b e}.encard := S.set_encard_biUnion_le _
      _ ≤ ∑ _b ∈ S, (δ : ℕ∞) := Finset.sum_le_sum fun b _ => h_step_hyp_26934 b
      _ = (S.card * δ : ℕ) := by simp
      _ ≤ (2 * δ ^ 4 : ℕ) := by
        have h : S.card * δ ≤ 2 * δ ^ 4 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
        exact_mod_cast h
  have hfin := Set.finite_of_encard_le_coe h_step_hyp_16682
  refine ⟨hfin, ?_⟩
  rw [← hfin.cast_ncard_eq] at h_step_hyp_16682
  exact_mod_cast h_step_hyp_16682
end

end ExplicitBounds.ArtinGaloisNs1930
