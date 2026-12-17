import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs13
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyIff13

noncomputable section
namespace aux_sym_4781.AuxNs4211
open aux_sym_5167 aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module WithZero aux_sym_5167.D

section Constants
variable {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω]

private lemma alg_hom_le_lem_20 (v : aux_sym_9762 Ω) (a : aux_sym_4014) : v.1 (algebraMap aux_sym_4014 Ω a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · exact (v.2.2 a h).le

private lemma aux_eq_lem_235 (v : aux_sym_9762 Ω) {n : ℕ} (hn : n ≠ 0) : v.1 (n : Ω) = 1 := by
  rw [← map_natCast (algebraMap aux_sym_4014 Ω)]
  exact v.2.2 _ (Nat.cast_ne_zero.2 hn)

private lemma aux_eq_lem_151 (v : aux_sym_9762 Ω) {n : ℤ} (hn : n ≠ 0) : v.1 (n : Ω) = 1 := by
  rw [← map_intCast (algebraMap aux_sym_4014 Ω)]
  exact v.2.2 _ (Int.cast_ne_zero.2 hn)

private lemma exp_eq_lem_90 {v : aux_sym_9762 Ω} {e : ℕ} {j : ℤ} {s g : Ω} (he : e ≠ 0)
    (hs : v.1 s = exp (-e : ℤ)) (h : v.1 (e * s * g) = exp (-j)) : v.1 g = exp (e - j) := by
  rw [map_mul, map_mul, aux_eq_lem_235 v he, one_mul, hs] at h
  calc v.1 g = exp (e : ℤ) * (exp (-e : ℤ) * v.1 g) := by
        rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    _ = exp (e - j) := by rw [h, ← exp_add, sub_eq_add_neg]

end Constants

private lemma eq_of_list_lem_27 {α β : Type} [Add α] (f : α → β → α)
    (hf : ∀ u u' p, f (u + u') p = f u p + f u' p)
    (l : List β) (w w' : α) : l.foldl f (w + w') = l.foldl f w + l.foldl f w' := by
  induction l generalizing w w' with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, hf, ih]

private lemma eq_of_list_lem_68 {α β γ : Type} [SMul γ α] (f : α → β → α) (a : γ)
    (hf : ∀ u p, f (a • u) p = a • f u p) (l : List β) (w : α) :
    l.foldl f (a • w) = a • l.foldl f w := by
  induction l generalizing w with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons, hf, ih]

namespace AuxStruct209
variable {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω)

def aux_sym_9253 : Set (aux_sym_9762 Ω) := {v | ∃ b e, C.Over v b e ∧ 2 ≤ e}

theorem aux_eq_lem_2569 (ρ : Ω) (N M : ℕ) (w w' : Ω) :
    C.aux_decl_178 ρ N M (w + w') = C.aux_decl_178 ρ N M w + C.aux_decl_178 ρ N M w' := by
  refine eq_of_list_lem_27 _ (fun u u' p => ?_) _ w w'
  rw [map_add]
  ring

theorem aux_eq_lem_3765 (ρ : Ω) (N M : ℕ) (a : aux_sym_4014) (w : Ω) :
    C.aux_decl_178 ρ N M (a • w) = a • C.aux_decl_178 ρ N M w := by
  refine eq_of_list_lem_68 _ a (fun u p => ?_) _ w
  rw [C.d.map_smul]
  simp only [Algebra.smul_def]
  ring

theorem aux_le_lem_4310 {v : aux_sym_9762 Ω} (aux_sym_6589 : v.1 C.t ≤ 1) {f : Ω}
    (hf : IsIntegral (Algebra.adjoin aux_sym_4014 {C.t}) f) : v.1 f ≤ 1 := by
  have hA : ∀ x ∈ Algebra.adjoin aux_sym_4014 {C.t}, v.1 x ≤ 1 := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h => rw [Set.mem_singleton_iff.1 h]; exact aux_sym_6589
    | algebraMap r => exact alg_hom_le_lem_20 v r
    | add x y _ _ hx hy => exact v.1.map_add_le hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy
  let φ : Algebra.adjoin aux_sym_4014 {C.t} →+* v.1.integer :=
    { toFun := fun x => ⟨x, hA x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact (Valuation.integer.integers v.1).mem_of_integral (hf.map_of_comp_eq φ (RingHom.id Ω) rfl)

theorem exp_le_lem_40 (h_step_6363 : auxDef_9075) {v : aux_sym_9762 Ω} {b : aux_sym_4014} {e : ℕ}
    (aux_sym_6589 : C.Over v b e) {f : Ω} (hf : v.1 f ≤ 1) : v.1 (C.d f) ≤ exp (e - 1 : ℤ) := by
  have : aux_sym_6463.V.aux_sym_6047 aux_sym_4014 Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  obtain ⟨a, ha⟩ := aux_sym_6463.V.alg_hom_lt_lem_2 (k := aux_sym_4014) (F := Ω) v hf
  have h_step_54001 : C.d (f - algebraMap aux_sym_4014 Ω a) = C.d f := by rw [map_sub, C.d.map_algebraMap, sub_zero]
  rcases eq_or_ne (f - algebraMap aux_sym_4014 Ω a) 0 with h0 | h0
  · rw [← h_step_54001, h0, map_zero, map_zero]
    exact zero_le
  obtain ⟨j, hj⟩ : ∃ j : ℤ, v.1 (f - algebraMap aux_sym_4014 Ω a) = exp (-j) :=
    ⟨-log (v.1 (f - algebraMap aux_sym_4014 Ω a)), by rw [neg_neg, exp_log ((_root_.map_ne_zero _).2 h0)]⟩
  have hj1 : 1 ≤ j := by
    have h := ha
    rw [hj, ← exp_zero, exp_lt_exp] at h
    omega
  have h_step_26083 : v.1 ((j : Ω) * (f - algebraMap aux_sym_4014 Ω a)) = v.1 (f - algebraMap aux_sym_4014 Ω a) := by
    rw [map_mul, aux_eq_lem_151 v (by omega), one_mul]
  have h2 : v.1 (e * (C.t - algebraMap aux_sym_4014 Ω b) * C.d (f - algebraMap aux_sym_4014 Ω a)) = exp (-j) := by
    rw [← hj, ← h_step_26083]
    apply Valuation.map_eq_of_sub_lt
    rw [h_step_26083]
    exact h_step_6363 Ω C v b e j _ aux_sym_6589 hj
  rw [h_step_54001] at h2
  rw [exp_eq_lem_90 aux_sym_6589.1.ne' aux_sym_6589.2 h2, exp_le_exp]
  omega

theorem exp_eq_lem_12 (h_step_6363 : auxDef_9075) {v : aux_sym_9762 Ω} {b : aux_sym_4014} {e : ℕ}
    (aux_sym_6589 : C.Over v b e) {f : Ω} (hf : v.1 f = exp (-1 : ℤ)) :
    v.1 (C.d f) = exp (e - 1 : ℤ) := by
  have h_step_26083 : v.1 (((1 : ℤ) : Ω) * f) = v.1 f := by rw [Int.cast_one, one_mul]
  have h2 : v.1 (e * (C.t - algebraMap aux_sym_4014 Ω b) * C.d f) = exp (-1 : ℤ) := by
    rw [← hf, ← h_step_26083]
    apply Valuation.map_eq_of_sub_lt
    rw [h_step_26083]
    exact h_step_6363 Ω C v b e 1 f aux_sym_6589 hf
  exact exp_eq_lem_90 aux_sym_6589.1.ne' aux_sym_6589.2 h2
end AuxStruct209

theorem exp_lt_lem_25 {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (v : aux_sym_9762 Ω)
    (x z : Ω) (k : ℤ) (hx : v.1 x = exp k) : {c : aux_sym_4014 | v.1 (x + c • z) < exp k}.Subsingleton := by
  intro c₁ h₁ c₂ h₂
  have h₁' : v.1 (x + c₁ • z) < exp k := h₁
  have h₂' : v.1 (x + c₂ • z) < exp k := h₂
  by_contra aux_sym_8036
  have hz : v.1 z < exp k := by
    have h := Valuation.map_sub_lt v.1 h₁' h₂'
    rwa [add_sub_add_left_eq_sub, ← sub_smul, Algebra.smul_def, map_mul,
      v.2.2 _ (sub_ne_zero.2 aux_sym_8036), one_mul] at h
  have hc : v.1 (c₁ • z) < exp k := by
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' (alg_hom_le_lem_20 v c₁)).trans_lt hz
  have h := Valuation.map_sub_lt v.1 h₁' hc
  rw [add_sub_cancel_right, hx] at h
  exact lt_irrefl _ h

section
variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : AuxNs400 K δ Λ) (i : K →+* aux_sym_4014)
  {Ω : Type} [Field Ω] [Algebra aux_sym_4014 Ω] (C : AuxStruct209 Ω) (y : Ω)

theorem AuxNs400.aux_lem_31174 (hg : M.AuxNs4317 i C y) :
    IsIntegral (Algebra.adjoin aux_sym_4014 {C.t}) y := by
  let φ : 𝓞 K →+* Algebra.adjoin aux_sym_4014 {C.t} :=
    (algebraMap aux_sym_4014 (Algebra.adjoin aux_sym_4014 {C.t})).comp (i.comp (algebraMap (𝓞 K) K))
  let ψ : (𝓞 K)[X] →+* Algebra.adjoin aux_sym_4014 {C.t} :=
    eval₂RingHom φ ⟨C.t, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hψ : (algebraMap (Algebra.adjoin aux_sym_4014 {C.t}) Ω).comp ψ =
      eval₂RingHom (((algebraMap aux_sym_4014 Ω).comp i).comp (algebraMap (𝓞 K) K)) C.t :=
    Polynomial.ringHom_ext (fun a => by simp [ψ, φ]) (by simp [ψ])
  refine ⟨M.g.map ψ, M.monic.map ψ, ?_⟩
  rw [eval₂_map, hψ]
  exact hg.1

theorem AuxNs400.aux_le_lem_7863 (hg : M.AuxNs4317 i C y) : 1 ≤ C.aux_sym_327 ∧ C.aux_sym_327 ≤ δ := by
  obtain ⟨h0, -, hd⟩ := hg
  refine ⟨?_, hd ▸ M.degree⟩
  rw [hd, Nat.one_le_iff_ne_zero]
  intro h
  rw [eq_one_of_monic_natDegree_zero M.monic h] at h0
  simp [aux_sym_42] at h0

theorem AuxNs400.aux_le_lem_9441 (h_step_50015 : auxDef_14189) (hU : AuxNs6724) (hg : M.AuxNs4317 i C y) :
    C.aux_sym_9253.Finite ∧ C.aux_sym_9253.ncard ≤ 2 * δ ^ 4 := by
  classical
  have hφ : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp RingOfIntegers.coe_injective
  have hP : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 M.ne_zero
  set S := (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).roots.toFinset with h_step_38171
  have hS : S.card ≤ 2 * δ ^ 3 := by
    have hΔ : M.Δ.natDegree ≤ 2 * δ ^ 3 := by simpa using (M.sized.2.2.1.2 0).1
    calc S.card ≤ Multiset.card (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).roots :=
          Multiset.toFinset_card_le _
      _ ≤ (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).natDegree := card_roots' _
      _ ≤ M.Δ.natDegree := natDegree_map_le
      _ ≤ 2 * δ ^ 3 := hΔ
  have hsub : C.aux_sym_9253 ⊆ ⋃ b ∈ S, {v | ∃ e, C.Over v b e} := by
    rintro v ⟨b, e, aux_sym_6589, he⟩
    have hb := (hU K δ Λ M i Ω C y v b e hg aux_sym_6589 he).1
    refine Set.mem_biUnion (x := b) ?_ ⟨e, aux_sym_6589⟩
    rw [h_step_38171, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, eval_map]
    simpa [aux_sym_42] using hb
  have h_step_23817 : ∀ b, {v | ∃ e, C.Over v b e}.encard ≤ δ := fun b =>
    ((h_step_50015 Ω C).2.2.1 b).trans (by exact_mod_cast (M.aux_le_lem_7863 i C y hg).2)
  have h_step_14687 : C.aux_sym_9253.encard ≤ (2 * δ ^ 4 : ℕ) :=
    calc C.aux_sym_9253.encard ≤ (⋃ b ∈ S, {v | ∃ e, C.Over v b e}).encard := Set.encard_le_encard hsub
      _ ≤ ∑ b ∈ S, {v | ∃ e, C.Over v b e}.encard := S.set_encard_biUnion_le _
      _ ≤ ∑ _b ∈ S, (δ : ℕ∞) := Finset.sum_le_sum fun b _ => h_step_23817 b
      _ = (S.card * δ : ℕ) := by simp
      _ ≤ (2 * δ ^ 4 : ℕ) := by
        have h : S.card * δ ≤ 2 * δ ^ 4 := (Nat.mul_le_mul_right _ hS).trans_eq (by ring)
        exact_mod_cast h
  have hfin := Set.finite_of_encard_le_coe h_step_14687
  refine ⟨hfin, ?_⟩
  rw [← hfin.cast_ncard_eq] at h_step_14687
  exact_mod_cast h_step_14687
end

end aux_sym_4781.AuxNs4211
