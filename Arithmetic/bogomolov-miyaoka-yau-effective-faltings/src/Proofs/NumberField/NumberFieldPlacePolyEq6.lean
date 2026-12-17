import Proofs.Integration.IntegralNumberFieldPlace

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs9

open Module AuxNs6291 NumberField AuxNs5946 Polynomial Val
open scoped NNReal Classical

namespace AuxNs1522

variable {F K : Type} [Field F] [Algebra F aux_sym_7787] [Field K] [Algebra aux_sym_7787 K] {n : ℕ}
  (C : AuxNs1909 F K n)

theorem aux_eq_lem_2107 (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) (a : aux_sym_7787) (φ : K) : C.ρ γ (a • φ) = γ a • C.ρ γ φ := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, C.aux_sym_1933]

theorem aux_lem_31831 {φ : K} (z : F) (h : C.AuxNs243 F φ) : C.AuxNs243 F (up z • φ) := by
  intro γ hγ
  rw [aux_eq_lem_2107, hγ, h γ hγ]

theorem aux_lem_10677 {a b : K} (ha : C.AuxNs243 F a) (hb : C.AuxNs243 F b) : C.AuxNs243 F (a * b) := by
  intro γ hγ
  rw [map_mul, ha γ hγ, hb γ hγ]

theorem aux_lem_18081 {a b : K} (ha : C.AuxNs243 F a) (hb : C.AuxNs243 F b) : C.AuxNs243 F (a - b) := by
  intro γ hγ
  rw [map_sub, ha γ hγ, hb γ hγ]

theorem sum_mem_of_finset_lem_62 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, C.AuxNs243 F (f i)) :
    C.AuxNs243 F (∑ i ∈ s, f i) := by
  intro γ hγ
  rw [map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi γ hγ

theorem le_of_number_field_place_lem_27 [NumberField F] {v : AbsoluteValue aux_sym_7787 ℝ} {l : FinitePlace F} (aux_sym_6589 : AuxNs4698 v l)
    {a : F} (ha : l a ≤ 1) : v (up a) ≤ 1 := by
  obtain ⟨-, t, ht, hvt⟩ := aux_sym_6589
  rw [hvt]
  exact Real.rpow_le_one (by positivity) ha ht.le

end AuxNs1522

theorem AuxNs1522 : auxDef_4156 := by
  intro hP hR F K _ _ _ _ _ _ n C X g ν n₀ n₁ G q v l hx aux_sym_6589 hG η hη
  obtain ⟨hD, -, hind⟩ := hR F K n C
  obtain ⟨⟨m, c, p, hp, rfl⟩, h_step_29774⟩ := hη
  have hw : ∀ w ∈ aux_decl_303 n₀ n₁, ∀ j, C.AuxNs243 F (G w j) := hG
  have h_step_26370 : ∀ i, C.AuxNs243 F (p i) := by
    intro i
    obtain ⟨i', hi'⟩ := (hp i).1
    rw [← hi']
    exact hw 2 (by simp [aux_decl_303]) i'
  have h_step_52087 : ∀ j, C.AuxNs243 F (G (2 * n₀ + n₁ - 1) j) := hw _ (by simp [aux_decl_303])
  have h2 := h_step_29774
  choose M d φ hφ hsum using h2
  have h_step_27388 : ∀ j k, C.AuxNs243 F (φ j k) := by
    intro j k
    rcases (hφ j k).1 with ((⟨i, i', l', h⟩ | ⟨i, l', -, h⟩) | ⟨i, h⟩) <;>
      first | rw [h] | rw [← h]
    · have h0 := hw n₀ (by simp [aux_decl_303])
      have hD' : ∀ a, C.AuxNs243 F a → C.AuxNs243 F (X.D a) := fun a ha γ hγ => by
        rw [hD X hx γ a, ha γ hγ]
      exact AuxNs1522.aux_lem_10677 C (AuxNs1522.aux_lem_18081 C
        (AuxNs1522.aux_lem_10677 C (h0 i) (hD' _ (h0 i')))
        (AuxNs1522.aux_lem_10677 C (h0 i') (hD' _ (h0 i)))) (hw n₁ (by simp [aux_decl_303]) l')
    · exact AuxNs1522.aux_lem_10677 C (hw 2 (by simp [aux_decl_303]) i) (h_step_52087 l')
    · exact AuxNs1522.aux_lem_31831 C q (hw _ (by simp [aux_decl_303]) i)
  let x : (Fin m ⊕ Σ j : Fin (dim g (2 * n₀ + n₁ - 1)), Fin (M j)) → aux_sym_7787 :=
    Sum.elim c fun aux_sym_7353 => d aux_sym_7353.1 aux_sym_7353.2
  have hx1 : ∀ i, v (x i) ≤ 1 := by
    rintro (i | ⟨j, k⟩)
    · exact (hp i).2
    · exact (hφ j k).2
  obtain ⟨N, β, z, hβ, aux_sym_7917, hxs⟩ := hP.flat F v l aux_sym_6589 _ x hx1
  have aux_sym_10764 : ∀ r i, v (up (z r i)) ≤ 1 := fun r i => AuxNs1522.le_of_number_field_place_lem_27 aux_sym_6589 ((aux_sym_7917 r).2 i)
  let η' : Fin N → K := fun r => ∑ i, up (z r (.inl i)) • p i
  let χ : Fin N → Fin (dim g (2 * n₀ + n₁ - 1)) → K := fun r j =>
    ∑ k, up (z r (.inr ⟨j, k⟩)) • φ j k
  have h_step_20430 : ∀ r, C.AuxNs243 F (η' r) := fun r =>
    AuxNs1522.sum_mem_of_finset_lem_62 C _ _ fun i _ => AuxNs1522.aux_lem_31831 C _ (h_step_26370 i)
  have h_step_9814 : ∀ r j, C.AuxNs243 F (χ r j) := fun r j =>
    AuxNs1522.sum_mem_of_finset_lem_62 C _ _ fun k _ => AuxNs1522.aux_lem_31831 C _ (h_step_27388 j k)
  have h_step_13428 : ∑ i, c i • p i = ∑ r, β r • η' r := by
    have hc : ∀ i, c i = ∑ r, β r * up (z r (.inl i)) := fun i => hxs (.inl i)
    simp only [η', Finset.smul_sum, smul_smul, hc, Finset.sum_smul]
    exact Finset.sum_comm
  have h_step_43629 : ∀ j, (∑ i, c i • p i) * G (2 * n₀ + n₁ - 1) j = ∑ r, β r • χ r j := by
    intro j
    have hd : ∀ k, d j k = ∑ r, β r * up (z r (.inr ⟨j, k⟩)) := fun k => hxs (.inr ⟨j, k⟩)
    rw [hsum j]
    simp only [χ, Finset.smul_sum, smul_smul, hd, Finset.sum_smul]
    exact Finset.sum_comm
  have aux_sym_6647 : ∀ j r, η' r * G (2 * n₀ + n₁ - 1) j = χ r j := by
    intro j
    have h0 : ∑ r, β r • (η' r * G (2 * n₀ + n₁ - 1) j - χ r j) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← h_step_43629 j, h_step_13428, Finset.sum_mul, smul_mul_assoc]
      exact sub_self _
    intro r
    exact sub_eq_zero.mp (hind N β _ hβ (fun r => AuxNs1522.aux_lem_18081 C
      (AuxNs1522.aux_lem_10677 C (h_step_20430 r) (h_step_52087 j)) (h_step_9814 r j)) h0 r)
  refine ⟨N, β, η', fun r => ⟨⟨⟨⟨m, _, p, fun i => ⟨(hp i).1, aux_sym_10764 r (.inl i)⟩, rfl⟩, fun j => ?_⟩,
    h_step_20430 r⟩, (aux_sym_7917 r).1⟩, h_step_13428⟩
  exact ⟨M j, _, φ j, fun k => ⟨(hφ j k).1, aux_sym_10764 r (.inr ⟨j, k⟩)⟩, aux_sym_6647 j r⟩

end aux_sym_5167.AuxNs6225.AuxNs9
