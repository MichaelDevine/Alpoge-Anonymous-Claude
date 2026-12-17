import Proofs.WittVector.WittMvpolyFinrankLt
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem aux_le_lem_3109 {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDef_45 p dep K 1 γ ≤ submoduleDef_45 p dep K 1 γ' :=
  fun _ hQ => aux_sym_6919.2 fun a ha => (aux_sym_6919.1 hQ a ha).trans h

private theorem aux_mem_lem_2158 {γ : ℝ} (hγ : 0 ≤ γ) (k : K) : (C k : AuxStruct4 K dep) ∈ submoduleDef_45 p dep K 1 γ := by
  refine aux_sym_6919.2 fun a ha => ?_
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simpa [aux_sym_377] using hγ

private theorem sum_prod_mem_of_finset_lem_24 {α : Type} (s : Finset α) (f : α → AuxStruct4 K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ submoduleDef_45 p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ submoduleDef_45 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using aux_mem_lem_2158 p le_rfl (1 : K)
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact aux_sym_3570 (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem
        hi))

private theorem mem_of_submodule_lem_98 (J : Submodule K (AuxStruct4 K dep)) {D e D' : ℝ} (hle : D + e ≤ D') {z
    y : AuxStruct4 K dep}
    (hz : z ∈ submoduleDef_45 p dep K 1 e) (hy : y ∈ J * submoduleDef_45 p dep K 1 D) : z * y ∈ J * submoduleDef_45 p dep K 1 D' := by
  have aux_sym_5952 : J * submoduleDef_45 p dep K 1 D ≤ (J * submoduleDef_45 p dep K 1 D').comap (LinearMap.mulLeft K z) := by
    refine Submodule.mul_le.2 fun j hj q hq => Submodule.mem_comap.2 ?_
    rw [LinearMap.mulLeft_apply, mul_left_comm, mul_comm z q]
    exact Submodule.mul_mem_mul hj (aux_le_lem_3109 p hle (aux_sym_3570 hq hz))
  exact Submodule.mem_comap.1 (aux_sym_5952 hy)

theorem submodule_card_mem_of_finset_lem {τ : Type} [Fintype τ] [DecidableEq τ] (J : Submodule K (AuxStruct4 K
    dep))
    (v A : τ → AuxStruct4 K dep) (G : τ → ℕ) (T : ℕ) (c : K) (hc : c ≠ 0) (aux_sym_6589 : ∀ g, v g ∈ submoduleDef_45 p dep K 1 1)
    (hA : ∀ g, A g ∈ submoduleDef_45 p dep K 1 1)
    (hrel : (∑ g, A g * ∏ g' ∈ Finset.univ.erase g, v g' ^ G g') - C c ∈ J) {P : AuxStruct4 K dep} {D : ℝ}
    (hP0 : P ∈ submoduleDef_45 p dep K 1 D)
    (hP : ∀ g, P ∈ Submodule.span K {v g ^ (G g * T)} * submoduleDef_45 p dep K 1 D ⊔ J * submoduleDef_45 p dep K 1 D) :
    P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * submoduleDef_45 p dep K 1 (D + Fintype.card τ * T * (1 + ∑
        g, G g)) ⊔
      J * submoduleDef_45 p dep K 1 (D + Fintype.card τ * T * (1 + ∑ g, G g)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + ∑ g, (G g : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card τ * T := ⟨_, rfl⟩
  have aux_sym_9303 : 1 ≤ L := by
    have : (0 : ℝ) ≤ ∑ g, (G g : ℝ) := Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
    rw [hL]; linarith
  have he : D + (n : ℝ) * L = D + Fintype.card τ * T * (1 + ∑ g, G g) := by
    rw [hn, hL]; push_cast; ring
  rw [← he]
  obtain ⟨e, aux_sym_7719⟩ : ∃ e : ℝ, e = D + (n : ℝ) * L := ⟨_, rfl⟩
  rw [← aux_sym_7719]
  have h_step_41706 : D ≤ e := by
    have : (0 : ℝ) ≤ n * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [aux_sym_7719]; linarith
  rcases isEmpty_or_nonempty τ with hτ | hτ
  · have h_step_10688 : C c ∈ J := by simpa using hrel
    have hPc : C c * (c⁻¹ • P)    = P := by
      rw [mul_smul_comm, C_mul',  smul_smul, inv_mul_cancel₀ hc, one_smul]
    refine Submodule.mem_sup_right ?_
    rw [← hPc]
    exact Submodule.mul_mem_mul   h_step_10688 (aux_le_lem_3109 p h_step_41706 (Submodule.smul_mem _ _ hP0))
  obtain ⟨W, h_step_33335⟩ : ∃ W : τ → AuxStruct4 K dep, W = fun g => ∏ g' ∈ Finset.univ.erase g, v g' ^ G g' :=
      ⟨_, rfl⟩
  obtain ⟨S, h_step_38171⟩ : ∃ S : AuxStruct4 K dep, S = ∑ g, A g * W g := ⟨_, rfl⟩
  have h_step_16724 : S - C c ∈ J := by rw [h_step_38171, h_step_33335]; exact hrel
  have h_step_7449 : ∀ g, W g * v g ^ G g = ∏ g', v g' ^ G g' := by
    intro g; rw [h_step_33335]; exact Finset.prod_erase_mul _ _ (Finset.mem_univ g)
  have hW : ∀ g, W g ∈ submoduleDef_45 p dep K 1 (L - 1) := by
    intro g
    rw [h_step_33335]
    refine aux_le_lem_3109 p ?_ (sum_prod_mem_of_finset_lem_24 p (Finset.univ.erase g) (fun g' => v g' ^ G g')
      (fun g' => (G g' : ℝ) * 1) fun g' _ => aux_mem_lem_1507 (aux_sym_6589 g') (G g'))
    simp only [mul_one]
    rw [hL, add_sub_cancel_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
        Nat.cast_nonneg _
  have h_step_25723 : ∀ g, A g * W g ∈ submoduleDef_45 p dep K 1 L := by
    intro g
    have h := aux_sym_3570 (hA g) (hW g)
    rwa [show (1 : ℝ) + (L - 1) = L by ring] at h
  have hS : S ∈ submoduleDef_45 p dep K 1 L := by rw [h_step_38171]; exact sum_mem fun g _ => h_step_25723 g
  obtain ⟨R, h_step_40938⟩ : ∃ R : AuxStruct4 K dep, R = ∑ i ∈ Finset.range n, S ^ i * C c ^ (n - 1 - i) := ⟨_, rfl⟩
  have h_step_54523 : R * (S - C c) = S ^ n - C c ^ n := by rw [h_step_40938]; exact geom_sum₂_mul S (C c) n
  have hR : R ∈ submoduleDef_45 p dep K 1 (n * L) := by
    rw [h_step_40938]
    refine sum_mem fun i hi => ?_
    have h1 := aux_sym_3570 (aux_mem_lem_1507 hS i) (aux_mem_lem_2158 p (dep := dep) le_rfl (c ^ (n - 1 - i)))
    rw [add_zero, map_pow] at h1
    refine aux_le_lem_3109 p ?_ h1
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.1 hi).le) (by linarith)
  have aux_sym_5952 : (S ^ n - C c ^ n) * P ∈ J * submoduleDef_45 p dep K 1 e := by
    rw [← h_step_54523, show R * (S - C c) * P = (S - C c) * (R * P) by ring]
    exact Submodule.mul_mem_mul h_step_16724 (aux_le_lem_3109 p (by rw [aux_sym_7719]; linarith) (aux_sym_3570 hR hP0))
  have hSn : S ^ n * P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * submoduleDef_45 p dep K 1 e ⊔ J * submoduleDef_45 p dep
      K 1 e := by
    rw [h_step_38171, Finset.sum_pow', Finset.sum_mul]
    refine sum_mem fun φ _ => ?_
    obtain ⟨g, hg⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := φ) (n := T)
      (by rw [Fintype.card_fin, hn])
    obtain ⟨F, h_step_9772, h_step_9216⟩ := Finset.exists_subset_card_eq hg
    have hFg : ∀ i ∈ F, φ i = g := fun i hi => (Finset.mem_filter.1 (h_step_9772 hi)).2
    have h_step_1598 : ∏ i ∈ F, A (φ i) * W (φ i) = (A g * W g) ^ T := by
      rw [← h_step_9216, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by rw [hFg i hi]
    have hcard : (T : ℝ) + (Fᶜ.card : ℝ) = n := by
      have h := Finset.card_add_card_compl F
      rw [h_step_9216, Fintype.card_fin] at h
      exact_mod_cast h
    have aux_sym_6924 : (n : ℝ) * L = T * L + Fᶜ.card * L := by rw [← hcard]; ring
    have h_step_43054 : (T : ℝ) * 1 ≤ T * L := mul_le_mul_of_nonneg_left aux_sym_9303 (Nat.cast_nonneg T)
    have hQ := sum_prod_mem_of_finset_lem_24 p Fᶜ (fun i => A (φ i) * W (φ i)) (fun _ => L) fun i _ => h_step_25723 (φ i)
    rw [Finset.sum_const, nsmul_eq_mul] at hQ
    rw [← Finset.prod_mul_prod_compl F, h_step_1598]
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hP g)
    obtain ⟨q, hq, h_step_14307⟩ := Submodule.mem_span_singleton_mul.1 hx
    rw [← hxy, ← h_step_14307, mul_add]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [show (A g * W g) ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * (v g ^ (G g * T) * q) =
          (W g * v g ^ G g) ^ T * (A g ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * q) by
              rw [pow_mul]; ring, h_step_7449 g]
      refine Submodule.mem_span_singleton_mul.2 ⟨_, aux_le_lem_3109 p ?_ (aux_sym_3570 (aux_sym_3570 (aux_mem_lem_1507
          (hA g) T) hQ) hq), rfl⟩
      rw [aux_sym_7719]; linarith
    · exact mem_of_submodule_lem_98 p J (by rw [aux_sym_7719]; linarith) (aux_sym_3570 (aux_mem_lem_1507 (h_step_25723 g) T) hQ) hy
  have aux_sym_7077 : C (c ^ n) * P = S ^ n * P - (S ^ n - C c ^ n) * P := by rw [map_pow]; ring
  have hmem : C (c ^ n) * P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * submoduleDef_45 p dep K 1 e ⊔ J * submoduleDef_45
      p dep K 1 e := by
    rw [aux_sym_7077]; exact sub_mem hSn (Submodule.mem_sup_right aux_sym_5952)
  have hPc : (c ^ n)⁻¹ • (C (c ^ n) * P) = P := by
    rw [C_mul', smul_smul, inv_mul_cancel₀ (pow_ne_zero n hc), one_smul]
  rw [← hPc]
  exact Submodule.smul_mem _ _ hmem
end

end aux_sym_4781.AuxNs4098
