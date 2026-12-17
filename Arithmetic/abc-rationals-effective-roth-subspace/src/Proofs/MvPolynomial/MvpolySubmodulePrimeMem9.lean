import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem8
import Proofs.MvPolynomial.MvpolySubmoduleAlgHom12
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem10

section

noncomputable section

namespace aux_sym_4781.AuxNs2318

open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_4781.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

private theorem mem_of_submodule_lem_63 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k j : ℕ} {rel : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → AuxStruct4 K fun _ : ι => n} {x : AuxStruct4 K fun _ : ι => n}
    (h₁ : x ∈ submoduleDef_45 p (fun _ : ι => n) K 1 k) (h₂ : x ∈ submoduleDef_45 p (fun _ : ι => n) K τ (γ j))
    (h₃ : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ aux_sym_5167.aux_sym_8787 p K n k rel ⊔
      aux_sym_5167.null p K n k rel τ γ U j) * submoduleDef_45 p (fun _ : ι => n) K 1 k) :
    x ∈ aux_sym_5167.null p K n k rel τ γ U (j + 1) :=
  Submodule.mem_sup_right
    (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h₁, h₂⟩, (Submodule.mem_iInf _).2 h₃⟩)

private theorem mem_of_submodule_lem_62 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type}
    {n k d aux_sym_2730 : ℕ} {rel : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → AuxStruct4 K fun _ : ι => n} (F : ℕ → AuxStruct4 K fun _ : ι => n) (hd : 1 ≤ d)
    (hk : 2 * aux_sym_2730 ≤ k)
    (h₀ : F 0 ∈ (aux_sym_5167.null p K n k rel τ γ U 1 ⊔ aux_sym_5167.aux_sym_8787 p K n k rel) *
      submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ))
    (aux_sym_5024 : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ aux_sym_5167.aux_sym_8787 p K n k
        rel ⊔
      Submodule.span K {F j}) * submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ))
    (aux_sym_8921 : ∀ j, 1 ≤ j → j ≤ d → F j ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (k : ℝ) ∧
      F j ∈ submoduleDef_45 p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ aux_sym_5167.null p K n k rel τ γ U (d + 1) := by
  have h_step_3248 : submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) ≤ submoduleDef_45 p _ K 1 (k : ℝ) :=
    aux_sym_6652 (by exact_mod_cast (by omega : aux_sym_2730 ≤ k))
  suffices ∀ j, 1 ≤ j → j ≤ d → F j ∈ aux_sym_5167.null p K n k rel τ γ U (j + 1) from this d hd le_rfl
  intro j
  induction j with
  | zero => intro h; omega
  | succ j ih =>
    intro _ h_step_4516
    obtain ⟨h_step_24199, h_step_28006⟩ := aux_sym_8921 (j + 1) (by omega) h_step_4516
    refine mem_of_submodule_lem_63 h_step_24199 h_step_28006 fun f => ?_
    set S := Submodule.span K {U (j + 1) f} ⊔ aux_sym_5167.aux_sym_8787 p K n k rel ⊔
      aux_sym_5167.null p K n k rel τ γ U (j + 1)
    have hF : Submodule.span K {F j} * submoduleDef_45 p _ K 1 (aux_sym_2730 : ℝ) ≤ S * submoduleDef_45 p _ K 1 (k : ℝ) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · calc Submodule.span K {F 0} * submoduleDef_45 p _ K 1 (aux_sym_2730 : ℝ)
            ≤ (aux_sym_5167.null p K n k rel τ γ U 1 ⊔ aux_sym_5167.aux_sym_8787 p K n k rel) * submoduleDef_45 p _ K 1 (aux_sym_2730 : ℝ) *
                submoduleDef_45 p _ K 1 (aux_sym_2730 : ℝ) :=
              mul_le_mul' ((Submodule.span_singleton_le_iff_mem _ _).2 h₀) le_rfl
          _ = (aux_sym_5167.null p K n k rel τ γ U 1 ⊔ aux_sym_5167.aux_sym_8787 p K n k rel) *
                (submoduleDef_45 p _ K 1 (aux_sym_2730 : ℝ) * submoduleDef_45 p _ K 1 (aux_sym_2730 : ℝ)) := mul_assoc _ _ _
          _ ≤ S * submoduleDef_45 p _ K 1 (k : ℝ) :=
              mul_le_mul' (sup_le le_sup_right (le_sup_right.trans le_sup_left))
                ((aux_le_lem_786 _ _).trans (aux_sym_6652 (by exact_mod_cast (by omega : aux_sym_2730 + aux_sym_2730 ≤ k))))
      · exact mul_le_mul'
          ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega)) |>.trans le_sup_right) h_step_3248
    have hle : (Submodule.span K {U (j + 1) f} ⊔ aux_sym_5167.aux_sym_8787 p K n k rel ⊔ Submodule.span K {F
        j}) *
        submoduleDef_45 p _ K 1 (aux_sym_2730 : ℝ) ≤ S * submoduleDef_45 p _ K 1 (k : ℝ) := by
      rw [Submodule.sup_mul]
      exact sup_le (mul_le_mul' le_sup_left h_step_3248) hF
    exact hle (aux_sym_5024 j (by omega) f)

theorem mem_of_submodule_prime_lem (p : ℕ) [Fact p.Prime] (d r m k aux_sym_2730 : ℕ) (τ : aux_sym_5167.aux_sym_349.AuxStruct24 r → ℝ) (γ : ℕ →
    ℝ)
    (g : ℕ → ℕ) (F : ℕ → AuxStruct4 (aux_sym_7932 p) (auxDef_6823 d r m)) (hd : 1 ≤ d) (hk : 2 * aux_sym_2730 ≤ k)
    (h₀ : F 0 ∈ (aux_sym_5167.aux_sym_349.submodulePrimeAevalDef p (aux_sym_7932 p) d r m k τ γ g 1 ⊔ submoduleDef_135 p (aux_sym_7932 p) d r m
        k) *
      submoduleDef_45 p (auxDef_6823 d r m) _ 1 (aux_sym_2730 : ℝ))
    (aux_sym_5024 : ∀ j < d, F (j + 1) ∈
      (Submodule.span (aux_sym_7932 p) {(∏ i, aux_sym_2528 p (auxDef_6823 d r m) _ (X (aux_sym_5167.aux_sym_349.AuxStruct24.c, i))) ^ g
          (j + 1)} ⊔
          submoduleDef_135 p (aux_sym_7932 p) d r m k ⊔ Submodule.span (aux_sym_7932 p) {F j}) *
        submoduleDef_45 p (auxDef_6823 d r m) _ 1 (aux_sym_2730 : ℝ))
    (aux_sym_8921 : ∀ j, 1 ≤ j → j ≤ d → F j ∈ submoduleDef_45 p (auxDef_6823 d r m) _ 1 (k : ℝ) ∧
      F j ∈ submoduleDef_45 p (auxDef_6823 d r m) _ (fun x => τ x.1) (γ j)) :
    F d ∈ aux_sym_5167.aux_sym_349.submodulePrimeAevalDef p (aux_sym_7932 p) d r m k τ γ g (d + 1) :=
  mem_of_submodule_lem_62 F hd hk h₀ (fun j hj _ => aux_sym_5024 j hj) aux_sym_8921

theorem aux_lem_28115 : aux_sym_5167.aux_sym_349.primeProdDef_3 := by
  intro s l m κ d r k hC hd hr hl hk p _ hp τ hτ
  obtain ⟨hr₂, hκ, -⟩ := aux_le_lem_7309 s l m κ d r hd hr
  obtain ⟨h, δ, h0, hh, hδ, h_step_35614⟩ := hC p (aux_sym_7932 p) (r ^ 2) (by omega) (by omega)
  refine ⟨finsetSumDef_36 d κ δ, auxDef_6273 d κ, ?_⟩
  rw [← prod_of_mvpoly_lem_5 (aux_sym_7932 p) d r κ δ h]
  exact mem_of_submodule_prime_lem p d r m k (aux_sym_5167.aux_sym_349.aux_sym_5822 d r s l m κ / 2) τ (aux_sym_5167.aux_sym_349.aux_sym_9676 d r s l m κ τ)
      (aux_sym_5167.aux_sym_349.aux_sym_157 d s l m κ)
    (fun j => aux_sym_2528 p (auxDef_6823 d r m) _ (mvpolyProdDef_7 (aux_sym_7932 p) d r h κ δ j)) hd (by omega)
    (mem_of_mvpoly_prime_lem_11 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ h_step_35614 τ hτ)
    (fun j hj => submodule_prod_mem_of_mvpoly_lem_2 s l m κ d r k hd hr hl hk p hp h δ h0 hh hδ j hj)
    fun j hj₁ hj₂ =>
      have hF := mem_of_mvpoly_prime_lem_4 s l m κ d r hd hr p h δ hh hδ τ hτ j hj₁ hj₂
      ⟨aux_sym_3449 hF.1 (by exact_mod_cast hk), hF.2⟩

end aux_sym_4781.AuxNs2318
