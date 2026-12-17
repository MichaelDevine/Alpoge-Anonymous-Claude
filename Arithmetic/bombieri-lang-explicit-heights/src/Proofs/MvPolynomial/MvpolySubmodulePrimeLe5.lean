import Proofs.MvPolynomial.MvpolySubmodulePrime10

noncomputable section
namespace aux_sym_5167.A
open aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : aux_sym_3628 p κ (AuxStruct4 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → AuxStruct4 K fun _ : ι => n}

theorem aux_le_lem_3137 {ω : ι → ℝ} {a b : ℝ} (h : a ≤ b) :
    submoduleDef_45 p (fun _ : ι => n) K ω a ≤ submoduleDef_45 p (fun _ : ι => n) K ω b := by
  intro Q hQ
  exact aux_sym_6919.2 fun x hx => (aux_sym_6919.1 hQ x hx).trans h

theorem aux_le_lem_8106 {ω : ι → ℝ} {a b : ℝ} :
    submoduleDef_45 p (fun _ : ι => n) K ω a * submoduleDef_45 p (fun _ : ι => n) K ω b ≤ submoduleDef_45 p (fun _ : ι => n) K ω (a + b) :=
  Submodule.mul_le.2 fun _ hQ _ hR => aux_sym_3570 hQ hR

theorem le_of_submodule_lem_63 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

theorem mem_of_submodule_lem_126 {j : ℕ} {x : AuxStruct4 K fun _ : ι => n} (h1 : x ∈ submoduleDef_45 p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ submoduleDef_45 p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U j) *
      submoduleDef_45 p (fun _ : ι => n) K 1 k) :
    x ∈ aux_sym_5167.null p K n k rr τ γ U (j + 1) := by
  rw [aux_sym_5167.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem mem_of_submodule_lem_39 {d aux_sym_2730 : ℕ} (F : ℕ → AuxStruct4 K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * aux_sym_2730 ≤ k)
    (h0 : F 0 ∈ (aux_sym_5167.null p K n k rr τ γ U 1 ⊔ aux_sym_8787 p K n k rr) * submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔
      Submodule.span K {F j}) * submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ))
    (aux_sym_8921 : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ submoduleDef_45 p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ submoduleDef_45 p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ aux_sym_5167.null p K n k rr τ γ U (d + 1) := by
  have h_step_3248 : (aux_sym_2730 : ℝ) ≤ k := by exact_mod_cast (by omega : aux_sym_2730 ≤ k)
  have h2 : (aux_sym_2730 : ℝ) + aux_sym_2730 ≤ k := by exact_mod_cast (by omega : aux_sym_2730 + aux_sym_2730 ≤ k)
  have hD : submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) ≤ submoduleDef_45 p (fun _ : ι => n) K 1 (k : ℝ) := aux_le_lem_3137 h_step_3248
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ aux_sym_5167.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ h_step_4516
      obtain ⟨aux_sym_1538, aux_sym_5488⟩ := aux_sym_8921 (j + 1) (by omega) h_step_4516
      refine mem_of_submodule_lem_126 aux_sym_1538 aux_sym_5488 fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : aux_sym_8787 p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : aux_sym_5167.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U (j + 1)) *
            submoduleDef_45 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (aux_sym_5167.null p K n k rr τ γ U 1 ⊔ aux_sym_8787 p K n k rr) * submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ)
              ≤ (aux_sym_5167.null p K n k rr τ γ U 1 ⊔ aux_sym_8787 p K n k rr) * submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) *
                  submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) := le_of_submodule_lem_63 hs0 le_rfl
            _ = (aux_sym_5167.null p K n k rr τ γ U 1 ⊔ aux_sym_8787 p K n k rr) * (submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) *
                  submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ)) := mul_assoc _ _ _
            _ ≤ _ := le_of_submodule_lem_63 (sup_le hC hB) (aux_le_lem_8106.trans (aux_le_lem_3137 h2))
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact le_of_submodule_lem_63 hs1 hD
      have aux_sym_3246 : (Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔ Submodule.span K {F j}) *
          submoduleDef_45 p (fun _ : ι => n) K 1 (aux_sym_2730 : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ aux_sym_8787 p K n k rr ⊔ aux_sym_5167.null p K n k rr τ γ U (j + 1)) *
            submoduleDef_45 p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (le_of_submodule_lem_63 hA hD) (le_of_submodule_lem_63 hB hD)) hF
      exact aux_sym_3246 (hs j (by omega) f)
  exact key d hd le_rfl
end

theorem aux_lem_31236 : submodulePrimeProdDef := by
  intro p _ d r m k aux_sym_2730 τ γ g F hd hk h0 hs aux_sym_8921
  exact mem_of_submodule_lem_39 (rr := aevalDef_32 p (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) d r m) (τ := fun x => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, aux_sym_2528 p (auxDef_3531 d r m) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) (X (aux_sym_734 r j, i))) ^ g j)
    F hd hk h0 (fun j hj _ => hs j hj) aux_sym_8921

end aux_sym_5167.A
