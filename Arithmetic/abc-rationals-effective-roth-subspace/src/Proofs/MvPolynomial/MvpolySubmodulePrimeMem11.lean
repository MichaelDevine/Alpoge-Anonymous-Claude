import Proofs.General.AuxModule143
import Proofs.MvPolynomial.MvpolyAlgHomFinsetEqZero2
import Proofs.MvPolynomial.MvpolySubmoduleAlgHomMem4

noncomputable section
namespace aux_sym_4781.AuxNs2032.AuxNs5978
open aux_sym_5167
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem mem_of_submodule_lem_61 {S : Submodule K (AuxStruct4 K dep)} {γ γ' : ℝ} {x y : AuxStruct4 K dep}
    (hx : x ∈ S * submoduleDef_45 p dep K 1 γ) (hy : y ∈ submoduleDef_45 p dep K 1 γ') :
    x * y ∈ S * submoduleDef_45 p dep K 1 (γ + γ') := by
  refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x₁ x₂ h₁ h₂ => ?_)
  · rw [mul_assoc]
    exact Submodule.mul_mem_mul ha (aux_sym_3570 hb hy)
  · rw [add_mul]
    exact add_mem h₁ h₂

private theorem aux_le_lem_5842 {γ γ' : ℝ} (h : γ ≤ γ') : submoduleDef_45 p dep K 1 γ ≤ submoduleDef_45 p dep K 1 γ' :=
  fun _ hx => AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl) h hx

private theorem aux_le_lem_3226 {M N P Q : Submodule K (AuxStruct4 K dep)} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

end Lemmas

theorem aux_lem_16590 : auxDef_3984 := by
  intro hU hF p _ r m D N κ k τ hC hm hDN hk hkp hτ
  have hk' : r + 4 * κ + 2 ≤ k := by
    have h1 : r + 2 ≤ (r + 2) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold auxDef_5837 at hk
    omega
  obtain ⟨h, δ, h0, hh, hδ, hmem⟩ := hC p (by omega) (by omega)
  have h_step_32633 : ∀ l : auxDef_13443 r, 1 ≤ (fun _ : auxDef_13443 r => m + 1) l := fun _ => Nat.le_add_left 1 m
  set T : AuxStruct4 (aux_sym_7932 p) (fun _ : auxDef_13443 r => m + 1) :=
    aux_sym_2528 p _ (aux_sym_7932 p) ((X (.inl 1) * (X (.inl 0) + X (.inl 1))) ^ (2 * κ + 1)) with hT
  have aux_sym_9572 : T ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 ((2 * (2 * κ + 1) : ℕ) : ℝ) := by
    have hl : (X (.inl 1) * (X (.inl 0) + X (.inl 1)) : MvPolynomial (auxDef_13443 r)
        (aux_sym_7932 p)).IsHomogeneous 2 :=
      (isHomogeneous_X _ _).mul ((isHomogeneous_X _ _).add (isHomogeneous_X _ _))
    exact AuxNs2845.aux_mem_lem_382 (mem_of_mvpoly_lem_114 (p := p) (K := aux_sym_7932 p) h_step_32633 (hl.pow (2 * κ + 1)))
  have h_step_35489 : T ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 k :=
    AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl) (by exact_mod_cast
                                                              (by omega : 2 * (2 * κ + 1) ≤ k)) aux_sym_9572
  have h_step_41579 : T ∈ submoduleDef_45 p _ (aux_sym_7932 p) τ ((2 * κ + 1) / 2) := by
    refine aux_sym_6919.2 fun a ha => ?_
    have h1 := aux_lem_31732 (p := p) (ω' := fun _ => (1 / 4 : ℝ)) (fun l => (hτ l).2) a
    rw [AuxNs2845.aux_eq_lem_14080] at h1
    have h2 := aux_sym_6919.1 aux_sym_9572 a ha
    push_cast at h2
    linarith
  have key : ∀ (ℓ : MvPolynomial (Fin 2) (aux_sym_7932 p)) (q₁ q₂ : MvPolynomial (Fin 2) (aux_sym_7932 p)),
      ℓ.IsHomogeneous 1 → q₁.IsHomogeneous (2 * (2 * κ + 1) - δ) → q₂.IsHomogeneous
          (2 * (2 * κ + 1) - (3 * κ + 2)) →
      (X 1 * (X 0 + X 1)) ^ (2 * κ + 1) = h * q₁ + ℓ ^ (3 * κ + 2) * q₂ →
      ∀ V, V = aux_sym_2528 p _ (aux_sym_7932 p) (rename Sum.inl ℓ) ^ (3 * κ + 2) →
      T ∈ (Submodule.span (aux_sym_7932 p) {V} ⊔ aux_sym_8787 p (aux_sym_7932 p) (m + 1) k (aevalDef_23 p (aux_sym_7932 p) r m) ⊔
        aux_sym_2280 p (aux_sym_7932 p) r m D N κ k τ 1) * submoduleDef_45 p _ (aux_sym_7932 p) 1 k := by
    intro ℓ q₁ q₂ hℓ hq₁ hq₂ e V hV
    have h_step_39840 : T = auxDef_5853 p (aux_sym_7932 p) r m (aux_sym_2528 p _ (aux_sym_7932 p) h) * aux_sym_2528 p _ (aux_sym_7932 p) (rename Sum.inl q₁) +
        V * aux_sym_2528 p _ (aux_sym_7932 p) (rename Sum.inl q₂) := by
      have e' := congrArg (fun f => aux_sym_2528 p (fun _ : auxDef_13443 r => m + 1) (aux_sym_7932 p) (rename Sum.inl f)) e
      rw [hV, (hU p (aux_sym_7932 p) r m).2, hT]
      simp only [map_add, map_mul, map_pow, rename_X] at e' ⊢
      linear_combination e'
    have hA : auxDef_5853 p (aux_sym_7932 p) r m (aux_sym_2528 p _ (aux_sym_7932 p) h) ∈
        aux_sym_2280 p (aux_sym_7932 p) r m D N κ k τ 1 * submoduleDef_45 p _ (aux_sym_7932 p) 1 (δ : ℝ) := by
      have := Submodule.mem_map_of_mem (f := (auxDef_5853 p (aux_sym_7932 p) r m).toLinearMap) hmem
      rw [Submodule.map_mul] at this
      refine aux_le_lem_3226 ?_ ?_ this
      · rintro _ ⟨P, hP, rfl⟩
        exact hF p (aux_sym_7932 p) r m D N κ k τ hm hDN hk hτ P hP
      · rintro _ ⟨P, hP, rfl⟩
        exact (hU p (aux_sym_7932 p) r m).1 1 δ P hP
    have h_step_24518 : aux_sym_2528 p _ (aux_sym_7932 p) (rename Sum.inl q₁) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1
        ((2 * (2 * κ + 1) - δ : ℕ) : ℝ) :=
      AuxNs2845.aux_mem_lem_382 (mem_of_mvpoly_lem_114 h_step_32633 (hq₁.rename_isHomogeneous))
    have h_step_15235 : aux_sym_2528 p _ (aux_sym_7932 p) (rename Sum.inl q₂) ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 k :=
      AuxNs2845.aux_mem_lem_966 (fun _ => le_rfl) (by exact_mod_cast
                                                                (by omega : 2 * (2 * κ + 1) -
                                                                      (3 * κ + 2) ≤ k))
        (AuxNs2845.aux_mem_lem_382 (mem_of_mvpoly_lem_114 h_step_32633 (hq₂.rename_isHomogeneous)))
    rw [h_step_39840]
    refine add_mem ?_ ?_
    · refine aux_le_lem_3226 le_sup_right (aux_le_lem_5842 ?_) (mem_of_submodule_lem_61 hA h_step_24518)
      have : δ + (2 * (2 * κ + 1) - δ) ≤ k := by omega
      exact_mod_cast this.trans' (by omega)
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self V))) h_step_15235
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h_step_35489, h_step_41579⟩, Submodule.mem_iInf _ |>.2 fun f => ?_⟩
  rcases f with x | i
  · simpa [aux_sym_203] using Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self (1 : AuxStruct4 (aux_sym_7932 p) fun _ : auxDef_13443 r => m + 1)))) h_step_35489
  · have h_step_2080 : δ ≤ 2 * κ + 1 := by omega
    have h_step_15882 : δ + (3 * κ + 2) ≤ 2  * (2 * κ + 1) := by omega
    fin_cases i
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   AuxNs2845.mvpoly_eq_lem_25 h0 hh h_step_2080 h_step_15882
      exact key (X 1) q₁ q₂ (isHomogeneous_X _ _) hq₁ hq₂ e _ (by simp [aux_sym_195, aux_sym_203, aux_sym_198])
    · obtain ⟨q₁, q₂, hq₁, hq₂, e⟩ :=   AuxNs2845.mvpoly_eq_lem_128 h0 hh h_step_2080 h_step_15882
      exact key (X 0 + X 1) q₁ q₂ ((isHomogeneous_X _ _).add (isHomogeneous_X _ _)) hq₁ hq₂ e _
        (by simp [aux_sym_195, aux_sym_203, aux_sym_198])

end aux_sym_4781.AuxNs2032.AuxNs5978
