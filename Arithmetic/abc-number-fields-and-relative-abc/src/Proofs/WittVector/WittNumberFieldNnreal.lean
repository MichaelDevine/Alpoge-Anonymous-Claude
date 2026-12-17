import Proofs.WittVector.WittCard
import Proofs.WittVector.WittMatrixZmod10
import Proofs.NumberField.NumberFieldMod46

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs21
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField aux_sym_5167.E aux_sym_5167.E.AuxNs3967
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

theorem aux_lem_11078 (h_step_1393 : AuxNs1676) {n a : ℕ} (hna : n ≤ a) :
    cardDef_107 (auxDef_5922 n) n a (auxDef_3501 n a) := by
  rintro F _ _ T J h_step_8023 h1 hτ rfl hι aux_sym_5952
  have hk : 1 ≤ T.k := h_step_8023.card.2.2
  have h_step_54209 : T.k + 1 ≤ 20 * T.k ^ 4 := (aux_lem_30490 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_step_11817, hsN, h_step_29068, hs⟩ := zmod_prime_le_of_card_lem_2 T.dep T.n a (20 * T.k ^ 4) h_step_8023.ne h_step_8023.dep hι hna (by omega)
  obtain ⟨-, aux_sym_9143, h_step_5902, hmN⟩ :=
    aux_lem_30490 T.k (aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_step_29068
  have hH : AuxNs327 T s (2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) := ⟨h_step_8023, hτ, aux_sym_9143, h_step_5902, h_step_11817, hsN, hmN⟩
  intro M hM h_step_19980
  have h_step_35628 : 0 ≤ J := by
    by_contra h
    have h := not_le.mp h
    have aux_sym_6142 : (0 : ℝ) < T.k := by exact_mod_cast hk
    have := mul_neg_of_pos_of_neg aux_sym_6142 h
    linarith [aux_le_lem_7951 M]
  have h_step_24035 : aux_sym_4393 M ≤ ((2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_9143) h_step_35628)
  obtain ⟨q, hq, aux_sym_5010, hy⟩ := h_step_1393 F T s (2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) J hH h1 aux_sym_5952 M hM h_step_24035
  have h_step_15765 : 0 < J := aux_lem_14919 q J hq h_step_35628 aux_sym_5010
  refine ⟨q, hq, aux_sym_5010, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, hp0, W, ζ, ξ, σ, l, τ, A, hA, hA', Z, w, hpq, h_step_34731, h_step_35790, hU, h_step_34781, h_step_52631, h_step_11501, hR⟩ :=
    hy y e hV
  obtain ⟨h_step_47642, aux_sym_4271, hkp, h_step_42235⟩ :=
    aux_lem_21420 T.k (aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl h_step_29068 hsN h_step_52631 h_step_11501
  refine ⟨p, hp, wittRingHomDef p T.n τ, s.N * σ, hpq, of_ring_hom_lem_139 h_step_34731, hkp, h_step_47642, aux_sym_4271, fun y' hy' => ?_⟩
  have h_step_9267 : ∀ v l', (q : AuxNs265 p) ^ e v l' * (WittVector.frobenius)^[T.dep l' - 1] (y' v l') = τ (y v l') :=
    fun v l' => witt_eq_of_ring_hom_lem_6 (h_step_8023.dep l').1 (h_step_8023.dep l').2 τ q (e v l') (y v l') (y' v l')
      (hy' v l')
  have h_step_33655 : (fun v l' => (WittVector.frobenius)^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := h_step_9267 T.o l'
    rw [hV.zero, hV.small T.o h_step_8023.zero] at h
    simpa using h
  have h_step_22571 := of_zmod_eval_lem L hH (mem_of_number_field_lem_5 hτ h_step_15765 hV) ξ Z w σ _ h_step_33655 (hR _ h_step_9267)
  obtain ⟨h_step_17229, h_step_38064⟩ := hs p W ζ ξ σ l Z w y' h_step_35790 hU h_step_34781 h_step_42235 h_step_11501
  intro r hr
  obtain ⟨hS, hK, h_step_13535, h_step_29846, h_step_20840, hlen, aux_sym_7039⟩ := aux_sym_8188.aux_lem_27814 T h_step_8023 (20 * T.k ^ 4) (by omega) r hr
  have aux_sym_4142 := mem_of_number_field_lem_5 hτ h_step_15765 hV r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ aux_sym_4393 (y r.z f.ϖ) / J * f.g ∧ aux_sym_4393 (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_step_48525 := aux_sym_4142 f hf
    have h2' := aux_sym_7039 f hf
    refine ⟨mul_nonneg h_step_48525.1 h2'.1, ?_⟩
    have := mul_le_mul h_step_48525.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨aux_sym_9176, hC⟩ := aux_lem_16589 r.pl (fun f => aux_sym_4393 (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have h_step_1806 := aux_lem_18294 T.k (aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl h_step_17229 aux_sym_9176 hC h_step_29846 h_step_20840
  have h_step_23548 : 0 < evalDef_17 ξ Z w σ s := by
    by_contra h
    have h := not_lt.mp h
    have : (aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4) : ℝ) * evalDef_17 ξ Z w σ s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_step_41470 : aux_decl_877 r.S = 1 := rfl
  have ht := aux_sym_8188.aux_lem_24819 r.pl (fun f => aux_sym_4393 (y r.z f.ϖ) / J * f.g)
    (fun f => AuxStruct315.rel (evalDef_33 ξ Z w σ s _ r.S) (evalDef_33 ξ Z w σ s _ f.P))
    (fun f => AuxStruct315.rel (evalDef_33 ξ Z w σ s _ r.S) (evalDef_33 ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => auxDef_13695 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => auxDef_13695 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (AuxStruct315.rel (evalDef_33 ξ Z w σ s _ r.S) (evalDef_33 ξ Z w σ s _ (r.K T.o)))
    (auxDef_13695 p T.dep (s.N * σ) y' r.S (r.K T.o)) (evalDef_17 ξ Z w σ s) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) h_step_23548 (by positivity) (fun f hf => (hc f hf).1)
    (h_step_38064 _ _ hS hK (by rw [h_step_41470]; omega))
    (fun f hf => ⟨h_step_38064 _ _ hS (aux_sym_7039 f hf).2.2.1 (by have := (aux_sym_7039 f hf).2.2.2.1; rw [h_step_41470]; omega),
      h_step_38064 _ _ hS (aux_sym_7039 f hf).2.2.2.2 (by rw [h_step_41470]; show 1 + 1 ≤ _; omega)⟩)
    (h_step_22571 r hr)
  exact ht.trans (add_le_add le_rfl h_step_1806)

end aux_sym_5167.aux_sym_10058.AuxNs21
