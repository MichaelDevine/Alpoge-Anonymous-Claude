import Proofs.ZMod.ZmodPrimeCard
import Proofs.WittVector.WittRingHomPrime
import Proofs.NumberField.NumberFieldLe2
import Proofs.General.AuxLemmas150
import Proofs.General.ListSumLe2

namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_5167.E aux_sym_5167.E.AuxNs3967
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

theorem aux_lem_25762 : auxDef_12365 := by
  intro D P hD hP F _ _ T J h_step_8023 h_step_12597 hτ aux_sym_5952
  have hk : 1 ≤ T.k := h_step_8023.card.2.2
  have h_step_54209 : T.k + 1 ≤ 20 * T.k ^ 4 := by
    have := Nat.le_self_pow (n := 4) (by norm_num) T.k
    omega
  set k' := 20 * T.k ^ 4
  set m := 2 * T.k * D k'
  obtain ⟨s, hsA, h_step_11817, hsN, h_step_29068, hs⟩ := hD T.dep T.n k' h_step_8023.ne h_step_8023.dep
    (by have := h_step_8023.card.1; omega) (by have := h_step_8023.card.2.1; omega)
  obtain ⟨-, aux_sym_9143, h_step_5902, hmN⟩ := aux_lem_30490 T.k (D k') m s.A s.N hk rfl hsA hsN h_step_29068
  have hH : AuxNs327 T s m := ⟨h_step_8023, hτ, aux_sym_9143, h_step_5902, h_step_11817, hsN, hmN⟩
  intro M hM h_step_19980
  have h_step_35628 : 0 ≤ J :=
    nonneg_of_mul_nonneg_right ((aux_le_lem_7951 M).trans h_step_19980) (by exact_mod_cast hk)
  have h_step_24035 : aux_sym_4393 M ≤ (m : ℝ) * J :=
    h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_9143) h_step_35628)
  obtain ⟨q, hq, aux_sym_5010, hy⟩ := hP F T s m J hH h_step_12597 aux_sym_5952 M hM h_step_24035
  have h_step_15765 : 0 < J := aux_lem_14919 q J hq h_step_35628 aux_sym_5010
  refine ⟨q, hq, aux_sym_5010, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, _, W, ζ, ξ, σ, l, τ, A, _, _, Z, w, hpq, h_step_34731, h_step_35790, hU, h_step_34781, h_step_52631, h_step_11501,
    hR⟩ := hy y e hV
  obtain ⟨h_step_47642, aux_sym_4271, hkp, h_step_28040⟩ := aux_lem_21420 T.k (D k') m p s.N σ hk rfl h_step_29068 hsN h_step_52631 h_step_11501
  refine ⟨p, hp, wittRingHomDef p T.n τ, s.N * σ, hpq, of_ring_hom_lem_139 h_step_34731, hkp, h_step_47642, aux_sym_4271,
    fun y' hy' => ?_⟩
  have h_step_9267 : ∀ v l', (q : AuxNs265 p) ^ e v l' * WittVector.frobenius^[T.dep l' - 1] (y' v l') =
      τ (y v l') := fun v l' =>
    witt_eq_of_ring_hom_lem_6 (h_step_8023.dep l').1 (h_step_8023.dep l').2 τ q (e v l') (y v l')
      (y' v l') (hy' v l')
  have h_step_33655 : (fun v l' => WittVector.frobenius^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := h_step_9267 T.o l'
    rw [hV.zero, hV.small T.o h_step_8023.zero] at h
    simpa using h
  have h_step_30186 := mem_of_number_field_lem_5 hτ h_step_15765 hV
  have h_step_22571 := of_zmod_eval_lem L hH h_step_30186 ξ Z w σ _ h_step_33655 (hR _ h_step_9267)
  obtain ⟨h_step_17229, h_step_38064⟩ := hs p W ζ ξ σ l Z w y' h_step_35790 hU h_step_34781 h_step_28040 h_step_11501
  have h_step_23548 : 0 < evalDef_17 ξ Z w σ s :=
    pos_of_mul_pos_right (zero_lt_one.trans_le h_step_17229) (Nat.cast_nonneg _)
  have hatom : ∀ a : AuxNs4792 T.ι T.V, aux_decl_877 (aux_sym_7815.atom a) = 1 := fun _ => rfl
  intro r hr
  obtain ⟨hS, hK, h_step_13535, h_step_29846, h_step_20840, hlen, aux_sym_7039⟩ := aux_sym_8188.aux_lem_27814 T h_step_8023 k' (by omega) r hr
  have h_step_41470 : aux_decl_877 r.S = 1 := rfl
  have hc : ∀ f ∈ r.pl, 0 ≤ aux_sym_4393 (y r.z f.ϖ) / J * f.g ∧
      aux_sym_4393 (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    obtain ⟨aux_sym_6653, aux_sym_1538⟩ := h_step_30186 r hr f hf
    obtain ⟨hg0, hgk, -⟩ := aux_sym_7039 f hf
    have aux_sym_9068 : (T.k : ℝ) ≤ 3 * T.k := by linarith [(Nat.cast_nonneg T.k : (0 : ℝ) ≤ T.k)]
    exact ⟨mul_nonneg aux_sym_6653 hg0,
      ((mul_le_mul aux_sym_1538 hgk hg0 zero_le_one).trans_eq (one_mul _)).trans aux_sym_9068⟩
  obtain ⟨aux_sym_9176, hC⟩ := aux_lem_16589 r.pl (fun f => aux_sym_4393 (y r.z f.ϖ) / J * f.g) T.k (3 * T.k)
    hlen (by positivity) hc
  have h_step_1806 := aux_lem_18294 T.k (D k') m _ r.γ _ hk rfl h_step_17229 aux_sym_9176 hC h_step_29846 h_step_20840
  have ht := aux_sym_8188.aux_lem_24819 r.pl (fun f => aux_sym_4393 (y r.z f.ϖ) / J * f.g)
    (fun f => AuxStruct315.rel (evalDef_33 ξ Z w σ s _ r.S) (evalDef_33 ξ Z w σ s _ f.P))
    (fun f => AuxStruct315.rel (evalDef_33 ξ Z w σ s _ r.S)
      (evalDef_33 ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => auxDef_13695 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => auxDef_13695 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (AuxStruct315.rel (evalDef_33 ξ Z w σ s _ r.S) (evalDef_33 ξ Z w σ s _ (r.K T.o)))
    (auxDef_13695 p T.dep (s.N * σ) y' r.S (r.K T.o)) (evalDef_17 ξ Z w σ s)
    (1 / (k' : ℝ)) (1 / (m : ℝ)) h_step_23548 (by positivity) (fun f hf => (hc f hf).1)
    (h_step_38064 _ _ hS hK (by rw [h_step_41470]; omega))
    (fun f hf => by
      obtain ⟨-, -, h_step_19603, h_step_33556, h_step_31227⟩ := aux_sym_7039 f hf
      exact ⟨h_step_38064 _ _ hS h_step_19603 (by rw [h_step_41470]; omega),
        h_step_38064 _ _ hS h_step_31227 (by rw [h_step_41470, hatom]; omega)⟩)
    (h_step_22571 r hr)
  exact ht.trans (add_le_add le_rfl h_step_1806)

end aux_sym_5167.aux_sym_10058
