import Proofs.Computability.PrimeComputable

namespace aux_sym_5167.E.AuxNs3967
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

theorem aux_lem_25742 (h1 : auxDef_10747) (h2 : auxDef_1956) (h3 : primeDef_60) (h4 : listSumDef_8) (h5 : listSumDef_11)
    (aux_sym_10106 : auxDef_10238) (h7 : auxDef_401) (h_step_21241 : auxDef_10332) : aux_sym_5167.E.auxDef_3851 := by
  intro aux_sym_4804 FP hD hP T hT hτ
  have hk : 1 ≤ T.k := hT.card.2.2
  have h_step_54209 : T.k + 1 ≤ 20 * T.k ^ 4 := (h7 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_step_11817, hsN, h_step_29068, hs⟩ := hD T.dep T.n (20 * T.k ^ 4) hT.ne hT.dep (by have := hT.card.1; omega)
    (by have := hT.card.2.1; omega)
  obtain ⟨-, aux_sym_9143, h_step_5902, hmN⟩ := h7 T.k (aux_sym_4804 (20 * T.k ^ 4)) (2 * T.k * aux_sym_4804 (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_step_29068
  intro J aux_sym_5952 M hM h_step_19980
  have hJ1 : ((FP (2 * T.k * aux_sym_4804 (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := aux_sym_5952
  have h_step_35628 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have h_step_24035 : aux_sym_5167.aux_sym_17 M ≤ ((2 * T.k * aux_sym_4804 (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_9143) h_step_35628)
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, hy⟩ := hP T s (2 * T.k * aux_sym_4804 (20 * T.k ^ 4)) hT hτ aux_sym_9143 h_step_5902 h_step_11817 hsN hmN J hJ1 M hM h_step_24035
  have h_step_15765 : 0 < J := h3 q J hq h_step_35628 aux_sym_5010
  refine ⟨q, hq, h_step_44009, aux_sym_5010, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_3452, h_step_9502, hU, h_step_52631, h_step_11501, hR⟩ := hy y e hV
  obtain ⟨h_step_47642, aux_sym_4271, hkp, h_step_42235⟩ :=
    h_step_21241 T.k (aux_sym_4804 (20 * T.k ^ 4)) (2 * T.k * aux_sym_4804 (20 * T.k ^ 4)) p s.N σ hk rfl h_step_29068 hsN h_step_52631 h_step_11501
  refine ⟨p, hp, s.N * σ, h_step_3452, hkp, h_step_47642, aux_sym_4271, fun y' hy' => ?_⟩
  obtain ⟨h_step_17229, h_step_38064⟩ := hs p W ζ σ E y' h_step_9502 hU h_step_42235 h_step_11501
  have h_step_47733 := hR y' hy'
  have aux_sym_4142 := h2 T _ J q y e hT h_step_15765 hV
  intro r hr
  obtain ⟨hS, hK, h_step_13535, h_step_29846, h_step_20840, hlen, aux_sym_7039⟩ := h1 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g ∧ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_step_48525 := aux_sym_4142 r hr f hf
    have h2' := aux_sym_7039 f hf
    refine ⟨mul_nonneg h_step_48525.1 h2'.1, ?_⟩
    have := mul_le_mul h_step_48525.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨aux_sym_9176, hC⟩ := h5 r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have h_step_1806 := aux_sym_10106 T.k (aux_sym_4804 (20 * T.k ^ 4)) (2 * T.k * aux_sym_4804 (20 * T.k ^ 4)) _ r.γ _ hk rfl h_step_17229 aux_sym_9176 hC h_step_29846 h_step_20840
  have h_step_23548 : 0 < G.zmodEvalDef s ζ E σ := by
    by_contra h
    push_neg at h
    have : (aux_sym_4804 (20 * T.k ^ 4) : ℝ) * G.zmodEvalDef s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_step_41470 : aux_decl_877 r.S = 1 := rfl
  have ht := h4 r.pl (fun f => aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J * f.g)
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' f.P))
    (fun f => AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => aux_sym_5167.aux_sym_8177 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => aux_sym_5167.aux_sym_8177 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (AuxStruct315.rel (G.aux_sym_7206 s ζ E σ y' r.S) (G.aux_sym_7206 s ζ E σ y' (r.K T.o)))
    (aux_sym_5167.aux_sym_8177 p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.zmodEvalDef s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * aux_sym_4804 (20 * T.k ^ 4) : ℕ) : ℝ)) h_step_23548 (by positivity) (fun f hf => (hc f hf).1)
    (h_step_38064 _ _ hS hK (by rw [h_step_41470]; omega))
    (fun f hf => ⟨h_step_38064 _ _ hS (aux_sym_7039 f hf).2.2.1 (by have := (aux_sym_7039 f hf).2.2.2.1; rw [h_step_41470]; omega),
      h_step_38064 _ _ hS (aux_sym_7039 f hf).2.2.2.2 (by rw [h_step_41470]; show 1 + 1 ≤ _; omega)⟩)
    (h_step_47733 r hr)
  exact ht.trans (add_le_add le_rfl h_step_1806)

end aux_sym_5167.E.AuxNs3967
