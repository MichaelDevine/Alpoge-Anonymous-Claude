import Proofs.IntermediateField.IntermediateFieldNumberFieldPadicEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_2249
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Module Filter NumberField
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 aux_sym_274 aux_sym_2561 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (aux_sym_360 aux_sym_10453)
open aux_sym_10278 (aux_sym_9701)
open A (aux_sym_8874 norm_le_lem_24 norm_iff_lem_30 aux_sym_472 aux_iff_lem_794 aux_iff_lem_1028 aux_sym_3742 aux_sym_6326)
open B (aux_iff_lem_440 aux_sym_1319)
variable {l : ℕ} [Fact l.Prime] {D : AuxStruct54} {𝔱 V : aux_sym_5898 D.n} {N d : ℕ} {z : aux_sym_3583 D.n ℤ} {f : Polynomial ℤ}

theorem aux_lem_29574 {A : aux_sym_6650 D.n ℚ_[l]} {W : aux_sym_5046 D.n ℚ_[l]} (u : IsUnit W) (h : W ∈ aux_sym_472 A) : W⁻¹ ∈ aux_sym_472 A := fun a m => by
  have e : A.map W.mulVecLin = A := Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨b, i, rfl⟩; exact h b i)
    (aux_sym_3065.A.aux_sym_6457 fun b _ => eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 u).ne_zero)
  obtain ⟨b, i, rfl⟩ := e.ge m
  rwa [mulVecLin_apply, mulVec_mulVec, (aux_sym_6996 u).2, one_mulVec]
theorem aux_sym_302 (aux_sym_4826 : auxDef_146) (aux_sym_3262 : primeDef_80) (aux_sym_10007 : aux_sym_8992) (st : auxDef_11148) (aux_sym_7869 : auxDef_10196) (aux_sym_2297 : finrankNormDef) {C : D.AuxNs171} {k K : AuxStruct297} {y} (R : AuxNs6127 C k y) {U t B e ω}
    (G : aux_sym_11009 D y U t B) (aux_sym_1372 : aux_sym_2561 D (aux_sym_251 D U)) (F : aux_sym_1505 D U e) {p p'} {v : AuxNs5604 p} {v' : AuxNs5604 p'} {σ σ' : aux_sym_2949 k} {E E' x x' w w' h_step_6848 δ₀ δ' B₁ B₂ z' f' d'}
    (s : v.σ = σ) (s' : v'.σ = σ') (h : auxDef_5209 C y U t v E x w 𝔱 δ₀) (h' : auxDef_5209 C y U t v' E' x' w' h_step_6848 δ') (T : aux_sym_3156 D 𝔱 B₁ z f d)
    (T' : aux_sym_3156 D h_step_6848 B₂ z' f' d') (aux_sym_741 : aux_sym_7490 D.L e (aux_sym_4369 e 𝔱)) (ca' : aux_sym_7490 D.L e (aux_sym_4369 e h_step_6848)) (aux_sym_2758 : aux_sym_4369 e h_step_6848 = aux_sym_4369 e (h_step_6848 ⊓ aux_sym_251 D U)) {h_step_2047 c₂ : ℕ}
    (aux_sym_9054 : D.AuxNs313 (aux_sym_251 D U) h_step_2047) (ne : l ≠ p) (ne' : l ≠ p') (h_step_8156 : ¬ l ∣ h_step_2047) (nd : ¬ l ∣ d) (aux_sym_3308 : l ^ (c₂ + 3) ∣ N) (cn : R.aux_sym_10149 N σ' σ)
    (aux_sym_1032 : ∀ W, aux_sym_1633 p w W → aux_sym_3505 c₂ (aux_sym_1211 l (aux_sym_251 D U)) ((aux_sym_1211 l 𝔱).map W.mulVecLin) (R.ϱ l σ)) (lv : AuxNs34 p (3 * N)) (aux_sym_5988 : AuxNs34 p' (3 * N))
    {ν : aux_sym_360 l} {τ : aux_sym_5908} (aux_sym_7769 : ν.AuxNs399 τ) (aux_sym_10772 : τ ∈ aux_sym_2949 K) (m₀ : aux_sym_9790 D.L e (aux_sym_4369 e 𝔱) (aux_sym_4369 e 𝔱) τ ω 1) :
    aux_sym_10419 D.L e (aux_sym_9701 (aux_sym_3395 (w (3 * N)).1)) ∧ aux_sym_10419 D.L e (aux_sym_9701 (aux_sym_3395 (w' (3 * N)).1))⁻¹ ∧ ∃ τ ∈ aux_sym_2949 K, ∃ g ∈ AuxNs2478 D.L e,
      aux_sym_9790 D.L e (aux_sym_4369 e 𝔱) (aux_sym_4369 e h_step_6848) τ ω ((aux_sym_9701 (aux_sym_3395 (w' (3 * N)).1))⁻¹ * g * aux_sym_9701 (aux_sym_3395 (w (3 * N)).1)) := by
  obtain ⟨s1, -, aux_sym_7098⟩ := st D U y G.aux_sym_3986.1.1
  obtain ⟨-, -, cm, -⟩ := aux_sym_7098 e F
  have h_step_32988 : l ^ 2 ∣ 3 * N := ((pow_dvd_pow _ (by omega)).trans aux_sym_3308).mul_left _
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490, -, h_step_39768⟩ := aux_decl_367 aux_sym_3262 st aux_sym_10007 R G aux_sym_1372 F s h ne ν.κ
  obtain ⟨W', -, v2, v3, aux_sym_5719, aux_sym_3314⟩ := aux_decl_367 aux_sym_3262 st aux_sym_10007 R G aux_sym_1372 F s' h' ne' ν.κ
  obtain ⟨π, hπ⟩ := aux_decl_188 s1.1.2.1 aux_sym_9054 h_step_8156
  have aux_sym_10936 := aux_sym_6996 aux_sym_2416.1.1.1
  have aux_sym_3954 : ∀ a, W *ᵥ W⁻¹ *ᵥ a = a ∧ W⁻¹ *ᵥ W *ᵥ a = a := fun a => by simp only [mulVec_mulVec, aux_sym_10936, one_mulVec, and_self]
  have h_step_12034 := aux_lem_29574 aux_sym_2416.1.1.1 aux_sym_9490
  have aux_sym_10449 := aux_sym_2416.aux_decl_130.mul v2
  obtain ⟨g, g1, g2⟩ := aux_sym_2297 _ D.L _ ⟨_, D.mem⟩ _ π _ ((aux_sym_1211 _ (h_step_6848 ⊓ aux_sym_251 D U)).map (W⁻¹ * W').mulVecLin) (W⁻¹ * R.ϱ _ σ * W) (W⁻¹ * R.ϱ _ σ' * W)
    c₂ (aux_sym_8463 T nd) hπ
    (aux_mem_lem_855 ((aux_eq_lem_157 st G h).2 _ ((T.ker _).1.2 (aux_sym_6513 _)))) (fun a m => by
      obtain ⟨_, ⟨i, b, j, rfl⟩, q⟩ := aux_sym_1032 W aux_sym_3055 _ (aux_sym_9490 a m)
      refine ⟨b, ⟨(aux_sym_3954 b).2 ▸ h_step_12034 _ i, (aux_sym_2826 T).ge j⟩, ((aux_sym_3954 (a - b)).2 ▸ norm_le_lem_24 (norm_le_lem_183 aux_sym_2416.1).2 _).trans ?_⟩
      rw [mulVec_sub]
      refine q.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (norm_le_lem_24 (norm_le_lem_183 aux_sym_2416.1).1 _)) (by positivity))
      rw [mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, (aux_sym_3954 _).1])
    ((aux_sym_8874 (by positivity)).2 (by
      rw [← sub_mul, ← mul_sub]
      exact (aux_sym_10648 (norm_le_lem_183 aux_sym_2416.1).1 _).trans ((aux_sym_1545 (norm_le_lem_183 aux_sym_2416.1).2 _).trans (((aux_sym_8874 (norm_nonneg _)).1 (aux_sym_3065.B.aux_lem_12902 cn _)).trans (norm_le_lem_229 aux_sym_3308)))))
    (Submodule.map_le_iff_le_comap.2 (aux_le_lem_10121 fun b m => mul_mem h_step_12034 v3 _ (aux_mem_lem_783 m.2))) (by
      rintro _ ⟨a, m, rfl⟩
      refine ⟨aux_le_lem_10121 (S := LinearMap.eqLocus ((W⁻¹ * R.ϱ l σ' * W).mulVecLin ∘ₗ (W⁻¹ * W').mulVecLin) (W⁻¹ * W').mulVecLin) (fun b m => ?_) m, ?_⟩
      · simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, ← mulVec_mulVec, (aux_sym_3954 _).1, aux_sym_5719 b m.1]
      · rintro _ ⟨b, j, rfl⟩
        refine (aux_sym_10576.aux_sym_1028 aux_sym_10449.1.1.2 a b).symm.trans ((congrArg _ ?_).trans (mulVec_zero _))
        refine aux_le_lem_10121 (S := aux_sym_6806 D.L a) (fun b j => aux_iff_lem_1028.2 ?_) j
        rw [aux_eq_lem_10312, aux_iff_lem_1028.1 (aux_le_lem_10121 (S := aux_sym_6806 D.L (aux_sym_9275 b)) (fun a m => aux_iff_lem_1028.2 ?_) m), neg_zero]
        obtain ⟨-, _, _, _, _, _, -, i, -⟩ := h'
        rw [aux_sym_6683, aux_sym_3727, (i.tor.2.1 a).1 m.1 b j.1]; exact funext fun _ => Rat.cast_zero) (by
      rw [A.aux_sym_6457 fun b _ j => eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 aux_sym_10449.1.1.1).ne_zero j, finrank_eq_lem_8, aux_sym_2826 T]
      refine (Submodule.finrank_mono (s := aux_sym_1211 l (aux_sym_251 D U) ⊓ aux_sym_1211 l 𝔱) (t := aux_sym_1211 l (𝔱 ⊓ aux_sym_251 D U)) fun a m => linear_map_iff_lem_7.2 fun φ => ⟨linear_map_iff_lem_7.1 m.2 φ, linear_map_iff_lem_7.1 m.1 φ⟩).trans ?_
      have i := Submodule.finrank_sup_add_finrank_inf_eq 𝔱 (aux_sym_251 D U)
      have j := Submodule.finrank_sup_add_finrank_inf_eq h_step_6848 (aux_sym_251 D U)
      rw [(aux_eq_lem_157 st G h).1, aux_sym_7869 D _ _ _ _ _ _ _ _ _ _ T T'] at i
      rw [(aux_eq_lem_157 st G h').1] at j
      rw [finrank_eq_lem_8]; omega)
  have gg : AuxStruct77 D.L ν.κ e g := aux_lem_20997 g1 (aux_le_lem_10121 (S := (aux_sym_3010 ν.κ e).toSubmodule.comap (aux_sym_5248 D.L _)) fun b m => by
    show Commute (ν.κ.mapMatrix (ad D.L _ (aux_sym_9275 b))) e
    rw [aux_eq_lem_10227]
    refine cm _ (aux_iff_lem_794.2 fun _ m' => (Submodule.span_le (p := (aux_sym_13 (aux_sym_251 D U)).comap (ad D.L ℂ (ν.κ ∘ aux_sym_9275 b)).mulVecLin)).2 ?_ m')
    rintro _ ⟨a, i, rfl⟩
    show ad D.L ℂ (ν.κ ∘ aux_sym_9275 b) *ᵥ aux_sym_135 (aux_sym_8218 a) ∈ aux_sym_13 (aux_sym_251 D U)
    rw [← aux_sym_5119 (κ := ν.κ), ← complex_eq_lem_470]
    exact aux_mem_lem_223 (hπ.2.2.2.2 _ (aux_mem_lem_783 m) _ (aux_mem_lem_783 i)))
  obtain ⟨x1, aux_sym_9368⟩ := h_step_39768 _ lv
  obtain ⟨aux_sym_2778, y2⟩ := aux_sym_3314 _ aux_sym_5988
  rw [← aux_sym_3065.B.eq_of_ring_hom_prime_lem_2 ν.κ, ← aux_sym_3065.B.eq_of_ring_hom_prime_lem_2 ν.κ]
  refine ⟨x1.aux_sym_9766, aux_lem_11732 aux_sym_2778.aux_sym_9766, τ, aux_sym_10772, _, mul_mem (mul_mem
    (aux_sym_2778.aux_sym_9570 aux_sym_4826 v2 (norm_sub_rev W' _ ▸ y2 h_step_32988)) (aux_sym_2416.aux_sym_9570 aux_sym_4826 x1 (aux_sym_9368 h_step_32988))) ((x1.mul gg).aux_sym_9570 aux_sym_4826 x1 (by
      rw [← mul_sub_one]; exact (aux_sym_1545 (aux_sym_5690 _) _).trans (A.norm_le_lem_327 g1))), ?_⟩
  convert aux_lem_19013 aux_sym_7769 aux_sym_741 ca' aux_lem_6769 m₀ (aux_sym_10449.aux_decl_130.mul gg) (aux_sym_2758 ▸ le_of_complex_lem_51 fun b m => ?_) using 1
  · rw [← aux_lem_25977 aux_sym_2778.1.1.1, mul_one, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 aux_sym_2416.1.1.1)]
    simp only [← Matrix.map_mul, mul_assoc, (aux_sym_6996 x1.1.1.1).2, mul_one, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 x1.1.1.1),
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 aux_sym_2778.1.1.1)]
  · obtain ⟨a, i, j⟩ := g2.ge ⟨_, aux_mem_lem_783 m, rfl⟩
    refine ⟨e *ᵥ (ν.κ ∘ a), ⟨_, aux_mem_lem_223 ((aux_sym_2826 T).le i.2), rfl⟩, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, (aux_sym_10449.aux_decl_130.mul gg).aux_sym_9766.2.1, ← mulVec_mulVec, ← aux_lem_126, ← mulVec_mulVec, show g *ᵥ a = _ from j,
      mulVecLin_apply, mulVec_mulVec, (aux_sym_6996 aux_sym_10449.1.1.1).2, one_mulVec, aux_sym_5119]
end aux_sym_6671.aux_sym_3065.aux_sym_2249
