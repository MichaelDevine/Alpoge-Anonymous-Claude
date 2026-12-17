import Proofs.NumberField.NumberFieldMatrixFinrank53
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly103
import Proofs.NumberField.NumberFieldMatrixSubmoduleLe5

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_2249.N
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Module Filter
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 aux_sym_274 aux_sym_2561)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (aux_sym_360 aux_sym_10453)
open aux_sym_10278 (aux_sym_9701)
open A (aux_sym_8874 norm_le_lem_24 norm_iff_lem_30 aux_sym_472 aux_iff_lem_794 aux_sym_3742 aux_sym_6326)
variable {n l p : ℕ} [Fact l.Prime] {L : MatrixSumStruct n} {κ : ℚ_[l] →+* ℂ} {e g₀ ω : aux_sym_5046 n ℂ} {g g' W : aux_sym_5046 n ℚ_[l]} {U : aux_sym_5898 n}
  {a b : aux_sym_3583 n ℚ_[l]} {𝔰 h_step_20353 h_step_35273 : aux_sym_6650 n ℂ}
variable {D : AuxStruct54} {𝔱 V : aux_sym_5898 D.n} {N d E : ℕ} {z t : aux_sym_3583 D.n ℤ} {f : Polynomial ℤ} {C : D.AuxNs171} {k : AuxStruct297} {y x : aux_sym_3583 D.n ℝ}
variable {v : AuxNs5604 p} {w : ℕ → aux_sym_5527 D.n} {δ₀ : aux_sym_5046 D.n ℚ} {e : aux_sym_5046 D.n ℂ}
theorem tor (ta : aux_sym_9778) (D : AuxStruct54) : ∃ c, ∀ {C : D.AuxNs171} {y V t p} {v : AuxNs5604 p} {E x w 𝔱 δ₀}, auxDef_5209 C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ aux_sym_251 D V ⊔ D.aux_sym_5619 V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ aux_sym_3156 D 𝔱 N z f d := (ta D).imp fun c h _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => aux_iff_lem_1823.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
theorem aux_decl_367 (aux_sym_3262 : primeDef_80) (st : auxDef_11148) (aux_sym_10007 : aux_sym_8992) (R : AuxNs6127 C k y) {σ : aux_sym_2949 k} (G : aux_sym_11009 D y V t N) (aux_sym_1372 : aux_sym_2561 D (aux_sym_251 D V)) (F : aux_sym_1505 D V e)
    (s : v.σ = σ) (h : auxDef_5209 C y V t v E x w 𝔱 δ₀) (ne : l ≠ p) (κ : ℚ_[l] →+* ℂ) : ∃ W, aux_sym_1633 p w W ∧ AuxStruct77 D.L κ e W ∧
      W ∈ aux_sym_472 (aux_sym_1211 l (aux_sym_251 D V)) ∧ (∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ aux_sym_9275 a = W *ᵥ aux_sym_9275 a) ∧ ∀ M, AuxNs34 p M → AuxStruct77 D.L κ e (aux_sym_274 (aux_sym_3395 (w M).1)) ∧
        (l ^ 2 ∣ M → ‖W - aux_sym_274 (aux_sym_3395 (w M).1)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) := by
  obtain ⟨aux_sym_838, r₀, γ, c, e', δ, m, k, u⟩ := h
  obtain ⟨W, aux_sym_3055, aux_sym_2416, -, -, aux_sym_9490⟩ := aux_sym_3262 D C _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ aux_sym_838 (s ▸ m) k l ne
  have hm := fun M q => ((aux_lem_8125 D 3).2 _ (((aux_lem_8125 D 3).1 _).1 (k.aux_sym_6375 M q).1).1).2.2.1
  have h1 : ∀ M, AuxNs34 p M → ∀ a ∈ aux_sym_251 D V, aux_sym_3395 (w M).1 *ᵥ a ∈ aux_sym_251 D V := fun M q => by
    rw [← ((aux_sym_10007 D).choose_spec y V t N G aux_sym_1372).2.2.1]
    refine (Submodule.span_le (p := (D.aux_sym_1508 _).comap (aux_sym_3395 (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (u.2.2.1 M q).2 a i, _, (u.2.2.1 M q).2 b j, aux_sym_10576.aux_sym_1028 (hm M q) a b⟩
  have h2 : ∀ M, AuxNs34 p M → AuxStruct77 D.L κ e (aux_sym_274 (aux_sym_3395 (w M).1)) := fun M q => ⟨norm_iff_lem_30.2 ⟨of_ring_hom_lem_115 (Rat.castHom ℚ_[l]) (hm M q), aux_sym_5690 _, _,
    (map_mul (aux_decl_38 ℚ_[l]) _ _).symm.trans ((congrArg _ (aux_eq_lem_10532 (w M)).1).trans (map_one _)), aux_sym_5690 _⟩, show Commute (Matrix.map _ κ) e by
      rw [B.eq_of_ring_hom_prime_lem_2]; exact ((st D V y G.aux_sym_3986.1.1).2.2 e F).2.2.2.2.2 _ (k.aux_sym_6375 M q).1 (h1 M q)⟩
  exact ⟨W, aux_sym_3055, ⟨aux_sym_2416, aux_mem_lem_996 aux_sym_3055 v.hp.1 aux_sym_838 ne _ fun M q => (h2 M q).2⟩, aux_mem_lem_996 aux_sym_3055 v.hp.1 aux_sym_838 ne _ fun M q => aux_mem_lem_355 (h1 M q), aux_sym_9490,
    fun M q => ⟨h2 M q, fun d => ((aux_sym_8874 (norm_nonneg _)).1 (aux_sym_3055 M q)).trans (norm_le_lem_229 d)⟩⟩
end aux_sym_6671.aux_sym_3065.aux_sym_2249.N
namespace aux_sym_6671.aux_sym_3065.aux_sym_2249.N
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Module Filter NumberField
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 aux_sym_274 aux_sym_2561 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (aux_sym_360 aux_sym_10453)
open aux_sym_10278 (aux_sym_9701)
open A (aux_sym_8874 norm_le_lem_24 norm_iff_lem_30 aux_sym_472 aux_iff_lem_794 aux_iff_lem_1028 aux_sym_3742 aux_sym_6326)
open B (aux_iff_lem_440 aux_sym_1319)
variable {l : ℕ} [Fact l.Prime] {D : AuxStruct54} {𝔱 V : aux_sym_5898 D.n} {N d : ℕ} {z : aux_sym_3583 D.n ℤ} {f : Polynomial ℤ}
theorem aux_eq_lem_157 {C : D.AuxNs171} {y t p} {v : AuxNs5604 p} {E x w δ₀} (st : auxDef_11148) (G : aux_sym_11009 D y V t N) (h : auxDef_5209 C y V t v E x w 𝔱 δ₀) :
    𝔱 ⊔ aux_sym_251 D V = aux_sym_251 D V ⊔ aux_sym_6077 D V t ∧ ∀ a ∈ 𝔱, ∀ b ∈ aux_sym_251 D V, ad D.L ℚ a *ᵥ b ∈ aux_sym_251 D V := by
  obtain ⟨-, _, _, _, _, _, -, k, u⟩ := h
  obtain ⟨s1, s2, -⟩ := st D V y G.aux_sym_3986.1.1
  refine ⟨le_antisymm (sup_le u.2.1 le_sup_left) (sup_le le_sup_right (le_sup_of_le_left fun c m => (k.tor.2.1 c).2 fun a i => ?_)),
    fun a i b j => ?_⟩ <;> obtain ⟨s, p, c', q, rfl⟩ := Submodule.mem_sup.1 (u.2.1 i) <;> rw [aux_sym_5935, add_mulVec]
  · rw [aux_iff_lem_1823.1 (s2.ge m.1) s p, G.aux_sym_6069.2.2 c' q c m.2, add_zero]
  · rw [aux_eq_lem_10312 c', aux_iff_lem_1823.1 (s2.ge q.1) b j, neg_zero, add_zero]; exact s1.1.2.1 s p b j

end aux_sym_6671.aux_sym_3065.aux_sym_2249.N
namespace aux_sym_6671.aux_sym_3065.aux_sym_2249.N
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Module Filter NumberField
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 aux_sym_274 aux_sym_2561 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (aux_sym_360 aux_sym_10453)
open aux_sym_10278 (aux_sym_9701)
open A (aux_sym_8874 norm_le_lem_24 norm_iff_lem_30 aux_sym_472 aux_iff_lem_794 aux_iff_lem_1028 aux_sym_3742 aux_sym_6326)
open B (aux_iff_lem_440 aux_sym_1319)
variable {l : ℕ} [Fact l.Prime] {D : AuxStruct54} {𝔱 V : aux_sym_5898 D.n} {N d : ℕ} {z : aux_sym_3583 D.n ℤ} {f : Polynomial ℤ}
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
end aux_sym_6671.aux_sym_3065.aux_sym_2249.N
namespace aux_sym_6671.aux_sym_3065.aux_sym_2249.N
open Matrix aux_sym_6671.L aux_sym_6671.E.AuxNs4262 Module Filter NumberField
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 aux_sym_274 aux_sym_2561 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (aux_sym_360 aux_sym_10453)
open aux_sym_10278 (aux_sym_9701)
open A (aux_sym_8874 norm_le_lem_24 norm_iff_lem_30 aux_sym_472 aux_iff_lem_794 aux_iff_lem_1028 aux_sym_3742 aux_sym_6326)
open B (aux_iff_lem_440 aux_sym_1319)
variable {n l : ℕ} [Fact l.Prime] {D : AuxStruct54} {C : D.AuxNs171} {k : AuxStruct297} {y : aux_sym_3583 D.n ℝ} {R : AuxNs6127 C k y} {σ : aux_sym_2949 k}
variable (R) in
def aux_sym_5668 (U : aux_sym_5898 D.n) (t : aux_sym_3583 D.n ℤ) (e : aux_sym_5046 D.n ℂ) (K : AuxStruct297) (𝔰 : aux_sym_6650 D.n ℂ) (N : ℕ) (s : aux_sym_2949 k) (ω : aux_sym_5046 D.n ℂ) : Prop :=
  ∀ p (v : AuxNs5604 p) (σ : aux_sym_2949 k) E x w 𝔱 δ₀ M, v.σ = σ → s⁻¹ * σ ∈ B.K R N → auxDef_5209 C y U t v E x w 𝔱 δ₀ → AuxNs34 p M → N ∣ M →
    aux_sym_10419 D.L e (aux_sym_9701 (aux_sym_3395 (w M).1))⁻¹ ∧ ∃ τ ∈ aux_sym_2949 K, ∃ g ∈ AuxNs2478 D.L e, aux_sym_9790 D.L e 𝔰 (aux_sym_4369 e 𝔱) τ ω ((aux_sym_9701 (aux_sym_3395 (w M).1))⁻¹ * g * 1)
theorem aux_sym_62 (aux_sym_8248 : primeComplexDef_5) (ap : AuxNs3054) (h_step_16795 : normDef_25) (aux_sym_4826 : auxDef_146) (aux_sym_3262 : primeDef_80) (aux_sym_10007 : aux_sym_8992) (st : auxDef_11148) (ta : aux_sym_9778) (sl : auxDef_11408) {U t B₀ e 𝔰 ω} {K K' : AuxStruct297}
    (rk : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U, aux_sym_9275 x ∈ aux_decl_27 l C k y) (G : aux_sym_11009 D y U t B₀) (aux_sym_1372 : aux_sym_2561 D (aux_sym_251 D U)) (F : aux_sym_1505 D U e) (aux_sym_741 : aux_sym_7490 D.L e 𝔰)
    (m : ω ∈ aux_sym_3053 D.L e 𝔰) (fd : FiniteDimensional ℚ K') (aux_sym_2730 : K ≤ K') (eK : ∀ i j, e i j ∈ K') (aux_sym_9204 : ∀ ν ∈ aux_sym_273 D.L e 𝔰, ∀ i, ν i ∈ K') {r : ℕ}
    (aux_sym_2837 : 0 < r) : ∃ l, l.Prime ∧ ¬ l ∣ r ∧ ∀ G₀ : Subgroup (aux_sym_2949 k), G₀.index ≠ 0 → ∃ j, ∃ s ∈ G₀, aux_sym_5668 R U t e K 𝔰 (l ^ j) s ω := by
  obtain ⟨aux_sym_10448, -, -, sc, aux_sym_5923, -⟩ := (st D U y G.aux_sym_3986.1.1).2.2 e F
  obtain ⟨l, _, ν, τ, a₀, h_step_20353, aux_sym_8942, aux_sym_2468, aux_sym_7769, m₀, z₀, g₀, i₀, t₀⟩ := (aux_sym_8248 D.n).choose_spec D.L e 𝔰 (det_ne_zero_lem_7 D.mem) aux_sym_10448 aux_sym_741 ω m K' r fd aux_sym_2837 eK aux_sym_9204
  obtain ⟨a, aux_sym_2268, m₁, z₁⟩ : ∃ a : aux_sym_3583 D.n ℚ_[l], ‖a‖ ≤ 1 ∧ ν.κ ∘ a ∈ h_step_20353 ∧ ∀ b, e *ᵥ b = b → ad D.L ℂ (ν.κ ∘ a) *ᵥ b = 0 → b ∈ h_step_20353 := by
    obtain ⟨j, hj⟩ := (aux_decl_442 (l := l) ‖a₀‖ one_pos).exists
    refine ⟨(l : ℚ_[l]) ^ j • a₀, by rw [norm_smul, norm_pow]; exact hj.le, aux_eq_lem_2917 (κ := ν.κ) _ a₀ ▸ h_step_20353.smul_mem _ m₀, fun b p q => z₀ b p ?_⟩
    rw [aux_eq_lem_2917, aux_sym_8511, smul_mulVec] at q
    exact (smul_eq_zero.1 q).resolve_left ((map_ne_zero _).2 (pow_ne_zero _ aux_sym_7933))
  choose e' he using fun i j => aux_sym_2468 _ (eK i j)
  obtain rfl : e = (of e').map ν.κ := Matrix.ext fun i j => (he i j).symm
  generalize of e' = π at *
  obtain ⟨V, aux_sym_6617⟩ : ∃ V : aux_sym_6650 D.n ℚ_[l], ∀ b, b ∈ V ↔ π.map ν.κ *ᵥ (ν.κ ∘ b) = ν.κ ∘ b := ⟨LinearMap.eqLocus π.mulVecLin .id, fun b => by
    rw [← aux_lem_126]; exact ν.κ.injective.comp_left.eq_iff.symm⟩
  have aux_sym_1632 : ∀ b, π *ᵥ b ∈ V := fun b => by rw [aux_sym_6617, aux_lem_126, mulVec_mulVec, aux_sym_10448.1]
  have sV : Lie.Sub D.L V := fun a p b q => by
    rw [aux_sym_6617, Lie.aux_sym_1028, complex_eq_lem_470, mulVec_mulVec, ← aux_sym_10448.2.2.1 _ ((aux_sym_6617 a).1 p), ← mulVec_mulVec, (aux_sym_6617 b).1 q]
  have A₀ := aux_lem_27747 i₀
  obtain ⟨s₀, p₀, e₀⟩ := t₀.1.ge m₁
  have aux_sym_9279 : a ∈ V := by rw [aux_sym_6617, ← e₀]; exact aux_sym_8927 A₀ ((aux_sym_741.1 _).1 p₀).1
  have h_step_33612 : ∀ b ∈ V ⊓ aux_sym_6806 D.L a, ν.κ ∘ b ∈ h_step_20353 := fun b q => z₁ _ ((aux_sym_6617 b).1 q.1) ((complex_eq_lem_470 _ _).symm.trans (aux_sym_5270.2 q.2))
  obtain ⟨β, aux_sym_8407, hβ⟩ := aux_decl_456 (sV a aux_sym_9279) fun x p q => by
    have i := aux_lem_11732 A₀
    have j : g₀⁻¹ *ᵥ (ν.κ ∘ a) = s₀ := by rw [← e₀, mulVecLin_apply, mulVec_mulVec, (aux_sym_6996 A₀.1).2, one_mulVec]
    have u : ∀ x ∈ V, (ad D.L ℂ s₀ * π.map ν.κ) *ᵥ g₀⁻¹ *ᵥ (ν.κ ∘ x) = g₀⁻¹ *ᵥ (ν.κ ∘ (ad D.L ℚ_[l] a *ᵥ x)) := fun x p => by
      rw [← mulVec_mulVec, aux_sym_8927 i ((aux_sym_6617 x).1 p), complex_eq_lem_470, complex_eq_lem_285 i ((aux_sym_6617 a).1 aux_sym_9279) ((aux_sym_6617 x).1 p), j]
    have := aux_eq_zero_lem_340 (aux_sym_741.2 s₀ p₀) (x := g₀⁻¹ *ᵥ (ν.κ ∘ x)) (by rw [u x p, u (ad D.L ℚ_[l] a *ᵥ x) (sV a aux_sym_9279 x p), aux_sym_5270.2 q, mulVec_zero])
    exact aux_sym_5270.1 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 i.1).ne_zero ((u x p).symm.trans this))
  obtain ⟨x₀, aux_sym_4537, ex⟩ : a ∈ (Submodule.span ℚ_[l] {a | ∃ g, aux_sym_5128 D.L (R.ϱ l g) a}).map π.mulVecLin := by
    letI := ν.κ.toAlgebra
    refine E7.mem_of_submodule_alg_hom_lem_5 (B := ℂ) (le_of_complex_lem_51 (U := U) (fun b q => ?_) (aux_sym_5923.ge ⟨_, (aux_sym_6617 a).1 aux_sym_9279⟩))
    rw [← aux_sym_5119 (κ := ν.κ)]
    refine (Submodule.mem_comap (f := (π.map ν.κ).mulVecLin)).1 (mem_of_submodule_complex_lem_5 _ ?_ (rk l b q))
    rintro _ ⟨o, p, u, g, c, ⟨ρ, f, mk⟩, lm, h_step_6235, rfl⟩
    obtain ⟨z, hz⟩ := sc o p
    rw [Submodule.mem_comap, mulVecLin_apply, aux_lem_126, B.eq_of_ring_hom_prime_lem_2, mulVec_mulVec, hz, smul_mulVec, ← aux_lem_126]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨c, Submodule.subset_span ⟨⟨ρ, aux_iff_lem_440.2 f⟩,
      aux_eq_lem_283 (R := R) (σ := ⟨ρ, aux_iff_lem_440.2 f⟩) mk lm ▸ h_step_6235⟩, rfl⟩, rfl⟩)
  refine ⟨l, Fact.out, aux_sym_8942, fun G₀ aux_sym_9982 => ?_⟩
  have := aux_sym_6612 (l := l)
  obtain ⟨s, ms, δ, d0, hs⟩ := ap _ D.L l ⟨_, D.mem⟩ _ (R.ϱ l) G₀ (B.aux_sym_5702 R l) aux_sym_9982 x₀ aux_sym_4537 (‖(l : ℚ_[l])‖ ^ 3 / (β ^ 4 * (‖π‖ + 1))) (by positivity)
  obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ := ((aux_decl_442 (l := l) 1 d0).and (eventually_ge_atTop 2)).exists
  refine ⟨j, s, ms, fun p v σ E x w 𝔱 δ₀ M aux_sym_8367 cn h lv aux_sym_1133 => ?_⟩
  obtain ⟨W, -, aux_sym_2416, -, aux_sym_4648, h_step_39768⟩ := aux_decl_367 aux_sym_3262 st aux_sym_10007 R G aux_sym_1372 F aux_sym_8367 h (fun q : l = p => (Fact.out : l.Prime).ne_one ((Nat.coprime_self l).1
    (Nat.Coprime.coprime_dvd_left ((dvd_pow_self l (by omega)).trans aux_sym_1133) (q ▸ lv.2.2)))) ν.κ
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, ca', -⟩ := sl D U y _ 𝔱 _ z f d G.aux_sym_3986.1.1 F T le
  obtain ⟨a', c, h_step_6235, c0, h_step_11558⟩ := hs _ (B.aux_sym_5702 R l σ) fun i i' => ((B.aux_iff_lem_1851.2 cn l i i').trans (norm_le_lem_229 dvd_rfl)).trans (by linarith)
  obtain ⟨g, g1, g2⟩ := h_step_16795 _ D.L l ⟨_, D.mem⟩ V β a aux_sym_9279 _ (aux_sym_1632 a') sV aux_sym_8407 aux_sym_2268 (fun b q b' q' => aux_sym_5270.1 (by
    obtain ⟨u, u1, aux_sym_8753⟩ := t₀.1.ge (h_step_33612 b q)
    obtain ⟨u', aux_sym_10939, u4⟩ := t₀.1.ge (h_step_33612 b' q')
    refine (complex_eq_lem_470 (κ := ν.κ) _ _).trans ?_
    rw [← aux_sym_8753, ← u4]
    exact (complex_eq_lem_285 A₀ ((aux_sym_741.1 _).1 u1).1 ((aux_sym_741.1 _).1 aux_sym_10939).1).symm.trans (by rw [((aux_sym_741.1 _).1 aux_sym_10939).2 _ u1, mulVec_zero]))) hβ (by
    rw [← ex, mulVecLin_apply, ← mulVec_sub]
    rw [lt_div_iff₀ (by positivity)] at h_step_11558
    nlinarith [mul_le_mul_of_nonneg_left (A.norm_le_lem_195 π (a' - x₀)) (by positivity : 0 ≤ β ^ 4), mul_nonneg (norm_nonneg (a' - x₀))
      (by positivity : 0 ≤ β ^ 4)])
  have aux_sym_10943 := fun g (g1 : aux_sym_4774 D.L V g) => aux_lem_20997 (κ := ν.κ) g1 fun b q => show Commute (ν.κ.mapMatrix _) _ from
    aux_eq_lem_10227 ν.κ b ▸ aux_sym_10448.2.2.1 _ ((aux_sym_6617 b).1 q)
  obtain ⟨x1, aux_sym_9368⟩ := h_step_39768 M lv
  have aux_sym_10936 := aux_sym_6996 aux_sym_2416.1.1.1
  rw [← B.eq_of_ring_hom_prime_lem_2 ν.κ]
  refine ⟨aux_lem_11732 x1.aux_sym_9766, τ, aux_iff_lem_440.2 fun b q => let ⟨c, u⟩ := aux_sym_2468 b (aux_sym_2730 q); u ▸ aux_sym_7769 c, _, mul_mem (mul_mem (x1.aux_sym_9570 aux_sym_4826 aux_sym_2416 (norm_sub_rev W _ ▸
    aux_sym_9368 ((pow_dvd_pow _ aux_sym_4350).trans aux_sym_1133))) ((aux_sym_10943 g g1).aux_sym_9570 aux_sym_4826 (aux_sym_10943 1 A.aux_lem_24415) (A.norm_le_lem_327 g1))) i₀, ?_⟩
  convert aux_lem_19013 aux_sym_7769 aux_sym_741 ca' A₀ t₀ (aux_sym_2416.aux_decl_130.mul (aux_sym_10943 g g1)) (le_of_complex_lem_51 fun b q => ?_) using 1
  · rw [← aux_lem_25977 x1.1.1.1, mul_one, inv_one, mul_one, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      (aux_sym_6996 x1.1.1.1).2, one_mul]
  obtain ⟨a'', rfl⟩ : ∃ b, a' = W *ᵥ b := ⟨W⁻¹ *ᵥ a', by rw [mulVec_mulVec, aux_sym_10936.1, one_mulVec]⟩
  have u1 : a'' ∈ aux_sym_1211 l 𝔱 := (aux_sym_2826 T).le (aux_iff_lem_1028.2 (by
    have := aux_eq_zero_lem_641 h_step_6235 (aux_sym_4648 _ ((T.ker _).1.2 (aux_sym_6513 _)))
    rw [aux_sym_8511, smul_mulVec, smul_eq_zero_iff_right c0, ← aux_sym_10576.aux_sym_1028 aux_sym_2416.1.1.2] at this
    rw [aux_eq_lem_10312, eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 aux_sym_2416.1.1.1).ne_zero this, neg_zero]))
  have aux_sym_8753 : ∀ b, ν.κ ∘ (π *ᵥ W *ᵥ b) = W.map ν.κ *ᵥ π.map ν.κ *ᵥ (ν.κ ∘ b) := fun b => by
    rw [aux_lem_126, aux_lem_126, mulVec_mulVec, mulVec_mulVec, aux_sym_2416.aux_sym_9766.2.1]
  have aux_sym_10939 := fun b (q : b ∈ aux_sym_1211 l 𝔱) => (ca'.1 _).1 ⟨_, aux_mem_lem_223 (κ := ν.κ) q, rfl⟩
  obtain ⟨c', i, j'⟩ := g2.ge ⟨aux_sym_1632 (W *ᵥ aux_sym_9275 b), aux_sym_5270.1 ((complex_eq_lem_470 (κ := ν.κ) _ _).trans (by
    rw [aux_sym_8753, aux_sym_8753]
    exact (complex_eq_lem_285 aux_sym_2416.aux_sym_9766 (aux_sym_10939 _ u1).1 (aux_sym_10939 _ (aux_mem_lem_783 q)).1).symm.trans ((congrArg _ ((aux_sym_10939 _ (aux_mem_lem_783 q)).2 _ ⟨_, aux_mem_lem_223 u1, rfl⟩)).trans
      (mulVec_zero _))))⟩
  refine ⟨_, h_step_33612 c' i, ?_⟩
  rw [mulVecLin_apply, ← aux_lem_126, ← mulVec_mulVec, show g *ᵥ c' = _ from j', aux_lem_126, aux_sym_8753, mulVec_mulVec, aux_lem_25977 aux_sym_2416.1.1.1, (aux_sym_6996 aux_sym_2416.aux_sym_9766.1).2,
    one_mulVec, aux_sym_5119]

theorem aux_sym_10406 (aux_sym_8248 : aux_sym_8136 → primeComplexDef_5) (ap : AuxNs3054) (h_step_16795 : normDef_25) (aux_sym_4826 : auxDef_146) (aux_sym_1282 : auxDef_13874) (wf : AuxNs406) (aux_sym_3262 : primeDef_80) (aux_sym_10007 : aux_sym_8992) (st : auxDef_11148) (ta : aux_sym_9778) (sl : auxDef_11408)
    (S : aux_sym_10109) : auxDef_13633 S := by
  refine fun ch rk ty D => ⟨0, fun k y R U t B₀ aux_sym_10199 G e K G₀ F fd aux_sym_9982 => ?_⟩
  by_cases h : ∃ p, ∃ v : AuxNs5604 p, ∃ E x w 𝔱 δ₀, auxDef_5209 (S.C D) y U t v E x w 𝔱 δ₀
  swap
  · exact ⟨1, 1, one_mem _, one_pos, fun p v _ E x w 𝔱 δ₀ _ _ _ q => (h ⟨p, v, E, x, w, 𝔱, δ₀, q⟩).elim⟩
  obtain ⟨_, _, _, _, _, 𝔱, _, h⟩ := h
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, aux_sym_741, -, -, aux_sym_8653, sF⟩ := sl D U y e 𝔱 _ z f d G.aux_sym_3986.1.1 F T le
  have aux_sym_10448 := ((st D U y G.aux_sym_3986.1.1).2.2 e F).1
  obtain ⟨⟨Ω, -, aux_sym_9003, aux_sym_5928⟩, -⟩ := (wf D.n).choose_spec D.L e _ (det_ne_zero_lem_7 D.mem) aux_sym_10448 aux_sym_741
  haveI := (aux_sym_4696 T).1
  have key : ∀ r > 0, ∃ P > 0, P.Coprime r ∧ ∀ G₀ : Subgroup (aux_sym_2949 k), G₀.index ≠ 0 → ∃ N j, N ∣ P ^ j ∧ ∃ s ∈ G₀,
      ∀ ω ∈ Ω, aux_sym_5668 R U t e K (aux_sym_4369 e 𝔱) N s ω := by
    clear aux_sym_5928
    induction Ω using Finset.cons_induction with
    | empty => exact fun r _ => ⟨1, one_pos, by simp, fun G₀ _ => ⟨1, 0, dvd_rfl, 1, one_mem _, by simp⟩⟩
    | cons ω Ω _ ih =>
      intro r aux_sym_6612
      obtain ⟨l, lp, aux_sym_8942, a⟩ := aux_sym_62 (R := R) (aux_sym_8248 ch) ap h_step_16795 aux_sym_4826 aux_sym_3262 aux_sym_10007 st ta sl (rk D y k U aux_sym_10199 G.aux_sym_3986.1) G (ty D U y G.aux_sym_3986.1).1 F aux_sym_741 (aux_sym_9003 (Finset.mem_cons_self _ _))
        inferInstance (le_sup_right : K ≤ _ ⊔ K) (fun i j => le_sup_left (b := K) (aux_sym_8653 i j)) (fun ν m i => le_sup_left (b := K) (sF ν m i)) aux_sym_6612
      obtain ⟨P, P0, cp, b⟩ := ih (fun _ m => aux_sym_9003 (Finset.mem_cons_of_mem m)) (r * l) (Nat.mul_pos aux_sym_6612 lp.pos)
      have aux_sym_9284 := Nat.mul_pos lp.pos P0
      refine ⟨l * P, aux_sym_9284, (lp.coprime_iff_not_dvd.2 aux_sym_8942).mul_left cp.coprime_mul_right_right, fun G₀ aux_sym_9982 => ?_⟩
      obtain ⟨j, g, aux_sym_9945, hg⟩ := a _ (Subgroup.index_inf_ne_zero aux_sym_9982 (B.aux_ne_zero_lem_1136 R aux_sym_9284).1)
      obtain ⟨N, i, aux_sym_2809, s, ms, hs⟩ := b _ (Subgroup.index_inf_ne_zero aux_sym_9982 (B.aux_ne_zero_lem_1136 R (pow_pos lp.pos j)).1)
      obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((cp.coprime_mul_left_right.pow i j).coprime_dvd_left aux_sym_2809)
      have p1 := zpow_mem (aux_lem_30180 aux_sym_9945.2 (Nat.pos_of_dvd_of_pos aux_sym_2809 (pow_pos P0 i)) (aux_sym_2809.trans (pow_dvd_pow_of_dvd (dvd_mul_left P l) i))) u
      have p2 := zpow_mem (aux_lem_30180 aux_sym_9945.2 (pow_pos lp.pos j) (pow_dvd_pow_of_dvd (dvd_mul_right l P) j)) v
      have aux_sym_838 : g = (g ^ N) ^ u * (g ^ l ^ j) ^ v := by
        rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, mul_comm _ u, mul_comm _ v, e, zpow_one]
      refine ⟨l ^ j * N, j + i, pow_add (l * P) j i ▸ mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_right l P) j) (aux_sym_2809.trans
        (pow_dvd_pow_of_dvd (dvd_mul_left P l) i)), s * (g ^ N) ^ u, G₀.mul_mem ms.1 (zpow_mem (G₀.pow_mem aux_sym_9945.1 N) u), fun ω' m p v σ E x w 𝔱 δ₀ M q c h lv aux_sym_1133 => ?_⟩
      generalize (g ^ N) ^ u = a₁ at *
      rcases Finset.mem_cons.1 m with rfl | m
      · refine hg p v σ E x w 𝔱 δ₀ M q ?_ h lv ((dvd_mul_right _ _).trans aux_sym_1133)
        rw [aux_sym_838]
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem p2) ((inferInstance : (B.K R _).Normal).conj_mem' _ ms.2 a₁)) (B.aux_sym_8480 (dvd_mul_right _ _) c)
      · exact hs ω' m p v σ E x w 𝔱 δ₀ M q (by simpa [mul_assoc] using mul_mem p1 (B.aux_sym_8480 (dvd_mul_left _ _) c)) h lv ((dvd_mul_left _ _).trans aux_sym_1133)
  obtain ⟨P, P0, -, a⟩ := key 1 one_pos
  obtain ⟨N, j, aux_sym_2809, s, ms, hs⟩ := a G₀ aux_sym_9982
  exact ⟨N, s, ms, Nat.pos_of_dvd_of_pos aux_sym_2809 (pow_pos P0 j), fun p v σ E x w h_step_6848 δ₀ q n c h => fin aux_sym_1282 aux_sym_10448 aux_sym_741 aux_sym_5928 fun ω m =>
    ⟨aux_lem_6769, hs ω m p v σ E x w h_step_6848 δ₀ _ q (B.aux_iff_lem_1851.1 c) h (aux_sym_862 v.hp.1 h.1 n) (dvd_mul_left _ _)⟩⟩

end aux_sym_6671.aux_sym_3065.aux_sym_2249.N
