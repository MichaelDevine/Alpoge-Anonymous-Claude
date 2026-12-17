import Proofs.Matrix.MatrixRingHomAlgHomDefs
import Proofs.Derivation.DerivationMvpolyMatrixDefs2
import Proofs.IntermediateField.IntermediateFieldMvpolyPolyInjective4
import Proofs.Matrix.MatrixComplexNorm39
import Proofs.Matrix.MatrixRingHomZmod7
import Proofs.MvPolynomial.MvpolyMatrixSubmodule60

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206
open Matrix aux_sym_6671.AuxNs6498 aux_sym_1752
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is)
open aux_sym_4702.aux_sym_6157 (aux_injective_lem_259 aux_eq_lem_11073 aux_eq_lem_12397 aux_eq_lem_9955 aux_lem_8148 aux_lem_10103 aux_lem_17953 alg_hom_lem_50 eq_of_ring_hom_lem_221 aux_eq_lem_15515 coeff_lem_24)
namespace aux_sym_8729
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {ε : m.κ ≃ Fin (C.r 3)} {W : aux_sym_1752 D C s K}
  {ψ : W.F ≃+* T.F} {σ : ℂ ≃+* ℂ} {y y' x x' : aux_sym_3583 D.n ℝ} {u v : ℕ → aux_sym_5046 D.n ℤ} {M : ℕ} {a b : W.F} {z w : ℂ}
theorem aux_decl_34 (m₀ : C.AuxNs1714 σ y y' u) (mk : C.AuxNs1714 σ x x' v) (l : AuxNs1460 M) (c : aux_sym_2711 M (v M) (u M)) {L : ℕ} (p : 0 < L) :
    ∃ γ ∈ D.aux_sym_5807 M, ∃ w, C.AuxNs1714 σ (aux_sym_47 γ x) x' w ∧ aux_sym_2711 L (w L) (u L) := by
  obtain ⟨u', mu, aux_sym_6253⟩ := aux_decl_130 m₀
  obtain ⟨v', mv, aux_sym_1850⟩ := aux_decl_130 mk
  have t := mul_pos l.1 p
  obtain ⟨x₁, w', h_step_24176, c'⟩ := aux_exists_lem_121 mu t (l.2.mul_right L) (C.wf _ _ _ _ mk).2.1
  obtain ⟨γ, aux_sym_8244, rfl, h_step_16219⟩ := aux_lt_lem_509 mv h_step_24176
  obtain ⟨w, aux_sym_4542, aux_sym_5892⟩ := aux_decl_130 h_step_24176
  refine ⟨γ, aux_iff_lem_611.2 ⟨(aux_iff_lem_611.1 aux_sym_8244).1, aux_lem_1067.2 ?_⟩, w, aux_sym_4542, aux_lem_1067.2 ?_⟩
  · rw [← mul_one (r M γ.1), ← (aux_sym_1850 M l.1).1, ← mul_assoc, ← map_mul, ← aux_lem_1067.1 (h_step_16219 M l.1), aux_lem_1067.1 c,
      aux_lem_1067.1 (aux_decl_44 h_step_24176 mu t (dvd_mul_right M L) c'), (aux_sym_6253 M l.1).1, map_one]
  · rw [← mul_one (r L (w L)), ← (aux_sym_6253 L p).1, ← mul_assoc, ← aux_lem_1067.1 (aux_decl_44 h_step_24176 mu t (dvd_mul_left L M) c'), (aux_sym_5892 L p).1, one_mul]
theorem aux_eq_lem_9127 (h : W.aux_sym_9184 y a z) (h' : W.aux_sym_9184 y a w) : z = w := h.2.choose_spec.symm.trans h'.2.choose_spec
theorem aux_lem_20678 (h : W.aux_sym_9184 y a z) (h' : W.aux_sym_9184 y b w) : W.aux_sym_9184 y (a - b) (z - w) := by
  obtain ⟨t, p, rfl⟩ := h
  obtain ⟨-, q, rfl⟩ := h'
  exact ⟨t, sub_mem p q, map_sub (W.ev y) ⟨a, p⟩ ⟨b, q⟩⟩
theorem aux_iff_lem_75 : a ∈ W.AuxNs34 M ↔ ∀ γ ∈ D.aux_sym_5807 M, W.π (aux_sym_3395 γ.1) a = a := by
  simp only [aux_sym_1752.AuxNs34, Subring.mem_iInf]
  rfl
theorem aux_eq_lem_1336 (g : T.G) : o.mat g⁻¹ = (o.mat g)⁻¹ := (inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])).symm
theorem lift {Φ : T.R ≃+* T.R} (h : ∀ j f, T.aux_sym_235 j f → T.aux_sym_235 j (Φ f)) : ∃ Ψ : W.F ≃+* W.F, ∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a)) := by
  have h' : ∀ j f, T.aux_sym_235 j f → T.aux_sym_235 j (Φ.symm f) := fun j f d => by
    have := congrArg (·.coeff j) (eq_of_ring_hom_lem_221 Φ.toRingHom h (Φ.symm f))
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply, aux_eq_lem_15515 d, Polynomial.coeff_monomial_same,
      Polynomial.coeff_map] at this
    rw [(RingEquiv.symm_apply_eq _).2 this]
    exact coeff_lem_24 _ j
  refine aux_sym_81 (T.φ.comp ψ.toRingHom) (T.ext Φ) (fun a => ?_) fun a => ?_ <;>
    obtain ⟨j, f, g, aux_sym_3724, dg, e⟩ := (T.aux_sym_1453 _).1 ⟨ψ a, rfl⟩
  · obtain ⟨b, q⟩ := (T.aux_sym_1453 _).2 ⟨j, _, _, h j f aux_sym_3724, h j g dg, rfl⟩
    exact ⟨ψ.symm b, show T.φ (ψ (ψ.symm b)) = T.ext Φ (T.φ (ψ a)) by rw [ψ.apply_symm_apply, q, e, map_div₀, aux_eq_lem_9955, aux_eq_lem_9955]⟩
  · obtain ⟨b, q⟩ := (T.aux_sym_1453 _).2 ⟨j, _, _, h' j f aux_sym_3724, h' j g dg, rfl⟩
    exact ⟨ψ.symm b, show T.φ (ψ a) = T.ext Φ (T.φ (ψ (ψ.symm b))) by
      rw [ψ.apply_symm_apply, q, e, map_div₀, aux_eq_lem_9955, aux_eq_lem_9955, Φ.apply_symm_apply, Φ.apply_symm_apply]⟩
variable (o) in
def ringHomSubgroupComplexDef_3 (C : D.AuxNs171) (σ : ℂ ≃+* ℂ) (u : ℕ → aux_sym_5046 D.n ℤ) (Φ : T.R ≃+* T.R) : Prop := ∀ N (A : Subgroup T.G), 0 < N →
  (∀ g, ∀ γ ∈ D.aux_sym_5807 N, 1 * o.mat g = aux_sym_3395 γ.1 * 1 → g ∈ A) → ∀ x x' v, C.AuxNs1714 σ (aux_sym_79 1 (o.pr x)) (aux_sym_79 1 (o.pr x')) v →
    aux_sym_2711 (3 * N) (v (3 * N)) (u (3 * N)) → ∃ s : ℂˣ, T.aux_sym_8306 σ Φ A x (s • x')
variable (aux_sym_4070 : aux_sym_5232 o m ε W ψ)
include aux_sym_4070
theorem aux_lem_30719 (h : a ∈ W.AuxNs34 M) {G : T.G} {γ} (g : γ ∈ D.aux_sym_5807 M) (e : o.mat G = aux_sym_3395 γ.1) :
    T.ext (T.ρ G).toRingEquiv (T.φ (ψ a)) = T.φ (ψ a) := by
  have p := aux_sym_4070.pi G⁻¹ a
  rw [inv_inv, aux_eq_lem_1336, e, aux_lem_692, aux_iff_lem_75.1 h _ (inv_mem g)] at p
  exact p.symm
variable {Φ : T.R ≃+* T.R} {Ψ : W.F ≃+* W.F} (m₀ : C.AuxNs1714 σ y y' u) (hd : ∀ j f, T.aux_sym_235 j f → T.aux_sym_235 j (Φ f)) (mv : ringHomSubgroupComplexDef_3 o C σ u Φ)
  (hΨ : ∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a)))
include m₀ hd mv hΨ
theorem aux_sym_4629 (l : AuxNs1460 M) (h : a ∈ W.AuxNs34 M) : W.aux_sym_8668 σ M (u M) a (Ψ a) := fun x x' v z mk c ev => by
  obtain ⟨X, rfl⟩ := o.im.1.ge ev.1
  obtain ⟨X', rfl⟩ := o.im.1.ge (C.wf _ _ _ _ mk).2.1
  obtain ⟨j, f, -, g, -, aux_sym_3724, dg, aux_sym_6713, e1, e2⟩ := (aux_sym_4070.ev X a z).1 ev
  obtain ⟨A₁, aux_sym_9003, a1⟩ := T.aux_sym_10587 f
  obtain ⟨A₂, aux_sym_6212, a2⟩ := T.aux_sym_10587 g
  obtain ⟨N, aux_sym_3759, hN⟩ := (o.op _).1 ((T.up _ aux_sym_9003).2.1 _ aux_sym_6212)
  obtain ⟨γ, aux_sym_7426, w, aux_sym_4542, aux_sym_4323⟩ := aux_decl_34 m₀ mk l c (mul_pos three_pos aux_sym_3759)
  obtain ⟨G, hG⟩ := (o.inj.2 _).2 ⟨1, aux_lem_11085 aux_sym_7426⟩
  obtain ⟨t, ht⟩ := mv N ((A₁ ⊓ A₂).comap (MulAut.conj G⁻¹).toMonoidHom) aux_sym_3759 (fun h δ aux_sym_3558 e => by
    obtain ⟨δ', h_step_21256, e'⟩ := aux_eq_lem_16580 (M := N) (aux_lem_11085 aux_sym_7426) (δ := δ) (by rwa [one_pow, mul_one])
    rw [one_mul, mul_one] at e
    exact hN (G⁻¹ * h * G⁻¹⁻¹) δ' h_step_21256 (by rw [inv_inv, map_mul, map_mul, e', aux_eq_lem_1336, hG, e])) (G • X) X' w
      (by rwa [aux_lem_7875, aux_lem_7875, o.eqv, hG, aux_eq_lem_2869]) aux_sym_4323
  have k : ∀ f, (∀ h ∈ A₁ ⊓ A₂, T.ρ h f = f) → T.ev (t • X') (Φ (T.ρ G f)) = σ (T.ev X f) := fun f hf => (ht _ fun h q => by
    conv_rhs => rw [← hf (G⁻¹ * h * G⁻¹⁻¹) q, ← aux_eq_lem_12397, inv_inv, mul_assoc, mul_inv_cancel_left, aux_eq_lem_12397]).trans (by rw [T.aux_sym_2867])
  have bot : ∀ f, f ∈ T.aux_sym_35 ⊥ := fun f g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
  rw [(o.im.2 X' (t • X')).2 ⟨t, rfl⟩]
  refine (aux_sym_4070.ev _ _ _).2 ⟨j, Φ (T.ρ G f), bot _, Φ (T.ρ G g), bot _, hd _ _ (aux_lem_8148 aux_sym_3724), hd _ _ (aux_lem_8148 dg), ?_, ?_, ?_⟩
  · rw [k g fun h q => a2 h q.2]
    exact (map_ne_zero σ).2 aux_sym_6713
  · have := congrArg (T.ext (T.ρ G).toRingEquiv) e1
    rw [map_mul, aux_lem_30719 aux_sym_4070 h aux_sym_7426 hG, aux_eq_lem_9955, aux_eq_lem_9955] at this
    rw [hΨ, ← aux_eq_lem_9955, ← aux_eq_lem_9955, ← map_mul]
    exact congrArg _ this
  · rw [k g fun h q => a2 h q.2, k f fun h q => a1 h q.1, ← map_mul, e2]
omit m₀ hd mv hΨ
theorem aux_lem_2095 (aux_sym_5344 : aux_sym_67.auxDef_13838) (l : AuxNs1460 M) (h : a ∈ W.AuxNs34 M) : ∃ A : Finset aux_sym_4014, ∀ {σ : ℂ ≃+* ℂ} {y y' u Φ} {Ψ : W.F ≃+* W.F},
    (∀ c ∈ A, σ c = c) → σ (C.ζ M) = C.ζ M → C.AuxNs1714 σ y y' u → aux_sym_2711 M (u M) 1 → (∀ j f, T.aux_sym_235 j f → T.aux_sym_235 j (Φ f)) → ringHomSubgroupComplexDef_3 o C σ u Φ →
      (∀ a, T.φ (ψ (Ψ a)) = T.ext Φ (T.φ (ψ a))) → Ψ a = a := by
  classical
  obtain ⟨j, f₀, g₀, aux_sym_3724, dg, e⟩ := (T.aux_sym_1453 _).1 ⟨ψ a, rfl⟩
  obtain rfl | aux_sym_6713 := eq_or_ne g₀ 0
  · rw [map_zero, div_zero, map_eq_zero, map_eq_zero] at e
    exact ⟨∅, fun _ _ _ _ _ _ _ => by rw [e, map_zero]⟩
  let A : Subgroup T.G := ⟨⟨⟨{g | ∃ γ ∈ D.aux_sym_5807 M, 1 * o.mat g = aux_sym_3395 γ.1 * 1}, fun ⟨γ, p, q⟩ ⟨δ, p', q'⟩ => ⟨γ * δ, mul_mem p p', by
    rw [one_mul, mul_one] at *
    rw [map_mul, q, q', aux_lem_23664]⟩⟩, 1, one_mem _, by rw [map_one, Units.val_one, aux_sym_1308]⟩, fun ⟨γ, p, q⟩ => ⟨γ⁻¹, inv_mem p, by
    rw [one_mul, mul_one] at *
    rw [aux_eq_lem_1336, q, aux_lem_692]⟩⟩
  obtain ⟨w, wt⟩ := (C.base M l.1 l.2).1.full
  obtain ⟨b, c, aux_sym_8407, aux_sym_6691⟩ := aux_sym_5344 T D D o 1 C 3 m M w ⟨1, aux_lem_5485⟩ three_pos dvd_rfl aux_sym_4070.is.1 l.1 l.2 wt A fun _ => Iff.rfl
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero wt.1.ne'
  obtain ⟨ι, _, G, ⟨i₀, hi⟩, n⟩ := m.norm (Polynomial.C g₀)
  have n0 := n 0
  simp only [Polynomial.map_C, ← map_prod, Polynomial.coeff_C_zero, Polynomial.C_inj, RingHom.coe_coe] at n0 hi
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hi] at n0
  have dp : ∀ t : Finset ι, ∃ J, T.aux_sym_235 J (∏ i ∈ t, T.ρ (G i) g₀) := fun t => Finset.prod_induction _ (fun f => ∃ J, T.aux_sym_235 J f)
    (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, aux_lem_10103 p q⟩) ⟨0, map_one (algebraMap aux_sym_4702.aux_sym_4014 T.R) ▸ alg_hom_lem_50 1⟩ fun _ _ => ⟨j, aux_lem_8148 dg⟩
  obtain ⟨J, aux_sym_1602⟩ := dp (Finset.univ.erase i₀)
  have h0 : ∏ i ∈ Finset.univ.erase i₀, T.ρ (G i) g₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero_iff _ (T.ρ _).injective).2 aux_sym_6713
  generalize ∏ i ∈ Finset.univ.erase i₀, T.ρ (G i) g₀ = h₁ at n0 aux_sym_1602 h0
  have aux_sym_4684 : ∀ f, T.aux_sym_235 j f → T.aux_sym_235 (w.succ * (j + J)) (f * h₁ * (g₀ * h₁) ^ w) := fun f p =>
    (show j + J + (j + J) * w = w.succ * (j + J) by rw [Nat.succ_eq_add_one]; ring) ▸ aux_lem_10103 (aux_lem_10103 p aux_sym_1602) (aux_lem_17953 (aux_lem_10103 dg aux_sym_1602) w)
  have e2 : T.φ (ψ a) * T.ι (g₀ * h₁ * (g₀ * h₁) ^ w) = T.ι (f₀ * h₁ * (g₀ * h₁) ^ w) := by
    rw [e, mul_assoc g₀, mul_assoc f₀, map_mul, map_mul _ f₀, ← mul_assoc, div_mul_cancel₀ _ ((map_ne_zero_iff _ aux_injective_lem_259).2 aux_sym_6713)]
  have g2 : g₀ * h₁ * (g₀ * h₁) ^ w ≠ 0 := mul_ne_zero (mul_ne_zero aux_sym_6713 h0) (pow_ne_zero _ (mul_ne_zero aux_sym_6713 h0))
  have fg : g₀ * h₁ * (g₀ * h₁) ^ w ∈ T.aux_sym_35 A := fun g ⟨γ, p, q⟩ => by
    rw [map_mul, map_pow, n0 g ((aux_sym_4070.is.1.aux_sym_5807 g).2 ⟨γ, aux_sym_10111 l.2 p, q⟩)]
  have d1 := aux_sym_4684 f₀ aux_sym_3724
  have d2 := aux_sym_4684 g₀ dg
  generalize g₀ * h₁ * (g₀ * h₁) ^ w = g at e2 g2 fg d2
  generalize f₀ * h₁ * (g₀ * h₁) ^ w = f at e2 d1
  have aux_sym_5926 : f ∈ T.aux_sym_35 A := fun t ⟨γ, p, q⟩ => aux_injective_lem_259 (by
    have := congrArg (T.ext (T.ρ t).toRingEquiv) e2
    rw [map_mul, aux_lem_30719 aux_sym_4070 h p ((one_mul _).symm.trans (q.trans (mul_one _))), aux_eq_lem_9955, aux_eq_lem_9955] at this
    exact this.symm.trans ((congrArg (fun r => T.φ (ψ a) * T.ι r) (fg t ⟨γ, p, q⟩)).trans e2))
  obtain ⟨P, p1, p2⟩ := aux_sym_6691 _ f aux_sym_5926 d1
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_sym_6691 _ g fg d2
  refine ⟨P.coeffs ∪ Q.coeffs, fun {σ y y' u Φ Ψ} hA hz m₀ c1 hd mv hΨ => ψ.injective (T.φ.injective ?_)⟩
  have key : Φ f * g = f * Φ g := aux_eq_lem_11073 fun X' => by
    obtain ⟨u', mu, -⟩ := aux_decl_130 m₀
    obtain ⟨x₁, v', h_step_56152, -⟩ := aux_exists_lem_121 mu three_pos dvd_rfl (o.im.1.le ⟨X', rfl⟩)
    obtain ⟨v₁, h_step_27391, -⟩ := aux_decl_130 h_step_56152
    have aux_sym_9222 := mul_pos three_pos l.1
    obtain ⟨γ, -, v, mk, aux_sym_3836⟩ := aux_decl_34 m₀ h_step_27391 ⟨three_pos, dvd_rfl⟩
      (aux_lem_30736 (C.wf _ _ _ _ h_step_27391).2.2.1 (aux_lem_4726 (C.wf _ _ _ _ m₀).2.2.1)) aux_sym_9222
    obtain ⟨X, hX⟩ := o.im.1.ge (C.wf _ _ _ _ mk).1
    rw [← hX] at mk
    obtain ⟨t, ht⟩ := mv M A l.1 (fun g γ p q => ⟨γ, p, q⟩) X X' v (by rwa [aux_lem_7875, aux_lem_7875]) aux_sym_3836
    obtain ⟨-, -, ρ, aux_sym_9724, hρ⟩ := (C.ex M σ l.1 l.2 hz).2 _ _ _ mk (aux_lem_30736 (aux_decl_44 mk m₀ aux_sym_9222 (dvd_mul_left M 3) aux_sym_3836) c1)
    have q : ∀ I, σ (T.ev X (b I)) = σ (c X) / (c X' * ρ ^ T.k) * T.ev X' (b I) := fun I => by
      have := ((aux_sym_8407 I).2.2 X').1
      rw [((aux_sym_8407 I).2.2 X).2, ((aux_sym_8407 I).2.2 X').2, aux_lem_7875, aux_lem_7875, hρ]
      simp only [map_mul, map_prod, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      field_simp
    have aux_sym_5336 := (hd _ _ d1 t X').symm.trans ((ht f aux_sym_5926).trans (p2 ▸ aux_eq_lem_15152 p1 σ (fun a m => hA a (Finset.mem_union_left _ m)) _ _ b _ q))
    have aux_sym_5555 := (hd _ _ d2 t X').symm.trans ((ht g fg).trans (aux_sym_1492 ▸ aux_eq_lem_15152 aux_sym_1323 σ (fun a m => hA a (Finset.mem_union_right _ m)) _ _ b _ q))
    rw [map_mul, map_mul]
    exact mul_left_cancel₀ (pow_ne_zero (w.succ * (j + J)) t.ne_zero) (by linear_combination T.ev X' g * aux_sym_5336 - T.ev X' f * aux_sym_5555)
  have aux_sym_7858 := congrArg (T.ext Φ) e2
  have aux_sym_755 := congrArg T.ι key
  rw [map_mul, aux_eq_lem_9955, aux_eq_lem_9955, ← hΨ] at aux_sym_7858
  rw [map_mul, map_mul, ← aux_sym_7858, ← e2, mul_right_comm] at aux_sym_755
  exact mul_right_cancel₀ ((map_ne_zero_iff _ aux_injective_lem_259).2 g2) (mul_right_cancel₀ ((map_ne_zero_iff _ aux_injective_lem_259).2 ((map_ne_zero_iff _ Φ.injective).2 g2)) aux_sym_755)
end aux_sym_8729
end aux_sym_6671.aux_sym_2206
