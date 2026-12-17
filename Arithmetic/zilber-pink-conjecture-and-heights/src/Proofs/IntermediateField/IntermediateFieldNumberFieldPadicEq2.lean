import Proofs.Matrix.MatrixSubmoduleRingHomIff
import Proofs.Matrix.MatrixSubmoduleLinearMap96

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs6250
open Matrix Finset AuxNs2578 AuxNs5426 AuxNs5756 aux_sym_6671.L NumberField
open E (AuxStruct297)
open aux_sym_10278 (aux_sym_9701)
open W (aux_sym_816)
section
variable {D D₁ : AuxStruct54} {F : AuxStruct297} {ε : aux_sym_5046 D.n ℂ} {q : ℕ} (b : aux_sym_7990 D D₁ F ε q) {A : aux_sym_5566 D₁.n}
theorem eq_of_ring_hom_complex_lem_61 {A₀ : aux_sym_5046 D.n ℂ} (h : b.J' * aux_sym_9701 A.1 = A₀ * b.J') {l : aux_sym_7730} (v : aux_sym_360 l) (σ : ℂ ≃+* ℂ) :
    b.J'.map σ * (aux_sym_8265 l A).1.map v.κ = A₀.map σ * b.J'.map σ := by
  rw [← Matrix.map_mul, ← h, Matrix.map_mul, eq_of_matrix_lem_109]
  exact congrArg _ (ext fun _ _ => map_ratCast v.κ _)
theorem aux_lem_27025 {k : GL (Fin D.n) ℂ} (h : b.aux_sym_10408 A k.1) : b.J' * aux_sym_9701 A⁻¹.1 = k⁻¹.1 * b.J' :=
  aux_sym_2220 (X := GeneralLinearGroup.map (Rat.castHom ℂ) A) h.2
theorem aux_eq_lem_13814 {n : ℕ} (A : aux_sym_5046 n ℂ) (σ : ℂ ≃+* ℂ) : (A - 1).map σ = A.map σ - 1 := by
  rw [Matrix.map_sub _ (map_sub σ), Matrix.map_one _ (map_zero σ) (map_one σ)]
theorem aux_lem_19769 (pl : auxDef_3310) {k : GL (Fin D.n) ℂ} (h : b.aux_sym_10408 A k.1) {l : aux_sym_7730} (v : aux_sym_360 l) {r R : ℝ} (aux_sym_6612 : 0 ≤ r)
    (a : ∀ σ : ℂ ≃+* ℂ, aux_sym_8736 v.toVal r ((k.1 - 1).map σ) ∧ aux_sym_8736 v.toVal r ((k⁻¹.1 - 1).map σ))
    (e : (v.ν q)⁻¹ * (r * (v.ν q)⁻¹) ≤ R) (aux_sym_6736 : 1 ≤ R) : aux_sym_5701 (aux_sym_10744 l) R (aux_sym_8265 l A) :=
  aux_lem_804 ⟨aux_sym_158 b pl v aux_sym_6612 fun σ => ⟨_, eq_of_ring_hom_complex_lem_61 b h.2 v σ, aux_eq_lem_13814 _ σ ▸ (a σ).1⟩,
    aux_sym_158 b pl v aux_sym_6612 fun σ => ⟨_, eq_of_ring_hom_complex_lem_61 b (aux_lem_27025 b h) v σ, aux_eq_lem_13814 _ σ ▸ (a σ).2⟩⟩ (max_le e aux_sym_6736)
theorem aux_eq_lem_9443 (aux_sym_2094 : coprimeNormDef) (e : ε ∈ aux_sym_5619 D.L ℂ) {k : GL (Fin D.n) ℂ} (g : k ∈ G D.L ℂ) (h : b.aux_sym_10408 A k.1) {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℝ}
    (a : D.aux_sym_7570 𝔱 x) (f : ∀ s ∈ aux_sym_13 𝔱, k.1 *ᵥ s = s) : A ∈ Q D₁ ∧ aux_sym_816 A.1 (aux_sym_816 (aux_sym_7081 ℚ b.ι) x) = aux_sym_816 (aux_sym_7081 ℚ b.ι) x := by
  have : aux_sym_816 A.1 (aux_sym_816 (aux_sym_7081 ℚ b.ι) x) = aux_sym_816 (aux_sym_7081 ℚ b.ι) x := by
    change aux_sym_4062 _ *ᵥ aux_sym_4062 _ *ᵥ _ = aux_sym_4062 _ *ᵥ _
    rw [mulVec_mulVec, ← aux_eq_lem_15563]
    refine aux_sym_2902.aux_sym_8566.eq_of_matrix_lem_865 (fun s m => ?_) x a.2.2
    have := aux_eq_lem_11069 b (A := A.1 * aux_sym_7081 ℚ b.ι * replicateCol Unit s) (B := aux_sym_7081 ℚ b.ι * replicateCol Unit s) (by
      rw [aux_eq_lem_11993, aux_eq_lem_11993, aux_eq_lem_11993, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, Matrix.mul_assoc k.1, aux_eq_lem_8212,
        ← aux_iff_lem_443.1 g.2 ε e, Matrix.mul_assoc]
      exact congrArg _ (ext fun i _ => congrFun (f (fun i => (s i : ℂ)) (Submodule.subset_span ⟨s, m, funext fun _ =>
        Complex.ofReal_ratCast _⟩)) i))
    rw [eq_of_matrix_lem_481, eq_of_matrix_lem_481]
    exact congrArg aux_sym_8218 (funext fun i => congrFun₂ this i ())
  exact ⟨((aux_sym_2094 D₁).1 A h.1).2.2 ⟨_, b.aux_sym_10091.2.2.1.2.2.2.1 x a.1, this.symm ▸ b.aux_sym_10091.2.2.1.2.2.2.1 x a.1⟩, this⟩
end
theorem aux_eq_lem_2579 {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {k : GL (Fin n) K} (g : k ∈ G L K) {a : aux_sym_3583 n K} (h : k.1 *ᵥ a = a) :
    k.1 * ad L K a = ad L K a * k.1 := by
  have : aux_sym_10576 L k.1 := g.1.1
  rw [this a, h]
theorem aux_eq_lem_10227 {n : ℕ} {L : MatrixSumStruct n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : aux_sym_3583 n R) :
    ad L S (f ∘ x) = (ad L R x).map f := ext fun i j => by simp [ad, Matrix.sum_apply]
theorem aux_eq_lem_2050 {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : aux_sym_5046 n R) (x : aux_sym_3583 n R) :
    A.map f *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) := funext fun i => (f.map_mulVec A x i).symm
theorem aux_eq_lem_4748 {l : aux_sym_7730} (v : aux_sym_360 l) (N : ℕ) : v.ν N = ‖(N : ℚ_[l])‖ := by rw [← v.nm, map_natCast v.κ]
theorem aux_sym_4212 {x y m a : ℝ} (m0 : 0 < m) (a0 : 0 < a) (h : x ≤ 1) (k : m ≤ y * a) : x / y ≤ m⁻¹ * a := by
  have aux_sym_3129 : 0 < y := (mul_pos_iff_of_pos_right a0).1 (m0.trans_le k)
  rw [div_le_iff₀ aux_sym_3129, mul_assoc, le_inv_mul_iff₀ m0, mul_comm a]
  exact (mul_le_of_le_one_right m0.le h).trans k

set_option maxHeartbeats 800000 in
theorem aux_sym_2003 (cls : auxDef_6581) (ex : auxDef_10730) (aux_sym_2094 : coprimeNormDef) (pl : auxDef_3310) : aux_sym_8900 := by
  intro c₁
  obtain ⟨cc, cls⟩ := cls (c₁ * c₁)
  refine ⟨(6 + 1 + 1) * cc + c₁ + 5, fun D D' D₁ i c q q₁ s τ b qq hn hF sp => ?_⟩
  have q0 := b.aux_sym_10091.2.1
  have h_step_52731 := s.aux_sym_5284.1.fa.2.2.1
  have ex := (ex _ _ _ _ _ b h_step_52731).2.1
  have cm := AuxNs5499.aux_lem_19780 s.aux_sym_638.1.pt.2.2 s.fl.1
  obtain ⟨_, aux_sym_7517, aux_sym_5214⟩ := s.fl.2.2.2.2.2.2
  obtain ⟨aux_sym_6347, hh⟩ := tor pl s.aux_sym_638.1 qq q0 τ.aux_sym_5862.mem.1 τ.aux_sym_5862.ty.aux_sym_1289.1
  obtain ⟨aux_sym_5889, hx⟩ := tor pl s.aux_sym_638.1 qq q0 τ.aux_sym_5862.mem.2.1 τ.aux_sym_5862.ty.aux_sym_1289.2.1
  obtain ⟨u1, aux_sym_8753, aux_sym_10939, u4⟩ := s.un
  obtain ⟨aux_sym_3055, -, aux_sym_2416, -, aux_sym_9490, aux_sym_4648, h_step_39768, -⟩ := s.aux_sym_5284.1.ww
  have u0 := left_ne_zero_of_mul_eq_one aux_sym_8753
  obtain ⟨co, f1, ⟨k₁, g1, e1, h_step_44587⟩, aux_sym_7635, n1⟩ := hh _ u0
  obtain ⟨δ, h_step_46040⟩ := ex k₁ g1 (e1 ▸ aux_sym_7635.2 _ s.fl.1 s.fl.2.1 ((le_sup_left : s.L ≤ _) u1) aux_sym_8753)
  obtain ⟨w, aux_sym_6707⟩ := ex _ aux_sym_3055 fun x y => have := s.fl.1.1; AuxNs5499.aux_sym_1778 fun σ a =>
    congrFun₂ (h_step_39768 σ (ext fun x y => a _ (s.fl.2.2.1 x y).2)) x y
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (i.p ^ q₁.factorization i.p * i.p' ^ q₁.factorization i.p') ^ 3 := ⟨_, rfl⟩
  obtain ⟨-, -, -, pp, h_step_16599, -, aux_sym_9366, -⟩ := s.hy
  have aux_sym_9284 : 0 < Q := hQ ▸ pow_pos (mul_pos (pow_pos pp.pos _) (pow_pos h_step_16599.pos _)) 3
  obtain ⟨π, m, aux_sym_5333, m0, hm, -, h_step_31248, h_step_22973⟩ := cls (s.L ⊔ i.F) Q τ.𝓛 τ.a τ.v ((IntermediateField.finrank_sup_le _ _).trans
    (Nat.mul_le_mul (by
      have := s.aux_sym_638.1.pt.2.2.1
      have := s.aux_sym_638.2.1.pt.2.2.1
      exact (IntermediateField.finrank_le_of_le_right le_sup_left).trans (s.aux_sym_638.2.2.trans (by omega))) hF)) aux_sym_9284 fun l aux_sym_2765 h =>
    (τ.pl l aux_sym_2765).1 (((Nat.Prime.dvd_mul l.2).1 (l.2.dvd_of_dvd_pow (hQ ▸ h))).elim
      (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _)
  have mp : ∀ l : aux_sym_7730, 0 < (τ.v l).ν m := fun l => (τ.v l).ν.pos (Nat.cast_ne_zero.2 m0.ne')
  have lp : ∀ (l : aux_sym_7730) k, (1 : ℝ) ≤ l.1 ^ k := fun l k => one_le_pow₀ (aux_decl_269 l).le
  have h_step_43473 : ∀ l σ, ¬ (l ∈ τ.𝓛 ∧ ∃ ρ, (τ.v l).AuxNs399 ρ ∧ aux_sym_9214 (s.L ⊔ i.F) σ ρ) → (τ.v l).ν m ≤ (τ.v l).ν (σ π) * 1 := fun l σ h =>
    pow_zero (l.1 : ℝ) ▸ (h_step_22973 l σ 0 (Or.inr ⟨rfl, h⟩)).1
  have h_step_3809 : ∀ l (σ : ℂ ≃+* ℂ), (τ.v l).ν (σ π) ≤ 1 ∧ (τ.v l).ν m ≤ (τ.v l).ν (σ π) * l.1 ^ τ.a l := fun l σ => by
    by_cases h : l ∈ τ.𝓛 ∧ ∃ ρ, (τ.v l).AuxNs399 ρ ∧ aux_sym_9214 (s.L ⊔ i.F) σ ρ
    · have := h_step_22973 l σ _ (Or.inl ⟨rfl, h⟩)
      exact ⟨(le_mul_of_one_le_right ((τ.v l).ν.nonneg _) (lp l _)).trans this.2, this.1⟩
    · exact ⟨by simpa using (h_step_22973 l σ 0 (Or.inr ⟨rfl, h⟩)).2, (h_step_43473 l σ h).trans
        (mul_le_mul_of_nonneg_left (lp l _) ((τ.v l).ν.nonneg _))⟩
  have h_step_47251 : π ≠ 0 := fun h => (mp ⟨2, Nat.prime_two⟩).not_ge (by simpa [h] using (h_step_3809 ⟨2, Nat.prime_two⟩ (.refl ℂ)).2)
  have h_step_3633 : π / star π ≠ 0 := div_ne_zero h_step_47251 (star_ne_zero.2 h_step_47251)
  obtain ⟨aux_sym_822, f2, ⟨k₂, g2, e2, h_step_21217⟩, aux_sym_4725, -⟩ := hx _ h_step_3633
  obtain ⟨t, aux_sym_10534⟩ := ex k₂ g2 (e2 ▸ aux_sym_4725.2 _ s.fl.1 s.fl.2.1 (div_mem aux_sym_5333 (cm.2.2 starRingAut π aux_sym_5333).1) (by
    rw [star_div₀, star_star, div_mul_div_cancel₀ (star_ne_zero.2 h_step_47251), div_self h_step_47251]))
  have aux_sym_8270 : ∀ (l : aux_sym_7730) (σ : ℂ ≃+* ℂ) ζ r, ζ ≠ 0 → 0 ≤ r → (∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (σ ζ ^ k - 1) ≤ r) →
      aux_sym_8736 (τ.v l).toVal (r * ((τ.v l).ν q₁)⁻¹) ((aux_sym_5889 ζ - 1).map σ) ∧ aux_sym_8736 (τ.v l).toVal (r * ((τ.v l).ν q₁)⁻¹) ((aux_sym_5889 ζ⁻¹ - 1).map σ) :=
    fun l σ ζ r z aux_sym_6612 h => ⟨(hx ζ z).2.2.2.2 _ σ r aux_sym_6612 h, (hx _ (inv_ne_zero z)).2.2.2.2 _ σ r aux_sym_6612 fun k a => by
      rw [map_inv₀, _root_.inv_zpow']; exact h _ (by rwa [abs_neg])⟩
  have h_step_8617 : ∀ (l : aux_sym_7730) (σ : ℂ ≃+* ℂ) a, 1 ≤ a → (τ.v l).ν m ≤ (τ.v l).ν (σ π) * a → (τ.v l).ν m ≤ (τ.v l).ν (σ (star π)) * a →
      ∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (σ (π / star π) ^ k - 1) ≤ (((τ.v l).ν m)⁻¹ * a) ^ 2 := fun l σ a a1 h h' k =>
    aux_le_lem_10496 _ (one_le_mul_of_one_le_of_one_le (aux_sym_95 _ pl m0) a1) (by
      rw [map_div₀, map_div₀]; exact aux_sym_4212 (mp l) (one_pos.trans_le a1) (h_step_3809 l σ).1 h') (by
      rw [map_div₀, inv_div, map_div₀]; exact aux_sym_4212 (mp l) (one_pos.trans_le a1) (h_step_3809 l (starRingAut.trans σ)).1 h)
  have fin : ∀ (l : aux_sym_7730) (a : ℝ), 1 ≤ a → let R := ‖((q₁ * m : ℕ) : ℚ_[l]) ^ ((6 + 1 + 1) * cc + c₁ + 5)‖⁻¹ * a ^ 2
      ((τ.v l).ν q₁)⁻¹ * ((((τ.v l).ν m)⁻¹ * a) ^ 2 * ((τ.v l).ν q₁)⁻¹ * ((τ.v l).ν q₁)⁻¹) ≤ R ∧ 1 ≤ R := fun l a a1 => by
    have aux_sym_8407 := aux_sym_95 (τ.v l).toVal pl q0
    have aux_sym_6691 := aux_sym_95 (τ.v l).toVal pl m0
    have aux_sym_5404 := one_le_mul_of_one_le_of_one_le aux_sym_8407 aux_sym_6691
    rw [norm_pow, ← inv_pow, ← aux_eq_lem_4748 (τ.v l), Nat.cast_mul, map_mul, mul_inv]
    generalize ((τ.v l).ν q₁)⁻¹ = x at *
    generalize ((τ.v l).ν m)⁻¹ = y at *
    refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ aux_sym_5404 (by omega : 3 ≤ _)) (sq_nonneg a)),
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ aux_sym_5404) (one_le_pow₀ a1)⟩
    exact (le_mul_of_one_le_right (by positivity) aux_sym_6691).trans_eq (by ring)
  have aux_sym_9054 : ∀ (A : aux_sym_5566 D₁.n) (k : GL (Fin D.n) ℂ), b.aux_sym_10408 A k.1 → (∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ), aux_sym_8736 v ((v.ν q₁)⁻¹ ^ (c + 1)) ((k.1 - 1).map σ) ∧
      aux_sym_8736 v ((v.ν q₁)⁻¹ ^ (c + 1)) ((k⁻¹.1 - 1).map σ)) → aux_sym_7836.aux_sym_10647 (q₁ ^ ((6 + 1 + 1) * cc + c₁ + 5)) A.1 := fun A k h a =>
    ((aux_sym_2094 D₁).2.1 _ A (pow_pos q0 _)).1.1 fun l => by
      have aux_sym_8407 := aux_sym_95 (τ.v l).toVal pl q0
      rw [Nat.cast_pow, norm_pow, ← inv_pow, ← aux_eq_lem_4748 (τ.v l)]
      exact aux_lem_19769 b pl h (τ.v l) (by positivity) (a _) (by
        rw [← pow_succ, ← pow_succ']; exact pow_le_pow_right₀ aux_sym_8407 (by omega)) (one_le_pow₀ aux_sym_8407)
  have aux_sym_9628 : ∀ (A : aux_sym_5566 D₁.n) (k : GL (Fin D.n) ℂ), k ∈ G D.L ℂ → b.aux_sym_10408 A k.1 → k.1 *ᵥ τ.x = τ.x → A.1 * t.1 = t.1 * A.1 :=
    fun A k g h f => aux_eq_lem_11069 b (by
      rw [aux_eq_lem_11993, aux_eq_lem_11993, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, aux_sym_10534.2, Matrix.mul_assoc, Matrix.mul_assoc, h.2, aux_sym_10534.2,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, aux_eq_lem_12426 τ.aux_sym_5862.ty.aux_sym_1289.2.1 aux_sym_822 (aux_eq_lem_2579 g f)])
  have h_step_32135 := aux_eq_lem_9443 b aux_sym_2094 h_step_52731 g1 h_step_46040 s.aux_sym_638.1.pt.1 (e1 ▸ f1)
  have h_step_31521 := aux_eq_lem_9443 b aux_sym_2094 h_step_52731 aux_sym_3055 aux_sym_6707 s.aux_sym_638.1.pt.1 fun a m => (aux_sym_2416 a m).1
  refine ⟨δ, w, t, _, m, ?_, aux_sym_6707, h_step_46040, e1 ▸ co, m0, hm.trans ((aux_sym_32 (a := 6 + 1 + 1) ?_ _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))), ?_, ⟨(aux_eq_lem_9443 b aux_sym_2094 h_step_52731 g2 aux_sym_10534 s.aux_sym_638.1.pt.1 (e2 ▸ f2)).1, aux_iff_lem_443.2 ?_⟩, fun l => ?_⟩
  · rintro rfl
    have k := congrArg (· * b.J) h_step_46040.2
    simp only [Units.val_one, aux_lem_13646, Matrix.mul_one, Matrix.mul_assoc, b.aux_sym_4775.1, ← aux_iff_lem_443.1 g1.2 _ h_step_52731] at k
    refine τ.aux_sym_5862.ty.mem.2.2.2.2.1 (aux_eq_zero_lem_300 D.mem ?_)
    rw [← τ.aux_sym_5862.ty.mem.1, ← s.aux_sym_5284.1.fa.2.1, ← mulVec_mulVec, τ.aux_sym_5862.ty.mem.1, aux_lem_11524 h_step_52731]
    refine aux_eq_lem_5356 τ.aux_sym_5862.ty.aux_sym_1289.1 fun j a y m => ?_
    have := congrArg (· *ᵥ y) k
    simp only [← mulVec_mulVec, e1, co j y m, mulVec_smul] at this
    rw [← mulVec_mulVec, aux_iff_lem_1556.1 m, mulVec_smul, zero_mulVec, smul_eq_zero, Int.cast_eq_zero, or_iff_not_imp_left]
    refine fun aux_sym_3336 => (smul_eq_zero.1 (show (s.u ^ j - 1) • s.ε *ᵥ y = 0 by rw [sub_smul, one_smul, ← this, sub_self])).resolve_left
      (sub_ne_zero.2 fun e => u4 j.natAbs (Int.natAbs_pos.2 aux_sym_3336) (by have := abs_le.1 a; omega) ?_)
    rcases j.natAbs_eq with h | h <;> rw [h] at e
    · rwa [zpow_natCast] at e
    · rwa [_root_.zpow_neg, inv_eq_one, zpow_natCast] at e
  · rw [add_assoc]
    refine aux_le_lem_4116 (by omega) ?_ (by have := Nat.le_of_dvd q0 qq; rw [pow_one]; omega)
    rw [hQ]
    exact aux_sym_32 (a := 2) (sq (q₁ + 2) ▸ Nat.mul_le_mul ((Nat.ordProj_le _ q0.ne').trans (by omega))
      ((Nat.ordProj_le _ q0.ne').trans (by omega))) 3
  · have ub : ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ), v.ν (σ s.u) ≤ (v.ν q₁)⁻¹ := fun v σ => aux_le_lem_6131 v pl q0 σ (by
      obtain ⟨k, rfl⟩ := qq
      rw [Nat.cast_mul, mul_right_comm]; exact aux_sym_10939.mul (isIntegral_natCast k))
    have aux_sym_9191 : ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ) (A : aux_sym_5046 D.n ℂ), AuxNs5577 q A → aux_sym_8736 v ((v.ν q₁)⁻¹ ^ (c + 1)) ((A - 1).map σ) := fun v σ A h => by
      rw [aux_eq_lem_13814, sub_eq_add_neg]
      exact of_matrix_lem_337 ((of_matrix_complex_lem_83 v pl q0 σ (aux_lem_16816 h qq)).add (of_matrix_lem_243 (of_matrix_lem_337 aux_lem_25994 (aux_sym_95 v pl q0))))
        (le_self_pow₀ (aux_sym_95 v pl q0) (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · refine ⟨h_step_32135.1, aux_sym_9054 _ _ h_step_46040 fun v σ => ?_, h_step_32135.2⟩
      have p := pow_nonneg (inv_nonneg.2 (v.ν.nonneg q₁)) c
      have aux_sym_6996 : v.ν (σ s.u)⁻¹ ≤ (v.ν q₁)⁻¹ := by rw [← map_inv₀ σ, ← eq_inv_of_mul_eq_one_right aux_sym_8753]; exact ub v (starRingAut.trans σ)
      rw [e1, h_step_44587, pow_succ]
      exact ⟨n1 v σ _ p fun k => aux_le_lem_10496 v (aux_sym_95 v pl q0) (ub v σ) aux_sym_6996, (hh _ (inv_ne_zero u0)).2.2.2.2 v σ _ p fun k =>
        aux_le_lem_10496 v (aux_sym_95 v pl q0) (map_inv₀ σ s.u ▸ aux_sym_6996) (by rw [map_inv₀ σ, inv_inv]; exact ub v σ)⟩
    · exact ⟨h_step_31521.1, aux_sym_9054 _ _ aux_sym_6707 fun v σ => ⟨aux_sym_9191 v σ _ aux_sym_9490, aux_sym_9191 v σ _ aux_sym_4648⟩, h_step_31521.2⟩
  · rintro _ (rfl | rfl)
    exacts [aux_sym_9628 _ _ g1 h_step_46040 (e1 ▸ f1 _ τ.aux_sym_5862.mem.2.1), aux_sym_9628 _ _ aux_sym_3055 aux_sym_6707 (aux_sym_2416 _ τ.aux_sym_5862.mem.2.1).1]
  have tb : ∀ r R, 0 ≤ r → (∀ (σ : ℂ ≃+* ℂ) (k : ℤ), |k| ≤ (2 : ℕ) → (τ.v l).ν (σ (π / star π) ^ k - 1) ≤ r) →
      ((τ.v l).ν q₁)⁻¹ * (r * ((τ.v l).ν q₁)⁻¹ * ((τ.v l).ν q₁)⁻¹) ≤ R ∧ 1 ≤ R → aux_sym_5701 (aux_sym_10744 l) R (aux_sym_8265 l t) := fun r R aux_sym_6612 h k =>
    aux_lem_19769 b pl aux_sym_10534 (τ.v l) (mul_nonneg aux_sym_6612 (inv_nonneg.2 ((τ.v l).ν.nonneg _))) (fun σ => e2 ▸ h_step_21217 ▸ aux_sym_8270 l σ _ r h_step_3633 aux_sym_6612 (h σ)) k.1 k.2
  refine ⟨fun h => ?_, fun h => by
    simpa only [one_pow, mul_one] using tb _ _ (sq_nonneg _) (fun σ => h_step_8617 l σ 1 le_rfl (h_step_43473 l σ fun k => h k.1)
      (h_step_43473 l (starRingAut.trans σ) fun k => h k.1)) (fin l 1 le_rfl), fun aux_sym_2765 => ⟨pow_mul' (l.1 : ℝ) 2 _ ▸ tb _ _ (sq_nonneg _)
        (fun σ => h_step_8617 l σ _ (lp l _) (h_step_3809 l σ).2 (h_step_3809 l (starRingAut.trans σ)).2) (fin l _ (lp l _)), fun β t₀ d aux_sym_3262 => ?_⟩⟩
  · have aux_sym_3389 := (τ.v l).ν.pos (Nat.cast_ne_zero.2 q0.ne')
    have aux_sym_8407 : (τ.v l).ν q₁ ^ 3 < 1 := pow_lt_one₀ aux_sym_3389.le (by
      rw [aux_eq_lem_4748, aux_sym_2804 l q0]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (aux_decl_269 l) (l.2.factorization_pos_of_dvd q0.ne' (h.trans (aux_sym_9366.trans qq))).ne')) three_ne_zero
    have aux_sym_6691 : ∀ σ : ℂ ≃+* ℂ, (τ.v l).ν (σ π - 1) ≤ (τ.v l).ν q₁ ^ 3 := fun σ => by
      have := (pl 2).2.1 (τ.v l).toVal _ (map_isIntegral_int σ h_step_31248)
      rw [map_div₀, map_div₀, map_natCast, map_sub, map_one, div_le_one ((τ.v l).ν.pos (Nat.cast_ne_zero.2 aux_sym_9284.ne'))] at this
      refine this.trans ?_
      rw [aux_eq_lem_4748, aux_eq_lem_4748, aux_sym_2804 l q0, aux_sym_2804 l aux_sym_9284, inv_pow, ← pow_mul]
      refine inv_anti₀ (one_pos.trans_le (lp l _)) (pow_le_pow_right₀ (aux_decl_269 l).le ((l.2.pow_dvd_iff_le_factorization aux_sym_9284.ne').1 ?_))
      rw [hQ, pow_mul]
      refine pow_dvd_pow_of_dvd ?_ 3
      rcases (Nat.Prime.dvd_mul l.2).1 h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq l.2 pp).1 h]; exact dvd_mul_right _ _
      · rw [(Nat.prime_dvd_prime_iff_eq l.2 h_step_16599).1 h]; exact dvd_mul_left _ _
    have aux_sym_5404 : ∀ σ σ' : ℂ ≃+* ℂ, (τ.v l).ν (σ π / σ' π - 1) ≤ (τ.v l).ν q₁ ^ 3 := fun σ σ' => by
      have k := (τ.v l).aux_sym_2268 (σ' π) (-(σ' π - 1))
      rw [(τ.v l).ν.map_neg, neg_sub, add_sub_cancel, map_one] at k
      replace k := (le_max_iff.1 k).resolve_right ((aux_sym_6691 σ').trans_lt aux_sym_8407).not_ge
      rw [div_sub_one ((map_ne_zero σ').2 h_step_47251), map_div₀, show σ π - σ' π = σ π - 1 + -(σ' π - 1) by ring]
      exact (div_le_self ((τ.v l).ν.nonneg _) k).trans (((τ.v l).aux_sym_2268 _ _).trans
        (max_le (aux_sym_6691 σ) (((τ.v l).ν.map_neg _).trans_le (aux_sym_6691 σ'))))
    exact tb _ _ (by positivity) (fun σ k _ => aux_le_lem_10701 _ aux_sym_8407.le (by rw [map_div₀]; exact aux_sym_5404 σ (starRingAut.trans σ)) (by
      rw [map_div₀, inv_div]; exact aux_sym_5404 (starRingAut.trans σ) σ) k) ⟨by field_simp; rfl, le_rfl⟩
  have key : ∀ σ : ℂ ≃+* ℂ, ∃ (ρ : ℂ ≃+* ℂ) (ζ : ℂ), ζ ≠ 0 ∧ b.J'.map σ * (aux_sym_3824 (τ.v l) (d.t₀⁻¹ * aux_sym_8265 l t)).1 = (aux_sym_5889 ζ).map ρ * b.J'.map σ ∧
      ∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (ρ ζ ^ k - 1) ≤ (((τ.v l).ν m)⁻¹ * 1) ^ 2 := fun σ => by
    have h_step_54038 : ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (aux_sym_3824 (τ.v l) (aux_sym_8265 l t)).1 = k₂.1.map σ * b.J'.map σ := eq_of_ring_hom_complex_lem_61 b aux_sym_10534.2 (τ.v l)
    rw [map_mul, map_inv, Units.val_mul, ← Matrix.mul_assoc]
    by_cases h : ∃ ρ, (τ.v l).AuxNs399 ρ ∧ aux_sym_9214 i.F σ ρ
    · obtain ⟨ρ, aux_sym_7769, aux_sym_4870⟩ := h
      have aux_sym_7933 : (l.1 : ℂ) ^ τ.a l ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 l.2.ne_zero)
      obtain ⟨cl, -, ⟨k₃, -, aux_sym_7858, h_step_25258⟩, -⟩ := hx _ aux_sym_7933
      have aux_sym_8380 : b.J' * (aux_sym_3824 (τ.v l) d.t₀).1 = k₃.1 * b.J' := aux_sym_4537 fun j => by
        have := aux_lem_27012 d.ty.1.aux_sym_1289.2.1
          (f := (b.J' * d.t₀.1.map (τ.v l).κ).mulVecLin.toAddMonoidHom.comp ((τ.v l).κ.toAddMonoidHom.compLeft _))
          (g := (k₃.1 * b.J').mulVecLin.toAddMonoidHom.comp ((τ.v l).κ.toAddMonoidHom.compLeft _)) (fun i _ y m => by
            change _ *ᵥ ((τ.v l).κ ∘ y) = _ *ᵥ ((τ.v l).κ ∘ y)
            rw [← mulVec_mulVec, ← mulVec_mulVec, aux_sym_7858, cl i _ (aux_iff_lem_1556.2 (by
              rw [← aux_sym_3262.on.2.2.2, mulVec_mulVec, ← complex_eq_lem_313 b h_step_52731, ← mulVec_mulVec, aux_eq_lem_10227, aux_eq_lem_2050, aux_iff_lem_1556.1 m, ← mulVec_smul]
              exact congrArg _ (funext fun _ => by simp))), aux_eq_lem_2050, d.tt.2.2 i y m, ← mulVec_smul]
            exact congrArg _ (funext fun _ => by simp [_root_.zpow_mul])) (Pi.single j 1)
        rwa [show (Pi.single j 1 : _ → ℂ) = (τ.v l).κ ∘ Pi.single j 1 from funext fun k => by
          simp [Pi.single_apply, apply_ite (τ.v l).κ]]
      have z0 := mul_ne_zero (inv_ne_zero aux_sym_7933) h_step_3633
      have o := h_step_43473 l starRingAut fun ⟨_, ρ, aux_sym_7769, aux_sym_4870⟩ => by
        obtain ⟨a, ha, a0⟩ := s.aux_sym_638.1.pt.2.2.2.1
        exact a0 (Complex.conj_eq_iff_im.1 ((aux_sym_4870 a ((le_sup_left : s.L ≤ _) ha)).trans (sp l aux_sym_2765 ρ aux_sym_7769 (fun z hz =>
          (aux_sym_4870 z ((le_sup_right : i.F ≤ _) hz)).symm.trans (s.fl.1.2 z hz ρ).2) a ha)))
      have o' := h_step_22973 l (.refl ℂ) _ (Or.inl ⟨rfl, aux_sym_2765, .refl ℂ, fun _ => rfl, fun _ _ => rfl⟩)
      have e : (τ.v l).ν (((l.1 : ℂ) ^ τ.a l)⁻¹ * (π / star π)) = (τ.v l).ν π * l.1 ^ τ.a l / (τ.v l).ν (star π) := by
        rw [map_mul, map_inv₀, map_pow, map_div₀, aux_eq_lem_4748, Padic.norm_p, inv_pow, inv_inv]; ring
      refine ⟨ρ, _, z0, ?_, fun k => aux_le_lem_10496 _ (by simpa using aux_sym_95 _ pl m0) (by
        rw [(τ.v l).iso ρ aux_sym_7769, e]; exact aux_sym_4212 (mp l) one_pos o'.2 o) (by
        rw [map_inv₀, (τ.v l).iso ρ aux_sym_7769, e, inv_div]; exact aux_sym_4212 (mp l) one_pos (h_step_3809 l starRingAut).1 (o'.1.trans_eq (mul_one _).symm))⟩
      rw [show b.J'.map σ = b.J'.map ρ from ext fun x y => aux_sym_4870 _ (b.rat.2.1 x y), show (aux_sym_3824 (τ.v l) d.t₀)⁻¹.1 =
        (aux_sym_3824 (τ.v l) d.t₀)⁻¹.1.map ρ from ext fun _ _ => (aux_sym_7769 _).symm, ← Matrix.map_mul, aux_sym_2220 aux_sym_8380, Matrix.map_mul, Matrix.mul_assoc, h_step_54038,
        ← Matrix.mul_assoc, ← Matrix.map_mul, e2, h_step_25258, aux_sym_2649 τ.aux_sym_5862.ty.aux_sym_1289.2.1 (aux_lem_15502 (hx _ (inv_ne_zero aux_sym_7933)).1 aux_sym_822) (hx _ z0).1]
    · have k : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := by
        rw [aux_eq_lem_12426 d.ty.1.aux_sym_1289.2.1 d.tt.2.2 (by rw [sub_mul, mul_sub, d.cut.1, one_mul, mul_one])]
        refine aux_sym_4537 fun j => ?_
        rw [← mulVec_mulVec, d.tt.2.2 0 _ (aux_iff_lem_1556.2 (by
          rw [mulVec_mulVec, mul_sub, ← d.cut.1, ← aux_lem_11524 d.cut.1, d.cut.2.2.2.1, mul_one, sub_self, zero_mulVec, Int.cast_zero,
            zero_smul])), mul_zero, zpow_zero, one_smul]
      have aux_sym_8380 : b.J'.map σ * (aux_sym_3824 (τ.v l) d.t₀).1 = (1 : GL _ ℂ).1 * b.J'.map σ := by
        have := congrArg (b.J'.map σ * (τ.v l).κ.mapMatrix ·) k
        simp only [map_mul, map_sub, map_one, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, RingHom.mapMatrix_apply,
          (aux_sym_3262.off σ h).1, sub_zero] at this
        exact this.trans (Matrix.one_mul _).symm
      exact ⟨σ, _, h_step_3633, by rw [aux_sym_2220 aux_sym_8380, inv_one, Units.val_one, Matrix.one_mul, h_step_54038, e2], h_step_8617 l σ 1 le_rfl
        (h_step_43473 l σ fun ⟨_, ρ, aux_sym_7769, aux_sym_4870⟩ => h ⟨ρ, aux_sym_7769, fun z hz => aux_sym_4870 z ((le_sup_right : i.F ≤ _) hz)⟩)
        (h_step_43473 l (starRingAut.trans σ) fun ⟨_, ρ, aux_sym_7769, aux_sym_4870⟩ => h ⟨ρ, aux_sym_7769, fun z hz =>
          (congrArg σ (s.fl.1.2 z hz ρ).2).symm.trans (aux_sym_4870 z ((le_sup_right : i.F ≤ _) hz))⟩)⟩
  have aux_sym_6612 := mul_nonneg (sq_nonneg (((τ.v l).ν m)⁻¹ * 1)) (inv_nonneg.2 ((τ.v l).ν.nonneg q₁))
  refine aux_lem_804 ⟨aux_sym_158 b pl (τ.v l) aux_sym_6612 fun σ => ?_, aux_sym_158 b pl (τ.v l) aux_sym_6612 fun σ => ?_⟩
    ((max_le (fin l 1 le_rfl).1 (fin l 1 le_rfl).2).trans_eq (by rw [one_pow, mul_one])) <;> obtain ⟨ρ, ζ, z0, e, h⟩ := key σ
  · exact ⟨_, e, aux_eq_lem_13814 _ ρ ▸ (aux_sym_8270 l ρ ζ _ z0 (sq_nonneg _) h).1⟩
  · obtain ⟨-, -, ⟨k₄, -, aux_sym_755, h_step_26975⟩, -⟩ := hx _ z0
    exact ⟨k₄⁻¹.1.map ρ, aux_sym_2220 (Y := GeneralLinearGroup.map ρ.toRingHom k₄) (e.trans (by rw [← aux_sym_755]; rfl)),
      aux_eq_lem_13814 _ ρ ▸ h_step_26975 ▸ (aux_sym_8270 l ρ ζ _ z0 (sq_nonneg _) h).2⟩

end aux_sym_6671.aux_sym_6929.AuxNs6250
