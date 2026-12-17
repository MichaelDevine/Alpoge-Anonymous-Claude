import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule20
import Proofs.Polynomial.PolyMatrixTraceEq3
import Proofs.Matrix.MatrixSubmoduleLinearMapIff16
import Proofs.Matrix.MatrixLinearMapRingHomIff3
import Proofs.IntermediateField.IntermediateFieldFinrankRingHom6

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.R
open Matrix Module NumberField aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.E aux_sym_9078.aux_sym_3096
open aux_sym_7836 (AuxNs5604 AuxNs34 AuxNs57)
open scoped IntermediateField

abbrev aux_sym_2949 (k : AuxStruct297) : Subgroup (ℂ ≃+* ℂ) := fixingSubgroup (ℂ ≃+* ℂ) (k : Set ℂ)
theorem aux_iff_lem_440 {k : AuxStruct297} {σ : ℂ ≃+* ℂ} : σ ∈ aux_sym_2949 k ↔ ∀ a ∈ k, σ a = a := mem_fixingSubgroup_iff _
open Polynomial in
theorem aux_lem_14916 (f1 : aux_sym_2859.aux_sym_5369) {k k₂ : AuxStruct297} [FiniteDimensional ℚ k] [FiniteDimensional ℚ k₂] {H : Subgroup (aux_sym_2949 k)} (i : H.index ≠ 0)
    (h : ∀ g : aux_sym_2949 k, g.1 ∈ aux_sym_2949 k₂ → g ∈ H) : ∃ k' : AuxStruct297, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
      finrank ℚ k' ≤ finrank ℚ k * H.index ∧ ∀ g : aux_sym_2949 k, g.1 ∈ aux_sym_2949 k' → g ∈ H := by
  classical
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k₂
  have h1 : ∀ g : aux_sym_2949 k, g.1 θ = θ → g ∈ H := fun g e => h g (aux_iff_lem_440.2 fun a u => DFunLike.congr_fun
    ((Field.primitive_element_iff_algHom_eq_of_eval' ℚ ℂ (fun _ => IsAlgClosed.splits _) θ).1 hθ
      (a₁ := g.1.toRingHom.toRatAlgHom.comp k₂.val) (a₂ := k₂.val) e) ⟨a, u⟩)
  obtain ⟨O, hO⟩ : ∃ O : Finset ℂ, ∀ z, z ∈ O ↔ ∃ g ∈ H, g.1 θ = z := Set.Finite.exists_finset
    ((Set.finite_range fun φ : k₂ →ₐ[ℚ] ℂ => φ θ).subset fun _ ⟨g, _, e⟩ => ⟨g.1.toRingHom.toRatAlgHom.comp k₂.val, e⟩)
  have h2 : ∀ σ : ℂ ≃+* ℂ, (∏ z ∈ O, (X - C z)).map σ.toRingHom = ∏ z ∈ O, (X - C (σ z)) := fun σ => by simp [Polynomial.map_prod]
  have h3 : ∀ g ∈ H, ∀ j, g.1 ((∏ z ∈ O, (X - C z)).coeff j) = (∏ z ∈ O, (X - C z)).coeff j := fun g u j =>
    (coeff_map g.1.toRingHom j).symm.trans (congrArg (coeff · j) ((h2 g.1).trans (Finset.prod_nbij' g.1 g⁻¹.1
      (fun z v => ((hO z).1 v).elim fun g' w => (hO _).2 ⟨g * g', H.mul_mem u w.1, congrArg g.1 w.2⟩)
      (fun z v => ((hO z).1 v).elim fun g' w => (hO _).2 ⟨g⁻¹ * g', H.mul_mem (H.inv_mem u) w.1, congrArg g⁻¹.1 w.2⟩)
      (fun z _ => g.1.symm_apply_apply z) (fun z _ => g.1.apply_symm_apply z) fun _ _ => rfl)))
  haveI := H.fintypeOfIndexNeZero i
  obtain ⟨k', a1, a2, a3, aux_sym_6438⟩ := f1 k (∏ z ∈ O, (X - C z)).support (fun j => (∏ z ∈ O, (X - C z)).coeff j)
    (Finset.univ.image fun (q : aux_sym_2949 k ⧸ H) j => q.out.1 ((∏ z ∈ O, (X - C z)).coeff j)) fun σ u => by
      obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul H ⟨σ, aux_iff_lem_440.2 u⟩
      exact Finset.mem_image.2 ⟨_, Finset.mem_univ _, funext fun j => by rw [e]; exact congrArg σ (h3 g.1 g.2 j)⟩
  refine ⟨k', a1, a2, a3.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans_eq Nat.card_eq_fintype_card.symm)), fun g u => ?_⟩
  have h4 : (∏ z ∈ O, (X - C z)).map g.1.toRingHom = ∏ z ∈ O, (X - C z) := Polynomial.ext fun j => (coeff_map _ j).trans
    (aux_iff_lem_440.1 u _ ((em _).elim (fun v => aux_sym_6438 ⟨j, v⟩) fun v => notMem_support_iff.1 v ▸ zero_mem k'))
  have h5 := congrArg (eval (g.1 θ)) ((h2 g.1).symm.trans h4)
  rw [eval_prod, eval_prod, Finset.prod_eq_zero ((hO θ).2 ⟨1, H.one_mem, rfl⟩) (by simp), eq_comm, Finset.prod_eq_zero_iff] at h5
  obtain ⟨_, v, e⟩ := h5
  obtain ⟨g', w, rfl⟩ := (hO _).1 v
  rw [eval_sub, eval_X, eval_C, sub_eq_zero] at e
  exact (H.mul_mem_cancel_left (H.inv_mem w)).1 (h1 _ ((congrArg g'⁻¹.1 e).trans (g'.1.symm_apply_apply _)))

variable {D : AuxStruct54} {C : D.AuxNs171} {y : aux_sym_3583 D.n ℝ} {k : AuxStruct297}
theorem aux_decl_202 (c2 : F.aux_sym_2246) (h : y ∈ D.X) {β : aux_sym_5527 D.n} (b : β ∈ D.aux_sym_5807 3) (e : aux_sym_47 β y = y) : β = 1 := by
  have w : D.aux_sym_179 ⊥ y = {y} := Set.eq_singleton_iff_unique_mem.2 ⟨aux_sym_122.aux_mem_lem_1481 h, fun x u => sub_eq_zero.1
    ((aux_lem_31391 (W := ⊥)).2 (fun a v => (Submodule.mem_bot ℚ).1 v ▸ funext fun _ => Rat.cast_zero) u.2)⟩
  have := (c2 D ⊥ y β b ⟨aux_sym_122.aux_lem_18342 h, fun _ _ _ => bot_le⟩ (by rw [w, Set.image_singleton, e])).2
  exact Units.ext (ext_iff_mulVec.2 fun a => aux_injective_lem_79 ((aux_eq_lem_11509 _ a).trans ((this _ (aux_iff_lem_1823.2 fun x u => by
    rw [(Submodule.mem_bot ℚ).1 u, aux_eq_zero_lem_1359, zero_mulVec])).trans (congrArg aux_sym_7755 (one_mulVec a).symm))))
theorem aux_sym_8472 (m0 : aux_sym_67) {σ y' u u'} (a : C.AuxNs1714 σ y y u) (b : C.AuxNs1714 σ y y' u') :
    ∃ β ∈ D.aux_sym_5807 3, y' = aux_sym_47 β y ∧ ∀ N, 0 < N → aux_sym_2711 N (u' N) (β.1 * u N) := by
  simpa using (m0 D (auxDef_13783 C) σ y y u a).2.1 1 (one_mem _) y' u' ((aux_sym_122.aux_sym_324 y).symm ▸ b)
theorem aux_lem_361 (c2 : F.aux_sym_2246) (m0 : aux_sym_67) {σ u u'} (a : C.AuxNs1714 σ y y u) (b : C.AuxNs1714 σ y y u') (N : ℕ) (p : 0 < N) : aux_sym_2711 N (u' N) (u N) := by
  obtain ⟨β, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_8472 m0 a b
  simpa [aux_decl_202 c2 (C.wf _ _ _ _ a).1 aux_sym_8407 aux_sym_6691.symm] using aux_sym_5404 N p
theorem aux_sym_10111 {M M' : ℕ} (d : M ∣ M') : D.aux_sym_5807 M' ≤ D.aux_sym_5807 M := Subgroup.closure_mono fun _ h => ⟨h.1, aux_sym_9260 d h.2⟩
theorem aux_sym_10587 (lv : F.aux_sym_3085) (c2 : F.aux_sym_2246) (m0 : aux_sym_67) (aux_sym_8421 : aux_sym_3388) (h : C.AuxStruct101 k y) {M : ℕ} (p : 0 < M) (d : 3 ∣ M) : ∃ k₂ : AuxStruct297,
    FiniteDimensional ℚ k₂ ∧ ∀ σ ∈ aux_sym_2949 k₂, ∀ u, C.AuxNs1714 σ y y u → aux_sym_2711 M (u M) 1 := by
  obtain ⟨B, z⟩ := C.base M p d
  haveI := h.2.1
  haveI := IntermediateField.adjoin.finiteDimensional z.isIntegral
  have a1 : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ u, C.AuxNs1714 σ y y u → ∃ β ∈ D.aux_sym_5807 3, aux_sym_47 β y ∈ D.X ∧ aux_sym_2711 M (β.1 * u M) 1 ∧
      aux_sym_9078.aux_sym_5591 (fun i => σ (C.θ M y i)) (C.θ M (aux_sym_47 β y)) := fun σ e u m => by
    obtain ⟨y', u', m', c⟩ := (C.ex M σ p d e).1 y h.1
    obtain ⟨β, aux_sym_8407, rfl, aux_sym_5404⟩ := aux_sym_8472 m0 m m'
    exact ⟨β, aux_sym_8407, (C.wf _ _ _ _ m').2.1, aux_lem_30736 (aux_lem_4726 (aux_sym_5404 M p)) c, ((C.ex M σ p d e).2 _ _ _ m' c).2.2⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (B.model.ne y h.1)
  have a2 : ∀ i, IsIntegral ℚ (C.θ M y i / C.θ M y j) := fun i => by
    haveI : Countable (aux_sym_5527 D.n) := (Units.val_injective (α := aux_sym_5046 D.n ℤ)).countable (β := Fin D.n → Fin D.n → ℤ)
    refine isIntegral_trans (A := ↥(k ⊔ ℚ⟮C.ζ M⟯)) _ (IsAlgebraic.isIntegral ((aux_sym_9078.F.aux_lem_26161 aux_sym_9078.F.aux_lem_3728 (k ⊔ ℚ⟮C.ζ M⟯).toSubfield
      N.AuxNs2693.aux_sym_4293).2.1 _ ((Set.countable_range fun β => C.θ M (aux_sym_47 β y) i / C.θ M (aux_sym_47 β y) j).mono ?_)))
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨u, m⟩ := (aux_sym_8421 D C k y h).2.1 σ fun a v => s a (le_sup_left (α := AuxStruct297) v)
    obtain ⟨β, -, -, -, b⟩ := a1 σ (s _ (le_sup_right (α := AuxStruct297) (IntermediateField.mem_adjoin_simple_self ℚ _))) u m
    exact ⟨β, (aux_sym_6501.aux_lem_26092 b i j).trans (map_div₀ σ _ _).symm⟩
  refine ⟨.adjoin ℚ (insert (C.ζ M) (Set.range fun i => C.θ M y i / C.θ M y j)), IntermediateField.finiteDimensional_adjoin
    (Set.forall_mem_insert.2 ⟨z.isIntegral, Set.forall_mem_range.2 a2⟩), fun σ s u m => ?_⟩
  replace s := fun a v => aux_iff_lem_440.1 s a (IntermediateField.subset_adjoin ℚ _ v)
  obtain ⟨β, aux_sym_8407, aux_sym_6691, aux_sym_5404, t, t0, aux_sym_9087⟩ := a1 σ (s _ (.inl rfl)) u m
  obtain ⟨γ, c1, h_step_50428⟩ := (B.sep y h.1 _ aux_sym_6691).1 ⟨t * σ (C.θ M y j) / C.θ M y j, div_ne_zero (mul_ne_zero t0 (σ.map_ne_zero_iff.2 hj)) hj,
    aux_sym_9087.trans (funext fun i => by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_comm, ← s (C.θ M y i / C.θ M y j) (.inr ⟨i, rfl⟩),
        mul_left_comm, ← map_mul, div_mul_cancel₀ _ hj])⟩
  obtain rfl : γ = β := inv_mul_eq_one.1 (aux_decl_202 c2 h.1 (mul_mem (inv_mem (aux_sym_10111 d c1)) aux_sym_8407) (by
    rw [aux_sym_122.aux_sym_10662, h_step_50428, ← aux_sym_122.aux_sym_10662, inv_mul_cancel, aux_sym_122.aux_sym_324]))
  exact aux_lem_30736 (one_mul (u M) ▸ aux_lem_4726 (aux_sym_6724 (((lv D M).1 γ).1 c1).2 aux_sym_6933) :) aux_sym_5404
theorem rep (c2 : F.aux_sym_2246) (m0 : aux_sym_67) (aux_sym_8421 : aux_sym_3388) (aux_sym_3795 : auxDef_306) (h : C.AuxStruct101 k y) :
    ∃ ρ : aux_sym_2949 k → ℕ → aux_sym_5046 D.n ℤ, (∀ g, C.AuxNs1714 g.1 y y (ρ g)) ∧ aux_sym_96 D ρ := by
  choose ρ m using fun g : aux_sym_2949 k => (aux_sym_8421 D C k y h).2.1 g.1 (aux_iff_lem_440.1 g.2)
  exact ⟨ρ, m, fun g => have w := C.wf _ _ _ _ (m g); ⟨w.2.2.1, fun N p => ⟨aux_lem_361 c2 m0 (u := fun _ => 1) ((C.one y h.1 _ _).2
    ⟨1, one_mem _, (aux_sym_122.aux_sym_324 y).symm, fun _ _ => aux_sym_6933⟩) (m 1) N p, fun N' d => w.2.2.2.1 N' N p d,
    fun g' => aux_lem_361 c2 m0 (C.mul _ _ _ _ _ _ _ (m g') (m g)) (m (g * g')) N p, fun a => (w.2.2.2.2 N p a).1,
    fun z c => aux_sym_3795 D C _ _ _ _ (m g) z (fun x => ext_iff_mulVec.2 fun b => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, (c x trivial).2 b trivial]) N p⟩⟩⟩
theorem aux_lem_15314 {k' : AuxStruct297} (h : C.AuxStruct101 k y) (l : k ≤ k') (f : FiniteDimensional ℚ k') : C.AuxStruct101 k' y :=
  ⟨h.1, f, l h.2.2.1, fun i j => l (h.2.2.2 i j)⟩
theorem aux_sym_7599 {k' : AuxStruct297} {η η' : ℝ} (h : C.AuxNs211 k y η) (l : k ≤ k') (e : η ≤ η') : C.AuxNs211 k' y η' :=
  ⟨h.1.trans e, h.2.imp fun _ h => ⟨h.1, fun i => ⟨l (h.2 i).1, (h.2 i).2.1, fun σ => ((h.2 i).2.2 σ).trans (Real.exp_le_exp.2 e)⟩⟩⟩
theorem aux_lem_13978 {p E E' M M' : ℕ} {v : AuxNs5604 p} {x : aux_sym_3583 D.n ℝ} (h : AuxNs57 C v E M' x y) (l : E ≤ E') (d : M ∣ M') :
    AuxNs57 C v E' M x y := fun κ m f a b => by
  obtain ⟨α, j, a1, a2, a3, ⟨i, A, aux_sym_6438⟩, aux_sym_6135⟩ := h κ m f ⟨a.1, a.2.1, fun γ u => a.2.2 γ (aux_sym_10111 d u)⟩ b
  obtain ⟨c, rfl⟩ := d
  have : (0 : ℝ) < E := Nat.cast_pos.2 ((pow_pos v.hp.1.pos j).trans_le a2)
  refine ⟨α, j, a1, a2.trans l, a3, ⟨i, (c : ℤ) • A, aux_sym_6438.trans (Matrix.ext fun _ _ => by
    simp only [aux_sym_7836.aux_sym_3395, Matrix.smul_apply, map_apply, smul_eq_mul]; push_cast; ring)⟩, aux_sym_6135.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 v.hp.1.pos) (by gcongr))
      (pow_nonneg (Real.iSup_nonneg fun _ => v.ν.nonneg _) κ))⟩
variable (S : aux_sym_10109)
theorem aux_sym_7325 (f1 : aux_sym_2859.aux_sym_5369) (lv : F.aux_sym_3085) (c2 : F.aux_sym_2246) (m0 : aux_sym_67) (aux_sym_8421 : aux_sym_3388) (aux_sym_3795 : auxDef_306) {M Y : ℕ} {𝒢 : aux_sym_1905 D M} {η : ℝ}
    (h : (S.C D).AuxStruct101 k y) (h' : (S.C D).AuxNs211 k y η) (p : 0 < M) (d : 3 ∣ M) (g : ∀ ρ : aux_sym_2949 k → _, (∀ g, (S.C D).AuxNs1714 g.1 y y (ρ g)) →
      aux_sym_96 D ρ → ∃ G₁ : Subgroup (aux_sym_2949 k), G₁.index ≠ 0 ∧ G₁.index ≤ Y ∧ ∀ g ∈ G₁, (ρ g (M ^ 3)).map (Int.cast : ℤ → ZMod (M ^ 3)) ∈ 𝒢) :
    ∃ k' : AuxStruct297, FiniteDimensional ℚ k' ∧ finrank ℚ k' ≤ finrank ℚ k * Y ∧ ∀ (k'' : AuxStruct297) (X : ℝ), FiniteDimensional ℚ k'' → k' ≤ k'' →
      η ≤ X → finrank ℚ k'' ≤ X → AuxNs5672 S M 𝒢 k'' X y := by
  obtain ⟨ρ, m, r⟩ := rep c2 m0 aux_sym_8421 aux_sym_3795 h
  obtain ⟨G₁, g1, g2, aux_sym_8244⟩ := g ρ m r
  have aux_sym_838 := pow_pos p 3
  obtain ⟨k₂, _, o⟩ := aux_sym_10587 lv c2 m0 aux_sym_8421 h aux_sym_838 (d.trans (dvd_pow_self M three_ne_zero))
  let φ : aux_sym_2949 k →* aux_sym_5046 D.n (ZMod (M ^ 3)) := ⟨⟨fun g => (ρ g (M ^ 3)).map (Int.castRingHom _), (aux_lem_1067.1 ((r 1).2 _ aux_sym_838).1).trans
    (Matrix.map_one _ (map_zero _) (map_one _))⟩, fun g g' => (aux_lem_1067.1 (((r g).2 _ aux_sym_838).2.2.1 g')).trans Matrix.map_mul⟩
  have i := Subgroup.index_dvd_of_le (le_sup_left : G₁ ≤ G₁ ⊔ φ.ker)
  haveI := h.2.1
  obtain ⟨k', a1, a2, a3, aux_sym_6438⟩ := aux_lem_14916 f1 (k₂ := k₂) (ne_zero_of_dvd_ne_zero g1 i) fun g u => Subgroup.mem_sup_right
    ((aux_lem_1067.1 (o _ u _ (m g))).trans (Matrix.map_one _ (map_zero _) (map_one _)))
  refine ⟨k', a1, a3.trans (Nat.mul_le_mul_left _ ((Nat.le_of_dvd g1.bot_lt i).trans g2)), fun k'' X f l e e' =>
    ⟨aux_lem_15314 h (a2.trans l) f, aux_sym_7599 h' (a2.trans l) e, e', fun u ⟨σ, s, w⟩ => ?_⟩⟩
  obtain ⟨a, u1, b, aux_sym_8753, aux_sym_10939⟩ := Subgroup.mem_sup_of_normal_right.1 (aux_sym_6438 ⟨σ, aux_iff_lem_440.2 fun a v => s a (l (a2 v))⟩
    (aux_iff_lem_440.2 fun a v => s a (l v)))
  have := congrArg φ aux_sym_10939
  rw [map_mul, aux_sym_8753, mul_one] at this
  exact Set.mem_of_eq_of_mem ((aux_lem_1067.1 (aux_lem_361 c2 m0 (m ⟨σ, _⟩) w _ aux_sym_838)).trans this.symm) (aux_sym_8244 a u1)
variable {S} {U 𝔱 : aux_sym_5898 D.n} {t x δ} {E E' : ℕ}
theorem _root_.aux_sym_6671.aux_sym_2639.AuxNs104.le (h : AuxNs104 D y U t E x 𝔱 δ) (l : E ≤ E') : AuxNs104 D y U t E' x 𝔱 δ :=
  ⟨h.tor, ⟨h.reg.1, h.reg.2.1.imp fun _ u => ⟨u.1.trans l, u.2⟩, h.reg.2.2⟩, h.sub⟩
theorem aux_mem_lem_482 (c : D.aux_sym_5619 𝔱 = 𝔱) {z} (u : z ∈ aux_sym_4713 𝔱) : ∀ a ∈ 𝔱, aux_sym_8701 D z a := fun a v =>
  aux_iff_lem_1689.1 (c.symm ▸ aux_sym_7515 v : aux_sym_8218 a ∈ aux_sym_4713 (D.aux_sym_5619 𝔱)) z u
theorem _root_.aux_sym_6671.aux_sym_2639.AuxNs104.aux_sym_369 (aux_sym_5791 : F.aux_sym_10759) (h : AuxNs104 D y U t E x 𝔱 δ) : ∀ z ∈ D.X, W.aux_sym_816 δ z = z ↔ z = x := by
  have a : ∀ z, W.aux_sym_816 δ z = z ↔ z ∈ aux_sym_4713 𝔱 := fun z => ⟨fun e => aux_lem_33201.2 fun φ => (h.tor.2.2 _).2 ((eq_of_matrix_linear_map_lem_13 φ δ z).symm.trans
    (congrArg _ e)), fun u => (aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 δ).mulVecLin LinearMap.id)).2 (fun b v =>
      (eq_of_matrix_lem_481 δ b).trans (congrArg aux_sym_8218 ((h.tor.2.2 b).1 v))) u⟩
  have b : ∀ z ∈ aux_sym_4713 𝔱, aux_sym_2902.AuxNs2409 D 𝔱 0 z := fun z u => ⟨aux_lem_11929 ▸ zero_mem _, fun c v _ => aux_mem_lem_482 h.tor.2.1 u c v⟩
  exact fun z u => (a z).trans ⟨fun v => aux_sym_463.aux_eq_lem_4048 aux_sym_5791 (aux_lem_4423 h.tor.1) ⟨u, sub_mem v h.tor.1.2.2⟩ (b z v) (b x h.tor.1.2.2),
    fun e => e ▸ h.tor.1.2.2⟩
theorem aux_sym_2000 {q : ℕ} (h : q.Coprime 3) (B : ℕ) : ∃ M₀, 0 < M₀ ∧ 3 ∣ M₀ ∧ M₀.Coprime q ∧ ∀ M ≤ B, 0 < M → M.Coprime q → M ^ 3 ∣ M₀ :=
  ⟨3 * ∏ M ∈ (Finset.Icc 1 B).filter (·.Coprime q), M ^ 3, Nat.mul_pos three_pos (Finset.prod_pos fun _ u =>
    pow_pos (Finset.mem_Icc.1 (Finset.mem_filter.1 u).1).1 3), dvd_mul_right _ _, h.symm.mul_left (Nat.Coprime.prod_left fun _ u =>
      (Finset.mem_filter.1 u).2.pow_left 3), fun _ a b c => (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2
        ⟨Finset.mem_Icc.2 ⟨b, a⟩, c⟩)).mul_left 3⟩

theorem aux_lem_20328 (f1 : aux_sym_2859.aux_sym_5369) (lv : F.aux_sym_3085) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (c2 : F.aux_sym_2246) (m0 : aux_sym_67) (aux_sym_8421 : aux_sym_3388) (t1 : auxDef_10135) (aux_sym_8463 : auxDef_10222)
    (aux_sym_3795 : auxDef_306) (S : aux_sym_10109) : auxDef_5666 S := by
  intro iso aux_sym_7065 core aux_sym_2886 D U₀ D' h_step_45381 s1 cr s2
  obtain ⟨n, core⟩ := core D D' cr
  obtain ⟨aux_sym_9789, aux_sym_2886⟩ := aux_sym_2886 D cr n
  obtain ⟨aux_sym_2016, iso⟩ := iso D cr
  obtain ⟨c, core⟩ := core ((2 * aux_sym_2016 + 4) * aux_sym_9789)
  obtain ⟨aux_sym_6792, aux_sym_7065⟩ := aux_sym_7065 (n + 1) D U₀ D' h_step_45381 s1 cr s2
  haveI : NumberField (⊥ : AuxStruct297) := ⟨⟩
  obtain ⟨c₁, aux_sym_8407⟩ : aux_sym_5800 fun W => (3 * (W + (NumberField.discr (⊥ : AuxStruct297)).natAbs)) ^ aux_sym_6792 := by pb
  obtain ⟨c₂, aux_sym_6691⟩ : aux_sym_5800 fun W => (3 * ((W + W ^ c₁ + 2) ^ c + W * W ^ c₁ + W)) ^ aux_sym_6792 := by pb
  obtain ⟨c₃, aux_sym_5404⟩ : aux_sym_5800 fun W => (W + W ^ c₁ + W ^ c₂ + 2) ^ c + W ^ c₁ * W ^ c₂ := by pb
  obtain ⟨c₄, aux_sym_9087⟩ : aux_sym_5800 fun W => W ^ c₃ * (3 * W ^ c₃ + W) ^ c₃ := by pb
  refine ⟨2 * c₄, fun y hy y' hy' k η U U' t B β e e' ψ aux_sym_7635 h1 aux_sym_4725 h2 gp ex aux_sym_9054 aux_sym_8248 aux_sym_3262 => ?_⟩
  specialize aux_sym_7065 y hy y' hy' k η U U' t B β e e' ψ aux_sym_7635 h1 aux_sym_4725 h2 gp ex aux_sym_9054 aux_sym_8248 aux_sym_3262
  have x0 : ∀ W : ℕ, finrank ℚ k + η + B + 2 ≤ W → finrank ℚ k ≤ W ∧ B ≤ W ∧ 2 ≤ W ∧ η ≤ W := fun W w => by
    have := h1.1
    have : (0 : ℝ) ≤ B := B.cast_nonneg
    have : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
    exact ⟨Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith), Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith),
      Nat.cast_le.1 (show ((2 : ℕ) : ℝ) ≤ _ by push_cast; linarith), by linarith⟩
  have aux_sym_9368 : (2 : ℝ) ≤ finrank ℚ k + η + B + 2 := le_add_of_nonneg_left (by have := h1.1; positivity)
  beta_reduce at aux_sym_7065 ⊢
  generalize (finrank ℚ k + η + B + 2 : ℝ) = X at aux_sym_7065 x0 aux_sym_9368
  have aux_sym_2926 : ∀ (d : ℤ) (r W W' a : ℕ), X ≤ W → W ≤ W' → d.natAbs ≤ W' → r ≤ W' →
      (a : ℝ) ≤ (X + Real.log |(d : ℝ)| + Real.log r) ^ aux_sym_6792 → a ≤ (3 * W') ^ aux_sym_6792 := fun d r W W' a aux_sym_3055 aux_sym_2416 aux_sym_9490 aux_sym_4648 h => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
    rw [← Nat.cast_le (α := ℝ)] at aux_sym_2416 aux_sym_9490 aux_sym_4648 ⊢
    have := Real.log_le_self (Nat.cast_nonneg d.natAbs)
    have := Real.log_le_self (Nat.cast_nonneg r)
    exact h.trans ((pow_le_pow_left₀ (by positivity) (by push_cast; linarith) aux_sym_6792).trans_eq (Nat.cast_pow _ _).symm)
  have fx : ∀ {z} {V : aux_sym_5898 D.n} {σ u}, (∀ a ∈ V, aux_sym_8701 D z a) → (S.C D).AuxNs1714 σ z z u → auxDef_8316 V u := fun h m N p a v i =>
    t1 D _ _ _ _ m a (h _ v) N i p
  have pair : ∀ W r : ℕ, X ≤ W → r ≤ W → 0 < r → 3 ∣ r → ∃ q N, q.Coprime r ∧ N + q ≤ W ^ c₃ ∧ complexDef_399 ψ q N := fun W r aux_sym_3055 aux_sym_2416 aux_sym_6612 aux_sym_1252 => by
    obtain ⟨aux_sym_9490, aux_sym_4648, h_step_39768, aux_sym_2875⟩ := x0 W aux_sym_3055
    obtain ⟨p, v, E₁, P, p1, p2, aux_sym_838⟩ := aux_sym_7065 ⊥ r (by simp) aux_sym_6612
    replace p2 := (aux_sym_2926 _ r W _ (p + E₁) aux_sym_3055 le_self_add le_add_self (aux_sym_2416.trans le_self_add) (by exact_mod_cast p2)).trans (aux_sym_8407 W h_step_39768)
    obtain ⟨K, _, aux_sym_5336, aux_sym_5555⟩ := core y y' U U' t W β e e' ψ P ⟨⟨gp.aux_sym_3986.1, gp.aux_sym_3986.2.imp fun _ u => ⟨u.1.trans aux_sym_4648, u.2⟩⟩, gp.aux_sym_6069.1,
      fun i => (gp.aux_sym_6069.2.1 i).trans (Int.ofNat_le.2 aux_sym_4648), gp.aux_sym_6069.2.2⟩ ex (aux_sym_9054.imp fun _ u => ⟨u.1.trans aux_sym_4648, u.2⟩) aux_sym_8248
    have c1 := v.hp.1.coprime_iff_not_dvd.2 p1
    obtain ⟨x, 𝔱, δ, aux_sym_1323, aux_sym_1492, aux_sym_4257, -⟩ := aux_sym_838 3 ⟨three_pos, dvd_rfl, (c1.coprime_dvd_right aux_sym_1252).symm⟩
    have aux_sym_3657 := (aux_sym_5555 p E₁ x 𝔱 δ v.hp.1 aux_sym_1323 aux_sym_1492 aux_sym_4257).1.trans (Nat.pow_le_pow_left (show _ ≤ W + W ^ c₁ + 2 by omega) c)
    obtain ⟨p', v', E₂, P', aux_sym_2364, aux_sym_7726, aux_sym_8279⟩ := aux_sym_7065 K (r * p) (aux_sym_5336.trans n.le_succ) (Nat.mul_pos aux_sym_6612 v.hp.1.pos)
    replace aux_sym_7726 := (aux_sym_2926 _ _ W _ (p' + E₂) aux_sym_3055 le_add_self (aux_sym_3657.trans (le_self_add.trans le_self_add)) ((Nat.mul_le_mul aux_sym_2416
      (le_self_add.trans p2)).trans (le_add_self.trans le_self_add)) (by exact_mod_cast aux_sym_7726)).trans (aux_sym_6691 W h_step_39768)
    have aux_sym_10146 := c1.mul_left (v'.hp.1.coprime_iff_not_dvd.2 aux_sym_2364).coprime_mul_right_right
    have ne : p ≠ p' := fun e => aux_sym_2364 (e ▸ dvd_mul_left p r)
    have aux_sym_1545 := isLeast_csInf (s := {N | complexDef_399 ψ (p * p') N}) (exists_of_matrix_complex_lem_9 aux_sym_5655 gp.aux_sym_3986.1.1 ex.1 aux_sym_8248 _)
    generalize sInf {N | complexDef_399 ψ (p * p') N} = N at aux_sym_1545
    obtain ⟨M₀, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := aux_sym_2000 (aux_sym_10146.coprime_dvd_right aux_sym_1252) (N ^ c)
    obtain ⟨x, 𝔱, δ, aux_sym_1323, aux_sym_1492, aux_sym_4257, -, aux_sym_9620, -⟩ := aux_sym_838 M₀ ⟨m1, aux_sym_1112, aux_sym_9946.coprime_mul_right_right⟩
    obtain ⟨x', h_step_6848, δ', -, aux_sym_4065, aux_sym_3922, h_step_35026, -, aux_sym_1366⟩ := aux_sym_8279 M₀ ⟨m1, aux_sym_1112, aux_sym_9946.coprime_mul_left_right⟩
    replace aux_sym_1492 := aux_sym_1492.le (E' := E₁ + E₂) le_self_add
    replace aux_sym_4065 := aux_sym_4065.le (E' := E₁ + E₂) le_add_self
    refine ⟨p * p', N, aux_sym_10146, le_trans (Nat.add_le_add ?_ (Nat.mul_le_mul (le_self_add.trans p2) (le_self_add.trans aux_sym_7726))) (aux_sym_5404 W h_step_39768), aux_sym_1545.1⟩
    obtain h | ⟨D₁, Γ, M, A, 𝒢, Y, d, R, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, aux_sym_421, aux_sym_9160, aux_sym_712⟩ := (aux_sym_5555 p _ x 𝔱 δ v.hp.1 aux_sym_1323 aux_sym_1492
      (aux_sym_4257.imp fun _ u => ⟨u.1.trans le_self_add, u.2⟩)).2 p' x' h_step_6848 δ' N v'.hp.1 ne (aux_sym_10146.coprime_dvd_right aux_sym_1252) aux_sym_4065
        (aux_sym_3922.imp fun _ u => ⟨u.1.trans le_add_self, u.2⟩) h_step_35026 aux_sym_1545
    · exact h.trans (Nat.pow_le_pow_left (by omega) c)
    have aux_sym_2778 : ∀ a i, a ≤ Y ^ i → i ≤ 2 * aux_sym_2016 + 4 → (a : ℝ) ≤ Y ^ (2 * aux_sym_2016 + 4) := fun a i u w => by
      exact_mod_cast u.trans (Nat.pow_le_pow_right (by omega) w)
    have sp : ∀ {x h_step_7904 δ}, AuxNs104 D y U t (E₁ + E₂) x h_step_7904 δ → h_step_7904 = 𝔱 ∨ h_step_7904 = h_step_6848 → ∃ k' : AuxStruct297, FiniteDimensional ℚ k' ∧
        finrank ℚ k' ≤ Y ^ (aux_sym_2016 + 1) ∧ ∀ k'' : AuxStruct297, FiniteDimensional ℚ k'' → k' ≤ k'' → (finrank ℚ k'' : ℝ) ≤ Y ^ (2 * aux_sym_2016 + 4) →
          AuxNs5672 S M 𝒢 k'' (Y ^ (2 * aux_sym_2016 + 4)) x := fun T o => by
      obtain ⟨N', n1, aux_sym_6544⟩ := T.reg.2.1
      obtain ⟨k₁, a1, a2, a3⟩ := iso _ _ N' T.reg.1 aux_sym_6544 T.tor.1.1 (T.aux_sym_369 aux_sym_5791)
      have aux_sym_6438 := Nat.pow_le_pow_left (show N' + 2 ≤ Y by omega) aux_sym_2016
      obtain ⟨k', aux_sym_6135, aux_sym_1912, a7⟩ := aux_sym_7325 S f1 lv c2 m0 aux_sym_8421 aux_sym_3795 a1 a3 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => aux_sym_712 _ ρ (fun _ _ => 0) r
        (o.elim (fun e => .inl fun g => e ▸ fx (aux_mem_lem_482 T.tor.2.1 T.tor.1.2.2) (m g))
          fun e => .inr (.inl fun g => e ▸ fx (aux_mem_lem_482 T.tor.2.1 T.tor.1.2.2) (m g)))
      exact ⟨k', aux_sym_6135, aux_sym_1912.trans (Nat.mul_le_mul_right Y (a2.trans aux_sym_6438)), fun k'' f l =>
        a7 k'' _ f l (by exact_mod_cast aux_sym_2778 _ _ aux_sym_6438 (by omega))⟩
    obtain ⟨k₁, _, a1, a2⟩ := sp aux_sym_1492 (.inl rfl)
    obtain ⟨k₂, _, a3, aux_sym_6438⟩ := sp aux_sym_4065 (.inr rfl)
    obtain ⟨ρ', m', r'⟩ := rep c2 m0 aux_sym_8421 aux_sym_3795 aux_sym_4725
    obtain ⟨k₃, _, aux_sym_6135, aux_sym_1912⟩ := aux_sym_7325 S f1 lv c2 m0 aux_sym_8421 aux_sym_3795 aux_sym_7635 h1 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => aux_sym_712 _ ρ ρ' r (.inr (.inr ⟨r', fun g =>
      ⟨aux_sym_8463 D _ _ _ _ U (m g) gp.aux_sym_3986.1.1, fx (fun a u => gp.aux_sym_6069.1.2 a u.1 ((aux_eq_lem_10312 _ _).trans (neg_eq_zero.2 u.2))) (m g),
        aux_sym_3262 _ _ _ (aux_iff_lem_440.1 g.2) (m g) (m' g)⟩⟩))
    have a7 := aux_sym_2778 _ _ ((IntermediateField.finrank_sup_le (k₁ ⊔ k₂) k₃).trans ((Nat.mul_le_mul ((IntermediateField.finrank_sup_le
      k₁ k₂).trans (Nat.mul_le_mul a1 a3)) (aux_sym_6135.trans (Nat.mul_le_mul_right Y (show _ ≤ Y by omega)))).trans_eq (by ring))) le_rfl
    have aux_sym_10581 := aux_sym_2778 Y 1 (pow_one Y).ge (by omega)
    have aux_sym_6807 := aux_sym_3185 M aux_sym_10718 g1.2.2.1.1 aux_sym_8244
    obtain ⟨f1, f2, aux_sym_2616, aux_sym_9157, aux_sym_3991, aux_sym_2362, ι, Y', aux_sym_6272, aux_sym_1203, aux_sym_8625⟩ := g1
    have := aux_sym_2886 D₁ _ Γ M A 𝒢 (k₁ ⊔ k₂ ⊔ k₃) x y x' p p' v v' _ Y d R ⟨f1, f2, aux_sym_2616, aux_sym_9157.trans aux_sym_10581, aux_sym_3991.trans aux_sym_10581, aux_sym_2362.trans aux_sym_10581, ι, Y', aux_sym_6272,
      aux_sym_1203.trans aux_sym_10581, aux_sym_8625⟩ g2 (a2 _ inferInstance (le_sup_left.trans le_sup_left) a7) (aux_sym_1912 _ _ inferInstance le_sup_right
        (aux_sym_2875.trans (aux_sym_2778 W 1 (by rw [pow_one]; omega) (by omega))) a7) (aux_sym_6438 _ inferInstance (le_sup_right.trans le_sup_left) a7) ne aux_sym_8244
      (by exact_mod_cast aux_sym_2778 (E₁ + E₂ + Y + p + p') 2 (by nlinarith) (by omega)) (aux_lem_13978 aux_sym_9620 le_self_add aux_sym_6807)
      (aux_lem_13978 aux_sym_1366 le_add_self aux_sym_6807) aux_sym_421 aux_sym_9160
    rw [← pow_mul] at this
    exact absurd (by exact_mod_cast this) aux_sym_4651.not_ge
  obtain ⟨W, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ : ∃ W : ℕ, X ≤ W ∧ 3 ≤ W ∧ W ≤ X ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans aux_sym_9368)
    have := Nat.le_ceil X
    exact ⟨⌈X⌉₊ + 1, by push_cast; linarith, Nat.succ_le_succ (Nat.cast_le.1 (aux_sym_9368.trans this :)), by push_cast; nlinarith⟩
  obtain ⟨q, N, aux_sym_1323, aux_sym_1492, aux_sym_4257, j, aux_sym_9620⟩ := pair W 3 aux_sym_3055 aux_sym_2416 three_pos dvd_rfl
  obtain ⟨q', N', aux_sym_4065, aux_sym_3922, h_step_35026, j', aux_sym_1366⟩ := pair (3 * W ^ c₃ + W) (3 * q) (aux_sym_3055.trans (Nat.cast_le.2 le_add_self)) (by omega)
    (Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => by simp [e] at aux_sym_1323)) (dvd_mul_right _ _)
  obtain ⟨a, b, h⟩ := Nat.Coprime.cast (R := ℤ) (aux_sym_4065.coprime_mul_left_right.pow j' j)
  refine ⟨N * N', ⟨Nat.mul_pos aux_sym_4257 h_step_35026, 0, fun i l => ?_⟩, ?_⟩
  · convert ((aux_sym_1366 i l).smul (a * N)).add ((aux_sym_9620 i l).smul (b * N')) using 1
    have := congrArg (Int.cast (R := ℂ)) h
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast at this ⊢
    linear_combination -(N * N' * ψ i l) * this
  · rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ W.cast_nonneg aux_sym_9490 c₄)
    exact_mod_cast (Nat.mul_le_mul (le_self_add.trans aux_sym_1492) (le_self_add.trans aux_sym_3922)).trans (aux_sym_9087 W (by omega))

end aux_sym_6671.aux_sym_2639.R
