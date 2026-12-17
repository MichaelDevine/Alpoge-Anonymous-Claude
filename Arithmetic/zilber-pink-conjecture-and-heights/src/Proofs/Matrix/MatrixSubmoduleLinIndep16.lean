import Proofs.General.AuxLemmas1568
import Proofs.Matrix.MatrixSubmoduleLinearMapEq67

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs1277
open aux_sym_6671 aux_sym_6671.L Matrix Finset aux_sym_4729.AuxNs924
open aux_sym_6671.Top.U hiding aux_sym_10453
open aux_sym_6671.W (aux_sym_816)
section
open Complex aux_sym_6671.Lie
theorem aux_lem_410 : matrixDef_336 := by
  rintro n m L L' α J J' E r A U P h aux_sym_5952 ne _ rfl
  have b : ∀ x y, aux_sym_1028 L' ℂ (aux_sym_3042 ℂ α *ᵥ x) (aux_sym_3042 ℂ α *ᵥ y) = aux_sym_3042 ℂ α *ᵥ aux_sym_1028 L ℂ x y := fun x y => ((aux_sym_10518.aux_decl_221 ℂ h).aux_sym_1028 x y).symm
  have j : ∀ y, aux_sym_1028 L' ℂ (aux_sym_135 J') (aux_sym_3042 ℂ α *ᵥ y) = aux_sym_3042 ℂ α *ᵥ aux_sym_1028 L ℂ (aux_sym_135 J) y := fun y => by
    have q : aux_sym_3042 ℂ α = (aux_sym_4062 α).map ofRealHom := Matrix.ext fun _ _ => by simp [aux_sym_3042, aux_sym_4062]
    have := congrArg (fun M => M.map ofRealHom) aux_sym_5952
    simp only [Matrix.map_mul, ← q] at this
    rw [aux_sym_1028, aux_sym_1028, mulVec_mulVec, mulVec_mulVec, complex_eq_lem_106, complex_eq_lem_106]
    exact congrArg (· *ᵥ y) this.symm
  have i : ∀ v : aux_sym_3583 n ℂ, (∀ k, v k ∈ E) → ∀ k, (aux_sym_3042 ℂ α *ᵥ v) k ∈ E := fun v a k =>
    show ∑ l, (α k l : ℂ) * v l ∈ E from sum_mem fun l _ => mul_mem (SubfieldClass.ratCast_mem E _) (a l)
  have c : ∀ W, Lie.Sub L' W → Lie.Sub L (W.comap (aux_sym_3042 ℂ α).mulVecLin) := fun W a x u y v =>
    (congrArg (· ∈ W) (b x y)).mp (a _ u _ v)
  refine ⟨⟨fun i => aux_sym_3042 ℂ α *ᵥ P.e i, fun i => aux_sym_3042 ℂ α *ᵥ P.f i, P.c, P.μ, P.aux_sym_1814, fun k => ⟨ne k, fun l =>
    ⟨i _ (fun l => ((P.mem k).2.1 l).1) l, i _ (fun l => ((P.mem k).2.1 l).2) l⟩, ?_⟩, fun k l => ⟨?_, fun d => ?_⟩,
    fun σ k => ?_, fun σ k l => ?_, ?_, fun W a u σ k l => ?_⟩, rfl, fun F σ => (F σ).imp_right fun a k l => ?_, fun _ => ⟨rfl, rfl⟩⟩
  · rw [aux_sym_212, (P.mem k).2.2, mulVec_smul]
  · rw [b, b, (P.rel k l).1, mulVec_smul]
  · rw [b, (P.rel k l).2 d, mulVec_zero]
  · rw [aux_sym_178, j, P.aux_sym_4448, mulVec_smul]
  · rw [b, b, aux_sym_178, b, P.tor, mulVec_zero]
  · refine (congrArg (IsLeast _) (aux_lem_20155 (R := ℂ))).mpr ⟨⟨?_, fun σ k => ⟨_, P.gen.1.2 σ k, (aux_sym_178 σ _).symm⟩⟩, fun W a =>
      Submodule.map_le_iff_le_comap.2 (P.gen.2 ⟨c W a.1, fun σ k => (congrArg (· ∈ W) (aux_sym_178 σ _)).mp (a.2 σ k)⟩)⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, v, rfl⟩
    exact ⟨_, P.gen.1.1 x u y v, (b x y).symm⟩
  · rw [aux_sym_178, b]
    exact P.aux_sym_407 _ (c W a) u σ k l
  · simp only [aux_sym_178, b, a k l, mulVec_zero, and_self]
end
variable {F G : Sc} {R n m k : ℕ} {σ τ : Type}
theorem aux_sym_332 {β : Matrix (Fin n) (Fin m) ℚ} {β' : Matrix (Fin m) (Fin n) ℚ} (b : β' * β = 1) : β.rank = m ∧ m ≤ n :=
  have := β.rank_le_width.antisymm (((Fintype.card_fin m).ge.trans ((congrArg rank b).trans rank_one).ge).trans (rank_mul_le_right β' β))
  ⟨this, this.ge.trans β.rank_le_height⟩
theorem aux_sym_7737 (D : AuxStruct54) {β : Matrix (Fin D.n) (Fin m) ℚ} {β' : Matrix (Fin m) (Fin D.n) ℚ} (a : β * β' = 1) (b : β' * β = 1)
    (h : ∀ i k j, ∃ z : ℤ, (z : ℚ) = (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k) :
    ∃ (L : MatrixSumStruct m) (p : _), AuxStruct54.AuxNs199 ⟨m, L, aux_sym_4062 β' *ᵥ D.y₀, p⟩ D β ∧ D.AuxNs199 ⟨m, L, _, p⟩ β' ∧ aux_sym_816 β (aux_sym_4062 β' *ᵥ D.y₀) = D.y₀ ∧
      Top.U.aux_sym_10453 L D.L β' β ∧ ∀ i k j, (L.c i k j : ℚ) = (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single j 1) k := by
  choose c hc using h
  let Φ : aux_sym_3583 m ℚ →ₗ[ℚ] aux_sym_5046 m ℚ := ⟨⟨fun x => β' * ad D.L ℚ (β *ᵥ x) * β, fun x y => by
    rw [mulVec_add, aux_sym_5935, Matrix.mul_add, Matrix.add_mul]⟩, fun t x => by
      simp only [mulVec_smul, aux_sym_8511, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]⟩
  let P := (Int.castRingHom ℚ).mapMatrix (m := Fin m)
  have p : ∀ i, P (of (c i)) = Φ (Pi.single i 1) := fun i => Matrix.ext fun k j => (hc i k j).trans (by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl)
  have s : ∀ x : aux_sym_3583 m ℚ, ∑ i, x i • P (of (c i)) = β' * ad D.L ℚ (β *ᵥ x) * β := fun x => by
    simp only [p, ← map_smul, ← map_sum]; exact congrArg Φ (pi_eq_sum_univ' x).symm
  have p' : ∀ i, P (of (c i)) = β' * ad D.L ℚ (β *ᵥ Pi.single i 1) * β := p
  have u : ∀ w, β *ᵥ β' *ᵥ w = w := fun w => by rw [mulVec_mulVec, a, one_mulVec]
  obtain ⟨L, rfl⟩ : ∃ L : MatrixSumStruct m, L.c = c := ⟨⟨fun i => of (c i), fun i j k => Int.cast_injective (α := ℚ) (by
    rw [of_apply, of_apply, Int.cast_neg, hc, hc, aux_eq_lem_10312, mulVec_neg, Pi.neg_apply]), fun i j =>
      Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective (by
        change P _ = P _
        simp only [map_sub, map_mul, map_sum, map_zsmul, of_apply, ← Int.cast_smul_eq_zsmul ℚ, hc]
        rw [s, u, aux_eq_lem_5927, p', p']
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ← Matrix.mul_assoc β β', a, Matrix.one_mul])⟩, rfl⟩
  replace s : ∀ x, ad L ℚ x = β' * ad D.L ℚ (β *ᵥ x) * β := s
  have s1 : Top.U.aux_sym_10453 D.L L β β' := ⟨b, fun x => by simp only [s, Matrix.mul_assoc, ← Matrix.mul_assoc β β', a, Matrix.one_mul, Matrix.mul_one],
    fun x => by rw [s, u, Matrix.mul_assoc _ β, a, Matrix.mul_one]⟩
  have s2 : Top.U.aux_sym_10453 L D.L β' β := ⟨a, fun x => by rw [s, u], s1.aux_sym_2211⟩
  have e : aux_sym_4062 β *ᵥ aux_sym_4062 β' *ᵥ D.y₀ = D.y₀ := (s2.aux_decl_221 ℝ).aux_decl_151 _
  have d := (aux_sym_332 b).2.antisymm (aux_sym_332 a).2
  have q := (s1.aux_decl_221 ℝ).aux_sym_283 D.mem
  exact ⟨L, q, ⟨(aux_sym_332 b).1, d, Top.U.aux_sym_10453.hom (D := ⟨m, L, _, q⟩) s2 e⟩, ⟨(aux_sym_332 a).1, d.symm, Top.U.aux_sym_10453.hom (F := ⟨m, L, _, q⟩) s1 rfl⟩, e, s2, hc⟩
theorem aux_sym_3395 {z : ℤ} {x : ℚ} (e : (z : ℚ) = x) (h : aux_sym_1701 R x) : |z| ≤ R := aux_le_lem_3384 (aux_sym_7484 (Int.castRingHom ℚ) Int.cast_injective (e.symm ▸ h :))
theorem aux_decl_138 (h : n ≤ R) : Fintype.card (Fin n) ≤ R := (Fintype.card_fin n).trans_le h
variable (l : aux_sym_556 F) (b : aux_sym_6058 R) (c : n ≤ R)
include l b c
theorem co {J : aux_sym_3583 n ℚ →ₗ[ℚ] τ → ℂ} (i : Function.Injective J) (h : ∀ a, aux_sym_8288 R (J (Pi.single a 1))) {x} (s : aux_sym_8288 R (J x)) : aux_sym_8288 (F R) x := by
  have e : ∀ x : aux_sym_3583 n ℚ, (of fun t a => J (Pi.single a 1) t) *ᵥ (fun a => (x a : ℂ)) = J x := fun x => funext fun t => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [mulVec, dotProduct, of_apply, map_smul, Finset.sum_apply, Pi.smul_apply, Rat.smul_def, mul_comm]
  obtain ⟨y, p, q⟩ := (l R _ τ _ _ ⊤ b (aux_decl_138 c) (fun t a => h a t) s).2 x (e x)
  exact i ((e y).symm.trans p) ▸ q
theorem aux_sym_1952 {M : Matrix τ (Fin n) ℂ} (i : Function.Injective M.mulVec) (h : aux_sym_10453 R M) {x} (s : aux_sym_8288 R (M *ᵥ x)) : aux_sym_8288 (F R) x :=
  let ⟨_, p, q, _⟩ := ((l R _ τ M _ ⊤ b (aux_decl_138 c) h s).1 fun _ => ⟨trivial, fun _ => trivial⟩).2 x rfl
  i p ▸ q
omit b c
theorem aux_sym_483 {L : MatrixSumStruct n} (s : aux_sym_9112 R L) {J} (p : J ∈ aux_sym_8060 L) {w} (h : aux_sym_10453 R (ad L ℂ w)) : aux_sym_8288 (F R) w := by
  have e : ∀ w (t : Fin n × Fin n), ((of fun (t : Fin n × Fin n) i => (L.c i t.1 t.2 : ℂ)) *ᵥ w) t = ad L ℂ w t.1 t.2 := fun w t => by
    simp [mulVec, dotProduct, ad, Matrix.sum_apply, mul_comm]
  exact aux_sym_1952 l s.1 s.2.1 (fun x y q => aux_injective_lem_139 p (Matrix.ext fun i j => (e x (i, j)).symm.trans ((congrFun q _).trans (e y (i, j)))))
    (fun t i => aux_lem_17504 (s.2.2 _ _ _) (aux_sym_6691 s.1)) fun t => (e w t).symm ▸ h _ _
theorem rel (h : aux_sym_10637 F G) (bs : auxDef_3558 F) : auxDef_3761 G := by
  intro D R k N j v b hk hN aux_sym_9412 aux_sym_1028 sp aux_sym_10448 Λ
  have g := h.1
  let J : aux_sym_3583 D.n ℚ →ₗ[ℚ] Fin k × Fin k → ℂ := LinearMap.pi fun p => entryLinearMap ℚ ℂ p.1 p.2 ∘ₗ j
  have h_step_56065 : Function.Injective J := fun x y e => aux_sym_9412 (Matrix.ext fun p q => congrFun e (p, q))
  obtain ⟨m, hm, B, aux_sym_1795⟩ := bs (F R) _ (J '' Set.range v) (aux_sym_8675 g b) ((Fintype.card_prod _ _).trans_le ((aux_sym_351 (aux_decl_138 hk) (aux_decl_138 hk)).trans
    (aux_le_lem_6280 g b (k := 1)))) (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩ p; exact aux_sym_8505 (aux_sym_10448 a _ _) (aux_sym_4613 g R))
  have aux_sym_8615 : Submodule.span ℤ (J '' Set.range v) = Λ.map (J.restrictScalars ℤ) := Submodule.span_image (J.restrictScalars ℤ)
  choose u u1 aux_sym_8753 using fun i => aux_sym_8615.le (B i).2
  have h_step_34343 : ∀ x ∈ Λ, ∃ z : aux_sym_3583 m ℤ, x = ∑ i, (z i : ℚ) • u i := fun x p => ⟨B.repr ⟨J x, aux_sym_8615.ge ⟨x, p, rfl⟩⟩, h_step_56065 (by
    have := congrArg Subtype.val (B.sum_repr ⟨J x, aux_sym_8615.ge ⟨x, p, rfl⟩⟩)
    rw [AddSubmonoidClass.coe_finset_sum] at this
    rw [map_sum]
    exact this.symm.trans (Finset.sum_congr rfl fun i _ => by rw [map_smul, Int.cast_smul_eq_zsmul]; exact congrArg (B.repr _ i • ·) (aux_sym_8753 i).symm))⟩
  have li : LinearIndependent ℚ u := (LinearIndependent.iff_fractionRing ℤ ℚ).1 (.of_comp (J.restrictScalars ℤ)
    ((funext aux_sym_8753 : _ ∘ u = Submodule.subtype _ ∘ B) ▸ B.linearIndependent.map' _ (Submodule.ker_subtype _)))
  let C := (Module.Basis.mk li (sp.trans (Submodule.span_le.2 fun x p => (h_step_34343 x (Submodule.subset_span p)).elim fun z e =>
    e ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))).equivFun
  obtain ⟨β, β', a, a', eβ⟩ : ∃ (β : Matrix (Fin D.n) (Fin m) ℚ) (β' : Matrix (Fin m) (Fin D.n) ℚ), β * β' = 1 ∧ β' * β = 1 ∧
      ∀ z, β *ᵥ z = ∑ i, z i • u i :=
    ⟨LinearMap.toMatrix' C.symm.toLinearMap, LinearMap.toMatrix' C.toLinearMap, by rw [← LinearMap.toMatrix'_comp]; simp,
      by rw [← LinearMap.toMatrix'_comp]; simp, fun z => by simp [C, LinearMap.toMatrix'_mulVec]⟩
  have e1 : ∀ i, β *ᵥ Pi.single i 1 = u i := fun i => by simp [eβ, Pi.single_apply]
  have key : ∀ (t : ℕ) (β : Matrix (Fin D.n) (Fin m) ℚ) (β' : Matrix (Fin m) (Fin D.n) ℚ), 2 ≤ t → β * β' = 1 → β' * β = 1 →
      (∀ i, aux_sym_10453 (F^[t] R) (j (β *ᵥ Pi.single i 1))) →
      (∀ x, aux_sym_10453 (F (F (F^[t] R))) (j x) → aux_sym_8288 (F^[3 + t] R) (β' *ᵥ x)) ∧
        ∀ i i', aux_sym_8288 (F^[3 + t] R) (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single i' 1) := fun t β β' o a a' s => by
    have c := aux_sym_3013 g b t
    have w := (aux_sym_4613 g (F^[t] R)).trans (aux_sym_4613 g _)
    have kt := aux_decl_138 (hk.trans (up g R 0 t))
    rw [Function.iterate_add_apply]
    refine (and_iff_left_of_imp fun q i i' => q _ fun p p' => ?_).2 fun x q => co (F := F) l (aux_sym_8675 g (aux_sym_8675 g c)) (hm.trans ((up g R 2 t).trans w))
      (J := J ∘ₗ β.mulVecLin) (h_step_56065.comp (Function.LeftInverse.injective (g := β'.mulVec) fun z => by
        rw [mulVecLin_apply, mulVec_mulVec, a', one_mulVec])) (fun i p => aux_sym_8505 (s i _ _) w) fun p => ?_
    · rw [LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, a, one_mulVec]; exact q _ _
    · rw [aux_sym_1028]; exact aux_lem_21782 g (aux_sym_8675 g c) (aux_lem_2140 g c kt (s i) (s i') p p') (aux_lem_2140 g c kt (s i') (s i) p p')
  have s0 : ∀ i, aux_sym_10453 (F^[2] R) (j (β *ᵥ Pi.single i 1)) := fun i p q => by
    rw [e1]; exact (congrArg (aux_sym_1701 _) (congrFun (aux_sym_8753 i) (p, q))).mpr (aux_sym_1795 i (p, q))
  obtain ⟨d, d0, d1, d2, d3⟩ : ∃ d : ℕ, d ≠ 0 ∧ d ≤ F^[6] R ∧ (∀ i k i', ∃ z : ℤ, (z : ℚ) = d *
      (β' *ᵥ ad D.L ℚ (β *ᵥ Pi.single i 1) *ᵥ β *ᵥ Pi.single i' 1) k) ∧ ((∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ) → d = 1) := by
    by_cases q : ∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ
    · refine ⟨1, one_ne_zero, aux_sym_6691 (aux_sym_3013 g b 6), fun i k i' => ?_, fun _ => rfl⟩
      obtain ⟨z, e⟩ := h_step_34343 _ (q _ (u1 i) _ (u1 i'))
      exact ⟨z k, by rw [e1, e1, e, ← eβ, mulVec_mulVec, a', one_mulVec, Nat.cast_one, one_mul]⟩
    · refine ⟨_, (F^[5] R).factorial_ne_zero, (aux_lem_14268 _).trans (aux_le_lem_6280 (F := F) g (aux_sym_3013 g b 5) (k := 1)), fun i k i' => ?_, fun p => absurd p q⟩
      have := (key 2 β β' le_rfl a a' s0).2 i i' k
      generalize (β' *ᵥ _) k = x at this
      obtain ⟨t, e⟩ := Nat.dvd_factorial x.den_pos ((K.AuxNs366.aux_sym_1298 _ _ (aux_sym_2284 (Rat.castHom ℂ) this)).2.2.2.2.2.2 x rfl).1
      exact ⟨t * x.num, by rw [e]; push_cast; rw [← x.den_mul_eq_num]; ring⟩
  have aux_sym_5663 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0
  have a1 : (d : ℚ) • β * ((d : ℚ)⁻¹ • β') = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ aux_sym_5663, a]
  have a2 : (d : ℚ)⁻¹ • β' * ((d : ℚ) • β) = 1 := by rw [Matrix.smul_mul, Matrix.mul_smul, inv_smul_smul₀ aux_sym_5663, a']
  have s1 : ∀ i, aux_sym_10453 (F^[7] R) (j (((d : ℚ) • β) *ᵥ Pi.single i 1)) := fun i p q => by
    rw [smul_mulVec, map_smul, Matrix.smul_apply, Rat.smul_def, Rat.cast_natCast, ← Int.cast_natCast]
    exact aux_lem_2683 (F := F) g (aux_sym_3013 g b 6) (aux_lem_17504 ((Nat.abs_cast d).trans_le (Int.ofNat_le.2 d1)) (aux_sym_6691 (aux_sym_3013 g b 6))) (aux_sym_8505 (s0 i p q) (up g R 2 6))
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := key 7 _ _ (by omega) a1 a2 s1
  obtain ⟨L, p, aux_sym_7635, aux_sym_4725, y, -, hc⟩ := aux_sym_7737 D a1 a2 fun i k i' => by
    simpa only [smul_mulVec, aux_sym_8511, mulVec_smul, inv_smul_smul₀ aux_sym_5663, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ aux_sym_5663,
      mul_inv_cancel_left₀ aux_sym_5663] using d2 i k i'
  refine ⟨_, _, _, aux_sym_7635, aux_sym_4725, a1, y, aux_sym_9112.mono (h.aux_sym_333 R 10) ⟨aux_sym_3013 g b _, hm.trans (up g R 2 10), fun i k i' => aux_sym_3395 (hc i k i') (aux_sym_5555 i i' k)⟩,
    fun x q => (aux_sym_5336 x (q.mono (up g R 0 9))).mono (h.aux_sym_333 R 10), fun i => (s1 i).mono (h.aux_sym_333 R 7), fun q x => ?_⟩
  simp only [d3 q, Nat.cast_one, one_smul, eβ]
  exact ⟨h_step_34343 x, fun ⟨z, e⟩ => e ▸ sum_mem fun i _ => (Int.cast_smul_eq_zsmul ℚ (z i) (u i)).symm ▸ Λ.smul_mem _ (u1 i)⟩
end aux_sym_4729.aux_sym_5021.AuxNs1277
