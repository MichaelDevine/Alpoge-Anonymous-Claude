import Proofs.Matrix.MatrixSubmoduleSubring
import Proofs.IntermediateField.IntermediateFieldMvpolyPoly171
import Proofs.Matrix.MatrixDetFinrankIff2
import Proofs.Matrix.MatrixSubmoduleLinearMapLe9
import Proofs.Polynomial.PolyMatrixDetNeZero8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4354
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_4504
open aux_sym_7836 (AuxNs4060)

variable {n l : ℕ} {L : MatrixSumStruct n} {D : AuxStruct54} {𝔱 : aux_sym_5898 D.n} {x : aux_sym_3583 D.n ℝ}
theorem aux_lem_260 (h : (aux_sym_9261 L ℚ).det ≠ 0) : aux_sym_7591 L.c := ⟨fun _ _ => aux_eq_lem_10312, fun _ _ => aux_eq_lem_5927, fun K _ _ y e => eq_zero_of_mulVec_eq_zero (M := aux_sym_9261 L K) (by
  rw [show aux_sym_9261 L K = (algebraMap ℚ K).mapMatrix (aux_sym_9261 L ℚ) by ext; simp [aux_sym_9261], ← RingHom.map_det]
  exact (map_ne_zero _).2 h) (funext fun i => by simpa using (trace_eq_lem_82 _ y).trans (e (Pi.single i 1)))⟩
theorem aux_sym_283 (h : x ∈ D.X) : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ h
theorem aux_lem_7415 (h : x ∈ D.X) : aux_sym_7591 D.L.c := aux_lem_260 (det_ne_zero_lem_7 (aux_sym_283 h))
theorem aux_lem_29620 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : aux_sym_5046 n R} (h : aux_sym_10576 L g) : aux_sym_10576 L (g.map φ) := fun y => by
  rw [pi_eq_sum_univ' y]
  simp only [mulVec_sum, mulVec_smul, sum_eq_of_finset_lem_161, aux_sym_8511, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  have := congrArg (Matrix.map · φ) (h (Pi.single i 1))
  simp only [Matrix.map_mul] at this
  rw [show Pi.single i 1 = φ ∘ Pi.single i 1 from funext fun a => by simp [Pi.single_apply, apply_ite φ], ← aux_eq_lem_724]
  exact (congrArg _ (aux_eq_lem_10227 (c := L.c) φ _).symm).trans (this.trans (congrArg (· * _) (aux_eq_lem_10227 (c := L.c) φ _)))
theorem aux_sym_1303 (h : AuxNs6081 D 𝔱 x) : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, aux_sym_2498 D.L.c ℚ a *ᵥ b = 0 := fun a p b q => (h.2 b).1 q a p
theorem aux_sym_9307 (h : AuxNs6081 D 𝔱 x) (z) (e : ∀ a ∈ 𝔱, aux_sym_2498 D.L.c ℚ a *ᵥ z ∈ 𝔱) : z ∈ 𝔱 := (h.2 z).2 fun a p => by_contra fun q => by
  have m : ad D.L ℚ a *ᵥ z ∈ 𝔱 := e a p
  have aux_sym_5270 : (ad D.L ℚ a *ᵥ z) ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ ad D.L ℚ a *ᵥ z = 0 := by
    rw [aux_eq_lem_8861, (h.2 _).1 m a p, mulVec_zero, dotProduct_zero, neg_zero]
  generalize ad D.L ℚ a *ᵥ z = w at q m aux_sym_5270
  have aux_sym_5336 : ad D.L ℝ x *ᵥ aux_sym_8218 w = 0 := by
    rw [aux_eq_lem_10312, neg_eq_zero]
    exact aux_sym_10238 (W := ⊥) (fun b r => by rw [aux_eq_lem_7051, (h.2 b).1 r w m]; exact funext fun _ => Rat.cast_zero) x h.1.2.2
  have := (aux_sym_283 h.1.1).2.dotProduct_mulVec_pos (x := aux_sym_8218 w) fun t => q (funext fun i => Rat.cast_eq_zero.1 (congrFun t i))
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, aux_sym_5336, mulVec_zero, smul_zero, add_zero,
    one_mulVec, star_trivial, dotProduct_neg, show aux_sym_8218 w ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ aux_sym_8218 w = (w ⬝ᵥ aux_sym_9261 D.L ℚ *ᵥ w : ℚ) by
      simp [aux_sym_8218, aux_sym_9261, mulVec, dotProduct], aux_sym_5270] at this
  simp at this
theorem aux_sym_9570 {F : Type} [Field F] [CharZero F] {g : aux_sym_5046 n F} (h : aux_sym_7591 L.c) (a : AuxNs2435 L g) :
    g.map (algebraMap F (AlgebraicClosure F)) ∈ AuxNs4271 _ L.c :=
  Submonoid.closure_le.2 (by rintro _ ⟨x, b, rfl⟩; exact h.aux_sym_64 b) a
theorem aux_sym_570 (h : AuxNs6081 D 𝔱 x) {δ} (hm : aux_sym_10576 D.L δ) (u : δ.det ≠ 0) (fx : ∀ a ∈ 𝔱, δ *ᵥ a = a)
    (aux_sym_5923 : ∀ m : ℕ, 0 < m → ∀ a, δ ^ m *ᵥ a = a → a ∈ 𝔱) (F : Type) [Field F] [CharZero F] (g : aux_sym_5046 D.n F) (i : AuxNs2435 D.L g)
    (r : g * δ.map (algebraMap ℚ F) = δ.map (algebraMap ℚ F) * g) (a) (m : a ∈ 𝔱) : g *ᵥ (algebraMap ℚ F ∘ a) = algebraMap ℚ F ∘ a := by
  have q := aux_lem_7415 h.1.1
  obtain ⟨t, t1, t2, aux_sym_9222⟩ := q.aux_decl_321 𝔱 (aux_sym_1303 h) (aux_sym_9307 h)
  replace i := aux_sym_9570 q i
  obtain ⟨k, _, _, _, ψ, i⟩ : ∃ (k : Type) (_ : Field k) (_ : CharZero k) (_ : IsAlgClosed k) (ψ : F →+* k), g.map ψ ∈ AuxNs4271 k D.L.c :=
    ⟨_, _, inferInstance, inferInstance, _, i⟩
  have e : ψ.comp (algebraMap ℚ F) = algebraMap ℚ k := Subsingleton.elim _ _
  have := q.aux_sym_499 (t := algebraMap ℚ k ∘ t) (δ := δ.map (algebraMap ℚ k)) (v := algebraMap ℚ k ∘ a) (by rw [← aux_eq_lem_10227]; exact aux_sym_9222.map _)
    (fun u v a b => q.aux_lem_7949 (aux_sym_1303 h) u (mem_of_matrix_alg_hom_lem t2 (by rwa [aux_eq_lem_10227])) v (mem_of_matrix_alg_hom_lem t2 (by rwa [aux_eq_lem_10227]))) (aux_lem_29620 _ hm)
    ((algebraMap ℚ k).map_det δ ▸ (map_ne_zero _).2 u :)
    (fun v a => by rw [← iff_of_matrix_lem_22, ← eq_of_matrix_ring_hom_lem_19]; exact aux_sym_10091 (fun v b => iff_of_matrix_lem_22.2 (fx v (t2 v b))) v (by rwa [aux_eq_lem_10227]))
    (fun j aux_sym_3336 v a => by
      rw [← aux_eq_lem_10227]
      exact aux_sym_10091 (fun v b => aux_sym_1303 h t t1 v (aux_sym_5923 j aux_sym_3336 v (iff_of_matrix_lem_22.1 b))) v (by rwa [eq_of_matrix_ring_hom_lem_19, Matrix.map_pow])) i
    (by rw [← e]; exact Matrix.map_mul.symm.trans ((congrArg (Matrix.map · ψ) r.symm).trans Matrix.map_mul))
    (by rw [← aux_eq_lem_10227, aux_sym_9054, aux_sym_1303 h t t1 a m])
  rw [← e, ← iff_of_matrix_lem_22, ← eq_of_matrix_ring_hom_lem_19] at this
  exact iff_of_matrix_lem_22.1 ((aux_sym_9054 ψ).1 this)
theorem aux_sym_499 : polyFinrankDef_3 := fun D 𝔱 x h => ⟨fun δ a b => aux_sym_570 h a.1.1 a.2.1 a.2.2 b, by
  have q := aux_lem_7415 h.1.1
  obtain ⟨t, t1, t2, aux_sym_9222⟩ := q.aux_decl_321 𝔱 (aux_sym_1303 h) (aux_sym_9307 h)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose z hz using hb
  have aux_sym_3389 : ((b : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b)
  have e : aux_sym_7755 z = ((b : ℤ) : ℚ) • t := funext fun i => (hz i).trans (zsmul_eq_mul _ _)
  refine ⟨z, e ▸ 𝔱.smul_mem _ t1, ?_⟩
  rw [e, aux_sym_8511]
  refine (Fintype.card_fin _).ge.trans ((aux_sym_9222.smul aux_sym_3389).aux_sym_377 (fun v p => t2 v ?_) ((eq_or_ne t 0).imp (fun p => ?_) fun p => ⟨t, p, ?_⟩))
  · rwa [smul_mulVec, smul_eq_zero_iff_right aux_sym_3389] at p
  · rw [p, aux_eq_lem_6648, map_zero, smul_zero]
  · rw [smul_mulVec, q.aux_lem_12035, smul_zero]⟩
theorem aux_lem_19838 : auxDef_5186 := fun D 𝔱 x h => by
  obtain ⟨t, t1, t2, aux_sym_9222⟩ := (aux_lem_7415 h.1.1).aux_decl_321 𝔱 (aux_sym_1303 h) (aux_sym_9307 h)
  refine ⟨t, t1, fun F _ _ g a b => aux_sym_5458.aux_sym_5331 (A := aux_sym_2498 D.L.c F (algebraMap ℚ F ∘ t)) (by rw [← aux_eq_lem_10227]; exact aux_sym_9222.map _) ?_ fun v p =>
    iff_of_matrix_lem_22.1 (eq_zero_of_matrix_alg_hom_lem (fun y r => iff_of_matrix_lem_22.2 (b y r)) (mem_of_matrix_alg_hom_lem t2 (by rwa [aux_eq_lem_10227])))⟩
  have := a.2 (aux_decl_230 F t)
  rw [b t t1] at this
  exact this.symm
theorem aux_sym_6088 (aux_sym_1524 : AuxNs5964.detNormAevalDef) : auxDef_12477 := fun D y hy d δ F _ _ hk tr i c => by
  obtain ⟨-, ⟨hm, -⟩, β, -, -, e, -⟩ := hk
  have u : δ.det ≠ 0 := left_ne_zero_of_mul ((det_mul δ β).symm.trans_ne (by rw [e, det_one]; exact one_ne_zero))
  obtain ⟨s, M, M0, f, z⟩ := (aux_lem_7415 hy).aux_sym_6088 hm u (aux_sym_1524 D y hy δ hm u tr).2.1
  have aux_sym_9569 : ∀ {R : Type} [CommRing R] {g : aux_sym_5046 D.n R} {a} (m : ℕ), g *ᵥ a = a → g ^ m *ᵥ a = a := fun m p => by
    induction m with
    | zero => rw [pow_zero, one_mulVec]
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, p, ih]
  have hp : ∀ m : ℕ, aux_sym_10576 D.L (δ ^ m) := fun m => by
    induction m with
    | zero => exact fun x => by simp
    | succ m ih => rw [pow_succ]; exact ih.mul hm
  have c' : ∀ a ∈ LinearMap.ker (δ ^ M - 1).mulVecLin, ∀ b ∈ LinearMap.ker (δ ^ M - 1).mulVecLin, ad D.L ℚ a *ᵥ b = 0 :=
    fun a p b q => c M M0 a b (iff_of_matrix_lem_22.1 p) (iff_of_matrix_lem_22.1 q)
  have h : AuxNs6081 D (LinearMap.ker (δ ^ M - 1).mulVecLin) y := ⟨⟨hy, fun a p b q => c' a p b q ▸ zero_mem _,
    aux_lem_33201.2 fun φ => iff_of_matrix_lem_22.2 (aux_sym_9569 M ((eq_of_matrix_linear_map_lem_13 φ δ y).symm.trans (congrArg _ tr)))⟩, fun b => ⟨fun q a p => c' a p b q, z b⟩⟩
  have k := fun a p => aux_sym_570 h (hp M) (by rw [det_pow]; exact pow_ne_zero _ u) (fun a => iff_of_matrix_lem_22.1)
    (fun m m0 a p => f (M * m) (mul_pos M0 m0) a (iff_of_matrix_lem_22.2 (by rwa [pow_mul]))) F (δ.map (algebraMap ℚ F)) i
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, ← pow_succ, ← pow_succ']) a p
  refine ⟨_, h, fun m m0 => ⟨fun a => ⟨fun p => f m m0 a (iff_of_matrix_lem_22.2 p), fun p => aux_sym_9569 m ?_⟩, fun x => ?_⟩⟩
  · exact iff_of_matrix_lem_22.1 ((aux_sym_9054 (algebraMap ℚ F)).1 (by rw [eq_of_matrix_ring_hom_lem_19, iff_of_matrix_lem_22]; exact k a p))
  · obtain ⟨a, w, p, q⟩ := aux_sym_9828 (s m) x
    exact ⟨a, f m m0 a p, w, q⟩

open aux_sym_5566
variable {H : AuxNs4060 n l} {F : Type} [Field F] [CharZero F] {g : aux_sym_5046 n F}
theorem aux_sym_9587 (σ : Std H) (R : Type) [CommRing R] [Algebra ℚ R] : aux_sym_8465 H R ∧ aux_sym_10.AuxNs1249 H R ∧ aux_sym_1905 H R :=
  have u : ∀ c : ℕ, IsUnit (c.factorial : R) := fun c =>
    map_natCast (algebraMap ℚ R) _ ▸ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit.map (algebraMap ℚ R)
  let ⟨c, _, a⟩ := σ.aux_sym_9587; let ⟨d, b⟩ := aux_lem_14711 (H := H)
  ⟨(a c le_rfl R (u c)).1, (a c le_rfl R (u c)).2, b d le_rfl R (u d)⟩
theorem subring_le_lem (σ : Std H) : G H ⊤ (⊤ : Subring F) ≤ AuxNs4271 F H.L.c := by
  have γ := (aux_sym_9587 σ (aux_sym_7689 F)).1
  have p : ∀ {η g}, η ∈ G H ⊤ (⊤ : Subring (aux_sym_7689 F)) → (aux_sym_390 F).toRingHom.mapMatrix η = 1 → (aux_decl_150 F).toRingHom.mapMatrix η = g →
    g ∈ AuxNs4271 F H.L.c := fun a b c => ⟨_, (γ.aux_lem_22736 a).1, (γ.aux_lem_22736 a).2, b, c⟩
  obtain ⟨s, h0, h1⟩ : ∃ s, aux_sym_390 F s = 0 ∧ aux_decl_150 F s = 1 := ⟨_, (alg_hom_eval_eq_of_poly_lem_2 .X).trans Polynomial.eval_X, (alg_hom_eval_eq_of_poly_lem .X).trans Polynomial.eval_X⟩
  refine sup_le (aux_sym_10381 fun ν u _ _ => ?_) (aux_sym_2393 fun i a b z _ => p (aux_mem_lem_2281 a b (a := s * algebraMap F _ z) trivial) ?_ ?_)
  · obtain ⟨v, aux_sym_6589⟩ := aux_lem_20379 (1 + s * (algebraMap F _ u - 1)) (by simp [h0]) (by simp [h1])
    exact p (aux_lem_7219 (aux_mem_lem_1549 ν (u := v) trivial trivial))
      (by rw [aux_sym_10593, ← aux_lem_29525 (H := H) ν]; exact congrArg _ (Units.ext (by simp [aux_sym_6589, h0])))
      (by rw [aux_sym_10593]; exact congrArg _ (Units.ext (by simp [aux_sym_6589, h1])))
  · rw [aux_sym_1708 _ γ.two, ← aux_eq_lem_213 (H := H) i]; exact congrArg _ (by simp [h0])
  · rw [aux_sym_1708 _ γ.two]; exact congrArg _ (by simp [h1])
theorem mem_of_subring_lem_5 (σ : Std H) {A : Type} [AddCommGroup A] (χ : (Fin l → ℤ) →+ A) (aux_sym_4826 : ∀ i, H.wt i ≠ 0 → ∀ m : ℕ, 0 < m → m • χ (H.wt i) ≠ 0)
    (h : g ∈ G H ⊤ (⊤ : Subring F)) (e : ∀ a b, g a b ≠ 0 → χ (H.wt a) = χ (H.wt b)) : g ∈ T H ⊤ := by
  obtain ⟨γ, δ, -⟩ := aux_sym_9587 σ F
  obtain ⟨g', -, u, -⟩ := γ.aux_lem_3476 h
  have o : ∀ i, (1 : aux_sym_5046 n F)ᵀ i = Pi.single i 1 := fun i => funext fun a => (Pi.single_apply i 1 a).symm
  have := eq_of_matrix_lem_764 (aux_lem_260 σ.aux_sym_9261).inj (P := 1) (P' := 1) (mul_one _) (fun i => χ (H.wt i))
    (fun i p => aux_sym_4826 i fun q => p (by rw [q, map_zero])) (fun i a b p => by
      rw [one_mul, mul_one, o] at p
      have q : H.L.c i a b ≠ 0 := fun q => p ((congrFun₂ (aux_sym_7816 (H := H) i) a b).trans (by simp [q]))
      exact ⟨by rw [H.aux_sym_8744 i b a q, map_add], fun z => (aux_sym_10.aux_ne_zero_lem_1029 (by_contra fun w => aux_sym_4826 i w 1 one_pos (by rwa [one_smul])) q).1⟩)
    (subring_le_lem σ h) fun a b p => by rw [one_mul, mul_one]; exact by_contra fun q => p (e a b q)
  refine δ.tor (γ.aux_lem_22736 h).2 u (δ.aux_sym_35 (γ.aux_lem_22736 h).2 (Matrix.ext fun a b => ?_)) fun _ => trivial
  rw [aux_sym_10.aux_sym_1158, mul_diagonal]
  split_ifs with p
  · have := congrFun (this b (by rw [p, map_zero])) a
    rw [o, mulVec_single_one] at this
    rw [mul_one, diagonal_apply]
    refine this.trans ((Pi.single_apply _ _ _).trans ?_)
    split_ifs with q r
    exacts [rfl, (r (q ▸ p)).elim, rfl]
  · rw [mul_zero, diagonal_apply]
    split_ifs with q r
    exacts [(p (q ▸ r)).elim, rfl, rfl]
theorem aux_sym_4138 : subringDef_7 := fun n l H σ F _ _ t ht aux_sym_4826 g hg e => by
  obtain ⟨u, -, rfl⟩ := aux_sym_10.aux_sym_5469.1 ht
  refine mem_of_subring_lem_5 σ (AddMonoidHom.mk' (fun v => Additive.ofMul (aux_sym_10.aux_sym_78 u v)) (aux_sym_10.aux_eq_lem_11489 u)) (fun i p m m0 q => aux_sym_4826 i p m m0 ?_) hg
    fun a b p => Units.ext (mul_left_cancel₀ p ?_)
  · rw [aux_sym_10.aux_sym_2003, diagonal_apply_eq]; exact congrArg Units.val q
  · have := congrFun₂ e a b
    rw [aux_sym_10.aux_sym_2003, mul_diagonal, diagonal_mul] at this
    exact (mul_comm _ _).trans this.symm

end aux_sym_6671.aux_sym_4354
