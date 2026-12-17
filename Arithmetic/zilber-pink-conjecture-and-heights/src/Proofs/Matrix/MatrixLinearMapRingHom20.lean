import Proofs.Matrix.MatrixLinearMapLocalizationEq

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2902.AuxNs2056
open Matrix aux_sym_2281.B
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_5458 aux_sym_2941 aux_sym_5808 aux_sym_822 aux_sym_345 toR AuxNs1940 AuxNs382 AuxNs459 aux_sym_1764 AuxNs195 ringHomComplexDef_24 auxDef_2370)
open aux_sym_9078.aux_sym_918 (aux_sym_3555 aux_sym_4059 aux_sym_7878 aux_lem_27892 aux_sym_10467 aux_sym_7137 aux_sym_10034 aux_eq_lem_14113 aux_eq_lem_1484)
variable {g n N : ℕ} {L : MatrixSumStruct n}
def aux_sym_6157 {R : Type} [CommRing R] (b : Fin n → AuxNs196 g ℤ) (w : AuxNs196 g R) (u : aux_sym_5046 n R) : Prop :=
  ∀ x, w * aux_sym_74 R b x = aux_sym_74 R b (u *ᵥ x) * w
def aux_sym_3459 (N : ℕ) : aux_sym_5046 n ℤ →+* aux_sym_5046 n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem aux_iff_lem_342 {A B : aux_sym_5046 n ℤ} : aux_sym_2711 N A B ↔ aux_sym_3459 N A = aux_sym_3459 N B :=
  (forall₂_congr fun i j => by
    rw [Matrix.sub_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]; rfl).trans Matrix.ext_iff
section
variable {b : Fin n → AuxNs196 g ℤ}
section
variable {R : Type} [CommRing R] {w w' : AuxNs196 g R} {u u' : aux_sym_5046 n R}
theorem aux_sym_6157.aux_sym_62 : aux_sym_6157 b (1 : AuxNs196 g R) 1 := fun x => by rw [one_mulVec, one_mul, mul_one]
theorem aux_sym_6157.mul (a' : aux_sym_6157 b w' u') (a : aux_sym_6157 b w u) : aux_sym_6157 b (w' * w) (u' * u) := fun x => by
  rw [mul_assoc, a, ← mul_assoc, a', mulVec_mulVec, mul_assoc]
theorem aux_decl_336 (i : w * w' = 1) {A B : AuxNs196 g R} (e : A * w = B * w) : A = B := by
  rw [← mul_one A, ← i, ← mul_assoc, e, mul_assoc, i, mul_one]
theorem aux_sym_6157.aux_lem_361 (j : Function.Injective (aux_sym_74 R b)) (i : w * w' = 1) (a : aux_sym_6157 b w u) (a' : aux_sym_6157 b w u') : u = u' :=
  aux_decl_794 fun x => j (aux_decl_336 i ((a x).symm.trans (a' x)))
theorem aux_sym_6157.aux_sym_1028 (h : AuxStruct24 L b) (j : Function.Injective (aux_sym_74 R b)) (i : w * w' = 1) (a : aux_sym_6157 b w u) (x : aux_sym_3583 n R) :
    u * ad L R x = ad L R (u *ᵥ x) * u := aux_decl_794 fun z => j (aux_decl_336 i (by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← a, h.aux_sym_1028, h.aux_sym_1028, mul_sub, sub_mul, mul_assoc, mul_assoc, ← a, ← a, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, ← mul_assoc, ← a, ← a]))
theorem aux_sym_6157.map {S : Type} [CommRing S] (f : R →+* S) (a : aux_sym_6157 b w u) : aux_sym_6157 b (w.map f) (u.map f) := fun x => by
  refine LinearMap.congr_fun (f := LinearMap.mulLeft S (w.map f) ∘ₗ aux_sym_74 S b)
    (g := LinearMap.mulRight S (w.map f) ∘ₗ aux_sym_74 S b ∘ₗ (u.map f).mulVecLin) ((Pi.basisFun S _).ext fun i => ?_) x
  have := congrArg (·.map f) (a (Pi.single i 1))
  have e : f ∘ Pi.single i 1 = Pi.basisFun S _ i := funext fun j => by by_cases q : j = i <;> simp [q]
  simp only [Matrix.map_mul, eq_of_ring_hom_lem_126] at this
  rw [show f ∘ (u *ᵥ Pi.single i 1) = _ from funext (f.map_mulVec u _), e] at this
  exact this
end
theorem aux_sym_6157.aux_sym_27 {w : AuxNs196 g ℤ} {u : aux_sym_5046 n ℤ} (a : aux_sym_6157 b w u) (N : ℕ) : aux_sym_6157 b (aux_sym_3555 N w) (aux_sym_3459 N u) := a.map (Int.castRingHom (ZMod N))
theorem aux_iff_lem_1062 {w : AuxNs196 g ℤ} {u : aux_sym_5046 n ℤ} :
    aux_sym_6157 b (aux_sym_3555 N w) (aux_sym_3459 N u) ↔ ∀ a, AuxNs1940 N (w * aux_sym_74 ℤ b a) (aux_sym_74 ℤ b (u *ᵥ a) * w) := by
  have e : ∀ a, aux_sym_3555 N (aux_sym_74 ℤ b a) = aux_sym_74 (ZMod N) b (Int.castRingHom _ ∘ a) := eq_of_ring_hom_lem_126 _
  have e' : ∀ a, Int.castRingHom (ZMod N) ∘ (u *ᵥ a) = aux_sym_3459 N u *ᵥ (Int.castRingHom _ ∘ a) := fun a =>
    funext ((Int.castRingHom _).map_mulVec u a)
  simp only [aux_sym_4059, map_mul, e, e']
  refine ⟨fun h a => h _, fun h x => ?_⟩
  choose a ha using fun i => ZMod.intCast_surjective (x i)
  exact (show Int.castRingHom _ ∘ a = x from funext ha) ▸ h a
theorem aux_iff_lem_72 {w : AuxNs196 g ℤ} {u : aux_sym_5046 n ℤ} : aux_sym_6157 b (aux_sym_3555 N w) (aux_sym_3459 N u) ↔
    ∀ a A B, aux_sym_345 A = aux_sym_74 ℚ b (aux_sym_7755 a) → aux_sym_345 B = aux_sym_74 ℚ b (aux_sym_7755 (u *ᵥ a)) → AuxNs1940 N (w * A) (B * w) :=
  aux_iff_lem_1062.trans ⟨fun h a A B p q => by rw [aux_sym_5009 (p.trans (aux_eq_lem_10359 a).symm), aux_sym_5009 (q.trans (aux_eq_lem_10359 _).symm)]; exact h a,
    fun h a => h a _ _ (aux_eq_lem_10359 a) (aux_eq_lem_10359 _)⟩
theorem AuxStruct24.aux_lem_19315 (h : AuxStruct24 L b) (w : AuxNs196 g ℤ) (k : ℤ) :
    ∃ u : aux_sym_5046 n ℤ, ∀ a, aux_sym_74 ℤ b (u *ᵥ a) * w = w * aux_sym_74 ℤ b a * (k • -(J (Fin g) ℤ * (wᵀ * J (Fin g) ℤ * w))) := by
  have s : ∀ A, aux_sym_2941 A → aux_sym_2941 (w * A * -(J (Fin g) ℤ * wᵀ * J (Fin g) ℤ)) := fun A a => by
    have j := J_squared (Fin g) ℤ
    unfold aux_sym_2941 at *
    simp only [transpose_mul, transpose_neg, transpose_transpose, J_transpose]
    generalize J (Fin g) ℤ = Q at *
    linear_combination (norm := noncomm_ring) Q * w * Q * a * Q * wᵀ * Q - Q * w * Q * Aᵀ * j * wᵀ * Q - Q * w * j * A * Q * wᵀ * Q
  choose c hc using fun j => h.aux_sym_625 _ ((matrixSubmoduleDef_12 g ℤ).smul_mem k (s _ (h.sp j)))
  refine ⟨of fun i j => c j i, fun x => ?_⟩
  rw [show (of fun i j => c j i) *ᵥ x = ∑ j, x j • c j from funext fun k => by
    simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, show aux_sym_74 ℤ b x = ∑ i, x i • b i from rfl, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hc]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul]
  exact smul_comm _ _ _
theorem AuxStruct24.aux_lem_306 (h : AuxStruct24 L b) (β : aux_sym_5458 g) : ∃ u, aux_sym_6157 b β.1 u := (h.aux_lem_19315 β.1 1).imp fun u a x => by
  rw [a, SymplecticGroup.mem_iff'.1 β.2, J_squared, neg_neg, one_smul, mul_one]
end

def aux_sym_9407 (σ : ℂ ≃+* ℂ) (τ τ' : aux_sym_3628 g) (w : ℕ → AuxNs196 g ℤ) : Prop := ∃ τ₁ v, ∃ β : aux_sym_5458 g, aux_sym_9078.AuxNs1714 σ τ τ₁ v ∧ τ' = aux_sym_9078.aux_sym_47 β.1 τ₁ ∧
  ∀ N, 0 < N → aux_sym_3555 N (w N) = aux_sym_3555 N (β.1 * v N)
section
variable (aux_sym_1247 : AuxNs459) (c0 : AuxNs195) (aux_sym_10718 : ringHomComplexDef_24) (aux_sym_1654 : auxDef_2370) {σ σ' : ℂ ≃+* ℂ} {τ τ' τ'' : aux_sym_3628 g} {w w' : ℕ → AuxNs196 g ℤ}
theorem aux_sym_9407.aux_sym_6375 (h : aux_sym_9407 σ τ τ' w) {N' : ℕ} (p : 0 < N') (d : N ∣ N') : aux_sym_3555 N (w N) = aux_sym_3555 N (w N') := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  rw [e N (Nat.pos_of_dvd_of_pos d p), aux_sym_4059.1 (aux_sym_7137 d (aux_sym_4059.2 (e N' p))), map_mul, map_mul, aux_sym_4059.1 (m.aux_sym_6375 N N' p d)]
theorem aux_sym_9407.aux_sym_199 (h : aux_sym_9407 σ τ τ' w) (p : 0 < N) : ∃ k : ℤ, aux_sym_3555 N ((w N)ᵀ * J (Fin g) ℤ * w N) = k • aux_sym_3555 N (J (Fin g) ℤ) := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  obtain ⟨k, -, q⟩ := m.mul N p
  have t : aux_sym_3555 N (w N)ᵀ = aux_sym_3555 N (β.1 * v N)ᵀ := congrArg transpose (e N p)
  refine ⟨k, ?_⟩
  rw [← map_zsmul, ← aux_sym_4059.1 q, map_mul, map_mul, t, e N p, ← map_mul, ← map_mul, transpose_mul]
  congr 1
  linear_combination (norm := noncomm_ring) (v N)ᵀ * SymplecticGroup.mem_iff'.1 β.2 * v N
include aux_sym_1654 in
theorem aux_sym_9407.aux_decl_350 (h : aux_sym_9407 σ τ τ' w) (p : 0 < N) {x : aux_sym_3628 g} (t : x ∈ aux_sym_5808 g) : ∃ x' v, aux_sym_9407 σ x x' v ∧ aux_sym_3555 N (v N) = aux_sym_3555 N (w N) := by
  obtain ⟨_, v, β, m, -, e⟩ := h
  obtain ⟨x', v', m', q⟩ := aux_sym_1654 g σ _ _ v m N p x t
  exact ⟨_, fun N => β.1 * v' N, ⟨x', v', β, m', rfl, fun _ _ => rfl⟩, by rw [e N p, map_mul, map_mul, aux_sym_4059.1 q]⟩
include aux_sym_1247
theorem aux_sym_9407.aux_sym_208 (h : aux_sym_9407 σ τ τ' w) : τ ∈ aux_sym_5808 g ∧ τ' ∈ aux_sym_5808 g :=
  let ⟨_, _, β, m, e, _⟩ := h; ⟨m.src, e ▸ aux_sym_9078.aux_sym_918.aux_sym_9938 aux_sym_1247 β m.tgt⟩
theorem aux_sym_9407.aux_decl_157 (m : aux_sym_9078.AuxNs1714 σ τ τ' w) : aux_sym_9407 σ τ τ' w :=
  ⟨τ', w, 1, m, (aux_sym_9078.aux_sym_918.aux_sym_324 aux_sym_1247 τ').symm, fun _ _ => congrArg _ (one_mul _).symm⟩
include c0
include aux_sym_10718 in
theorem ring_hom_complex_iff_lem_2 (t : τ ∈ aux_sym_5808 g) : aux_sym_9407 (RingEquiv.refl ℂ) τ τ' w ↔
    ∃ β : aux_sym_5458 g, τ' = aux_sym_9078.aux_sym_47 β.1 τ ∧ ∀ N, 0 < N → aux_sym_3555 N (w N) = aux_sym_3555 N β.1 := by
  have m := (aux_sym_10718 g).2 1 τ t (.inl (aux_sym_7878 _ _))
  rw [aux_sym_9078.aux_sym_918.aux_sym_324 aux_sym_1247] at m
  refine ⟨fun ⟨x, v, β, m', e, q⟩ => ?_, fun ⟨β, e, q⟩ => ⟨τ, _, β, m, e, fun N p => (q N p).trans (congrArg _ (mul_one _).symm)⟩⟩
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m).2 1 x v ((aux_sym_9078.aux_sym_918.aux_sym_324 aux_sym_1247 τ).symm ▸ m')
  refine ⟨β * δ, e.trans (aux_sym_9078.aux_sym_918.aux_sym_10662 aux_sym_1247 _ _ t).symm, fun N p => ?_⟩
  have := aux_sym_4059.1 (r N p)
  rw [OneMemClass.coe_one, mul_one, mul_one] at this
  rw [q N p, map_mul, this, ← map_mul]; rfl
include aux_sym_1654
theorem aux_sym_9407.aux_decl_130 (h : aux_sym_9407 σ τ τ' w) : ∃ w', aux_sym_9407 σ.symm τ' τ w' ∧ ∀ N, 0 < N → aux_sym_3555 N (w' N) * aux_sym_3555 N (w N) = 1 := by
  obtain ⟨x, v, β, m, rfl, e⟩ := h
  obtain ⟨v', m', q⟩ := (c0 g _ _ _ _ m).1
  obtain ⟨y, v'', m'', -⟩ := aux_sym_1654 g _ _ _ _ m' 1 one_pos _ (aux_sym_9078.aux_sym_918.aux_sym_9938 aux_sym_1247 β m.tgt)
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m').2 β y v'' m''
  refine ⟨fun N => δ⁻¹.1 * v'' N, ⟨_, v'', δ⁻¹, m'', (aux_sym_9078.aux_sym_918.aux_eq_lem_2164 aux_sym_1247 δ m.src).symm, fun _ _ => rfl⟩, fun N p => ?_⟩
  rw [e N p, ← map_mul, mul_assoc, ← mul_assoc (v'' N), map_mul, map_mul, aux_sym_4059.1 (r N p), ← map_mul, ← map_mul, mul_assoc,
    ← mul_assoc, aux_eq_lem_1484, one_mul, aux_sym_4059.1 (q N p).1, map_one]
theorem aux_sym_9407.aux_sym_303 (h : aux_sym_9407 σ τ τ' w) (p : 0 < N) : ∃ z, aux_sym_3555 N (w N) * z = 1 :=
  let ⟨_, _, q⟩ := h.aux_decl_130 aux_sym_1247 c0 aux_sym_1654; ⟨_, mul_eq_one_comm.1 (q N p)⟩
theorem aux_sym_9407.aux_lem_19315 {b : Fin n → AuxNs196 g ℤ} (l : AuxStruct24 L b) (h : aux_sym_9407 σ τ τ' w) :
    ∃ u : ℕ → aux_sym_5046 n ℤ, ∀ N, 0 < N → aux_sym_6157 b (aux_sym_3555 N (w N)) (aux_sym_3459 N (u N)) := by
  obtain ⟨w', h', q⟩ := h.aux_decl_130 aux_sym_1247 c0 aux_sym_1654
  have : ∀ N, 0 < N → ∃ u, aux_sym_6157 b (aux_sym_3555 N (w N)) (aux_sym_3459 N u) := fun N p => by
    obtain ⟨k, e⟩ := h'.aux_sym_199 p
    refine (l.aux_lem_19315 (w N) k).imp fun u a => aux_iff_lem_1062.2 fun x => aux_sym_4059.2 ?_
    have t : aux_sym_3555 N (w N)ᵀ * aux_sym_3555 N (w' N)ᵀ = 1 := (transpose_mul _ _).symm.trans ((congrArg transpose (q N p)).trans transpose_one)
    rw [a, map_mul _ (_ * _), map_zsmul, map_neg, map_mul _ (J _ _), smul_neg, ← mul_smul_comm, map_mul _ (_ * J _ _),
      map_mul _ _ (J _ _), ← smul_mul_assoc, ← mul_smul_comm, ← e, map_mul _ (_ * J _ _), map_mul _ _ (J _ _), ← mul_assoc (aux_sym_3555 N (w N)ᵀ),
      ← mul_assoc (aux_sym_3555 N (w N)ᵀ), t, one_mul, mul_assoc _ _ (aux_sym_3555 N (w N)), q N p, mul_one, ← map_mul _ (J _ _), J_squared, map_neg,
      neg_neg, map_one, mul_one]
  choose! u hu using this
  exact ⟨u, hu⟩
include aux_sym_10718
theorem aux_sym_9407.mul (h : aux_sym_9407 σ τ τ' w) (h' : aux_sym_9407 σ' τ' τ'' w') : aux_sym_9407 (σ.trans σ') τ τ'' fun N => w' N * w N := by
  obtain ⟨x, v, β, m, rfl, e⟩ := h
  obtain ⟨y, v', β', m', rfl, e'⟩ := h'
  obtain ⟨z, v₃, m₃, -⟩ := aux_sym_1654 g _ _ _ _ m' 1 one_pos _ m.tgt
  obtain ⟨δ, rfl, r⟩ := (c0 g _ _ _ _ m₃).2 β y v' m'
  refine ⟨z, _, β' * δ, (aux_sym_10718 g).1 _ _ _ _ _ _ _ m m₃, (aux_sym_9078.aux_sym_918.aux_sym_10662 aux_sym_1247 _ _ m₃.tgt).symm, fun N p => ?_⟩
  rw [map_mul, e N p, e' N p, ← map_mul, mul_assoc, ← mul_assoc (v' N), map_mul, map_mul, aux_sym_4059.1 (r N p), ← map_mul, ← map_mul,
    mul_assoc, ← mul_assoc]
  rfl
end

section
variable {D : AuxStruct54} {b : Fin D.n → AuxNs196 g ℤ} {π : aux_sym_3628 g → aux_sym_3583 D.n ℝ} (aux_sym_1247 : AuxNs459) (h : aux_sym_6412 D b π)
include aux_sym_1247 h
theorem aux_sym_6412.aux_sym_47 {β : aux_sym_5458 g} {γ : aux_sym_5527 D.n} (a : aux_sym_6157 b β.1 γ.1) {τ : aux_sym_3628 g} (t : τ ∈ aux_sym_5808 g) : π (aux_sym_9078.aux_sym_47 β.1 τ) = aux_sym_47 γ (π τ) := by
  have i : toR (aux_sym_345 β.1) * toR (aux_sym_345 β⁻¹.1) = 1 := by
    rw [← aux_eq_lem_4133, ← aux_sym_9078.aux_sym_918.aux_sym_2869, aux_eq_lem_14113, aux_sym_9078.aux_sym_918.aux_eq_lem_9282]; exact map_one (Rat.castHom ℝ).mapMatrix
  have := (((aux_sym_1247 g).2.2.2 _ ((aux_sym_1247 g).2.1 β).1).2 τ t).2.1
  have a' : toR (aux_sym_345 β.1) * aux_sym_74 ℝ b (π τ) = aux_sym_74 ℝ b (aux_sym_6671.aux_sym_47 γ (π τ)) * toR (aux_sym_345 β.1) := by
    rw [toR, aux_eq_lem_16323]; exact a.map (Int.castRingHom ℝ) _
  rw [← (aux_sym_1247 g).1, h.aux_sym_822 _ t, h.aux_sym_822 _ (aux_sym_9078.aux_sym_918.aux_sym_9938 aux_sym_1247 β t), inv_eq_right_inv i, mul_smul_comm, a', smul_mul_assoc, mul_assoc, i,
    mul_one] at this
  exact h.aux_sym_9417 (smul_right_injective _ two_ne_zero this)
theorem aux_sym_6412.aux_sym_5902 (β : aux_sym_5458 g) : ∃ γ : aux_sym_5527 D.n, auxDef_4889 D.L D.y₀ γ ∧ aux_sym_6157 b β.1 γ.1 := by
  obtain ⟨u, a⟩ := h.aux_lem_306 β
  obtain ⟨u', a'⟩ := h.aux_lem_306 β⁻¹
  let γ : aux_sym_5527 D.n := ⟨u, u', aux_sym_6157.aux_lem_361 h.inj (mul_one 1) (aux_eq_lem_14113 β ▸ a.mul a') .aux_sym_62,
    aux_sym_6157.aux_lem_361 h.inj (mul_one 1) (aux_eq_lem_1484 β ▸ a'.mul a) .aux_sym_62⟩
  refine ⟨γ, ⟨a.aux_sym_1028 h.toAuxStruct24 h.inj (aux_eq_lem_14113 β), Set.Subset.antisymm ?_ fun x m => ?_⟩, a⟩
  · rintro _ ⟨x, m, rfl⟩
    obtain ⟨τ, t, rfl⟩ := h.bij.2.2 m
    exact h.aux_sym_47 aux_sym_1247 (γ := γ) a t ▸ h.bij.1 (aux_sym_9078.aux_sym_918.aux_sym_9938 aux_sym_1247 β t)
  · obtain ⟨τ, t, rfl⟩ := h.bij.2.2 m
    have t' := aux_sym_9078.aux_sym_918.aux_sym_9938 aux_sym_1247 β⁻¹ t
    exact ⟨_, h.bij.1 t', by rw [← h.aux_sym_47 aux_sym_1247 (γ := γ) a t', aux_sym_9078.aux_sym_918.aux_sym_3653 aux_sym_1247 β t]⟩
theorem aux_sym_6412.aux_sym_2719 (l1 : AuxNs382) {γ : aux_sym_5527 D.n} (a : auxDef_4889 D.L D.y₀ γ) : ∃ β : aux_sym_5458 g, aux_sym_6157 b β.1 γ.1 :=
  (h.aux_decl_416 l1 aux_sym_1247 a).imp fun β q x => aux_sym_5009 (by
    rw [aux_sym_9078.aux_sym_918.aux_sym_2869, aux_sym_9078.aux_sym_918.aux_sym_2869, aux_eq_lem_10359, aux_eq_lem_10359, ← q]
    exact congrArg (fun y => aux_sym_74 ℚ b y * _) (funext fun i => ((Int.castRingHom ℚ).map_mulVec γ.1 x i).symm))
theorem aux_sym_6412.aux_sym_1588 {a : aux_sym_3583 D.n ℚ} (z : ∀ x ∈ D.X, ad D.L ℝ x *ᵥ aux_sym_8218 a = 0) : a = 0 := by
  have k : ∀ Y, aux_sym_5514 Y → Y * aux_sym_74 ℚ b a = aux_sym_74 ℚ b a * Y := fun Y ⟨_, τ, t, e⟩ => aux_injective_lem_65 (by
    rw [aux_eq_lem_4133, aux_eq_lem_4133, ← e, h.aux_sym_822 τ t, aux_sym_8403, smul_mul_assoc, mul_smul_comm, ← sub_eq_zero, ← smul_sub, ← h.aux_sym_1028,
      z _ (h.bij.1 t), map_zero, smul_zero])
  refine h.aux_sym_9417 ((aux_lem_4078 (h.aux_sym_2041 a) fun e e0 => ?_).trans (map_zero _).symm)
  have k' := fun t => k _ (aux_decl_331 aux_sym_1247 e t)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm] at k'
  refine smul_right_injective _ (r := e ⬝ᵥ e) (mt dotProduct_self_eq_zero.1 e0) ?_
  beta_reduce
  linear_combination (norm := module) (4 : ℚ)⁻¹ • ((2 : ℚ) • k' 0 - k' 1 - k' (-1))
end

def aux_sym_10453 {D : AuxStruct54} (b : Fin D.n → AuxNs196 g ℤ) (π : aux_sym_3628 g → aux_sym_3583 D.n ℝ) : D.aux_sym_7954 := fun σ x x' u => aux_sym_2711 3 (u 3) 1 ∧
  ∃ τ τ' w, aux_sym_9407 σ τ τ' w ∧ x = π τ ∧ x' = π τ' ∧ ∀ N, 0 < N → aux_sym_6157 b (aux_sym_3555 N (w N)) (aux_sym_3459 N (u N))
theorem aux_iff_lem_1650 {D : AuxStruct54} {b : Fin D.n → AuxNs196 g ℤ} {π : aux_sym_3628 g → aux_sym_3583 D.n ℝ} {T : AuxNs3698 D} :
    linearMapDef_109 (aux_sym_74 ℚ b) π T ↔ ∀ σ x x' u, T.AuxNs1714 σ x x' u ↔ aux_sym_10453 b π σ x x' u :=
  forall₄_congr fun _ _ _ _ => iff_congr .rfl (and_congr_right fun _ =>
    ⟨fun ⟨τ, τ', v, β, m, p, q, r⟩ => ⟨τ, _, fun N => β.1 * v N, ⟨τ', v, β, m, rfl, fun _ _ => rfl⟩, p, q,
      fun N a => aux_iff_lem_72.2 (r N a)⟩,
    fun ⟨τ, _, _, ⟨τ', v, β, m, e, s⟩, p, q, r⟩ => ⟨τ, τ', v, β, m, p, e ▸ q, fun N a => aux_iff_lem_72.1 (s N a ▸ r N a)⟩⟩)

theorem aux_sym_6922 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (c0 : AuxNs195) (aux_sym_10718 : ringHomComplexDef_24) (aux_sym_1654 : auxDef_2370) (lv : F.aux_sym_3085) : auxDef_5028 := fun g D _ π s => by
  obtain ⟨b, rfl, h⟩ := eq_of_linear_map_lem_29 s
  have un : ∀ {σ} {τ τ' : aux_sym_3628 g} {w N u u'}, aux_sym_9407 σ τ τ' w → 0 < N → aux_sym_6157 b (aux_sym_3555 N (w N)) u → aux_sym_6157 b (aux_sym_3555 N (w N)) u' → u = u' :=
    fun e p a a' => let ⟨_, i⟩ := e.aux_sym_303 aux_sym_1247 c0 aux_sym_1654 p; a.aux_lem_361 (h.aux_sym_3339 p) i a'
  have co : ∀ {σ} {τ τ' : aux_sym_3628 g} {w} {u : ℕ → aux_sym_5046 D.n ℤ}, aux_sym_9407 σ τ τ' w → (∀ N, 0 < N → aux_sym_6157 b (aux_sym_3555 N (w N)) (aux_sym_3459 N (u N))) →
      ∀ N N', 0 < N' → N ∣ N' → aux_sym_3459 N (u N) = aux_sym_3459 N (u N') := fun e a N N' p d =>
    have q := Nat.pos_of_dvd_of_pos d p
    un e q (a N q) ((e.aux_sym_6375 p d).symm ▸ aux_iff_lem_1062.2 fun x => aux_sym_7137 d (aux_iff_lem_1062.1 (a N' p) x))
  refine ⟨⟨aux_sym_10453 b π, ?_, fun y m₀ y' u => ⟨?_, ?_⟩, ?_, ?_, ?_⟩, aux_iff_lem_1650.2 fun _ _ _ _ => .rfl, fun σ τ τ' v m c => ?_⟩
  · rintro σ _ _ u ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    refine ⟨h.bij.1 (e.aux_sym_208 aux_sym_1247).1, h.bij.1 (e.aux_sym_208 aux_sym_1247).2, c, fun N N' p d => aux_iff_lem_342.2 (co e a N N' p d), fun N p x => ⟨?_, fun z i => ?_⟩⟩
    · obtain ⟨_, i⟩ := e.aux_sym_303 aux_sym_1247 c0 aux_sym_1654 p
      have z : ∀ x, aux_sym_3459 N (ad D.L ℤ x) = ad D.L (ZMod N) (Int.castRingHom _ ∘ x) := fun x => by
        ext p q; simp [aux_sym_3459, ad, Matrix.sum_apply, -zsmul_eq_mul]
      rw [aux_iff_lem_342, map_mul, map_mul, z, z, (a N p).aux_sym_1028 h.toAuxStruct24 (h.aux_sym_3339 p) i]
      exact congrArg (fun y => ad D.L _ y * _) (funext fun i => ((Int.castRingHom _).map_mulVec (u N) x i).symm)
    · obtain rfl : x = 0 := funext fun i => Int.cast_eq_zero.1 (congrFun (h.aux_sym_1588 aux_sym_1247 z) i)
      simp
  · rintro ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    obtain ⟨β, rfl, q⟩ := (ring_hom_complex_iff_lem_2 aux_sym_1247 c0 aux_sym_10718 (e.aux_sym_208 aux_sym_1247).1).1 e
    obtain ⟨γ, p, t⟩ := h.aux_sym_5902 aux_sym_1247 β
    have k : ∀ N, 0 < N → aux_sym_3459 N (u N) = aux_sym_3459 N γ.1 := fun N o => un e o (a N o) ((q N o).symm ▸ t.aux_sym_27 N)
    exact ⟨γ, ((lv D 3).1 γ).2 ⟨p, aux_iff_lem_342.2 ((k 3 three_pos).symm.trans (aux_iff_lem_342.1 c))⟩, h.aux_sym_47 aux_sym_1247 t (e.aux_sym_208 aux_sym_1247).1,
      fun N o => aux_iff_lem_342.2 (k N o)⟩
  · rintro ⟨γ, p, rfl, q⟩
    obtain ⟨p, c⟩ := ((lv D 3).1 γ).1 p
    obtain ⟨β, t⟩ := h.aux_sym_2719 aux_sym_1247 l1 p
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact ⟨aux_iff_lem_342.2 ((aux_iff_lem_342.1 (q 3 three_pos)).trans (aux_iff_lem_342.1 c)), τ, _, fun _ => β.1, (ring_hom_complex_iff_lem_2 aux_sym_1247 c0 aux_sym_10718 m).2 ⟨β, rfl, fun _ _ => rfl⟩,
      rfl, (h.aux_sym_47 aux_sym_1247 t m).symm, fun N o => (aux_iff_lem_342.1 (q N o)).symm ▸ t.aux_sym_27 N⟩
  · rintro σ _ _ u ⟨c, τ, τ', w, e, rfl, rfl, a⟩
    obtain ⟨w', e', q⟩ := e.aux_decl_130 aux_sym_1247 c0 aux_sym_1654
    obtain ⟨u', a'⟩ := e'.aux_lem_19315 aux_sym_1247 c0 aux_sym_1654 h.toAuxStruct24
    have k : ∀ N, 0 < N → aux_sym_3459 N (u' N) * aux_sym_3459 N (u N) = 1 := fun N o =>
      aux_sym_6157.aux_lem_361 (h.aux_sym_3339 o) (mul_one 1) (q N o ▸ (a' N o).mul (a N o)) .aux_sym_62
    refine ⟨u', ⟨aux_iff_lem_342.2 ?_, _, _, w', e', rfl, rfl, a'⟩, fun N o => aux_iff_lem_342.2 (by rw [map_mul, k N o, map_one])⟩
    rw [map_one, ← k 3 three_pos, aux_iff_lem_342.1 c, map_one, mul_one]
  · rintro σ σ' _ _ _ u u' ⟨c, τ, τ', w, e, rfl, rfl, a⟩ ⟨c', x, τ'', w', e', q, rfl, a'⟩
    obtain rfl := h.bij.2.1 (e.aux_sym_208 aux_sym_1247).2 (e'.aux_sym_208 aux_sym_1247).1 q
    exact ⟨aux_iff_lem_342.2 (by rw [map_mul, aux_iff_lem_342.1 c, aux_iff_lem_342.1 c', map_one, mul_one]), _, _, _, e.mul aux_sym_1247 c0 aux_sym_10718 aux_sym_1654 e', rfl, rfl,
      fun N o => by rw [map_mul, map_mul]; exact (a' N o).mul (a N o)⟩
  · rintro M σ _ _ u o d ⟨c, τ, τ', w, e, rfl, rfl, a⟩ _ m₀
    obtain ⟨x, m, rfl⟩ := h.bij.2.2 m₀
    obtain ⟨x', w', e', q⟩ := e.aux_decl_350 aux_sym_1654 o m
    obtain ⟨u', a'⟩ := e'.aux_lem_19315 aux_sym_1247 c0 aux_sym_1654 h.toAuxStruct24
    have k := aux_iff_lem_342.2 (un e o (q ▸ a' M o) (a M o))
    refine ⟨_, u', ⟨aux_iff_lem_342.2 ?_, _, _, w', e', rfl, rfl, a'⟩, k⟩
    rw [co e' a' 3 M o d, ← aux_iff_lem_342.1 c, co e a 3 M o d]
    exact aux_iff_lem_342.1 fun i j => (Int.natCast_dvd_natCast.2 d).trans (k i j)
  · have e := aux_sym_9407.aux_decl_157 aux_sym_1247 m
    obtain ⟨u, a⟩ := e.aux_lem_19315 aux_sym_1247 c0 aux_sym_1654 h.toAuxStruct24
    exact ⟨u, ⟨aux_iff_lem_342.2 (un e three_pos (a 3 three_pos) (by rw [aux_sym_4059.1 c, map_one, map_one]; exact .aux_sym_62)), _, _, v, e, rfl, rfl, a⟩,
      fun N o => aux_iff_lem_72.1 (a N o)⟩

end aux_sym_6671.aux_sym_2902.AuxNs2056
