import Proofs.IntermediateField.IntermediateFieldPolyMatrixMem4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3199.aux_sym_8546
open Matrix Finset aux_sym_6671.AuxNs5964 aux_sym_6671.L aux_sym_6671.aux_sym_3199.A Polynomial
open aux_sym_4504 (AuxNs6081)
open aux_sym_4504.H (aux_sym_676 aux_sym_8633 aux_sym_297)
open E (AuxStruct297)
section
variable {n m : ℕ} {R : Type} [Field R] [CharZero R] {L : MatrixSumStruct n} {L' : MatrixSumStruct m} {v : aux_sym_3583 n R}
abbrev aux_sym_7848 (R : Type) [Field R] [CharZero R] (A : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) R := A.map (Rat.castHom R)
theorem aux_decl_782 (h : ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ v = 0) : v = 0 :=
  _root_.funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun (h φ) i
theorem aux_eq_lem_13155 (φ : R →ₗ[ℚ] ℚ) (A : Matrix (Fin m) (Fin n) ℚ) (v : aux_sym_3583 n R) : φ ∘ (aux_sym_7848 R A *ᵥ v) = A *ᵥ (φ ∘ v) := _root_.funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem eq_of_linear_map_lem_71 (φ : R →ₗ[ℚ] ℚ) (v : aux_sym_3583 n R) (a : aux_sym_3583 n ℚ) : φ ∘ (ad L R v *ᵥ aux_sym_2124 R a) = ad L ℚ (φ ∘ v) *ᵥ a := by
  rw [aux_eq_lem_10312, aux_eq_lem_10312 _ a, ← aux_eq_lem_13155, aux_sym_7848, aux_decl_282]
  exact _root_.funext fun _ => map_neg φ _
theorem eq_of_matrix_lem_36 (A : Matrix (Fin m) (Fin n) ℚ) (a : aux_sym_3583 n ℚ) : aux_sym_7848 R A *ᵥ aux_sym_2124 R a = aux_sym_2124 R (A *ᵥ a) := (eq_of_matrix_ring_hom_lem_2 (Rat.castHom R) A a).symm
theorem aux_eq_lem_1576 {A B : Matrix (Fin m) (Fin n) R} (h : ∀ a, A *ᵥ aux_sym_2124 R a = B *ᵥ aux_sym_2124 R a) : A = B := Matrix.ext fun i j => by
  simpa [mulVec, dotProduct, aux_sym_2124, Pi.single_apply, apply_ite] using congrFun (h (Pi.single j 1)) i
theorem aux_eq_lem_11786 (a b : aux_sym_3583 n ℚ) : aux_sym_2124 R (a + b) = aux_sym_2124 R a + aux_sym_2124 R b := _root_.funext fun _ => Rat.cast_add _ _
theorem eq_of_matrix_lem_476 {α : Matrix (Fin m) (Fin n) ℚ} (h : ∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α) (v : aux_sym_3583 n R) :
    aux_sym_7848 R α * ad L R v = ad L' R (aux_sym_7848 R α *ᵥ v) * aux_sym_7848 R α := aux_eq_lem_1576 fun a => sub_eq_zero.1 (aux_decl_782 fun φ => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, eq_of_matrix_lem_36, show ∀ a b : aux_sym_3583 m R, φ ∘ (a - b) = φ ∘ a - φ ∘ b from fun _ _ =>
    _root_.funext fun _ => map_sub φ _ _, aux_eq_lem_13155, eq_of_linear_map_lem_71, eq_of_linear_map_lem_71, aux_eq_lem_13155, mulVec_mulVec, h, mulVec_mulVec, sub_self])
theorem aux_lem_13223 (v : aux_sym_3583 n R) : ∃ ω : aux_sym_3583 n R →ₗ[R] R, v ≠ 0 → ∀ t s, ad L R t *ᵥ v = s • v → ω t = s := by
  by_cases h : v = 0
  · exact ⟨0, fun k => (k h).elim⟩
  obtain ⟨j, k⟩ := Function.ne_iff.1 h
  exact ⟨(v j)⁻¹ • LinearMap.proj j ∘ₗ (-(ad L R v).mulVecLin), fun _ t s e => by
    show (v j)⁻¹ * (-(ad L R v *ᵥ t)) j = s
    rw [← aux_eq_lem_10312, e, Pi.smul_apply, smul_eq_mul, mul_comm, mul_inv_cancel_right₀ k]⟩
end
variable {D D' : AuxStruct54} {U V 𝔱 : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ} {δ : aux_sym_5046 D.n ℚ} {v w : aux_sym_3583 D.n ℂ}
theorem aux_lem_28480 (h : U ≤ D.aux_sym_5619 V) : V ≤ D.aux_sym_5619 U := fun a p => aux_iff_lem_1823.2 fun b q => by rw [aux_eq_lem_10312, aux_iff_lem_1823.1 (h q) a p, neg_zero]
theorem aux_le_lem_7581 (a : U ≤ D.aux_sym_5619 U) (b : V ≤ D.aux_sym_5619 V) (c : U ≤ D.aux_sym_5619 V) : U ⊔ V ≤ D.aux_sym_5619 (U ⊔ V) :=
  sup_le (aux_lem_28480 (sup_le a (aux_lem_28480 c))) (aux_lem_28480 (sup_le c b))
theorem aux_lem_24617 : D.Sub (D.aux_sym_5619 U) := fun a p b q => aux_iff_lem_1823.2 fun c r => by
  rw [aux_sym_211, aux_iff_lem_1823.1 p c r, aux_iff_lem_1823.1 q c r, aux_eq_zero_lem_1359, zero_mulVec, mulVec_zero, add_zero]
theorem aux_lem_27600 (h : U ≤ V) : aux_sym_13 U ≤ aux_sym_13 V := fun _ p => aux_lem_3956.2 fun φ => h (aux_lem_3956.1 p φ)
theorem complex_mem_lem_55 {a} (h : a ∈ U) : aux_sym_2124 ℂ a ∈ aux_sym_13 U := Submodule.subset_span ⟨a, h, rfl⟩
theorem aux_lem_30431 : aux_sym_13 (U ⊔ V) ≤ aux_sym_13 U ⊔ aux_sym_13 V := aux_lem_4604 fun _ h => by
  obtain ⟨a, p, b, q, rfl⟩ := Submodule.mem_sup.1 h
  exact aux_eq_lem_11786 (R := ℂ) a b ▸ Submodule.add_mem_sup (complex_mem_lem_55 p) (complex_mem_lem_55 q)
theorem complex_eq_zero_lem_23 (h : U ≤ D.aux_sym_5619 V) (a : v ∈ aux_sym_13 V) (b : w ∈ aux_sym_13 U) : ad D.L ℂ v *ᵥ w = 0 :=
  aux_lem_4604 (W := LinearMap.ker (ad D.L ℂ v).mulVecLin) (fun c p => aux_decl_782 fun φ => (eq_of_linear_map_lem_71 φ v c).trans (aux_iff_lem_1823.1 (h p) _ (aux_lem_3956.1 a φ))) b
theorem aux_lem_1505 (h : ad D.L ℂ v *ᵥ w = 0) : Commute (ad D.L ℂ v) (ad D.L ℂ w) := sub_eq_zero.1 (by rw [← aux_eq_lem_5927, h, aux_eq_zero_lem_1359])
theorem aux_lem_29013 (h : D.aux_sym_1508 U = ⊥) : U ≤ D.aux_sym_5619 U := fun a p => aux_iff_lem_1823.2 fun b q => h.le (Submodule.subset_span ⟨b, q, a, p, rfl⟩)
theorem aux_lem_11769 (mt : AuxNs6081 D 𝔱 x) : D.aux_sym_3590 x :=
  have l : D.aux_decl_364 x ≤ 𝔱 := sInf_le mt.1.2
  ⟨mt.1.1, Submodule.span_eq_bot.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact (mt.2 b).1 (l q) a (l p))⟩
def AuxNs14 (x : aux_sym_3583 D.n ℝ) (W : aux_sym_10453 D.n ℂ) : Prop := W ≤ aux_sym_13 (D.aux_decl_364 x) ∧ ∀ (ι : Type) [Fintype ι] (m : ι → ℚ) (w : ι → aux_sym_3583 D.n ℂ)
  (ω : ι → aux_sym_3583 D.n ℂ →ₗ[ℂ] ℂ), (∀ i, m i ≠ 0 → w i ≠ 0 ∧ ∀ z ∈ aux_sym_13 (D.aux_decl_364 x), ad D.L ℂ z *ᵥ w i = ω i z • w i) →
    W ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω i) → aux_sym_13 (D.aux_decl_364 x) ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω i)
theorem aux_sym_4244 {W} (c : D.aux_sym_3590 x) (h : AuxNs5891 x W) : AuxNs14 x W := ⟨h.1, fun ι _ m w ω a b z p => by
  let e := (Fintype.equivFin {i // m i ≠ 0}).symm
  obtain ⟨d, A, -, d0, q, -⟩ := aux_sym_2902.aux_lt_lem_566 (fun j => m (e j)) (fun j => m (e j))
  have k : ∀ z, ∑ j, A j * ω (e j) z = d * (∑ i, (m i : ℂ) • ω i) z := fun z => by
    rw [LinearMap.sum_apply, mul_sum]
    refine Fintype.sum_of_injective (fun j => (e j).1) (Subtype.val_injective.comp e.injective) _ _ (fun i r => ?_) fun j => ?_
    · simp [show m i = 0 from by_contra fun s => r ⟨e.symm ⟨i, s⟩, by simp⟩]
    · have : (A j : ℂ) = d * m (e j) := by exact_mod_cast (congrFun q j : (A j : ℚ) = d * m (e j))
      rw [this, mul_assoc]; rfl
  have aux_sym_7081 : aux_sym_5578 x = D.aux_decl_364 x := inf_eq_left.2 (aux_lem_29013 c.2)
  have := h.2 _ A _ _ (fun j => aux_sym_7081 ▸ a _ (e j).2) (fun z p => by
    rw [k, sup_le b (aux_lem_4604 fun a r => by rw [c.2.le r]; exact (_root_.funext fun _ => Rat.cast_zero : aux_sym_2124 ℂ 0 = 0) ▸ zero_mem _) p.2, mul_zero]) z (aux_sym_7081 ▸ p)
  exact (mul_eq_zero.1 ((k z).symm.trans this)).resolve_left (Nat.cast_ne_zero.2 d0.ne')⟩
theorem both {l : ℕ} [Fact l.Prime] (aux_sym_6360 : auxDef_13449) (P : aux_sym_360 l) (aux_sym_8421 : aux_sym_2902.aux_sym_3388) (fin : auxDef_5734) {C : D.AuxNs171} {C' : D'.AuxNs171} {k k' : AuxStruct297} {y'}
    (h : C.AuxStruct101 k y) (h' : C'.AuxStruct101 k' y') {W} (H : ∀ σ g X g' X', aux_sym_9917 C y σ g X → aux_sym_9917 C' y' σ g' X' → P.j ∘ X' ∈ aux_sym_284 C' k' y' P → P.j ∘ X ∈ W) :
    aux_sym_284 C k y P ≤ W := by
  obtain ⟨E, f, a, b⟩ := deep aux_sym_6360 P aux_sym_8421 fin h'
  have := h.2.1
  rw [← aux_eq_lem_13660 aux_sym_6360 P (le_sup_left : k ≤ k ⊔ E)]
  refine aux_lem_3523.2 fun σ g X s r => ?_
  obtain ⟨g', X', r'⟩ := b σ fun c p => s c ((le_sup_right : E ≤ k ⊔ E) p)
  exact H σ g X g' X' r r' (aux_lem_3523.1 le_rfl σ g' X' (fun c p => s c ((le_sup_right : E ≤ k ⊔ E) (a p))) r')
def aux_sym_1158 (π : aux_sym_5046 D.n ℂ) : Prop := π * π = π ∧ ∀ σ : aux_sym_5908, (π.map σ)ᵀ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * (π.map σ).map (starRingEnd ℂ)
theorem aux_sym_288 (sep : auxDef_13919) (aux_sym_1524 : detNormAevalDef) (mt : AuxNs6081 D 𝔱 x) : ∃ (S : Finset ℂ) (f : ℂ → aux_sym_5046 D.n ℂ) (ω : ℂ → aux_sym_3583 D.n ℂ →ₗ[ℂ] ℂ) (r : ℂ → ℕ),
    ∑ b ∈ S, f b = 1 ∧ (∀ b ∈ S, f b ≠ 0 ∧ 0 < r b ∧ (f b).trace = r b ∧ ∀ t ∈ aux_sym_13 𝔱, ad D.L ℂ t * f b = ω b t • f b ∧
      f b * ad D.L ℂ t = ω b t • f b) ∧ ∀ T ⊆ S, aux_sym_1158 (∑ b ∈ T, f b) ∧ ∀ Z, (∀ b ∈ T, ∀ c ∈ S, c ∉ T → ∃ t ∈ aux_sym_13 𝔱, ω b t ≠ ω c t ∧
        Commute Z (ad D.L ℂ t)) → Commute (∑ b ∈ T, f b) Z := by
  obtain ⟨δ, sp, -⟩ := sep D 𝔱 x mt
  obtain ⟨ω, _, hω⟩ := tor mt sp
  have K := aux_sym_4504.H.aux_lem_3426 sp.2.2.1
  have fx : ∀ (R : Type) [Field R] [CharZero R] (t : aux_sym_3583 D.n R), (∀ φ : R →ₗ[ℚ] ℚ, φ ∘ t ∈ 𝔱) → aux_sym_7848 R δ *ᵥ t = t := fun R _ _ t p =>
    sub_eq_zero.1 (aux_decl_782 fun φ => (_root_.funext fun _ => map_sub φ _ _ : _ = φ ∘ _ - φ ∘ t).trans (by
      rw [aux_eq_lem_13155, sp.1.2.2 _ (p φ), sub_self]))
  have nm := (aux_sym_1524 D x mt.1.1 δ sp.1.1.1 sp.1.2.1 (fx ℝ x (aux_lem_33201.1 mt.1.2.2))).2.2.1
  have hm : aux_sym_10576 D.L (aux_sym_8633 ℂ δ) := eq_of_matrix_lem_476 sp.1.1.1
  have e1 : ∀ b, aux_sym_8633 ℂ δ * aux_sym_297 (aux_sym_676 δ) δ b = b • aux_sym_297 (aux_sym_676 δ) δ b := fun b => Matrix.ext_iff_mulVec.2 fun v => by
    rw [← mulVec_mulVec, K.aux_sym_7358, smul_mulVec]
  have e2 : ∀ b ∈ aux_sym_676 δ, ∀ c ∈ aux_sym_676 δ, aux_sym_297 (aux_sym_676 δ) δ b * aux_sym_297 (aux_sym_676 δ) δ c = if b = c then aux_sym_297 (aux_sym_676 δ) δ c else 0 := fun b p c q =>
    Matrix.ext_iff_mulVec.2 fun v => by
      rw [← mulVec_mulVec]
      split_ifs with s
      · exact aux_sym_4504.H.eq_of_complex_lem_257 p (s ▸ K.aux_sym_7358 _ v)
      · exact (aux_sym_4504.H.aeval_eq_of_poly_lem_2 (K.aux_sym_7358 c v) _).trans (by
          rw [coe_aeval_eq_eval, show eval c _ = 0 from Lagrange.eval_basis_of_ne (v := id) s q, zero_smul, zero_mulVec])
  have aux_sym_7858 : ∀ b ∈ aux_sym_676 δ, ∀ t ∈ aux_sym_13 𝔱, ad D.L ℂ t * aux_sym_297 (aux_sym_676 δ) δ b = ω b t • aux_sym_297 (aux_sym_676 δ) δ b ∧
      aux_sym_297 (aux_sym_676 δ) δ b * ad D.L ℂ t = ω b t • aux_sym_297 (aux_sym_676 δ) δ b := fun b p t q => by
    have c : Commute (ad D.L ℂ t) (aux_sym_297 (aux_sym_676 δ) δ b) := Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℂ _)
      ((hm t).trans (by rw [show aux_sym_8633 ℂ δ *ᵥ t = t from fx ℂ t (aux_lem_3956.1 q)])).symm
    rw [← c.eq, and_self]
    exact Matrix.ext_iff_mulVec.2 fun v => by rw [← mulVec_mulVec, (hω b p).1 t q _ (K.aux_sym_7358 b v), smul_mulVec]
  have cut : ∀ {p q : ℂ → aux_sym_5046 D.n ℂ} {Z : aux_sym_5046 D.n ℂ}, ∑ b ∈ aux_sym_676 δ, p b = 1 → ∑ b ∈ aux_sym_676 δ, q b = 1 → ∀ T ⊆ aux_sym_676 δ,
      (∀ b ∈ T, ∀ c ∈ aux_sym_676 δ, c ∉ T → p b * Z * q c = 0 ∧ p c * Z * q b = 0) → (∑ b ∈ T, p b) * Z = Z * ∑ b ∈ T, q b :=
    fun {p q Z} a a' T s h => by
      rw [← mul_one (_ * Z), ← a', ← sum_sdiff s, mul_add, ← one_mul (Z * _), ← a, ← sum_sdiff s, add_mul, ← mul_assoc, ← mul_assoc,
        add_left_inj, sum_mul _ _ Z, sum_mul _ _ Z, sum_mul_sum, sum_mul_sum, sum_eq_zero fun b u => sum_eq_zero fun c w =>
          (h b u c (mem_sdiff.1 w).1 (mem_sdiff.1 w).2).1, sum_eq_zero fun c w => sum_eq_zero fun b u =>
          (h b u c (mem_sdiff.1 w).1 (mem_sdiff.1 w).2).2]
  have z0 : ∀ {a b : ℂ} {Y : aux_sym_5046 D.n ℂ}, a ≠ b → a • Y = b • Y → Y = 0 := fun n e => by_contra fun h => n (smul_left_injective ℂ h e)
  refine ⟨aux_sym_676 δ, _, ω, fun b => Module.finrank ℂ (LinearMap.range (toLin' (aux_sym_297 (aux_sym_676 δ) δ b))), K.aux_sym_62, fun b p => ?_, fun T s =>
    ⟨⟨?_, fun σ => ?_⟩, fun Z h => cut K.aux_sym_62 K.aux_sym_62 T s fun b p c q n => ?_⟩⟩
  · obtain ⟨v, v0, e⟩ := aux_sym_4504.H.complex_ne_zero_lem_53 p
    have i := aux_sym_4504.H.eq_of_complex_lem_257 p e
    refine ⟨fun z => v0 (by rw [← i, z, zero_mulVec]), Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨v, v, i⟩, fun z =>
      v0 (congrArg Subtype.val z)⟩, ?_, aux_sym_7858 b p⟩
    rw [← trace_toLin'_eq]
    exact (LinearMap.IsIdempotentElem.isProj_range _ ((toLin'_mul _ _).symm.trans (by rw [e2 b p b p, if_pos rfl]))).trace
  · rw [sum_mul_sum]
    exact sum_congr rfl fun b p => (sum_congr rfl fun c q => e2 b (s p) c (s q)).trans (by rw [sum_ite_eq, if_pos p])
  · have mp : ∀ τ : ℂ →+* ℂ, ∑ b ∈ aux_sym_676 δ, τ.mapMatrix (aux_sym_297 (aux_sym_676 δ) δ b) = 1 ∧ ∀ b, aux_sym_8633 ℂ δ * τ.mapMatrix (aux_sym_297 (aux_sym_676 δ) δ b) =
        τ b • τ.mapMatrix (aux_sym_297 (aux_sym_676 δ) δ b) := fun τ => ⟨by rw [← map_sum, K.aux_sym_62, map_one], fun b => by
      rw [← show τ.mapMatrix (aux_sym_8633 ℂ δ) = aux_sym_8633 ℂ δ from Matrix.ext fun _ _ => map_ratCast τ _, ← map_mul, e1]
      exact Matrix.ext fun _ _ => map_mul τ _ _⟩
    obtain ⟨a1, a2⟩ := mp σ
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := mp ((starRingEnd ℂ).comp σ)
    have o := hm.aux_sym_9261 (g' := aux_sym_8633 ℂ δ⁻¹) (by rw [← map_mul, mul_nonsing_inv _ sp.1.2.1.isUnit, map_one])
    have k : ∀ b, ∀ c ∈ aux_sym_676 δ, b ≠ c → ((σ : ℂ →+* ℂ).mapMatrix (aux_sym_297 (aux_sym_676 δ) δ b))ᵀ * aux_sym_9261 D.L ℂ *
        ((starRingEnd ℂ).comp σ).mapMatrix (aux_sym_297 (aux_sym_676 δ) δ c) = 0 := fun b c q n => z0 (σ.injective.ne n) (by
      have u : σ c * starRingEnd ℂ (σ c) = 1 := by rw [Complex.mul_conj', nm _ (aux_decl_216 σ (aux_iff_lem_145.1 q))]; simp
      conv_rhs => rw [← o, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, a2, aux_sym_6691, transpose_smul, smul_mul_assoc, mul_smul_comm,
        smul_smul]
      rw [show σ c * ((starRingEnd ℂ).comp σ) c = 1 from u, one_smul, smul_mul_assoc]; rfl)
    have := cut (p := fun b => ((σ : ℂ →+* ℂ).mapMatrix (aux_sym_297 (aux_sym_676 δ) δ b))ᵀ) (by rw [← transpose_sum, a1, transpose_one]) aux_sym_8407 T s
      fun b p c q n => ⟨k b c q fun e => n (e ▸ p), k c b (s p) fun e => n (e ▸ p)⟩
    rwa [← transpose_sum, ← map_sum, ← map_sum] at this
  · obtain ⟨t, m, d, z⟩ := h b p c q n
    have k : ∀ b ∈ aux_sym_676 δ, ∀ c ∈ aux_sym_676 δ, ω b t ≠ ω c t → aux_sym_297 (aux_sym_676 δ) δ b * Z * aux_sym_297 (aux_sym_676 δ) δ c = 0 := fun b p c q d => z0 d (by
      rw [← mul_smul_comm (ω c t), ← (aux_sym_7858 c q t m).1, ← mul_assoc, mul_assoc _ Z (ad D.L ℂ t), z.eq, ← mul_assoc, (aux_sym_7858 b p t m).2,
        smul_mul_assoc, smul_mul_assoc])
    exact ⟨k b (s p) c q d, k c q b (s p) d.symm⟩

end aux_sym_6671.aux_sym_3199.aux_sym_8546
