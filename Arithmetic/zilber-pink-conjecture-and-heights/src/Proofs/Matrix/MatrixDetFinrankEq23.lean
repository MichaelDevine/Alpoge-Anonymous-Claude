import Proofs.Padic.PadicMatrixSubmodule10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs199
open Matrix AuxNs6770
open L (aux_sym_10576 aux_sym_5248 aux_eq_lem_10312)
variable {n : ℕ} {L : MatrixSumStruct n} {K : Type} [Field K] {T S : Submodule K (aux_sym_3583 n K)} {A B e f f' g g' : aux_sym_5046 n K}
section
variable (R : AuxNs2394 L T)
theorem aux_sym_874 (i) (y : aux_sym_3583 n K) : ∃ c : K, R.π i *ᵥ y = c • R.z i :=
  (Submodule.mem_span_singleton.1 ((R.dec y).2 i)).imp fun _ h => h.symm
theorem aux_eq_lem_2685 {s} (m : s ∈ T) (y : aux_sym_3583 n K) : ad L K s *ᵥ y = ∑ i, R.α i s • R.π i *ᵥ y := by
  have e := (R.aux_sym_7358 s m).1 _ (R.dec y).1
  rw [mulVec_sub, sub_eq_zero, mulVec_sum] at e
  refine e.trans (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨c, h⟩ := aux_sym_874 R i y
  rw [h, mulVec_smul, ((R.aux_sym_7358 s m).2 i).1, smul_comm]
theorem aux_eq_lem_708 {s} (m : s ∈ T) (j) (y : aux_sym_3583 n K) : R.π j *ᵥ ad L K s *ᵥ y = R.α j s • R.π j *ᵥ y := by
  rw [aux_eq_lem_2685 R m, mulVec_sum, Finset.sum_eq_single j (fun i _ d => ?_) (by simp)]
  · obtain ⟨c, h⟩ := aux_sym_874 R j y
    rw [h, mulVec_smul, mulVec_smul, (R.aux_sym_3763 j).2.1]
  · obtain ⟨c, h⟩ := aux_sym_874 R i y
    rw [h, mulVec_smul, mulVec_smul, (R.aux_sym_3763 i).2.2.1 j d.symm, smul_zero, smul_zero]
theorem aux_sym_105 [CharZero K] (i) : ∃ s ∈ T, R.α i s ≠ 0 :=
  ⟨_, (R.co i).1, by rw [((R.co i).2.2 i).1, (R.co i).2.1]; norm_num⟩
variable [CharZero K] (a : ∀ s ∈ T, A * ad L K s = ad L K s * A)
include a
theorem aux_sym_215 (i) : ∃ c : K, A *ᵥ R.z i = c • R.z i := by
  have k : ∀ s ∈ T, ad L K s *ᵥ A *ᵥ R.z i = R.α i s • A *ᵥ R.z i := fun s m => by
    rw [mulVec_mulVec, ← a s m, ← mulVec_mulVec, ((R.aux_sym_7358 s m).2 i).1, mulVec_smul]
  obtain ⟨s, m, d⟩ := aux_sym_105 R i
  have e := (k s m).symm.trans (aux_eq_lem_2685 R m _)
  rw [Finset.sum_eq_single i (fun j _ q => ?_) (by simp)] at e
  · exact (aux_sym_874 R i _).imp fun _ h => (smul_right_injective _ d e).trans h
  · refine smul_eq_zero_of_right _ (by_contra fun z => q (R.inj j i fun s m => smul_left_injective K z ?_))
    exact (aux_eq_lem_708 R m j _).symm.trans (by rw [k s m, mulVec_smul])
include R
theorem tor : ∀ s ∈ T, A *ᵥ s ∈ T := fun y u => by
  have := (R.dec (A *ᵥ y)).1
  rwa [Finset.sum_eq_zero fun j _ => ?_, sub_zero] at this
  obtain ⟨s, m, d⟩ := aux_sym_105 R j
  have e := aux_eq_lem_708 R m j (A *ᵥ y)
  rw [mulVec_mulVec y, ← a s m, ← mulVec_mulVec, (R.aux_sym_7358 s m).1 y u, mulVec_zero, mulVec_zero] at e
  exact (smul_eq_zero.1 e.symm).resolve_left d
theorem aux_lem_290 (b : aux_sym_10576 L B) (t : ∀ s ∈ T, B *ᵥ s = s) : A * B = B * A := ext_iff_mulVec.2 fun y => by
  have m := (R.dec y).1
  rw [← sub_add_cancel y (∑ i, R.π i *ᵥ y), mulVec_add, mulVec_add, mulVec_sum, mulVec_sum, ← mulVec_mulVec, ← mulVec_mulVec,
    t _ m, t _ (tor R a _ m)]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨c, h⟩ := aux_sym_874 R i y
  obtain ⟨c₁, h₁⟩ := aux_sym_215 R a i
  obtain ⟨c₂, h₂⟩ := aux_sym_215 R (A := B) (fun s u => by rw [b s, t s u]) i
  simp only [h, ← mulVec_mulVec, mulVec_smul, h₁, h₂]
  rw [smul_comm c₁]
end
theorem aux_lem_13674 {h : aux_sym_3583 n K} (a : aux_sym_10576 L A) (t : A *ᵥ h = h) (i) : lo L h i ≤ (lo L h i).comap A.mulVecLin :=
  iSup₂_le fun j q x m => (le_iSup₂_of_le (f := fun j (_ : j ≤ i) => wt L h j) j q le_rfl : wt L h j ≤ lo L h i)
    (Module.End.mem_eigenspace_iff.2 (show ad L K h *ᵥ A *ᵥ x = (j : K) • A *ᵥ x by
      conv_lhs => rw [← t, ← a.aux_sym_1028, show ad L K h *ᵥ x = (j : K) • x from Module.End.mem_eigenspace_iff.1 m, mulVec_smul]))
theorem aux_sym_4428 {v : Val K} {h w : aux_sym_3583 n K} {r : ℝ} (p : 0 ≤ r) (N : ∀ i, aux_sym_7087 v r (lo L w i) (lo L h i) ∧ aux_sym_7087 v r (lo L h i) (lo L w i))
    {k : GL (Fin n) K} (a : k ∈ aux_sym_10459 L v 1) (t : k ∈ aux_decl_371 w) : k ∈ aux_sym_7328 L v h r := by
  have H : ∀ k : GL (Fin n) K, k ∈ aux_sym_10459 L v 1 → k ∈ aux_decl_371 w → aux_sym_8736 v 1 k.1 ∧ ∀ i, ∀ x ∈ lo L h i, ∀ s, 0 ≤ s → AuxNs34 v s x →
      ∃ y ∈ lo L h i, AuxNs34 v s y ∧ AuxNs34 v (|r| * s) (k.1 *ᵥ x - y) := fun k a t => ⟨a.2.1.1, fun i x m s q b => by
    have c : aux_sym_8736 v 1 k.1 := a.2.1.1
    obtain ⟨y, aux_sym_2778, y2, h_step_28263⟩ := (N i).2 x m s q b
    obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := (N i).1 (k.1 *ᵥ y) (aux_lem_13674 (aux_iff_lem_718.1 a.1).1 (aux_iff_lem_665.1 t) i aux_sym_2778) s q
      (one_mul s ▸ c.aux_sym_317 y2 one_pos.le q)
    refine ⟨z, aux_sym_7014, aux_sym_619, ?_⟩
    rw [abs_of_nonneg p, show k.1 *ᵥ x - z = k.1 *ᵥ (x - y) + (k.1 *ᵥ y - z) by rw [mulVec_sub]; abel]
    exact AuxNs34.add (one_mul (r * s) ▸ c.aux_sym_317 h_step_28263 one_pos.le (mul_nonneg p q)) aux_sym_2634⟩
  exact ⟨H k a t, H k⁻¹ (inv_mem a) (inv_mem t)⟩
theorem aux_sym_3679 {v : Val K} {r : ℝ} (p : 0 ≤ r) (P : Submodule K (aux_sym_3583 n K)) : aux_sym_7087 v r P P := fun x m s q b =>
  ⟨x, m, b, fun i => by simpa using mul_nonneg p q⟩

variable (L S) in
def aux_sym_4396 (f : aux_sym_5046 n K) : Prop := f * f = f ∧ fᵀ * aux_sym_9261 L K = aux_sym_9261 L K * f ∧ (∀ x, f *ᵥ x ∈ S) ∧
  ∀ a ∈ S, f * ad L K a * f = ad L K a * f
variable (L S) in
def aux_sym_10920 (f : aux_sym_5046 n K) : Prop := aux_sym_4396 L S f ∧ f ≠ 0 ∧ ∀ f', aux_sym_4396 L S f' → f * f' = 0 ∨ f' * f = f
theorem aux_sym_4396.aux_sym_4629 (w : aux_sym_4396 L S f) (i : g * g' = 1) (i' : g' * g = 1) (a : aux_sym_10576 L g) (s : ∀ x ∈ S, g *ᵥ x ∈ S) (s' : ∀ x ∈ S, g' *ᵥ x ∈ S) :
    aux_sym_4396 L S (g * f * g') := by
  have c : ∀ X : aux_sym_5046 n K, g' * (g * X) = X := fun X => by rw [← mul_assoc, i', one_mul]
  have aux_sym_5336 : gᵀ * aux_sym_9261 L K = aux_sym_9261 L K * g' := by conv_rhs => rw [← a.aux_sym_9261 i, mul_assoc, i, mul_one]
  have aux_sym_5555 : g'ᵀ * aux_sym_9261 L K = aux_sym_9261 L K * g := by conv_rhs => rw [← (a.aux_decl_130 i).aux_sym_9261 i', mul_assoc, i', mul_one]
  refine ⟨?_, ?_, fun x => ?_, fun x m => ?_⟩
  · simp only [mul_assoc, c]
    rw [← mul_assoc f, w.1]
  · simp only [transpose_mul, mul_assoc, aux_sym_5336]
    rw [← mul_assoc fᵀ, w.2.1, mul_assoc, ← mul_assoc g'ᵀ, aux_sym_5555, mul_assoc]
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact s _ (w.2.2.1 _)
  · have t : ∀ Y, f * (ad L K (g' *ᵥ x) * (f * Y)) = ad L K (g' *ᵥ x) * (f * Y) := fun Y => by
      simp only [← mul_assoc, w.2.2.2 _ (s' x m)]
    have e := a.aux_eq_lem_13733 i (g' *ᵥ x)
    rw [mulVec_mulVec, i, one_mulVec] at e
    simp only [e, mul_assoc, c, t]
theorem aux_sym_10920.aux_sym_79 (m : aux_sym_10920 L S f) (Φ Ψ : aux_sym_5046 n K → aux_sym_5046 n K) (u : ∀ a b, Φ (a * b) = Φ a * Φ b) (z : ∀ a, Φ a = 0 ↔ a = 0)
    (i : ∀ a, Φ (Ψ a) = a) (h : ∀ a, aux_sym_4396 L S a → aux_sym_4396 L S (Φ a)) (h' : ∀ a, aux_sym_4396 L S a → aux_sym_4396 L S (Ψ a)) : aux_sym_10920 L S (Φ f) :=
  ⟨h _ m.1, mt (z f).1 m.2.1, fun a w => (m.2.2 _ (h' a w)).imp (fun e => by rw [← i a, ← u, z, e]) fun e => by rw [← i a, ← u, e]⟩
theorem aux_sym_10920.aux_sym_4629 (m : aux_sym_10920 L S f) (i : g * g' = 1) (i' : g' * g = 1) (a : aux_sym_10576 L g) (s : ∀ x ∈ S, g *ᵥ x ∈ S) (s' : ∀ x ∈ S, g' *ᵥ x ∈ S) :
    aux_sym_10920 L S (g * f * g') := by
  have c : ∀ X : aux_sym_5046 n K, g' * (g * X) = X := fun X => by rw [← mul_assoc, i', one_mul]
  have c' : ∀ X : aux_sym_5046 n K, g * (g' * X) = X := fun X => by rw [← mul_assoc, i, one_mul]
  exact m.aux_sym_79 (g * · * g') (g' * · * g) (fun _ _ => by simp only [mul_assoc, c])
    (fun x => ⟨fun e => by simpa only [mul_assoc, c, i', mul_one, mul_zero, zero_mul] using congrArg (g' * · * g) e,
      fun e => by simp only [e, mul_zero, zero_mul]⟩) (fun _ => by simp only [mul_assoc, c', i, mul_one])
    (fun _ w => w.aux_sym_4629 i i' a s s') fun _ w => w.aux_sym_4629 i' i (a.aux_decl_130 i) s' s
section
variable (σ : K ≃+* K)
theorem aux_eq_lem_12904 {m : ℕ} (A : Matrix (Fin m) (Fin n) K) (x : aux_sym_3583 n K) : A.map σ *ᵥ σ ∘ x = σ ∘ (A *ᵥ x) :=
  funext fun i => ((σ : K →+* K).map_mulVec A x i).symm
theorem aux_eq_lem_6798 (x : aux_sym_3583 n K) : ad L K (σ ∘ x) = (ad L K x).map σ := aux_eq_lem_10227 (σ : K →+* K) x
theorem aux_lem_16760 (x : aux_sym_3583 n K) : σ ∘ σ.symm ∘ x = x := funext fun _ => σ.apply_symm_apply _
theorem aux_lem_3792 (A B : aux_sym_5046 n K) : A.map σ * B.map σ = (A * B).map σ := (Matrix.map_mul (f := σ)).symm
variable (s : ∀ τ : K ≃+* K, ∀ x ∈ S, τ ∘ x ∈ S)
include s
theorem aux_sym_4396.map (w : aux_sym_4396 L S f) : aux_sym_4396 L S (f.map σ) := by
  have k : (aux_sym_9261 L K).map σ = aux_sym_9261 L K := Matrix.ext fun _ _ => map_intCast σ _
  refine ⟨by rw [aux_lem_3792, w.1], by rw [← k, ← transpose_map, aux_lem_3792, aux_lem_3792, w.2.1], fun x => ?_, fun x m => ?_⟩
  · rw [← aux_lem_16760 σ x, aux_eq_lem_12904]
    exact s _ _ (w.2.2.1 _)
  · rw [← aux_lem_16760 σ x, aux_eq_lem_6798, aux_lem_3792, aux_lem_3792, aux_lem_3792, w.2.2.2 _ (s _ _ m)]
theorem aux_sym_10920.map (m : aux_sym_10920 L S f) : aux_sym_10920 L S (f.map σ) := m.aux_sym_79 (·.map σ) (·.map σ.symm) (fun _ _ => (aux_lem_3792 σ _ _).symm)
  (fun _ => ⟨fun e => Matrix.ext fun i j => σ.map_eq_zero_iff.1 (congrFun₂ e i j), fun e => Matrix.ext fun i j => σ.map_eq_zero_iff.2 (congrFun₂ e i j)⟩)
  (fun _ => Matrix.ext fun _ _ => σ.apply_symm_apply _) (fun _ w => w.map σ s) fun _ w => w.map σ.symm s
end
theorem aux_lem_23816 (m : aux_sym_10453 L e) (w : aux_sym_4396 L S e) : aux_sym_10920 L S e := by
  obtain ⟨i, -, c, ⟨x, d⟩, m⟩ := m
  have aux_sym_2758 : ∀ y, e *ᵥ e *ᵥ y = e *ᵥ y := fun y => by rw [mulVec_mulVec, i]
  have k : ∀ {f : aux_sym_5046 n K}, aux_sym_4396 L S f → ∀ a ∈ S, ∀ y ∈ LinearMap.range f.mulVecLin, ad L K a *ᵥ y ∈ LinearMap.range f.mulVecLin :=
    fun {f} w a u _ ⟨y, q⟩ => ⟨ad L K a *ᵥ f *ᵥ y, by
      rw [← q, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, w.2.2.2 a u]⟩
  refine ⟨w, fun z => d (by rw [z, mul_zero]), fun f w' => (m (_ ⊓ LinearMap.range f.mulVecLin) inf_le_left fun a y u =>
    ⟨k w _ (w.2.2.1 a) y u.1, k w' _ (w.2.2.1 a) y u.2⟩).imp (fun z => ?_) fun z => ext_iff_mulVec.2 fun y => ?_⟩
  · refine (m (_ ⊓ ⨅ a, LinearMap.ker (ad L K (e *ᵥ a)).mulVecLin) inf_le_left fun a y u => ?_).elim
      (fun o => ext_iff_mulVec.2 fun y => ?_) fun o => (d (ext_iff_mulVec.2 fun y => ?_)).elim
    · rw [show ad L K (e *ᵥ a) *ᵥ y = 0 from (Submodule.mem_iInf _).1 u.2 a]
      exact zero_mem _
    · rw [zero_mulVec, ← mulVec_mulVec]
      refine o.le ⟨⟨_, rfl⟩, (Submodule.mem_iInf _).2 fun a => show ad L K (e *ᵥ a) *ᵥ e *ᵥ f *ᵥ y = 0 from ?_⟩
      have : ad L K (e *ᵥ a) *ᵥ f *ᵥ y = 0 := z.le ⟨by
        rw [aux_eq_lem_10312]
        exact neg_mem (k w _ (w'.2.2.1 y) _ ⟨a, rfl⟩), k w' _ (w.2.2.1 a) _ ⟨y, rfl⟩⟩
      rw [mulVec_mulVec, c _ (aux_sym_2758 a), ← mulVec_mulVec, this, mulVec_zero]
    · rw [zero_mulVec, ← mulVec_mulVec]
      exact (Submodule.mem_iInf _).1 (o.ge ⟨y, rfl⟩).2 x
  · obtain ⟨b, q⟩ := (z.ge ⟨y, rfl⟩).2
    rw [← mulVec_mulVec, ← show f *ᵥ b = e *ᵥ y from q, mulVec_mulVec, w'.1]
variable (d : (aux_sym_9261 L K).det ≠ 0)
include d
theorem swap (a : fᵀ * aux_sym_9261 L K = aux_sym_9261 L K * f) (a' : f'ᵀ * aux_sym_9261 L K = aux_sym_9261 L K * f') (e : f' * f = f) : f * f' = f :=
  ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_left_cancel (by
    rw [← mul_assoc, ← a, mul_assoc, ← a', ← mul_assoc, ← transpose_mul, e])
theorem aux_sym_10920.aux_sym_8686 (m : aux_sym_10920 L S f) (m' : aux_sym_10920 L S f') (q : f ≠ f') : f * f' = 0 := (m.2.2 f' m'.1).resolve_right fun e =>
  (m'.2.2 f m.1).elim (fun z => m.2.1 (e.symm.trans z)) fun e' => q ((swap d m.1.2.1 m'.1.2.1 e).symm.trans e')
theorem aux_lem_260 : LinearIndependent K (Subtype.val : {f // aux_sym_10920 L S f} → aux_sym_5046 n K) := linearIndependent_iff'.2 fun s c e i m => by
  have := congrArg (i.1 * ·) e
  simp only [Finset.mul_sum, mul_smul_comm, mul_zero] at this
  rw [Finset.sum_eq_single_of_mem i m fun j _ q => by rw [i.2.aux_sym_8686 d j.2 fun z => q (Subtype.ext z.symm), smul_zero], i.2.1.1] at this
  exact (smul_eq_zero.1 this).resolve_right i.2.2.1
theorem aux_sym_472 {Γ : Type} [Group Γ] (r : Γ →* aux_sym_5046 n K) (a : ∀ g, aux_sym_10576 L (r g)) (s : ∀ g, ∀ x ∈ S, r g *ᵥ x ∈ S) : ∃ Γ₀ : Subgroup Γ,
    Γ₀.index ≠ 0 ∧ Γ₀.index ≤ (Module.finrank K (aux_sym_5046 n K)).factorial ∧ ∀ g ∈ Γ₀, ∀ f, aux_sym_10920 L S f → f * r g = r g * f := by
  have i : ∀ g, r g * r g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  have i' : ∀ g, r g⁻¹ * r g = 1 := fun g => by rw [← map_mul, inv_mul_cancel, map_one]
  let act : MulAction Γ {f // aux_sym_10920 L S f} :=
    { smul := fun g f => ⟨r g * f.1 * r g⁻¹, f.2.aux_sym_4629 (i g) (i' g) (a g) (s g) (s _)⟩
      one_smul := fun f => Subtype.ext (show r 1 * f.1 * r 1⁻¹ = f.1 by rw [inv_one, map_one, one_mul, mul_one])
      mul_smul := fun g g' f => Subtype.ext (show r (g * g') * f.1 * r (g * g')⁻¹ = r g * (r g' * f.1 * r g'⁻¹) * r g⁻¹ by
        simp only [_root_.mul_inv_rev, map_mul, mul_assoc]) }
  have fin := (aux_lem_260 (S := S) d).finite
  have aux_sym_7222 := Fintype.ofFinite {f // aux_sym_10920 L S f}
  refine ⟨(MulAction.toPermHom Γ {f // aux_sym_10920 L S f}).ker, ?_, ?_, fun g m f u => ?_⟩
  · rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  · rw [Subgroup.index_ker]
    refine (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (Nat.card_perm.trans_le (Nat.factorial_le ?_))
    rw [Nat.card_eq_fintype_card]
    exact (aux_lem_260 d).fintype_card_le_finrank
  · have e : r g * f * r g⁻¹ = f := congrArg (fun p : Equiv.Perm {f // aux_sym_10920 L S f} => (p ⟨f, u⟩).1) (MonoidHom.mem_ker.1 m)
    conv_lhs => rw [← e, mul_assoc, i', mul_one]
end aux_sym_6671.aux_sym_6929.AuxNs199
