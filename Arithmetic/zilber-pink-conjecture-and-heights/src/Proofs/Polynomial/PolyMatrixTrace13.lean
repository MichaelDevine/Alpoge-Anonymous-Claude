import Proofs.Matrix.MatrixTraceLinearMap6
import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe18

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix Complex aux_sym_9078 aux_sym_9078.AuxNs6879
open aux_sym_9078.aux_sym_7320 (AuxStruct297 aux_sym_3388 auxDef_7556 aux_sym_5360 aux_lem_9112)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} (k : AuxStruct297) (τ : aux_sym_3628 g) {N N' : ℕ}

def aux_sym_4898 (N : ℕ) : Set (AuxNs196 g ℤ) := {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ AuxNs1714 σ τ τ v ∧ AuxNs1940 3 (v 3) 1 ∧ w = v N}
def aux_sym_4312 (N : ℕ) : Subring (AuxNs196 g ℤ) := ((Subring.closure (aux_sym_4898 k τ N)).map (aux_sym_7793 N)).comap (aux_sym_7793 N)
variable {k τ}
theorem aux_mem_lem_2508 {x y : AuxNs196 g ℤ} (h : aux_sym_7793 N x = aux_sym_7793 N y) (m : y ∈ aux_sym_4312 k τ N) : x ∈ aux_sym_4312 k τ N := by
  rw [aux_sym_4312, Subring.mem_comap] at m ⊢; rwa [h]
theorem aux_lem_11150 {σ : ℂ ≃+* ℂ} {v : ℕ → AuxNs196 g ℤ} (s : ∀ a ∈ k, σ a = a) (h : AuxNs1714 σ τ τ v) (h3 : AuxNs1940 3 (v 3) 1)
    (h0 : 0 < N') (d : N ∣ N') : v N' ∈ aux_sym_4312 k τ N :=
  ⟨v N, Subring.subset_closure ⟨σ, v, s, h, h3, rfl⟩, aux_iff_lem_1224.1 (h.aux_sym_6375 N N' h0 d)⟩
theorem aux_le_lem_2086 (h0 : 0 < N') (d : N ∣ N') : aux_sym_4312 k τ N' ≤ aux_sym_4312 k τ N := by
  rintro x ⟨y, m, e⟩
  refine aux_mem_lem_2508 (aux_iff_lem_1224.1 ((aux_iff_lem_1224.2 e.symm).aux_sym_339 d)) (Subring.closure_le.2 ?_ m)
  rintro _ ⟨σ, v, s, h, h3, rfl⟩
  exact aux_lem_11150 s h h3 h0 d
theorem mem_of_ring_hom_complex_lem_2 (l1 : AuxNs382) {σ : ℂ ≃+* ℂ} {v : ℕ → AuxNs196 g ℤ} (s : ∀ a ∈ k, σ a = a) (h : AuxNs1714 σ τ τ v)
    (h3 : AuxNs1940 3 (v 3) 1) (h0 : 0 < N) : J (Fin g) ℤ * (v N)ᵀ * -J (Fin g) ℤ ∈ aux_sym_4312 k τ N := by
  obtain ⟨w, a, b⟩ := (iff_of_ring_hom_complex_lem_5.1 h).2.2.aux_decl_130 (aux_sym_3970 l1 h.tgt)
  obtain ⟨c, -, hc⟩ := h.mul N h0
  refine aux_mem_lem_2508 ?_ (zsmul_mem (aux_lem_11150 (σ := σ.symm) (fun x m => σ.symm_apply_eq.2 (s x m).symm)
    (iff_of_ring_hom_complex_lem_5.2 ⟨h.tgt, h.src, a⟩) (aux_iff_lem_1224.2 (by simpa [aux_iff_lem_1224.1 h3] using (b 3 three_pos).1)) h0 dvd_rfl) c)
  have e : c • w N = -J (Fin g) ℤ * (c • J (Fin g) ℤ) * w N := by
    rw [mul_smul_comm, neg_mul, J_squared, neg_neg, smul_mul_assoc, one_mul]
  rw [e, map_mul _ _ (w N), map_mul _ (-_), ← aux_iff_lem_1224.1 hc]
  simp only [map_mul, map_neg, mul_assoc, (b N h0).2, mul_one, mul_neg, neg_mul]
theorem aux_mem_lem_1395 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (h : τ ∈ aux_sym_5808 g) {x : AuxNs196 g ℤ} (m : x ∈ aux_sym_4312 k τ N) :
    ∃ B ∈ AddSubgroup.closure (aux_sym_4898 k τ N), AuxNs1940 N x B := by
  obtain ⟨y, m, e⟩ := m
  let S : Submonoid (AuxNs196 g ℤ) :=
    { carrier := aux_sym_4898 k τ N
      one_mem' := ⟨.refl ℂ, fun _ => 1, fun _ _ => rfl, by
        have := (aux_sym_1992 l1 aux_sym_1247 g).2 1 τ h (.inl fun i j => by simp)
        rwa [(aux_sym_1247 g).1, show aux_sym_345 (1 : aux_sym_5458 g).1 = 1 from matrix_eq_lem_14, ((aux_sym_1247 g).2.2.1 τ).1] at this, aux_iff_lem_1224.2 rfl, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨σ, v, s, a, b, rfl⟩ ⟨σ', v', s', a', b', rfl⟩
        exact ⟨_, _, fun x m => by rw [RingEquiv.trans_apply, s' x m, s x m], (aux_sym_1992 l1 aux_sym_1247 g).1 _ _ _ _ _ _ _ a' a,
          aux_iff_lem_1224.2 (by rw [map_mul, aux_iff_lem_1224.1 b, aux_iff_lem_1224.1 b', ← map_mul, mul_one]), rfl⟩ }
  have := Subring.mem_closure_iff.1 m
  rw [show Submonoid.closure (aux_sym_4898 k τ N) = S from S.closure_eq] at this
  exact ⟨y, this, aux_iff_lem_1224.2 e.symm⟩

theorem aux_sym_302 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_6849 : aux_sym_11004) (a1 : auxDef_7294) {X : ℕ} {𝔩 : Lie g} {k' : AuxStruct297}
    (aux_sym_2730 : k ≤ k') (H : ∀ (τ : aux_sym_3628 (aux_sym_11009 g)) (𝔩 : Lie (aux_sym_11009 g)), (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → ringHomComplexDef_22 σ τ) → AuxNs458 𝔩 τ → 𝔩 ≤ aux_sym_9078.aux_decl_364 τ →
      ∃ N ≤ X, AuxNs313 (𝔩 : Set (AuxNs196 (aux_sym_11009 g) ℚ)) N)
    (o : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → ∃ v, AuxNs1714 σ τ τ v ∧ AuxNs1940 3 (v 3) 1)
    (t : AuxNs458 𝔩 τ) (m : 𝔩 ≤ aux_sym_9078.aux_decl_364 τ) (h0 : 0 < N) :
    ∃ b, 0 < b ∧ b ≤ X ∧ ∀ A, aux_sym_345 A ∈ 𝔩 → b • A ∈ aux_sym_4312 k τ N := by
  obtain ⟨α, a0, a2, a3, aux_sym_6438⟩ := aux_lem_12047 (aux_sym_4312 k τ N) h0 fun x => aux_mem_lem_2508 (aux_iff_lem_1224.1 (aux_sym_4059.2 ⟨x, (zero_add _).symm⟩)) (zero_mem _)
  obtain ⟨t1, t2⟩ := complex_le_lem_2 (aux_sym_2 g) aux_sym_3490 (fun i => (i, .inl 0)) t
  obtain ⟨c1, c2, aux_sym_10146⟩ := aux_sym_6849 _ α a0
  obtain ⟨h_step_24355, aux_sym_4629⟩ := c1 (𝔩.map (aux_sym_5214 (aux_sym_2 g)))
  have u := SymplecticGroup.symplectic_det a0
  have back : ∀ Y ∈ h_step_24355, ∃ Y₀ ∈ 𝔩, α * aux_decl_102 (aux_sym_2758 (aux_sym_2 g)) ℚ Y₀ * α⁻¹ = Y := fun Y y => by
    have e : α * (α⁻¹ * Y * α) * α⁻¹ = Y := by
      rw [← mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    obtain ⟨Y₀, aux_sym_3129, aux_sym_2778⟩ := (aux_sym_4629 _).2 (e ▸ y)
    exact ⟨Y₀, aux_sym_3129, by rw [← e, ← aux_sym_2778]; rfl⟩
  obtain ⟨b, aux_sym_8407, aux_sym_3389, aux_sym_6691⟩ := H (complexDef_601 α (aux_decl_102 (aux_sym_2 g) ℂ τ)) h_step_24355 (fun σ s => by
      obtain ⟨v, aux_sym_6589, h3⟩ := o σ s
      replace s := fun a m => s a (aux_sym_2730 m)
      refine aux_sym_369 l1 aux_sym_1247 a1 (complex_of_ring_hom_lem_2 (aux_sym_2 g) l1 aux_sym_6589) a0 h0 fun N' p d => ?_
      rw [aux_eq_lem_4052]
      exact a2 _ (aux_lem_11150 s aux_sym_6589 h3 p d) (aux_le_lem_2086 p d (mem_of_ring_hom_complex_lem_2 l1 s aux_sym_6589 h3 p)))
    (((aux_sym_10146 _ _ aux_sym_4629).2.2 _ t1.1.1).2.1 t1) fun Y y => by
      obtain ⟨Y₀, aux_sym_3129, rfl⟩ := back Y y
      exact ((c2 _ t1.1.1).1 _).1 (t2 m ⟨Y₀, aux_sym_3129, rfl⟩)
  refine ⟨b, aux_sym_3389, aux_sym_8407, fun A hA => ?_⟩
  obtain ⟨A', e⟩ := aux_sym_6438 A
  obtain ⟨B, p, q⟩ := aux_sym_6691 A'
  obtain ⟨Y₀, aux_sym_3129, aux_sym_2778⟩ := back _ p
  obtain ⟨w, aux_sym_3055, rfl⟩ := a3 Y₀ (aux_sym_2778 ▸ of_matrix_lem_47 B)
  have : b • A = Fintype.card (aux_sym_7328 g) • w := by
    refine aux_lem_11936 ?_
    rw [eq_of_matrix_lem_325, eq_of_matrix_lem_325]
    refine sub_eq_zero.1 (aux_sym_5360 aux_sym_10256 t.1 _ (sub_mem (𝔩.smul_mem _ hA) (𝔩.smul_mem _ aux_sym_3129)) fun Y y => ?_)
    have := q _ ((aux_sym_4629 _).1 ⟨Y, y, rfl⟩)
    change ((_ - _) * (α * aux_decl_102 (aux_sym_2758 (aux_sym_2 g)) ℚ Y * α⁻¹)).trace = 0 at this
    rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, e, ← aux_sym_2778, ← mul_assoc, trace_mul_comm _ α⁻¹, mul_assoc _ α⁻¹,
      nonsing_inv_mul_cancel_left _ _ u, mul_assoc α, nonsing_inv_mul_cancel_left _ _ u, ← map_mul, trace_card_eq_of_matrix_lem] at this
    rw [sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc, trace_smul, trace_smul]
    exact this
  rw [this]; exact nsmul_mem aux_sym_3055 _

theorem complex_lem_213 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_5791 : aux_sym_10759) (aux_sym_5655 : AuxNs5713) (aux_sym_9088 : AuxNs5361) (aux_sym_6849 : aux_sym_11004) (aux_sym_407 : auxDef_9569)
    (base : aux_sym_9078.auxDef_369) (a1 : auxDef_7294) (aux_sym_7631 : aux_sym_9078.aux_sym_7375) (aux_sym_3338 : auxDef_7556) (c2 : aux_sym_2859.auxDef_11752) (f1 : aux_sym_2859.aux_sym_5369) (g : ℕ) :
    ∃ c : ℕ, ∀ (k : AuxStruct297) (τ : aux_sym_3628 g) (𝔩 : Lie g),
    (FiniteDimensional ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ v, AuxNs1714 σ τ τ v) → AuxNs458 𝔩 τ → 𝔩 ≤ aux_sym_9078.aux_decl_364 τ →
      ∃ b : ℕ, b ≤ (Module.finrank ℚ k + 2) ^ c ∧ AuxNs313 (𝔩 : Set (AuxNs196 g ℚ)) b ∧ ∀ A, aux_sym_345 A ∈ 𝔩 → ∀ N, 0 < N →
        ∃ B ∈ AddSubgroup.closure (aux_sym_4898 k τ N), AuxNs1940 N (b • A) B := by
  have aux_sym_8421 := aux_sym_9078.aux_sym_7320.T.aux_sym_8421 aux_sym_1247 aux_sym_3338 f1
  obtain ⟨c, d1⟩ := den aux_sym_3490 aux_sym_5791 aux_sym_5655 aux_sym_9088 aux_sym_407 base aux_sym_8421 aux_sym_7631 g
  obtain ⟨e, d2⟩ := den aux_sym_3490 aux_sym_5791 aux_sym_5655 aux_sym_9088 aux_sym_407 base aux_sym_8421 aux_sym_7631 (aux_sym_11009 g)
  obtain ⟨C, d3⟩ := finrank_ring_hom_le_lem_4 l1 aux_sym_1247 base a1 aux_sym_3338 c2 f1 g
  obtain ⟨c', hc⟩ := aux_decl_11 ((Polynomial.C C * Polynomial.X + 2) ^ e)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  refine ⟨c' + c, fun k τ 𝔩 ⟨f, o⟩ t m => ?_⟩
  have sf : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ringHomComplexDef_22 σ τ := fun σ s => by
    obtain ⟨v, aux_sym_6589⟩ := o σ s
    exact ⟨τ, v, 1, aux_sym_6589, by rw [(aux_sym_1247 g).1, show aux_sym_345 (1 : aux_sym_5458 g).1 = 1 from matrix_eq_lem_14, ((aux_sym_1247 g).2.2.1 τ).1]⟩
  obtain ⟨n, n1, n0, aux_sym_6544⟩ := d1 k τ 𝔩 f sf t m
  obtain ⟨k', aux_sym_5336, aux_sym_5555, aux_sym_3657, o'⟩ := d3 k τ {τ} f fun σ s => by simpa only [Finset.mem_singleton, ringHomComplexDef_22] using sf σ s
  rw [Finset.card_singleton, mul_one] at aux_sym_3657
  obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ : ∃ b, 0 < b ∧ b ≤ (Module.finrank ℚ k + 2) ^ c' ∧
      ∀ N, 0 < N → ∀ A, aux_sym_345 A ∈ 𝔩 → b • A ∈ aux_sym_4312 k τ N := by
    by_contra! hn
    choose! F aux_sym_849 A hA hF using hn
    have p : 0 < ∏ b ∈ Finset.Icc 1 ((Module.finrank ℚ k + 2) ^ c'), F b :=
      Finset.prod_pos fun b h => aux_sym_849 b (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
    obtain ⟨b, aux_sym_3389, aux_sym_8407, aux_sym_6691⟩ := aux_sym_302 l1 aux_sym_1247 aux_sym_3490 aux_sym_10256 aux_sym_6849 a1 aux_sym_5336 (fun τ 𝔩 => d2 k' τ 𝔩 aux_sym_5555) o' t m p
    replace aux_sym_8407 := aux_sym_8407.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right aux_sym_3657 2) e).trans (hc _))
    exact hF b aux_sym_3389 aux_sym_8407 (aux_le_lem_2086 p (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨aux_sym_3389, aux_sym_8407⟩)) (aux_sym_6691 _ (hA b aux_sym_3389 aux_sym_8407)))
  refine ⟨b * n, by rw [pow_add]; exact Nat.mul_le_mul aux_sym_8407 n1, ⟨by positivity, fun A => ?_⟩, fun A a N h0 =>
    aux_mem_lem_1395 l1 aux_sym_1247 t.1.1 ?_⟩
  · obtain ⟨B, p, q⟩ := aux_sym_6544 (b • A)
    refine ⟨B, p, fun Y y => ?_⟩
    rw [← q Y y, show aux_sym_345 (b • A) = _ from eq_of_matrix_lem_325 b A, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]; rfl
  · rw [mul_comm, mul_smul]; exact nsmul_mem (aux_sym_6691 N h0 A a) _

end aux_sym_6671.aux_sym_4958
