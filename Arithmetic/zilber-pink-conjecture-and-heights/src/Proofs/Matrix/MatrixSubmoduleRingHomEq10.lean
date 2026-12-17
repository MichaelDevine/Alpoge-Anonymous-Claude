import Proofs.Galois.GaloisIntermediateFieldNumberField56

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.aux_sym_2249
open Matrix aux_sym_6671.L
open aux_sym_2639 (aux_sym_6650)
open scoped Pointwise
variable {n : ℕ} {L : MatrixSumStruct n} {e g g' a : aux_sym_5046 n ℂ} {𝔰 h_step_12987 : aux_sym_6650 n ℂ}

theorem aux_sym_8328 {G : Type} [Group G] (H : Subgroup G) [H.FiniteIndex] (h : ∀ x, ∃ u, u * x * u⁻¹ ∈ H) : H = ⊤ := by
  classical
  haveI := Subgroup.fintypeQuotientOfFiniteIndex (H := H)
  have i : ∀ q : G ⧸ H, (H.comap (MulAut.conj q.out⁻¹).toMonoidHom).index = H.index := fun q =>
    Subgroup.index_comap_of_surjective _ (MulAut.conj _).surjective
  have d := Subgroup.pairwiseDisjoint_leftCoset_cover_of_sum_inv_index_eq_one (s := Finset.univ) (g := fun _ => 1)
    (H := fun q : G ⧸ H => H.comap (MulAut.conj q.out⁻¹).toMonoidHom) (Set.eq_univ_of_forall fun x => by
      obtain ⟨u, p⟩ := h x
      obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul H u⁻¹
      refine Set.mem_iUnion₂.2 ⟨(u⁻¹ : G), Finset.mem_univ _, ?_⟩
      simpa [e, mul_assoc] using mul_mem (mul_mem (inv_mem k.2) p) k.2) (by
      simp only [i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Nat.card_eq_fintype_card]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero))
  have m : ∀ q : G ⧸ H, q ∈ (Finset.univ.filter fun q : G ⧸ H => (H.comap (MulAut.conj q.out⁻¹).toMonoidHom).FiniteIndex : Set _) :=
    fun q => Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨(i q).trans_ne Subgroup.FiniteIndex.index_ne_zero⟩⟩
  refine (Subgroup.eq_top_iff' H).2 fun x => ?_
  simpa using QuotientGroup.eq.1 (by_contra fun c => Set.not_disjoint_iff.2 ⟨1, by simp, by simp⟩ (d (m (1 : G)) (m x) c))
theorem aux_sym_6996 {K : Type} [Field K] {g : aux_sym_5046 n K} (h : IsUnit g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  ⟨mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 h), nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 h)⟩
theorem complex_iff_lem_77 : aux_sym_10419 L e g ↔ IsUnit g ∧ Commute g e ∧ ∀ x, g * (ad L ℂ (e *ᵥ x) * e) = ad L ℂ (e *ᵥ g *ᵥ x) * e * g :=
  and_congr_right fun _ => and_congr_right fun c => forall_congr' fun x => by
    rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, mul_assoc, mul_assoc, c]
theorem aux_lem_12968 (u : IsUnit g) (c : Commute g e) (h : aux_sym_10576 L g) : aux_sym_10419 L e g := ⟨u, c, fun x => by rw [h]⟩
theorem aux_lem_6769 : aux_sym_10419 L e 1 := aux_lem_12968 isUnit_one (Commute.one_left e) fun x => by simp
theorem aux_lem_10365 (h : aux_sym_10419 L e g) (h' : aux_sym_10419 L e g') : aux_sym_10419 L e (g * g') := by
  rw [complex_iff_lem_77] at *
  exact ⟨h.1.mul h'.1, h.2.1.mul_left h'.2.1, fun x => by rw [mul_assoc, h'.2.2, ← mul_assoc, h.2.2, mul_assoc, mulVec_mulVec x]⟩
theorem aux_lem_11732 (h : aux_sym_10419 L e g) : aux_sym_10419 L e g⁻¹ := by
  obtain ⟨⟨u, rfl⟩, c, k⟩ := complex_iff_lem_77.1 h
  rw [← coe_units_inv]
  exact complex_iff_lem_77.2 ⟨Units.isUnit _, c.units_inv_left, fun x => by
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, k, mulVec_mulVec x, u.mul_inv, one_mulVec, Units.mul_inv_cancel_right]⟩
theorem complex_eq_lem_285 (h : aux_sym_10419 L e g) {x y : aux_sym_3583 n ℂ} (p : e *ᵥ x = x) (q : e *ᵥ y = y) : g *ᵥ ad L ℂ x *ᵥ y = ad L ℂ (g *ᵥ x) *ᵥ g *ᵥ y := by
  simpa only [← mulVec_mulVec, p, q] using congrArg (· *ᵥ y) (h.2.2 x)
theorem aux_sym_8927 (h : aux_sym_10419 L e g) {x : aux_sym_3583 n ℂ} (p : e *ᵥ x = x) : e *ᵥ g *ᵥ x = g *ᵥ x := by rw [mulVec_mulVec, ← h.2.1, ← mulVec_mulVec, p]
theorem complex_eq_lem_610 (u : IsUnit a) (g : aux_sym_5046 n ℂ) : spectrum ℂ (a * g * a⁻¹) = spectrum ℂ g := by
  obtain ⟨u, rfl⟩ := u
  rw [← coe_units_inv, spectrum.units_conjugate]
theorem aux_lem_27747 (h : g ∈ AuxNs2478 L e) : aux_sym_10419 L e g := Submonoid.closure_induction (fun _ p => p.1) aux_lem_6769 (fun _ _ _ _ => aux_lem_10365) h
theorem aux_mem_lem_1786 (h : g ∈ AuxNs2478 L e) : g⁻¹ ∈ AuxNs2478 L e := by
  induction h using Submonoid.closure_induction with
  | mem g p =>
    refine Submonoid.subset_closure ⟨aux_lem_11732 p.1, fun z m => p.2 z ((Subgroup.closure_le _).2 (fun u q => ?_) m)⟩
    obtain ⟨⟨v, rfl⟩, -⟩ := p.1
    rw [← coe_units_inv] at q
    exact inv_mem_iff.1 (Subgroup.subset_closure (spectrum.inv_mem_iff.1 q))
  | one => rw [inv_one]; exact one_mem _
  | mul _ _ _ _ p q => rw [Matrix.mul_inv_rev]; exact mul_mem q p
theorem aux_mem_lem_1139 (k : aux_sym_10419 L e a) (h : g ∈ AuxNs2478 L e) : a * g * a⁻¹ ∈ AuxNs2478 L e := by
  induction h using Submonoid.closure_induction with
  | mem g p => exact Submonoid.subset_closure ⟨aux_lem_10365 (aux_lem_10365 k p.1) (aux_lem_11732 k), by rw [auxDef_6585, complex_eq_lem_610 k.1]; exact p.2⟩
  | one => rw [mul_one, (aux_sym_6996 k.1).1]; exact one_mem _
  | mul x y _ _ p q => simpa only [mul_assoc, ← mul_assoc a⁻¹, (aux_sym_6996 k.1).2, one_mul] using mul_mem p q
theorem map_mul' : 𝔰.map (g * g').mulVecLin = (𝔰.map g'.mulVecLin).map g.mulVecLin := by rw [mulVecLin_mul, Submodule.map_comp]
theorem map_inv' (u : IsUnit g) (h : 𝔰.map g.mulVecLin = h_step_12987) : h_step_12987.map g⁻¹.mulVecLin = 𝔰 := by
  rw [← h, ← map_mul', (aux_sym_6996 u).2, mulVecLin_one, Submodule.map_id]
theorem aux_lem_33416 (k : aux_sym_10419 L e g) (l : ∀ x ∈ 𝔰, e *ᵥ x = x) (h : 𝔰.map g.mulVecLin = h_step_12987) {ν : aux_sym_3583 n ℂ} (m : ν ∈ aux_sym_273 L e 𝔰) :
    g *ᵥ ν ∈ aux_sym_273 L e h_step_12987 := ⟨h.le ⟨ν, m.1, rfl⟩, by
  have := (complex_iff_lem_77.1 k).2.2 ν
  rw [aux_sym_8927 k (l ν m.1), l ν m.1] at this
  rw [← complex_eq_lem_610 (aux_lem_11732 k).1, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 k.1), mul_assoc, ← this, ← mul_assoc, (aux_sym_6996 k.1).2, one_mul]
  exact m.2⟩
theorem aux_eq_lem_11712 (c : aux_sym_7490 L e 𝔰) (c' : aux_sym_7490 L e h_step_12987) (k : aux_sym_10419 L e g) (h : h_step_12987 ≤ 𝔰.map g.mulVecLin) : 𝔰.map g.mulVecLin = h_step_12987 := by
  refine le_antisymm ?_ h
  rintro _ ⟨x, m, rfl⟩
  refine (c'.1 _).2 ⟨aux_sym_8927 k ((c.1 x).1 m).1, fun s q => ?_⟩
  obtain ⟨y, p, rfl⟩ := h q
  exact (complex_eq_lem_285 k ((c.1 y).1 p).1 ((c.1 x).1 m).1).symm.trans (by rw [((c.1 x).1 m).2 y p, mulVec_zero])
variable (L e 𝔰) in
def submoduleSubgroupComplexDef_2 : Subgroup (aux_sym_5046 n ℂ)ˣ where
  carrier := {g | g.1 ∈ aux_sym_3053 L e 𝔰}
  one_mem' := ⟨one_mem _, by rw [Units.val_one, mulVecLin_one, Submodule.map_id]⟩
  mul_mem' p q := ⟨mul_mem p.1 q.1, by rw [Units.val_mul, map_mul', q.2, p.2]⟩
  inv_mem' {g} p := Set.mem_of_eq_of_mem (s := aux_sym_3053 L e 𝔰) (coe_units_inv g) ⟨aux_mem_lem_1786 p.1, map_inv' g.isUnit p.2⟩
theorem aux_lem_885 (wf : AuxNs406) : auxDef_13874 := by
  refine fun n => (wf n).imp fun c wf L e 𝔰 d s aux_sym_741 h_step_12987 K a a' ha ha' h ω m => ?_
  obtain ⟨⟨S, -, -, hS⟩, -⟩ := wf L e 𝔰 d s aux_sym_741
  obtain ⟨-, -, g₁, m₁, k₁, -⟩ := h 1 (one_mem (submoduleSubgroupComplexDef_2 L e 𝔰))
  have A := fun g (m : g ∈ AuxNs2478 L e) => aux_lem_10365 (aux_lem_10365 ha' (aux_lem_27747 m)) ha
  have l : ∀ x ∈ h_step_12987, e *ᵥ x = x := by rw [← k₁]; rintro _ ⟨x, p, rfl⟩; exact aux_sym_8927 (A _ m₁) ((aux_sym_741.1 x).1 p).1
  have aux_sym_10448 := fun (g : submoduleSubgroupComplexDef_2 L e h_step_12987) ν => aux_lem_33416 (ν := ν) (aux_lem_27747 g.2.1) l g.2.2
  let Γ : Subgroup (submoduleSubgroupComplexDef_2 L e h_step_12987) := ⟨⟨⟨{g | ∃ τ ∈ aux_sym_2949 K, ∀ ν ∈ aux_sym_273 L e h_step_12987, τ ∘ ν = g.1.1 *ᵥ ν}, fun {g g'} ⟨τ, p, q⟩ ⟨τ', p', q'⟩ =>
    ⟨τ * τ', mul_mem p p', fun ν m => ((congrArg (τ ∘ ·) (q' ν m)).trans (q _ (aux_sym_10448 g' ν m))).trans (mulVec_mulVec _ _ _)⟩⟩,
    1, one_mem _, fun ν _ => (one_mulVec ν).symm⟩, fun {g} ⟨τ, p, q⟩ => ⟨τ⁻¹, inv_mem p, fun ν m => by
      have := q _ (aux_sym_10448 g⁻¹ ν m)
      rw [mulVec_mulVec, show g.1.1 * g⁻¹.1.1 = 1 from g.1.mul_inv, one_mulVec] at this
      exact funext fun i => (RingEquiv.symm_apply_eq τ).2 (congrFun this i).symm⟩⟩
  obtain ⟨u, e₁⟩ := (A _ m₁).1
  have aux_sym_6869 : ∀ g : submoduleSubgroupComplexDef_2 L e h_step_12987, (u⁻¹ * g.1 * u).1 ∈ aux_sym_3053 L e 𝔰 := fun g => ⟨by
    have := aux_mem_lem_1139 (aux_lem_11732 (A _ m₁)) g.2.1
    rwa [← e₁, ← coe_units_inv, ← coe_units_inv, inv_inv] at this, by
    rw [Units.val_mul, Units.val_mul, map_mul', map_mul', coe_units_inv, e₁, k₁, g.2.2, map_inv' (A _ m₁).1 k₁]⟩
  haveI : Γ.FiniteIndex := by
    choose f f1 f2 using fun g => hS _ (aux_sym_6869 g)
    haveI : Finite (submoduleSubgroupComplexDef_2 L e h_step_12987 ⧸ Γ) := Finite.of_injective (fun q => (⟨f q.out, f1 _⟩ : S)) fun q q' t =>
      Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 ⟨1, one_mem _, fun ν m => by
        obtain ⟨x, p, rfl⟩ := k₁.ge m.1
        have := congrArg (((q.out.1⁻¹ * u).1) *ᵥ ·) ((f2 _ x p).trans (((congrArg (·.1 *ᵥ x) t)).trans (f2 _ x p).symm))
        refine Eq.trans (show _ = _ *ᵥ x from rfl) ?_
        simpa only [mulVec_mulVec, ← Units.val_mul, mulVecLin_apply, ← e₁, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left,
          Subgroup.coe_mul, Subgroup.coe_inv] using this⟩)
    exact Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨ω, rfl⟩ := (aux_lem_27747 m.1).1
  refine Exists.imp (fun τ p => ⟨p.1, by rw [mulVecLin_one, Submodule.map_id], by simpa only [one_mulVec] using p.2⟩)
    ((aux_sym_8328 Γ fun x => ?_).ge (Subgroup.mem_top ⟨ω, m⟩))
  obtain ⟨τ, p, g, m, k, q⟩ := h _ (aux_sym_6869 x)
  obtain ⟨v, e₂⟩ := (A _ m).1
  refine ⟨⟨v * u⁻¹, ?_, ?_⟩, τ, p, fun ν t => ?_⟩
  · have := aux_mem_lem_1139 ha' (mul_mem m (aux_mem_lem_1786 m₁))
    rwa [Units.val_mul, coe_units_inv, e₁, e₂, Matrix.mul_inv_rev, Matrix.mul_inv_rev, mul_assoc, ← mul_assoc a, (aux_sym_6996 ha.1).1, one_mul,
      ← mul_assoc, mul_assoc a']
  · rw [Units.val_mul, map_mul', coe_units_inv, e₁, e₂, map_inv' (A _ m₁).1 k₁, k]
  · have := q _ (aux_lem_33416 (aux_lem_11732 (A _ m)) l (map_inv' (A _ m).1 k) t)
    simpa only [← e₂, ← coe_units_inv, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec, Subgroup.coe_mul,
      Subgroup.coe_inv, _root_.mul_inv_rev, inv_inv, mul_assoc] using this

end aux_sym_6671.aux_sym_3065.aux_sym_2249
