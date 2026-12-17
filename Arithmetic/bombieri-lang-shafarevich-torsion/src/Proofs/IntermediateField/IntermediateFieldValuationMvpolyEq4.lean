import Proofs.IntermediateField.IntermediateFieldMvpolySubmodule2
set_option autoImplicit false

namespace AuxNs5267.AuxNs223
open MvPolynomial IntermediateField Filter aux_sym_10583 AuxNs
noncomputable section
variable {σ : AuxStruct286}
section
variable {τ k L : Type} [Field k] {a b : τ → MvPolynomial τ k}
theorem aux_eq_lem_6929 [CommRing L] [Algebra k L] (h : ∀ j, bind₁ b (a j) = X j) (x : τ → L) : AuxNs283 a (AuxNs283 b x) = x :=
  funext fun j => (aeval_eq_of_mvpoly_lem_229 b x (a j)).trans (by rw [h, aeval_X])
theorem eq_of_mvpoly_lem_237 (h : ∀ j, bind₁ b (a j) = X j) (G : MvPolynomial τ k) : bind₁ b (bind₁ a G) = G :=
  (aeval_eq_of_mvpoly_lem_229 a b G).symm.trans (by rw [show AuxNs283 a b = X from funext h, aeval_X_left_apply])
theorem of_mvpoly_lem_59 (h : ∀ j, (b j).IsHomogeneous 1) {G : MvPolynomial τ k} {e : ℕ} (g : G.IsHomogeneous e) :
    (bind₁ b G).IsHomogeneous e := by
  have := g.aeval b h
  rwa [one_mul] at this
theorem eq_of_mvpoly_lem_201 (h : ∀ j, (b j).IsHomogeneous 1) (G : MvPolynomial τ k) (m : ℕ) :
    homogeneousComponent m (bind₁ b G) = bind₁ b (homogeneousComponent m G) := by
  conv_lhs => rw [← sum_homogeneousComponent G, map_sum, map_sum]
  rw [Finset.sum_congr rfl fun n _ => homogeneousComponent_of_mem (of_mvpoly_lem_59 h (homogeneousComponent_isHomogeneous n G)), Finset.sum_ite_eq]
  split_ifs with e
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using e), map_zero]
theorem aux_eq_lem_5781 [CommRing L] [Algebra k L] (h : ∀ j, (b j).IsHomogeneous 1) (c : L) (x : τ → L) : AuxNs283 b (c • x) = c • AuxNs283 b x := by
  rw [aux_eq_lem_1749 h, pow_one]
theorem aux_lem_28423 [CommRing L] [Algebra k L] (h : ∀ j, (b j).IsHomogeneous 1) : AuxNs283 b (0 : τ → L) = 0 := by
  simpa using aux_eq_lem_5781 h (0 : L) 0
theorem submodule_aeval_mem_of_mvpoly_lem [CommRing L] [Algebra k L] {G : MvPolynomial τ k} (g : G.IsHomogeneous 1) (x : τ → L) :
    aeval x G ∈ Submodule.span k (Set.range x) :=
  (Submodule.span_le (p := (Submodule.span k (Set.range x)).comap (aeval x : _ →ₐ[k] L).toLinearMap)).2
    (Set.range_subset_iff.2 fun j => Submodule.subset_span ⟨j, (aeval_X x j).symm⟩) (homogeneousSubmodule_one_eq_span_X.le g)
theorem of_submodule_lem_29 [Fintype τ] [Field L] [Algebra k L] {O : ValuationSubring L} (o : Over k O) {x : τ → L} {u : L}
    (h : u ∈ Submodule.span k (Set.range x)) : O.valuation u ≤ aux_sym_9734 O x := by
  induction h using Submodule.span_induction with
  | mem _ h => obtain ⟨j, rfl⟩ := h; exact AuxStruct286.aux_le_lem_3050 O x j
  | zero => simp
  | add _ _ _ _ p q => exact Valuation.map_add_le _ p q
  | smul c _ _ p =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c))).trans p
end

structure AuxNs4578 (D : AuxStruct249 σ) where
  (a b F : Fin (D.M + 1) → AuxStruct153 D.M σ.Q)
  ha : ∀ j, (a j).IsHomogeneous 1
  hb : ∀ j, (b j).IsHomogeneous 1
  aux_sym_1303 : ∀ j, bind₁ b (a j) = X j
  aux_sym_10261 : ∀ j, bind₁ a (b j) = X j
  aux_sym_5026 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, aux_sym_9152 (x j)) → ∀ j, aux_sym_9152 (AuxNs283 a x j)
  aux_sym_8370 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, aux_sym_9152 (x j)) → ∀ j, aux_sym_9152 (AuxNs283 b x j)
  I : Ideal (AuxStruct153 D.M σ.Q)
  hI : ∀ G, G ∈ I ↔ bind₁ b G ∈ D.I
  hF : ∀ j, (F j).IsHomogeneous D.δ
  c : σ.Q
  c0 : c ≠ 0
  rel : ∀ j, bind₁ b (F j) - C c * bind₁ D.F (b j) ∈ D.I

namespace AuxNs4578
variable {D : AuxStruct249 σ} (h : AuxNs4578 D)
section
variable {L : Type} [CommRing L] [Algebra σ.Q L] {x : Fin (D.M + 1) → L}
theorem aeval_eq_zero_lem_24 (hx : ∀ G ∈ h.I, aeval x G = 0) : ∀ G ∈ D.I, aeval (AuxNs283 h.a x) G = 0 := fun G g =>
  (aeval_eq_of_mvpoly_lem_229 _ _ G).trans (hx _ ((h.hI _).2 (by rwa [eq_of_mvpoly_lem_237 h.aux_sym_1303])))
theorem aeval_eq_zero_lem_12 (hx : ∀ G ∈ D.I, aeval x G = 0) : ∀ G ∈ h.I, aeval (AuxNs283 h.b x) G = 0 := fun G g =>
  (aeval_eq_of_mvpoly_lem_229 _ _ G).trans (hx _ ((h.hI _).1 g))
theorem aux_sym_110 (hx : ∀ G ∈ D.I, aeval x G = 0) : AuxNs283 h.F (AuxNs283 h.b x) = algebraMap σ.Q L h.c • AuxNs283 h.b (AuxNs283 D.F x) := funext fun j => by
  have := hx _ (h.rel j)
  rw [map_sub, map_mul, aeval_C, ← aeval_eq_of_mvpoly_lem_229, ← aeval_eq_of_mvpoly_lem_229, sub_eq_zero] at this
  exact this
theorem aux_sym_4918 (hx : ∀ G ∈ h.I, aeval x G = 0) : AuxNs283 h.a (AuxNs283 h.F x) = algebraMap σ.Q L h.c • AuxNs283 D.F (AuxNs283 h.a x) := by
  have := h.aux_sym_110 (h.aeval_eq_zero_lem_24 hx)
  rw [aux_eq_lem_6929 h.aux_sym_10261] at this
  rw [this, aux_eq_lem_5781 h.ha, aux_eq_lem_6929 h.aux_sym_1303]
end
theorem hom : Hom h.I := fun G g m => (h.hI _).2 (eq_of_mvpoly_lem_201 h.hb G m ▸ D.hom _ ((h.hI _).1 g) m)
theorem aux_lem_221 : ∀ G ∈ h.I, bind₁ h.F G ∈ h.I := fun G g => by
  have e : ∀ G, aeval (Ideal.Quotient.mkₐ σ.Q D.I ∘ X) G = 0 ↔ G ∈ D.I := fun G => by
    rw [← aeval_unique]; exact Ideal.Quotient.eq_zero_iff_mem
  rw [h.hI, ← e, ← aeval_eq_of_mvpoly_lem_229, ← aeval_eq_of_mvpoly_lem_229, h.aux_sym_110 fun G => (e G).2]
  exact aux_lem_5346 h.hom (h.aeval_eq_zero_lem_12 fun G g => (aeval_eq_of_mvpoly_lem_229 _ _ G).trans ((e _).2 (D.maps G g))) _ G g
def pre : AuxStruct28 σ where
  M := D.M
  δ := D.δ
  two := D.two
  f i j := aux_sym_212 (h.F j) i
  fld_2081 i j := of_mvpoly_lem_248 (h.hF j) i
  F := h.F
  lim _ := eventually_coeff_eq_of_mvpoly_lem _
  I := h.I
  prime := by
    have := D.prime
    exact (Ideal.ext h.hI : h.I = D.I.comap (bind₁ h.b)) ▸ Ideal.IsPrime.comap _
  hom := h.hom
  maps := h.aux_lem_221
  nd x hx z := by
    have e := h.aux_sym_4918 hx
    rw [show AuxNs283 h.F x = 0 from z, aux_lem_28423 h.ha] at e
    rw [← aux_eq_lem_6929 h.aux_sym_10261 x, D.nd _ (h.aeval_eq_zero_lem_24 hx) ((smul_eq_zero.1 e.symm).resolve_left h.c0), aux_lem_28423 h.hb]
theorem aux_mem_lem_2700 {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ h.pre.P) : AuxNs283 h.a x ∈ D.P :=
  aux_mem_lem_100 D.toAuxStruct28 h.pre h.a h.ha (fun _ v => ⟨h.c, h.c0, h.aux_sym_4918 v⟩) hx
    (fun z => hx.1 (by rw [← aux_eq_lem_6929 h.aux_sym_10261 x, show AuxNs283 h.a x = 0 from z]; exact aux_lem_28423 h.hb)) (h.aeval_eq_zero_lem_24 hx.2.1) (h.aux_sym_5026 x hx.2.2.1)
theorem aux_sym_9110 {x : Fin (D.M + 1) → σ.Q} (hx : x ∈ D.P) : AuxNs283 h.b x ∈ h.pre.P :=
  aux_mem_lem_100 h.pre D.toAuxStruct28 h.b h.hb (fun _ v => ⟨h.c⁻¹, inv_ne_zero h.c0, (eq_inv_smul_iff₀ h.c0).2 (h.aux_sym_110 v).symm⟩) hx
    (fun z => hx.1 (by rw [← aux_eq_lem_6929 h.aux_sym_1303 x, show AuxNs283 h.b x = 0 from z]; exact aux_lem_28423 h.ha)) (h.aeval_eq_zero_lem_12 hx.2.1) (h.aux_sym_8370 x hx.2.2.1)
theorem aux_sym_208 {x : Fin (D.M + 1) → σ.Q} (hx : AuxNs283 h.a x ∈ D.P) : x ∈ h.pre.P := aux_eq_lem_6929 h.aux_sym_10261 x ▸ h.aux_sym_9110 hx
def aux_sym_10990 : AuxStruct249 σ where
  toAuxStruct28 := h.pre
  κ := D.κ
  pos := D.pos
  dim := by
    have s : Function.Surjective ((Ideal.Quotient.mkₐ σ.Q D.I).comp (bind₁ h.b)) :=
      (Ideal.Quotient.mkₐ_surjective σ.Q D.I).comp fun G => ⟨_, eq_of_mvpoly_lem_237 h.aux_sym_1303 G⟩
    exact ((Ideal.quotientEquivAlgOfEq σ.Q (Ideal.ext fun G => (h.hI G).trans Ideal.Quotient.eq_zero_iff_mem.symm)).trans
      (Ideal.quotientKerAlgEquivOfSurjective s)).trdeg_eq.trans D.dim
  aux_sym_472 x hx := by
    obtain ⟨e, he⟩ := D.aux_sym_472 _ (h.aux_mem_lem_2700 hx)
    refine ⟨e * h.c⁻¹, h.aux_sym_208 ?_⟩
    have := (aux_eq_lem_5781 h.ha (e * h.c⁻¹) (AuxNs283 h.F x)).trans (congrArg _ (h.aux_sym_4918 hx.2.1))
    rw [smul_smul, show e * h.c⁻¹ * algebraMap σ.Q σ.Q h.c = e from inv_mul_cancel_right₀ h.c0 e] at this
    exact this ▸ he
  dense G e g n :=
    let ⟨x, hx, z⟩ := D.dense _ e (of_mvpoly_lem_59 h.hb g) fun m => n ((h.hI G).2 m)
    ⟨_, h.aux_sym_9110 hx, fun y => z ((aeval_eq_of_mvpoly_lem_229 h.b x G).symm.trans y)⟩
theorem aux_sym_7045 (c : D.aux_sym_3136) : h.aux_sym_10990.aux_sym_3136 := by
  refine ⟨fun G g l => ?_, fun L _ _ x e u hu aux_sym_6589 => ?_⟩
  · exact (eq_of_mvpoly_lem_237 h.aux_sym_10261 G).symm.trans (by rw [c.1 _ ((h.hI G).1 g) (of_mvpoly_lem_59 h.hb l), map_zero]; rfl)
  have s : ∀ j, x j ∈ Submodule.span σ.Q (Set.range (AuxNs283 h.a x)) := fun j =>
    congrFun (aux_eq_lem_6929 h.aux_sym_10261 x) j ▸ submodule_aeval_mem_of_mvpoly_lem (h.hb j) (AuxNs283 h.a x)
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun j => submodule_aeval_mem_of_mvpoly_lem (h.ha j) x) (c.2 L (AuxNs283 h.a x) (le_antisymm (fun G g => ?_)
    (h.aeval_eq_zero_lem_24 e.ge)) u (adjoin_le_iff.2 (Set.range_subset_iff.2 fun j => ?_) hu) fun O o =>
      (aux_sym_6589 O o).trans (Finset.sup_le fun j _ => of_submodule_lem_29 o (s j)))
  · exact eq_of_mvpoly_lem_237 h.aux_sym_1303 G ▸ (h.hI _).1 (e.le ((aeval_eq_of_mvpoly_lem_229 h.a x G).symm.trans g))
  · exact (Submodule.span_le (p := Subalgebra.toSubmodule (adjoin σ.Q (Set.range (AuxNs283 h.a x))).toSubalgebra)).2 (subset_adjoin _ _) (s j)
end AuxNs4578

theorem aux_sym_378 (D : AuxStruct249 σ) (a b : Fin (D.M + 1) → AuxStruct153 D.M σ.Q) (ha : ∀ j, (a j).IsHomogeneous 1) (hb : ∀ j, (b j).IsHomogeneous 1)
    (aux_sym_1303 : ∀ j, bind₁ b (a j) = X j) (aux_sym_10261 : ∀ j, bind₁ a (b j) = X j)
    (aux_sym_5026 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, aux_sym_9152 (x j)) → ∀ j, aux_sym_9152 (AuxNs283 a x j))
    (aux_sym_8370 : ∀ x : Fin (D.M + 1) → σ.Q, (∀ j, aux_sym_9152 (x j)) → ∀ j, aux_sym_9152 (AuxNs283 b x j)) : ∃ h : AuxNs4578 D, h.a = a ∧ h.b = b :=
  ⟨⟨a, b, fun j => bind₁ a (bind₁ D.F (b j)), ha, hb, aux_sym_1303, aux_sym_10261, aux_sym_5026, aux_sym_8370, D.I.comap (bind₁ b), fun _ => Iff.rfl, fun j => of_mvpoly_lem_59 ha (by
    have := (hb j).aeval D.F (aux_sym_2222 D.toAuxStruct28)
    rwa [mul_one] at this), 1, one_ne_zero, fun j => by rw [eq_of_mvpoly_lem_237 aux_sym_1303, map_one, one_mul, sub_self]; exact zero_mem _⟩, rfl, rfl⟩

end
end AuxNs5267.AuxNs223
