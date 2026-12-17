import Proofs.MvPolynomial.MvpolyMatrixDet128

set_option autoImplicit false
namespace aux_sym_7646
open MvPolynomial hiding funext
namespace MvpolySubmoduleNs13
variable {N d : ℕ} {A E J ι κ : Type} [CommRing A] [IsDomain A] {P Q : ∀ (L : Type) [Field L], (A →+* L) → Prop}

theorem both (h : ringHomDef_177 A P) (h' : ringHomDef_177 A Q) : ringHomDef_177 A fun L _ φ => P L φ ∧ Q L φ := by
  obtain ⟨u, u0, a⟩ := h
  obtain ⟨v, v0, b⟩ := h'
  exact ⟨u * v, mul_ne_zero u0 v0, fun L _ φ e => by
    rw [map_mul] at e
    exact ⟨a L φ (left_ne_zero_of_mul e), b L φ (right_ne_zero_of_mul e)⟩⟩
omit [IsDomain A] in
theorem mono (h : ringHomDef_177 A P) (i : ∀ (L : Type) [Field L] φ, P L φ → Q L φ) : ringHomDef_177 A Q := h.imp fun _ a => ⟨a.1, fun L _ φ e => i L φ (a.2 L φ e)⟩
theorem cases {p : Prop} (h : ¬ p → ringHomDef_177 A fun L _ φ => ¬ P L φ) : ringHomDef_177 A fun L _ φ => P L φ → p := by
  by_cases c : p
  exacts [⟨1, one_ne_zero, fun _ _ _ _ _ => c⟩, mono (h c) fun _ _ _ a b => (a b).elim]
omit [IsDomain A] in
theorem const {f : aux_sym_123 N A} (h : f.IsHomogeneous 0) : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h.totalDegree_le)
omit [IsDomain A] in
theorem aux_sym_378 {f : aux_sym_123 N A} (h : f.IsHomogeneous 1) : f = ∑ i, C (f.coeff (Finsupp.single i 1)) * X i := by
  ext α
  simp only [coeff_sum, coeff_C_mul, coeff_X]
  by_cases c : α.degree = 1
  · obtain ⟨i, rfl⟩ := Finsupp.range_single_one.ge c
    simp [Finsupp.single_left_inj]
  · rw [h.coeff_eq_zero c]
    exact (Finset.sum_eq_zero fun i _ => by rw [ite_eq_right fun e => c (by rw [← e, Finsupp.degree_single]), mul_zero]).symm

variable [Fintype J] [Fintype ι] [Fintype κ] [Field E] (gb : mvpolyRingHomEvalDef_6) (aux_sym_4919 : sumDef_155) {G : J → aux_sym_123 N A} (hG : ∀ j, (G j).IsHomogeneous d)
  (M : κ → ι → aux_sym_123 N A) (r : ι → ℕ) {ψ : A →+* E} (hψ : Function.Injective ψ)
include gb in
omit [IsDomain A] [Fintype κ] in
theorem push {z : ι → aux_sym_123 N A} (h : ∀ j, ∑ i, M j i * z i ∈ gen G) (L : Type) [Field L] (φ : A →+* L) (j) :
    ∑ i, map φ (M j i) * map φ (z i) ∈ gen (aux_sym_10091 φ G) := by
  rw [((gb N A J G).2.2.2 L φ).1]
  simpa only [map_sum, map_mul] using Ideal.mem_map_of_mem (map φ) (h j)
include gb aux_sym_4919 hG hψ
theorem aux_decl_44 (W : Submodule E (ι → aux_sym_123 N E)) {g : ι → aux_sym_123 N E} (h1 : ∀ i, (g i).IsHomogeneous (r i)) (h2 : ∀ j, ∑ i, map ψ (M j i) * g i ∈ gen (aux_sym_10091 ψ G))
    (h3 : g ∉ W) : ∃ z : ι → aux_sym_123 N A, (∀ i, (z i).IsHomogeneous (r i)) ∧ (fun i => map ψ (z i)) ∉ W ∧
      ∀ (L : Type) [Field L] (φ : A →+* L) j, ∑ i, map φ (M j i) * map φ (z i) ∈ gen (aux_sym_10091 φ G) := by
  obtain ⟨q, z, hz, u, u0, h⟩ := aux_sym_4919 N A J ι κ G _ M r hG
  obtain ⟨c, hc⟩ := h E ψ ((map_ne_zero_iff ψ hψ).2 u0) g h1 h2
  by_contra a
  refine h3 (Eq.mpr (congrArg (· ∈ W) (funext fun i => ?_)) (W.sum_mem fun t (_ : t ∈ Finset.univ) => W.smul_mem (c t)
    (by_contra fun b => a ⟨z t, (hz t).1, b, push gb M (hz t).2⟩)))
  simp only [hc i, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul]

theorem up (o : ι) (aux_sym_6612 : r o = 0) : ringHomDef_177 A fun L _ φ => ∀ g : ι → aux_sym_123 N L, (∀ i, (g i).IsHomogeneous (r i)) → g o = 1 →
    (∀ j, ∑ i, map φ (M j i) * g i ∈ gen (aux_sym_10091 φ G)) → ∃ g : ι → aux_sym_123 N E, (∀ i, (g i).IsHomogeneous (r i)) ∧ g o = 1 ∧
      ∀ j, ∑ i, map ψ (M j i) * g i ∈ gen (aux_sym_10091 ψ G) := by
  obtain ⟨q, z, hz, h⟩ := aux_sym_4919 N A J ι κ G _ M r hG
  refine mono h fun L _ φ h g h1 h2 h3 => ?_
  obtain ⟨c, hc⟩ := h g h1 h3
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (((hc o).symm.trans h2).trans_ne one_ne_zero)
  have e := const (aux_sym_6612 ▸ (hz t).1 o)
  generalize (z t o).coeff 0 = a at e
  have a0 : ψ a ≠ 0 := (map_ne_zero_iff ψ hψ).2 fun b => ht (by rw [e, b, C_0, map_zero, mul_zero])
  refine ⟨fun i => C (ψ a)⁻¹ * map ψ (z t i), fun i => (((hz t).1 i).map ψ).C_mul _, by beta_reduce; rw [e, map_C, ← C_mul, inv_mul_cancel₀ a0, C_1], fun j => ?_⟩
  simpa only [Finset.mul_sum, mul_left_comm (C _)] using (gen (aux_sym_10091 ψ G)).mul_mem_left (C (ψ a)⁻¹) (push gb M (hz t).2 E ψ j)

theorem aux_sym_62 (W : Submodule E (aux_sym_123 N E)) {k : ℕ} {f : aux_sym_123 N E} (h1 : f.IsHomogeneous k) (h2 : aux_sym_305 (gen (aux_sym_10091 ψ G)) f) (h3 : f ∉ W) :
    ∃ z : aux_sym_123 N A, z.IsHomogeneous k ∧ map ψ z ∉ W ∧ ∀ (L : Type) [Field L] (φ : A →+* L), aux_sym_305 (gen (aux_sym_10091 φ G)) (map φ z) := by
  choose e he using h2
  obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_decl_44 gb aux_sym_4919 hG (fun l (_ : Unit) => X l ^ e l) (fun _ => k) hψ (W.comap (LinearMap.proj ())) (g := fun _ => f)
    (fun _ => h1) (fun l => by simpa using he l) h3
  exact ⟨z (), aux_sym_7014 (), aux_sym_619, fun L _ φ l => ⟨e l, by simpa using aux_sym_2634 L φ l⟩⟩

theorem aux_sym_2770 (aux_sym_6682 : idealRingHomEvalDef_2) (aux_sym_5026 : AuxNs320) {c : ℕ} (s : ringHomEvalDef_3 c (aux_sym_10091 ψ G)) : ringHomDef_177 A fun _ _ φ => AuxNs4866 (gen (aux_sym_10091 φ G)) → AuxNs4866 (gen (aux_sym_10091 ψ G)) := by
  refine cases fun h => ?_
  simp only [AuxNs4866, not_forall] at h
  obtain ⟨k, _, _, χ, l, hl, aux_sym_7933⟩ := h
  have b := (gb N E J (aux_sym_10091 ψ G)).2.2.2 k χ
  have e : aux_sym_10091 χ (aux_sym_10091 ψ G) = aux_sym_10091 (χ.comp ψ) G := funext fun j => map_map _ _ _
  obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_62 gb aux_sym_4919 hG (ψ := χ.comp ψ) (χ.injective.comp hψ) ⊥ (f := ∑ i, C (l i) * X i)
    (IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ i).C_mul _) (e ▸ aux_sym_5026 N c k J _ ((b.2.2.1 c).2 s) _ k (RingHom.id k) fun x hx => by
      rw [b.1] at hx
      simpa [eval₂_sum] using hl x ((((aux_sym_6682 N E _).2.2.2.2.2.2 k χ).2.1 k _ x).1.1 hx))
    fun a => aux_sym_7933 (funext fun i => by simpa [coeff_sum, coeff_X, Finsupp.single_left_inj] using congrArg (·.coeff (Finsupp.single i 1)) ((Submodule.mem_bot _).1 a))
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((aux_sym_378 aux_sym_7014).symm.trans_ne fun a => aux_sym_619 (by rw [a, map_zero]; exact zero_mem _))
  refine ⟨z.coeff (Finsupp.single i 1), fun a => hi (by rw [a, C_0, zero_mul]), fun L _ φ u sp => u ((algebraMap L (AlgebraicClosure L)).injective ?_)⟩
  rw [map_zero]
  refine congrFun (sp (AlgebraicClosure L) (algebraMap L _) (fun i => algebraMap L _ (φ (z.coeff (Finsupp.single i 1)))) fun x hx => ?_) i
  have := (((aux_sym_6682 N L _).2.2.2.1 _ _ x).1.2 hx).2 _ (aux_sym_2634 L φ)
  rw [aux_sym_378 aux_sym_7014] at this
  simpa [eval₂_sum] using this

theorem aux_lem_415 [CharZero A] (aux_sym_5923 : aux_sym_8954) : ringHomDef_177 A fun _ _ φ => mvpolyIdealDef_45 (aux_decl_279 (gen (aux_sym_10091 φ G))) → mvpolyIdealDef_45 (aux_decl_279 (gen (aux_sym_10091 ψ G))) := by
  refine cases fun h => ?_
  simp only [mvpolyIdealDef_45, not_forall] at h
  obtain ⟨e, g, g1, g2, aux_sym_8244⟩ := h
  choose a ha using g2
  have q : ∀ (L : Type) [Field L] (φ : A →+* L) (g : Fin N → aux_sym_123 N L) (p : Fin N × Fin N × Fin N),
      ∑ i, map φ (X p.2.2 ^ a p.1 p.2.1 p.2.2 * ((if i = p.1 then X p.2.1 ^ e else 0) - if i = p.2.1 then X p.1 ^ e else 0)) * g i =
        X p.2.2 ^ a p.1 p.2.1 p.2.2 * (X p.2.1 ^ e * g p.1 - X p.1 ^ e * g p.2.1) := fun L _ φ g p => by
    simp [apply_ite (map φ), mul_assoc, ← Finset.mul_sum, sub_mul]
  let W : Submodule E (Fin N → aux_sym_123 N E) :=
    { carrier := {g | ∃ f : aux_sym_123 N E, f.IsHomogeneous 1 ∧ ∀ l, g l - X l ^ e * f ∈ aux_decl_279 (gen (aux_sym_10091 ψ G))}
      add_mem' := fun ⟨f, f1, f2⟩ ⟨f', aux_sym_2616, aux_sym_9157⟩ => ⟨f + f', f1.add aux_sym_2616, fun l => by
        convert add_mem (f2 l) (aux_sym_9157 l) using 1; rw [Pi.add_apply]; ring⟩
      zero_mem' := ⟨0, isHomogeneous_zero _ _ _, fun l => by simp⟩
      smul_mem' := fun c _ ⟨f, f1, f2⟩ => ⟨C c * f, f1.C_mul c, fun l => by
        convert Ideal.mul_mem_left _ (C c) (f2 l) using 1; rw [Pi.smul_apply, smul_eq_C_mul]; ring⟩ }
  obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_decl_44 gb aux_sym_4919 hG _ (fun _ => e + 1) hψ W g1 (fun p => (q E ψ g p).symm ▸ ha p.1 p.2.1 p.2.2) aux_sym_8244
  obtain ⟨e₀, he⟩ := aux_sym_5923 N A J G _ hG
  refine mono (both he (up gb aux_sym_4919 hG (fun (p : Fin N × Fin N) => ![X p.2 ^ e₀ * z p.1, -(X p.2 ^ e₀ * X p.1 ^ e)]) ![0, 1] hψ 0 rfl)) fun L _ φ h n => ?_
  obtain ⟨f, f1, f2⟩ := n e (fun l => map φ (z l)) (fun l => (aux_sym_7014 l).map φ) fun l l' m => ⟨_, q L φ _ (l, l', m) ▸ aux_sym_2634 L φ (l, l', m)⟩
  obtain ⟨g, g1, g2, aux_sym_8244⟩ := h.2 ![1, f] (Fin.forall_fin_two.2 ⟨isHomogeneous_one _ _, f1⟩) rfl fun p => by
    have := (h.1 _ (Nat.le_add_right _ _)).1 _ ((isHomogeneous_X_pow p.2 e₀).mul (((aux_sym_7014 p.1).map φ).sub ((isHomogeneous_X_pow p.1 e).mul f1)))
      ((aux_decl_279 _).mul_mem_left _ (f2 p.1))
    simpa [mul_sub, mul_assoc, ← sub_eq_add_neg] using this
  exact aux_sym_619 ⟨g 1, g1 1, fun l m => ⟨e₀, by simpa [g2, mul_sub, mul_assoc, ← sub_eq_add_neg] using aux_sym_8244 (l, m)⟩⟩

theorem aux_sym_4531 : ringHomDef_177 A fun L _ φ => (∀ f ∈ aux_decl_279 (gen (aux_sym_10091 φ G)), f.IsHomogeneous d → f ∈ Submodule.span L (Set.range (aux_sym_10091 φ G))) →
    ∀ f ∈ aux_decl_279 (gen (aux_sym_10091 ψ G)), f.IsHomogeneous d → f ∈ Submodule.span E (Set.range (aux_sym_10091 ψ G)) := by
  refine cases fun h => ?_
  simp only [not_forall] at h
  obtain ⟨f, f1, f2, aux_sym_2616⟩ := h
  obtain ⟨z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_62 gb aux_sym_4919 hG hψ _ f2 f1 aux_sym_2616
  refine mono (up gb aux_sym_4919 hG (fun (_ _ : Unit) => z) (fun _ => 0) hψ () rfl) fun L _ φ h n => ?_
  obtain ⟨g, -, g2, aux_sym_8244⟩ := h (fun _ => 1) (fun _ => isHomogeneous_one _ _) rfl fun _ => by
    simpa [gen] using Submodule.span_le_restrictScalars L (aux_sym_123 N L) _ (n _ (aux_sym_2634 L φ) (aux_sym_7014.map φ))
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := ((gb N E J (aux_sym_10091 ψ G)).2.1 (fun _ => d) fun j => (hG j).map ψ).2.2 _ (by simpa [g2] using aux_sym_8244 ()) d (aux_sym_7014.map ψ)
  refine aux_sym_619 (aux_sym_1492 ▸ Submodule.sum_mem _ fun j _ => ?_)
  rw [const (f := q j) (Nat.sub_self d ▸ (aux_sym_1323 j).1), ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end MvpolySubmoduleNs13
open MvpolySubmoduleNs13

theorem aux_lem_15522 : idealRingHomEvalDef_2 → mvpolyRingHomEvalDef_6 → linearMapIdealAlgHomDef → AuxNs320 → sumDef_155 → aux_sym_8954 → algHomDef_259 → algHomDef_161 := by
  intro aux_sym_6682 gb _ aux_sym_5026 aux_sym_4919 aux_sym_5923 aux_sym_4045 N n d a b A E J _ _ _ _ _ _ _ G hG
  have i := IsFractionRing.injective A E
  by_cases f : auxDef_2101 n d a b (aux_sym_10091 (algebraMap A E) G)
  · exact mono (both (aux_sym_2770 gb aux_sym_4919 hG i aux_sym_6682 aux_sym_5026 f.2.1) (both (aux_lem_415 gb aux_sym_4919 hG i aux_sym_5923) (aux_sym_4531 gb aux_sym_4919 hG i))) fun L _ φ h p =>
      ⟨f, h.1 p.2.1, h.2.1 p.2.2.1, h.2.2 p.2.2.2⟩
  · exact mono (aux_sym_4045 N n d a b A E J G hG) fun L _ φ h p => (f (h p.1)).elim

end aux_sym_7646
