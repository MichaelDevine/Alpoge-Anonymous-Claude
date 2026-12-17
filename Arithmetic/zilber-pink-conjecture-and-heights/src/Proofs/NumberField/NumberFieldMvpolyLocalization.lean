import Proofs.Localization.LocalizationRingHomAlgHomMem2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_5471
open aux_sym_6671.AuxNs6498 aux_sym_1752 Subring
open aux_sym_4702 (aux_sym_6157 AuxNs895 Is)
open aux_sym_4702.aux_sym_6157 (aux_injective_lem_259 aux_eq_lem_9955 aux_eq_lem_303 aux_eq_lem_12397 aux_eq_lem_28 aux_lem_10103 aux_lem_17953 aux_lem_8148 alg_hom_lem_50 coeff_lem_24 aux_eq_lem_15515 eval_eq_lem_118 aux_lem_25856 aux_eq_lem_11073 aux_sym_4831)
open aux_sym_7961 (Val)
open aux_sym_7922 (AuxNs5727)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {T : aux_sym_6157} {o : AuxNs895 T D} {m : T.aux_sym_6412} {ε : m.κ ≃ Fin (C.r 3)} {W : aux_sym_1752 D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : aux_sym_3583 D.n ℝ}

section
open TensorProduct
variable {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] {f : A →+* B} {g : A' →+* B'} (p : A →+* A') (q : B →+* B')
  (c : g.comp p = q.comp f) (ex : ∀ (X : Type) [CommRing X] (u : A' →+* X) (v : B →+* X), u.comp p = v.comp f →
    ∃ w : B' →+* X, w.comp g = u ∧ w.comp q = v) (un : ∀ w : B' →+* B', w.comp g = g → w.comp q = q → w = .id _)
include c ex un
theorem push (h : f.Etale ∧ f.Finite) : g.Etale ∧ g.Finite := by
  let := f.toAlgebra; let := p.toAlgebra; let := g.toAlgebra; let := (g.comp p).toAlgebra
  have : IsScalarTower A A' B' := .of_algebraMap_eq' rfl
  have : Algebra.Etale A B := h.1
  have : Module.Finite A B := h.2
  let l : A' ⊗[A] B →ₐ[A'] B' := Algebra.TensorProduct.lift (Algebra.ofId _ _) ⟨q, fun a => (RingHom.congr_fun c a).symm⟩ fun _ _ => .all _ _
  have e : ∀ a b, l (a ⊗ₜ b) = g a * q b := fun _ _ => rfl
  obtain ⟨w, a, b⟩ := ex (A' ⊗[A] B) _ _ Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  replace a : ∀ x, w (g x) = x ⊗ₜ 1 := RingHom.congr_fun a
  replace b : ∀ x, w (q x) = 1 ⊗ₜ x := RingHom.congr_fun b
  let E : A' ⊗[A] B ≃ₐ[A'] B' := .ofBijective l ⟨Function.LeftInverse.injective (g := w) fun x => x.inductionOn (motive := fun x => w (l x) = x)
    (fun x y => by simp [e, a, b]) fun x y r s => by rw [map_add, map_add, r, s], Function.RightInverse.surjective (g := w)
    (RingHom.congr_fun (un (l.toRingHom.comp w) (RingHom.ext fun x => by simp [e, a]) (RingHom.ext fun x => by simp [e, b])))⟩
  exact ⟨Algebra.Etale.of_equiv E, Module.Finite.equiv E.toLinearEquiv⟩
theorem of_localization_lem {a : A} (i : IsUnit (p a)) (h : (Localization.awayMap f a).Etale ∧ (Localization.awayMap f a).Finite) :
    g.Etale ∧ g.Finite := by
  have i' : IsUnit (q (f a)) := (RingHom.congr_fun c a : g _ = q _) ▸ i.map g
  have r : (Localization.awayMap f a).comp (algebraMap _ _) = (algebraMap _ _).comp f := RingHom.ext (AuxNs462.T.localization_alg_hom_eq_of_ring_hom_lem f a)
  have r1 := IsLocalization.Away.lift_comp (S := Localization.Away a) a i
  have r2 := IsLocalization.Away.lift_comp (S := Localization.Away (f a)) (f a) i'
  refine push (IsLocalization.Away.lift a i) (IsLocalization.Away.lift (f a) i') (IsLocalization.ringHom_ext (.powers a) ?_)
    (fun X _ u v k => ?_) (fun w u v => un w u (by rw [← r2, ← RingHom.comp_assoc, v])) h
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, r, r1, ← RingHom.comp_assoc, r2, c]
  · obtain ⟨w, b, b'⟩ := ex X u (v.comp (algebraMap _ _)) (by rw [RingHom.comp_assoc, ← r, ← RingHom.comp_assoc, ← k, RingHom.comp_assoc, r1])
    exact ⟨w, b, IsLocalization.ringHom_ext (.powers (f a)) (by rw [RingHom.comp_assoc, r2, b'])⟩
omit c ex un
theorem of_localization_ring_hom_lem {F : Type} [Field F] {Z Y S S' : Subring F} {h : F} (p : A →+* Z) (q : B →+* Y) (sp : Function.Surjective p)
    (sq : Function.Surjective q) (aux_sym_10669 : Z ≤ Y) (c : ∀ a, (q (f a)).1 = p a) (ker : ∀ (X : Type) [CommRing X] (w : B →+* X),
      (∀ a, p a = 1 → w (f a) = 1) → RingHom.ker q ≤ RingHom.ker w) (hz : h ∈ Z) (n : h ≠ 0) (e : S = aux_sym_7481 Z h hz) (e' : S' = aux_sym_7481 Y h (aux_sym_10669 hz))
    (l : S ≤ S') (aux_sym_9445 : Z ≤ S) (hu : IsUnit (inclusion aux_sym_9445 ⟨h, hz⟩)) {a : A} (i : IsUnit (((inclusion aux_sym_9445).comp p) a))
    (E : (Localization.awayMap f a).Etale ∧ (Localization.awayMap f a).Finite) : (inclusion l).Etale ∧ (inclusion l).Finite := by
  have aux_sym_7479 : Y ≤ S' := e' ▸ aux_le_lem_1737 _
  let := (inclusion aux_sym_9445).toAlgebra
  let := (inclusion aux_sym_7479).toAlgebra
  have := aux_lem_21588 hz n e aux_sym_9445
  have := aux_lem_21588 _ n e' aux_sym_7479
  refine of_localization_lem _ ((inclusion aux_sym_7479).comp q) (RingHom.ext fun a => Subtype.ext (c a).symm) (fun X _ u w r => ?_) (fun w _ r =>
    IsLocalization.ringHom_ext (.powers (⟨h, aux_sym_10669 hz⟩ : Y)) (RingHom.ext (sq.forall.2 (RingHom.congr_fun r)))) i E
  replace r : ∀ a, u (inclusion aux_sym_9445 (p a)) = w (f a) := RingHom.congr_fun r
  have k := ker X w fun a k => by rw [← r, k, map_one, map_one]
  obtain ⟨w₀, e₀⟩ : ∃ w₀ : Y →+* X, ∀ b, w₀ (q b) = w b := ⟨q.liftOfSurjective sq ⟨w, k⟩, q.liftOfRightInverse_comp_apply _ _ ⟨w, k⟩⟩
  have e₁ : ∀ a, w₀ (inclusion aux_sym_10669 a) = u (inclusion aux_sym_9445 a) := sp.forall.2 fun a => by
    rw [r, ← e₀]; exact congrArg w₀ (Subtype.ext (c a).symm)
  obtain ⟨w₁, r'⟩ := ring_hom_eq_lem_9 (aux_sym_10669 hz) n e' aux_sym_7479 w₀ ((e₁ ⟨_, hz⟩ : w₀ ⟨_, aux_sym_10669 hz⟩ = _).symm ▸ hu.map u)
  exact ⟨w₁, IsLocalization.ringHom_ext (.powers (⟨h, hz⟩ : Z)) (RingHom.ext fun a => (RingHom.congr_fun r' (inclusion aux_sym_10669 a)).trans (e₁ a)),
    RingHom.ext fun b => (RingHom.congr_fun r' (q b)).trans (e₀ b)⟩
theorem of_localization_ring_hom_lem_2 {F : Type} [Field F] {Z Y S S' : Subring F} {h : F} {P Q : Subring A} (e : A →+* F) (le : P ≤ Q)
    (p : ∀ a, a ∈ Z ↔ ∃ b ∈ P, e b = a) (q : ∀ a, a ∈ Y ↔ ∃ b ∈ Q, e b = a) (aux_sym_10669 : Z ≤ Y) (ker : ∀ (X : Type) [CommRing X] (w : Q →+* X),
      (∀ a k, e a = 1 → w ⟨a, le k⟩ = 1) → ∀ b : Q, e b = 0 → w b = 0) (hz : h ∈ Z) (n : h ≠ 0) (r : S = aux_sym_7481 Z h hz)
    (r' : S' = aux_sym_7481 Y h (aux_sym_10669 hz)) (l : S ≤ S') (u : P →+* S) (v : ∀ a, (u a).1 = e a) {a : P} (i : IsUnit (u a))
    (E : (Localization.awayMap (inclusion le) a).Etale ∧ (Localization.awayMap (inclusion le) a).Finite) :
    (inclusion l).Etale ∧ (inclusion l).Finite :=
  of_localization_ring_hom_lem (e.restrict P Z fun a k => (p _).2 ⟨a, k, rfl⟩) (e.restrict Q Y fun a k => (q _).2 ⟨a, k, rfl⟩)
    (fun a => let ⟨b, k, w⟩ := (p _).1 a.2; ⟨⟨b, k⟩, Subtype.ext w⟩) (fun a => let ⟨b, k, w⟩ := (q _).1 a.2; ⟨⟨b, k⟩, Subtype.ext w⟩) aux_sym_10669
    (fun _ => rfl) (fun X _ w k b c => ker X w (fun a c c' => k ⟨a, c⟩ (Subtype.ext c')) b (congrArg Subtype.val c)) hz n r r' l
    (r ▸ aux_le_lem_1737 _) (.of_mul_eq_one ⟨_, r ▸ aux_mem_lem_368 hz⟩ (Subtype.ext (mul_inv_cancel₀ n))) ((congrArg IsUnit (Subtype.ext (v a))).mp i) E
end
open MvPolynomial NumberField
theorem mem_of_alg_hom_lem_36 (h : ∀ (a : 𝓞 K) (c : aux_sym_4014), c.1 = (a : K) → W.κ a = algebraMap _ _ c) (a : 𝓞 K) : W.κ a ∈ aux_sym_2745 W.F V.toSubring := by
  have k : IsIntegral ℤ ((a : K) : ℂ) := a.isIntegral_coe.map K.val.toRingHom.toIntAlgHom
  obtain ⟨w, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 (k.tower_top (A := V))
  rw [h a ⟨_, mem_algebraicClosure_iff'.2 k.tower_top⟩ rfl]
  exact aux_sym_3826 ((congrArg (· ∈ V) r).mp w.2)
theorem aux_lem_7938 {N : ℕ} (n : V.valuation N = 1) : (N : W.F)⁻¹ ∈ aux_sym_2745 W.F V.toSubring :=
  ⟨(N : aux_sym_4014)⁻¹, (V.valuation_le_one_iff _).1 (by simp [n]), by simp⟩
theorem aux_eq_lem_481 (c : m.κ →₀ ℕ) : (∏ l ∈ c.support, (⟨_, m.aux_mem_lem_1810 V l⟩ : m.A V ⊤) ^ c l).1 = m.aux_sym_176 c := by simp; rfl
theorem aux_lem_27477 (h : aux_sym_1348 ψ (m.z (ε.symm i)) e) {X : Type} [CommRing X] (w : m.B V A →+* X) (k) (r : w ⟨m.z (ε.symm i), k⟩ = 1)
    (b : m.B V A) (u : e b = 0) : w b = 0 := by
  obtain ⟨N, b', d, r'⟩ := aux_sym_5556 (fun _ => aux_sym_4702.aux_sym_6157.aux_sym_6412.coeff_mem_lem_5) ⟨_, k⟩ (m.aux_sym_7014 _) b
  obtain rfl : b' = 0 := Subtype.ext (aux_injective_lem_259 (((h.iff d).2 ((r' _ (e.comp (Subring.subtype _)) (h.aux_sym_62 (m.aux_sym_7014 _))).trans u)).symm.trans (by simp)))
  rw [← r' _ w r, map_zero]
theorem aux_sym_4369 (t : aux_sym_5232 o m ε W ψ) {l N : ℕ} {H : aux_sym_7836.AuxNs4060 s.N l} (fin : aux_sym_6522 (AuxNs5052.fin (W := W) (H := H) (N := N)))
    (gen : aux_sym_6522 (AuxNs5052.gen (W := W) (H := H) (N := N))) (v : AuxNs1460 M) (n : V.valuation N = 1) (L : AuxNs5727 (D' := D) o 1 M A) (E : m.aux_sym_9612 V A) :
    W.aux_sym_9612 V.toSubring M := fun j => by
  obtain ⟨g1, g2, -, T₀, hT, aux_sym_3308⟩ := gen j
  obtain ⟨le, E⟩ := E
  have sl : ∀ {S}, W.S j ≤ S ↔ ((∀ a, W.κ a ∈ S) ∧ ∀ l, W.f (W.i j) l ∈ S) ∧ (N : W.F)⁻¹ ∈ S ∧ (W.h (W.i j) j 1)⁻¹ ∈ S := by
    intro S
    rw [g1, closure_le]
    simp only [Set.union_subset_iff, Set.range_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  have s0 := sl.1 le_rfl
  generalize W.i j = i at *
  have aux_sym_3308 : ∀ l, l = i ∨ l ∈ T₀ → X l ∣ W.U j := fun l k => k.elim (fun k => k ▸ (dvd_mul_right _ _).trans aux_sym_3308) fun k =>
    ((Finset.dvd_prod_of_mem _ k).mul_left _).trans aux_sym_3308
  obtain ⟨e, h⟩ := aux_decl_401 (i := i) t fun k => let ⟨_, u⟩ := aux_sym_3308 _ (.inl rfl); g2 (by simp [aux_sym_1752.h, u, k])
  have aux_sym_7755 : aux_sym_2745 W.F V.toSubring ≤ W.Z V.toSubring i := le_sup_left
  have aux_sym_8706 : ∀ a, W.κ a ∈ W.Z V.toSubring i := fun a => aux_sym_7755 (mem_of_alg_hom_lem_36 fin.2.2.2 a)
  have hz : W.h i j 1 ∈ W.Z V.toSubring i := aux_lem_80 aux_sym_8706 aux_mem_lem_1974 _
  have aux_sym_10669 : W.Z V.toSubring i ≤ W.B V.toSubring M i := fun a u => let ⟨_, f, p, _, r⟩ := aux_eq_lem_12474 t h u; r ▸ aux_mem_lem_1191 t h v L f (le p)
  have aux_sym_9445 : W.Z V.toSubring i ≤ W.S j ⊔ aux_sym_2745 W.F V.toSubring := aux_sym_3820 le_sup_right fun l => le_sup_left (a := W.S j) (s0.1.2 l)
  have aux_sym_6198 : W.S j ≤ aux_sym_7481 _ _ hz := sl.2 ⟨⟨fun a => aux_le_lem_1737 _ (aux_sym_8706 a), fun l => aux_le_lem_1737 _ (aux_mem_lem_1974 l)⟩,
    aux_le_lem_1737 _ (aux_sym_7755 (aux_lem_7938 n)), aux_mem_lem_368 _⟩
  have e1 := le_antisymm (sup_le aux_sym_6198 (aux_sym_7755.trans (aux_le_lem_1737 hz))) (aux_le_lem_1628 _ g2 aux_sym_9445 (le_sup_left (a := W.S j) s0.2.2))
  have e2 := le_antisymm (sup_le (fun _ k => (aux_sym_6198 k).imp fun _ => @aux_sym_10669 _) (aux_le_lem_1737 (aux_sym_10669 hz)))
    (aux_le_lem_1628 _ g2 le_sup_right (le_sup_left (a := W.S j) s0.2.2))
  obtain ⟨p, aux_sym_2⟩ : ∃ p : m.A V ⊤ →+* ↥(W.S j ⊔ aux_sym_2745 W.F V.toSubring), ∀ a, (p a).1 = e a :=
    ⟨e.restrict _ _ fun a k => aux_sym_9445 (aux_mem_lem_470 t h a k), fun _ => rfl⟩
  obtain ⟨c, k, u⟩ := aux_sym_4076 t hT i (m.A V ⊤).subtype Subtype.val_injective (⟨_, m.aux_mem_lem_1810 V ·⟩) (fun _ => rfl) p fun l k => by
    obtain ⟨P, r⟩ := aux_sym_3308 l k
    refine .of_mul_eq_one ⟨_, mul_mem (aux_sym_9445 (aux_lem_80 aux_sym_8706 aux_mem_lem_1974 P)) (le_sup_left (a := W.S j) s0.2.2)⟩ (Subtype.ext ?_)
    rw [Subring.coe_mul, aux_sym_2, aux_eq_lem_6905 t h, ← mul_assoc, Subring.coe_one, mul_inv_eq_one₀ g2, aux_sym_1752.h, r, eval₂_mul, eval₂_X]; rfl
  refine ⟨sup_le_sup_left (aux_sym_7755.trans aux_sym_10669) _, of_localization_ring_hom_lem_2 e le
    (fun _ => ⟨fun k => let ⟨_, f, b, _, r⟩ := aux_eq_lem_12474 t h k; ⟨f, b, r⟩, fun ⟨f, b, r⟩ => r ▸ aux_mem_lem_470 t h f b⟩)
    (fun _ => ⟨fun k => let ⟨_, f, b, _, r⟩ := aux_eq_lem_3843 t h v L k; ⟨f, b, r⟩, fun ⟨f, b, r⟩ => r ▸ aux_mem_lem_1191 t h v L f b⟩) aux_sym_10669
    (fun X _ w r => aux_lem_27477 h w _ (r _ (m.aux_mem_lem_1810 V _) (h.aux_sym_62 (m.aux_sym_7014 _)))) hz g2 e1 e2 _ p aux_sym_2 ?_ (E c k _ (aux_eq_lem_481 c))⟩
  rw [map_prod]
  exact IsUnit.prod_iff.2 fun l k => by rw [map_pow]; exact (u l k).pow _
theorem aux_decl_396 : aux_sym_8971 := fun _ _ _ _ _ o _ _ _ _ _ H N t fin gen =>
  ⟨fun M v => let ⟨_, L⟩ := aux_exists_lem_479 o M; aux_sym_4369 (V := ⊤) (H := H) t fin gen v (((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨N, trivial⟩).1
    (.of_mul_eq_one ⟨(N : ℂ)⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 fin.2.2.1.ne'))))) L (aux_lem_26991 t.is.1 v L).aux_lem_32148,
    fun _ _ _ => aux_sym_4369 (H := H) t fin gen⟩

end aux_sym_6671.aux_sym_2206.aux_sym_5471
