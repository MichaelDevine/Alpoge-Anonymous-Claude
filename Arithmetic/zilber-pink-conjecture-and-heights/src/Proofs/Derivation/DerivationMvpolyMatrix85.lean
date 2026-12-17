import Proofs.NumberField.NumberFieldMvpolyMatrix126
import Proofs.MvPolynomial.MvpolyIdealComplexLe2

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace aux_sym_4729.C.aux_sym_9112
open Matrix MvPolynomial K K.P AuxNs924
variable {c : Sc} {τ τ' ι U U' : Type} [Fintype τ] [Fintype τ'] [CommRing U] [CommRing U'] {υ : τ → U} {a b : U} {i j k R : ℕ}

attribute [local irreducible] aux_sym_9569
omit [Fintype τ] in
theorem aux_sym_1035 {f : MvPolynomial τ ℤ} (p : AuxNs30 R f) (l : 2 ≤ R) (t : τ) : AuxNs30 (aux_sym_9569^[4] R) (pderiv t f) := by
  classical
  refine ⟨le_trans (Finset.sup_le fun m h => le_trans ?_ (le_totalDegree (s := m + Finsupp.single t 1)
    (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv f m ▸ mem_support_iff.1 h))))) (p.1.trans (aux_sym_2349 4 _)), fun m => ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
    exact Nat.le_add_right _ _
  rw [coeff_pderiv]
  by_cases o : m + Finsupp.single t 1 ∈ f.support
  · have := (monomial_le_degreeOf t o).trans ((degreeOf_le_totalDegree f t).trans p.1)
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    exact aux_lem_24486 (p.2 _) (aux_lem_17504 (K := ℤ) (c := m t + 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega)) l
  · rw [notMem_support_iff.1 o, zero_mul]; exact aux_sym_738 ((by omega : 1 ≤ R).trans (aux_sym_2349 4 _))
class AuxNs34 (c : Sc) (υ : τ → U) (a : U) (j : outParam ℕ) : Prop where
  n : Fintype.card τ ≤ c.aux_sym_326 j
  h : ∃ f : MvPolynomial τ ℤ, AuxNs30 (c.aux_sym_326 j) f ∧ a = aeval υ f
namespace AuxNs34
theorem up (h : AuxNs34 c υ a i) (l : i ≤ j := by omega) : AuxNs34 c υ a j := ⟨h.n.trans (c.up l), h.h.imp fun _ q => ⟨aux_sym_2248 q.1 (c.up l), q.2⟩⟩
theorem aux_decl_157 (k : ℕ) [h : AuxNs34 c υ a j] (l : j ≤ k := by decide) : AuxNs34 c υ a k := h.up l
theorem aux_sym_353 [h : aux_sym_2733 c (Fintype.card τ) k] (t : τ) : AuxNs34 c υ (υ t) k := ⟨h.le, X t, aux_sym_10128 (aux_sym_105 (c.aux_sym_8675 k)) t, (aeval_X _ _).symm⟩
section
variable [aux_sym_2733 c (Fintype.card τ) k]
instance int {z : ℤ} [h : aux_sym_2733 c z.natAbs i] : AuxNs34 c υ (z : U) (max k i) := ⟨aux_sym_5 c _ _, C z, mvpoly_lem_295 (aux_lem_17504 (K := ℤ)
  ((Int.natCast_natAbs z).ge.trans (Int.ofNat_le.2 (aux_sym_5 c _ _))) (aux_sym_105 (c.aux_sym_8675 _))), by simp⟩
instance aux_sym_121 {n : ℕ} [h : aux_sym_2733 c n i] : AuxNs34 c υ (n : U) (max k i) := Int.cast_natCast (R := U) n ▸ int (z := n) (h := h)
instance aux_sym_256 : AuxNs34 c υ (0 : U) (max k 0) := Nat.cast_zero (R := U) ▸ aux_sym_121 (h := ⟨Nat.zero_le _⟩)
instance aux_sym_62 : AuxNs34 c υ (1 : U) (max k 0) := Nat.cast_one (R := U) ▸ aux_sym_121 (h := ⟨aux_sym_105 c.aux_sym_7269⟩)
instance aux_sym_8248 : AuxNs34 c υ (2 : U) (max k 0) := aux_sym_121 (n := 2) (h := ⟨aux_sym_105 c.aux_sym_7269⟩)
variable {t : Finset ι} {f : ι → U} [aux_sym_2733 c t.card i]
theorem aux_sym_39 (h : ∀ x ∈ t, AuxNs34 c υ (f x) j) : AuxNs34 c υ (∑ x ∈ t, f x) (max k (max i j) + 1) := by
  choose! g p e using fun x q => ((h x q).up (j := max k (max i j))).h
  exact ⟨aux_sym_5 c _ _, ∑ x ∈ t, g x, aux_sym_2248 (sum_of_card_lem_2 (aux_sym_5 c _ _) p) (c.aux_sym_212 _ 4), by rw [map_sum]; exact Finset.sum_congr rfl e⟩
theorem aux_decl_100 (h : ∀ x ∈ t, AuxNs34 c υ (f x) j) : AuxNs34 c υ (∏ x ∈ t, f x) (max k (max i j) + 1) := by
  choose! g p e using fun x q => ((h x q).up (j := max k (max i j))).h
  exact ⟨aux_sym_5 c _ _, ∏ x ∈ t, g x, aux_sym_2248 (prod_mem_lem_28 (aux_sym_5 c _ _) (aux_sym_5 c _ _) p) (c.aux_sym_212 _ 8), by rw [map_prod]; exact Finset.prod_congr rfl e⟩
instance [h : ∀ x, AuxNs34 c υ (f x) j] : AuxNs34 c υ (∑ x ∈ t, f x) (max k (max i j) + 1) := aux_sym_39 fun x _ => h x
instance [h : ∀ x, AuxNs34 c υ (f x) j] : AuxNs34 c υ (∏ x ∈ t, f x) (max k (max i j) + 1) := aux_decl_100 fun x _ => h x
end
section
variable [h : AuxNs34 c υ a i] [h' : AuxNs34 c υ b j]
instance aux_lem_591 {p : Prop} {_ : Decidable p} : AuxNs34 c υ (if p then a else b) (max i j) := by split_ifs; exacts [h.up, h'.up]
instance add : AuxNs34 c υ (a + b) (max i j + 1) := by
  have : aux_sym_2733 c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : AuxNs34 c υ (∑ x : Bool, if x then a else b) _).up
instance mul : AuxNs34 c υ (a * b) (max i j + 1) := by
  have : aux_sym_2733 c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : AuxNs34 c υ (∏ x : Bool, if x then a else b) _).up
omit h' in
instance aux_sym_191 : AuxNs34 c υ (-a) (i + 1) := by
  have : aux_sym_2733 c (Fintype.card τ) i := ⟨h.n⟩
  have : aux_sym_2733 c (-1 : ℤ).natAbs 0 := ⟨aux_sym_105 c.aux_sym_7269 (k := 1)⟩
  simpa using (inferInstance : AuxNs34 c υ ((-1 : ℤ) * a) _).up
omit h' in
instance pow {n : ℕ} [aux_sym_2733 c n j] : AuxNs34 c υ (a ^ n) (max i j + 1) := by
  have : aux_sym_2733 c (Fintype.card τ) i := ⟨h.n⟩
  simpa using (inferInstance : AuxNs34 c υ (∏ _ ∈ Finset.range n, a) _).up
instance aux_sym_60 : AuxNs34 c υ (a - b) (max i (j + 1) + 1) := (sub_eq_add_neg a b).symm ▸ inferInstance
end
section
variable [aux_sym_2733 c (Fintype.card τ) k] {n : ℕ} [aux_sym_2733 c n i] {M : Matrix (Fin n) (Fin n) U} [h : ∀ p q, AuxNs34 c υ (M p q) j]
instance det : AuxNs34 c υ M.det (max k (max i j) + 3) := by
  have : aux_sym_2733 c (Fintype.card (Equiv.Perm (Fin n))) (i + 1) := aux_sym_2733.aux_decl_314 Fintype.card_perm
  have (e : ℤˣ) : aux_sym_2733 c (e : ℤ).natAbs 0 := ⟨(Int.units_natAbs e).trans_le (aux_sym_105 c.aux_sym_7269)⟩
  rw [det_apply']
  exact up inferInstance
instance aux_decl_76 {p q} : AuxNs34 c υ (M.adjugate p q) (max k (max i j) + 3) := by
  have (u v : Fin n) : AuxNs34 c υ (M.updateRow q (Pi.single p 1) u v) (max k j) := by
    rw [updateRow_apply, Pi.single_apply]; exact up inferInstance
  rw [adjugate_apply]
  exact up inferInstance
end
variable {x : τ' → U'} {a' : U'} (ψ : U' →+* U) [n : aux_sym_2733 c (Fintype.card τ) j] (h : AuxNs34 c x a' j) (h' : ∀ t, AuxNs34 c υ (ψ (x t)) j)
include h h'
theorem ev : AuxNs34 c υ (ψ a') (j + 1) := by
  obtain ⟨f, p, rfl⟩ := h.h
  choose g q e using fun t => (h' t).h
  refine ⟨aux_sym_5 c _ _, bind₁ g f, aux_sym_2248 (of_mvpoly_card_lem_2 n.le h.n (aux_sym_105 (c.aux_sym_8675 j)) q p) (c.aux_sym_212 _ 28), ?_⟩
  rw [aeval_bind₁, ← funext e]
  exact comp_aeval_apply x ψ.toIntAlgHom f
theorem aux_sym_1508 (d : Derivation ℤ U U) (hd : ∀ t, AuxNs34 c υ (d (ψ (x t))) j) : AuxNs34 c υ (d (ψ a')) (j + 4) := by
  classical
  obtain ⟨f, p, rfl⟩ := h.h
  have e (f : MvPolynomial τ' ℤ) : d (ψ (aeval x f)) = ∑ t, ψ (aeval x (pderiv t f)) * d (ψ (x t)) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q u v => simp only [map_add, u, v, add_mul, Finset.sum_add_distrib]
    | mul_X p i u =>
      simp only [map_mul, map_add, aeval_X, Derivation.leibniz, u, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
        mul_assoc, pderiv_X, Pi.single_apply]
      simp [apply_ite]
  have (t : τ') : AuxNs34 c υ (ψ (aeval x (pderiv t f))) (j + 1 + 1) := ev ψ (n := ⟨aux_sym_5 c _ _⟩) ⟨h.n.trans c.up, _,
    aux_sym_2248 (aux_sym_1035 p (aux_sym_105 (c.aux_sym_8675 j)) t) (c.aux_sym_212 _ 4), rfl⟩ fun t => (h' t).up
  have : aux_sym_2733 c (Fintype.card τ') j := ⟨h.n⟩
  rw [e]
  exact up inferInstance
omit n h h'
theorem aux_decl_53 [n : aux_sym_2733 c (Fintype.card τ) j] [aux_sym_2733 c R 0] {f : MvPolynomial τ ℤ} (h : aux_sym_1601 R f) : AuxNs34 c υ (aeval υ f) j :=
  ⟨n.le, f, ⟨h.1.trans (aux_sym_5 c _ _), fun m => aux_lem_17504 (K := ℤ) ((h.2 m).trans (Int.ofNat_le.2 (aux_sym_5 c _ _))) (aux_sym_105 (c.aux_sym_8675 _))⟩, rfl⟩
theorem aux_sym_241 (h : AuxNs34 c υ a j) : aux_sym_10005 (c.aux_sym_326 (j + 1)) υ a := h.h.imp fun f q => ⟨⟨q.1.1.trans c.up, fun m => by
  have := (AuxNs366.aux_sym_1298 _ _ (aux_sym_2284 (Int.castRingHom ℂ) (q.1.2 m))).1
  rw [eq_intCast, Complex.norm_intCast] at this
  exact le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (aux_sym_5 c (c.aux_sym_326 j + 1) _))⟩, q.2⟩
theorem toC (h : AuxNs34 c υ a j) : ∃ f : MvPolynomial τ ℂ, AuxNs30 (c.aux_sym_326 j) f ∧ ∀ ψ : U →+* ℂ, ψ a = eval (ψ ∘ υ) f := by
  obtain ⟨f, p, rfl⟩ := h.h
  exact ⟨f.map (Int.castRingHom ℂ), ⟨(Finset.sup_mono (support_map_subset _ _)).trans p.1, fun m => by
    rw [coeff_map]; exact aux_sym_2284 _ (p.2 m)⟩, fun ψ => (comp_aeval_apply υ ψ.toIntAlgHom f).trans (eval₂_eq_eval_map _ _ _)⟩
end AuxNs34

theorem aux_sym_7090 (aux_sym_407 : auxDef_9569) {α : Type} [AuxNs165 ℂ α] (g : aux_sym_6058 R) (n : aux_decl_368 ℂ α ≤ R) (n' : Fintype.card τ ≤ R) {S : α × (τ → ℂ) → Prop} (h : aux_sym_7604 R S)
    {a : α} {b : MvPolynomial τ ℂ} (aux_sym_3389 : b ≠ 0) (hb : ∀ x, eval x b ≠ 0 → S (a, x)) :
    ∃ x : τ → ℕ, (∀ t, x t ≤ A 4 R) ∧ S (a, Nat.cast ∘ x) := by
  classical
  by_contra! o
  have e := ((aux_sym_407 α τ R (¬S ·) a g n n' fun _ _ _ _ e k u => k (h _ _ _ _ (aux_lem_7241 e) u)).2 _ (Set.mem_insert _ _)).1
  refine aux_sym_3389 ((Ideal.span_le (I := ⊥)).2 (fun f q => eq_zero_of_eval_zero_at_prod_finset f
    (fun _ => (Finset.range (A 4 R + 1)).image Nat.cast) (fun t => ?_) fun x u => ?_) (e.le fun x u => by_contra fun v => u (hb x v)))
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree f t).trans q.2)
  · choose y v w using fun t => Finset.mem_image.1 (u t)
    obtain rfl : Nat.cast ∘ y = x := funext w
    exact q.1 _ (o y fun t => Finset.mem_range_succ_iff.1 (v t))
theorem localization_alg_hom_lem_13 (aux_sym_407 : auxDef_9569) (g : aux_sym_6058 R) (h : aux_sym_5771 R υ) {e : U} (he : IsIdempotentElem e) :
    aux_sym_5771 (A 20 R) (algebraMap U (Localization.Away e) ∘ υ) := by
  classical
  obtain ⟨n, top, aux_sym_7769⟩ := h
  have l := aux_le_lem_2368 10 R
  refine ⟨n.trans (aux_le_lem_2368 _ _), by
    rw [Set.range_comp, ← RingHom.map_closure, top, ← RingHom.range_eq_map, RingHom.range_eq_top]
    exact IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem e he, ?_⟩
  obtain ⟨H, rfl⟩ : ∃ H : MvPolynomial τ ℤ, aeval υ H = e := (Subring.closure_le (t := (aeval (R := ℤ) υ).toRingHom.range)).2
    (Set.range_subset_iff.2 fun t => ⟨X t, aeval_X _ _⟩) (top.ge trivial)
  have v (x : U →+* ℂ) : aeval (x ∘ υ) (H.map (algebraMap ℤ ℂ)) = x (aeval υ H) :=
    (aeval_map_algebraMap ℂ _ _).trans (comp_aeval_apply υ x.toIntAlgHom H).symm
  generalize H.map (algebraMap ℤ ℂ) = G, aeval υ H = e at v he ⊢
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z : (τ → ℂ) → Prop, Z = fun ξ => ∃ x : U →+* ℂ, ξ = x ∘ υ := ⟨_, rfl⟩
  have aux_sym_7456 : aux_sym_7604 (A 10 R) fun p : Unit × (τ → ℂ) => Z p.2 := by
    have : aux_sym_2733 (aux_sym_10768 g) (Fintype.card τ) 0 := ⟨n⟩
    have := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 g) (aux_sym_5944 ▸ aux_sym_7769 : aux_sym_7604 R Z)).comp
    exact aux_sym_10488 (aux_sym_10768 g) 10
  subst aux_sym_5944
  rintro _ _ _ ξ E ⟨y, rfl⟩
  let x := y.comp (algebraMap U _)
  have x1 : x e = 1 := (IsIdempotentElem.iff_eq_one_of_isUnit ((IsLocalization.Away.algebraMap_isUnit e).map y)).1 (he.map x)
  obtain ⟨x', rfl⟩ := aux_lem_13039 aux_sym_7769 (aux_le_lem_2368 20 R) _ _ _ _ E ⟨x, rfl⟩
  have := RingHom.ker_isPrime (aeval (R := ℂ) (x ∘ υ))
  obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal ℂ {ξ | ∃ x : U →+* ℂ, ξ = x ∘ υ})
    (J := RingHom.ker (aeval (R := ℂ) (x ∘ υ))) fun f u => u _ ⟨x, rfl⟩
  have z := aux_lem_13039 (complex_mem_of_mvpoly_ideal_lem ((g.trans l).trans (aux_le_lem_2368 9 _)) ((n.trans l).trans (aux_le_lem_2368 9 _)) (((aux_sym_407 Unit τ _ _ () (g.trans l) (Nat.zero_le _)
    (n.trans l) aux_sym_7456).2 q (.inr aux_sym_1323)).2 (·.elim))) (le_refl (A 20 R)) _ _ _ _ E aux_sym_1492
  have aux_sym_9368 : x' e = 1 := by
    refine ((aux_sym_1323.1.1.mem_or_mem (aux_sym_1323.1.2 (show G * (G - 1) ∈ _ from ?_))).elim (fun u => absurd ((v x).symm.trans (aux_sym_1492 u)) (by simp [x1]))
      fun u => by simpa only [map_sub, map_one, v, sub_eq_zero] using z _ u)
    rintro _ ⟨w, rfl⟩
    rw [map_mul, map_sub, map_one, v, mul_sub, mul_one, ← map_mul, he, sub_self]
  exact ⟨IsLocalization.Away.lift e (aux_sym_9368 ▸ isUnit_one), funext fun t => (IsLocalization.Away.lift_eq _ _ _).symm⟩

end aux_sym_4729.C.aux_sym_9112
