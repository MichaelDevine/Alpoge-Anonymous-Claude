import Proofs.Matrix.MatrixLinearMapLocalRingMem6
import Proofs.Matrix.MatrixSubring
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open IsLocalRing
variable {ρ : Fin l → ℤ} {Λ : AuxStruct24 l} {S : Set (Fin l → ℤ)} {g g' t u : aux_sym_5046 n R} {y h d : aux_sym_3583 n R}

theorem aux_sym_10618 {B L K : Type} [CommRing B] [Field L] [Field K] (ψ : B →+* L) (s : Function.Surjective ψ) (β : B →+* K)
    (i : Function.Injective β) : ∃ (O : ValuationSubring K) (β' : B →+* O) (lam : L →+* ResidueField O),
      (∀ b, (β' b : K) = β b) ∧ ∀ b, lam (ψ b) = residue O (β' b) := by
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring ((RingHom.ker ψ).map β.rangeRestrict) fun e => by
    obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := (Ideal.mem_map_iff_of_surjective _ β.rangeRestrict_surjective).1 ((Ideal.eq_top_iff_one _).1 e)
    obtain rfl := i ((congrArg Subtype.val aux_sym_6691).trans (map_one β).symm)
    exact one_ne_zero ((map_one ψ).symm.trans aux_sym_8407)
  exact ⟨O, β.codRestrict O fun b => h1 ⟨b, rfl⟩, ψ.liftOfSurjective s ⟨(residue O).comp (β.codRestrict O fun b => h1 ⟨b, rfl⟩), fun b e =>
    (residue_eq_zero_iff _).2 (O.coe_mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_map_of_mem _ e, rfl⟩))⟩, fun _ => rfl,
    fun b => ψ.liftOfRightInverse_comp_apply _ _ _ b⟩
theorem subring_eq_lem_11 {K : Type} [Field K] {O : ValuationSubring K} (δ : AuxNs1249 H O) {g : aux_sym_5046 n K} (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ aux_sym_10408 H Λ ⊤ 1, ∃ t ∈ T H ⊤, ∃ k ∈ G H Λ (⊤ : Subring O), O.subtype.mapMatrix k = t * u * g := by
  obtain ⟨u, a, t, b, _, c, rfl⟩ := aux_sym_10.AuxNs1249.aux_sym_5282 (O := O) δ (aux_sym_10.aux_sym_6287 δ.aux_sym_8325) hg
  obtain ⟨k, aux_sym_5336, rfl⟩ := aux_sym_10.aux_lem_1765 (A := O.toSubring) δ.two c
  obtain ⟨u', u1, -, aux_sym_8753⟩ := (δ.map O.subtype).aux_lem_11867 a
  obtain ⟨t', t1, -, t2⟩ := aux_lem_10361 b
  exact ⟨u', u1, t', t1, k, aux_sym_5336, by rw [← mul_assoc, aux_sym_10.aux_eq_lem_16063 t2 aux_sym_8753, one_mul]; rfl⟩
theorem subring_finset_mem_lem (hg : g ∈ G H Λ ⊤) : ∃ s : Finset R, ∀ A : Subring R, ↑s ⊆ (A : Set R) → g ∈ G H Λ A := by
  classical
  exact aux_sym_10.aux_lem_28196 (P := fun g => ∃ s : Finset R, ∀ A : Subring R, ↑s ⊆ (A : Set R) → g ∈ G H Λ A)
    (fun u _ => ⟨Finset.univ.image (fun k => (u k).1) ∪ Finset.univ.image fun k => (u k)⁻¹.1, fun A e =>
      aux_lem_7219 (aux_sym_10.aux_sym_5469.2 ⟨u, fun k => ⟨e (by simp), e (by simp)⟩, rfl⟩)⟩) (fun i a b c _ => ⟨{c}, fun A e => aux_mem_lem_2281 a b (e (by simp))⟩)
    (fun a b ⟨s, c⟩ ⟨t, d⟩ => ⟨s ∪ t, fun A e => mul_mem (c A fun _ f => e (by simp [f])) (d A fun _ f => e (by simp [f]))⟩) hg
theorem aux_sym_296 (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Nontrivial B] [Algebra k B] [Algebra.FiniteType k B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal B
  let _ := Ideal.Quotient.field Q
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k Q)⟩
theorem spec {k κ : Type} [Field k] [IsAlgClosed k] [Field κ] (lam : k →+* κ) (h2 : IsUnit (2 : k)) {g : aux_sym_5046 n κ} (hg : g ∈ G H Λ ⊤) (z : κ) :
    ∃ (A : Subring κ) (c : k →+* A) (χ : A →+* k), A.subtype.comp c = lam ∧ χ.comp c = .id k ∧ z ∈ A ∧
      ∃ g₀ ∈ G H Λ (⊤ : Subring A), g = A.subtype.mapMatrix g₀ := by
  classical
  obtain ⟨s, hs⟩ := subring_finset_mem_lem hg
  let _ := lam.toAlgebra
  let B := Algebra.adjoin k (↑(insert z s) : Set κ)
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset _)
  obtain ⟨χ⟩ := aux_sym_296 k B
  exact ⟨B.toSubring, algebraMap k B, χ.toRingHom, rfl, RingHom.ext χ.commutes, Algebra.subset_adjoin (by simp),
    aux_sym_10.aux_lem_1765 (map_ofNat (algebraMap k B) 2 ▸ h2.map (algebraMap k B) : IsUnit (2 : B)) (hs _ fun _ a => Algebra.subset_adjoin (by simp [a]))⟩
open PowerSeries in
theorem aux_lem_553 (k : Type) [Field k] : ∃ (F : Type) (_ : Field F) (ι : k⟦X⟧ →+* F) (O : ValuationSubring F) (B : Subring k⟦X⟧) (j : B →+* O)
    (c : k →+* B) (s : B), O.subtype.comp j = ι.comp B.subtype ∧ B.subtype.comp c = C ∧ s.1 = X ∧ residue O (j s) = 1 ∧
      ∀ r : B, IsUnit (constantCoeff r.1) → IsUnit (residue O (j r)) → IsUnit r := by
  have i := IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)
  obtain ⟨O, β, lam, h1, h2⟩ := aux_sym_10618 (Polynomial.evalRingHom (1 : k)) (fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩)
    ((algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).comp Polynomial.coeToPowerSeries.ringHom) (i.comp (Polynomial.coe_injective k))
  have m : ∀ p : Polynomial k, (p : k⟦X⟧) ∈ O.toSubring.comap (algebraMap _ _) := fun p => (h1 p ▸ (β p).2 : _ ∈ O)
  refine ⟨_, _, algebraMap _ _, O, O.toSubring.comap (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)), ((algebraMap k⟦X⟧ _).comp (Subring.subtype _)).codRestrict O
    fun r => Subring.mem_comap.1 r.2,
    (C : k →+* k⟦X⟧).codRestrict _ fun a => Polynomial.coe_C a ▸ m _, ⟨_, m Polynomial.X⟩, rfl, rfl, Polynomial.coe_X,
    (congrArg _ (Subtype.ext (h1 _).symm)).trans ((h2 _).symm.trans (by simp)), fun r a b => ?_⟩
  obtain ⟨p, hp⟩ := (isUnit_iff_constantCoeff.2 a).exists_right_inv
  obtain ⟨q, hq⟩ := (isUnit_of_map_unit _ _ b).exists_left_inv
  have : (q : FractionRing k⟦X⟧) = algebraMap _ _ p :=
    left_inv_eq_right_inv (a := algebraMap k⟦X⟧ _ r.1) (congrArg Subtype.val hq) (by rw [← map_mul, hp, map_one])
  exact IsUnit.of_mul_eq_one ⟨p, Subring.mem_comap.2 (this ▸ q.2)⟩ (Subtype.ext hp)
theorem subring_eq_of_ring_hom_lem {B k₀ k₁ : Type} [CommRing B] [CommRing k₀] [CommRing k₁] (c : R →+* B) (e₀ : B →+* k₀) (e₁ : B →+* k₁) {s : B}
    (h0 : e₀ s = 0) (h1 : e₁ s = 1) (hu : ∀ r, IsUnit (e₀ r) → IsUnit (e₁ r) → IsUnit r) (h2 : IsUnit (2 : R)) (hg : g ∈ G H Λ ⊤) :
    ∃ p ∈ G H Λ (⊤ : Subring B), e₀.mapMatrix p = 1 ∧ e₁.mapMatrix p = (e₁.comp c).mapMatrix g := by
  have t2 : IsUnit (2 : B) := map_ofNat c 2 ▸ h2.map c
  let M : Submonoid (aux_sym_5046 n R) := ⟨⟨{g | ∃ p ∈ G H Λ (⊤ : Subring B), e₀.mapMatrix p = 1 ∧ e₁.mapMatrix p = (e₁.comp c).mapMatrix g},
    fun ⟨_, a, b, d⟩ ⟨_, a', b', d'⟩ => ⟨_, mul_mem a a', by rw [map_mul, b, b', one_mul], by rw [map_mul, map_mul, d, d']⟩⟩,
    1, one_mem _, map_one _, by rw [map_one, map_one]⟩
  refine (sup_le (aux_sym_10381 fun ν u _ _ => ?_) (aux_sym_2393 fun i a b z _ => ⟨_, aux_mem_lem_2281 a b (a := s * c z) trivial, ?_, ?_⟩) : _ ≤ M) hg
  · obtain ⟨v, aux_sym_6589⟩ := hu (1 + s * (c u - 1)) (by simp [h0]) (by simpa [h1] using (u.isUnit.map c).map e₁)
    exact ⟨_, aux_lem_7219 (aux_mem_lem_1549 ν (u := v) trivial trivial), by rw [aux_sym_10593, ← aux_lem_29525 (H := H) ν]; exact congrArg _ (Units.ext (by simp [aux_sym_6589, h0])),
      by rw [aux_sym_10593, aux_sym_10593]; exact congrArg _ (Units.ext (by simp [aux_sym_6589, h1]))⟩
  · rw [aux_sym_1708 _ t2, map_mul, h0, zero_mul, aux_eq_lem_213]
  · rw [aux_sym_1708 _ t2, aux_sym_1708 _ h2, map_mul, h1, one_mul]; rfl
section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem aux_eq_lem_724 (g : aux_sym_5046 n R) (y : aux_sym_3583 n R) : φ.mapMatrix g *ᵥ (φ ∘ y) = φ ∘ (g *ᵥ y) := funext fun i => (φ.map_mulVec g y i).symm
theorem aux_mem_lem_16 (a : y ∈ submoduleDef_96 H R S) : φ ∘ y ∈ submoduleDef_96 H R' S := fun i b => by simp [a i b]
theorem aux_mem_lem_2034 (i : Function.Injective φ) (a : φ ∘ y ∈ submoduleDef_96 H R' S) : y ∈ submoduleDef_96 H R S := fun j b => i ((a j b).trans (map_zero φ).symm)
theorem aux_eq_lem_10227 (y : aux_sym_3583 n R) : φ.mapMatrix (ad H.L R y) = ad H.L R' (φ ∘ y) := by ext; simp [ad, Matrix.sum_apply]
theorem aux_lem_13832 (a : g ∈ AuxStruct242 H R S) : φ.mapMatrix g ∈ AuxStruct242 H R' S := fun i j b => by simp [a i j b]
theorem aux_mem_lem_2590 (i : Function.Injective φ) (a : φ.mapMatrix g ∈ AuxStruct242 H R' S) : g ∈ AuxStruct242 H R S :=
  fun p q b => i ((a p q b).trans (map_zero φ).symm)
variable (H) in
def aux_sym_10252 (k g : aux_sym_5046 n R) : Prop := ∃ k', k * k' = 1 ∧ k * g * k' ∈ AuxStruct242 H R (aux_sym_10149 (l := l) 1)
theorem aux_sym_10252.map (a : aux_sym_10252 H t g) : aux_sym_10252 H (φ.mapMatrix t) (φ.mapMatrix g) :=
  let ⟨k, b, c⟩ := a; ⟨φ.mapMatrix k, by rw [← map_mul, b, map_one], by rw [← map_mul, ← map_mul]; exact aux_lem_13832 φ c⟩
theorem aux_sym_10252.aux_sym_254 (i : Function.Injective φ) (e : t * u = 1) (a : aux_sym_10252 H (φ.mapMatrix t) (φ.mapMatrix g)) : aux_sym_10252 H t g :=
  let ⟨k, b, c⟩ := a
  ⟨u, e, aux_mem_lem_2590 φ i (by rwa [map_mul, map_mul, right_inv_eq_right_inv (by rw [← map_mul, e, map_one] : _ * φ.mapMatrix u = 1) b])⟩
end
theorem aux_sym_8465.aux_sym_4618 [IsLocalRing R] (γ : aux_sym_8465 H R) (δ : AuxNs1249 H R) (hg : g ∈ G H Λ ⊤) (e : g ∈ AuxStruct242 H R (aux_sym_10149 (l := l) 1)) : ∃ t ∈ T H ⊤, ∃ u ∈ aux_sym_10408 H Λ ⊤ 1, g = t * u := by
  obtain ⟨u, a, v, b, m, c, rfl⟩ := γ.aux_lem_17084 δ hg (aux_sym_10551 (γ.aux_lem_3476 hg).choose_spec.2.1 (Or.inr (aux_mem_lem_1906 e).2))
  replace c := aux_sym_10.aux_mem_lem_1370 (aux_sym_10.aux_sym_6287 γ.aux_sym_8325) c
  obtain ⟨v', v1, v2, -⟩ := γ.aux_lem_11867 b
  obtain ⟨m', m1, aux_sym_1112, -⟩ := aux_lem_10361 c
  have := aux_mem_lem_1909 e (aux_mem_lem_1909 (γ.mem_of_subring_lem_8 v1) (aux_sym_5015 (aux_sym_10149 (l := l) 1) m1).2 fun _ a _ b => add_mem a b) fun _ a _ b => add_mem a b
  rw [mul_assoc u, mul_assoc u, aux_sym_10.aux_eq_lem_16063 aux_sym_1112 v2, mul_one] at this
  exact ⟨m, c, v, b, by rw [γ.aux_eq_lem_56 a (by rwa [neg_neg]), one_mul]⟩
theorem AuxStruct77.aux_eq_zero_lem_538 (γ : AuxStruct77 H R) (hd : ad H.L R h = diagonal d) (h0 : h ∈ submoduleDef_96 H R {0}) (hy : y - h ∈ submoduleDef_96 H R (aux_sym_326 Λ ρ 0)) :
    ∃ u ∈ aux_sym_10408 H Λ ⊤ ρ, ∃ z ∈ submoduleDef_96 H R (aux_sym_326 Λ ρ 0), (∀ a, IsUnit (d a) → z a = 0) ∧ u *ᵥ y = h + z := by
  have : ∀ k, ∃ u ∈ aux_sym_10408 H Λ ⊤ ρ, ∃ z ∈ submoduleDef_96 H R (aux_sym_326 Λ ρ 0), (∀ a, IsUnit (d a) → z a = 0) ∧ u *ᵥ y - (h + z) ∈ submoduleDef_96 H R (aux_sym_326 Λ ρ k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, 0, zero_mem _, fun _ _ => rfl, by rwa [one_mulVec, add_zero]⟩
    | succ k ih =>
      obtain ⟨u, u1, z, aux_sym_7014, aux_sym_619, aux_sym_8753⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w, u *ᵥ y = h + z + w := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hw, add_sub_cancel_left] at aux_sym_8753
      have aux_sym_6643 : w ∈ submoduleDef_96 H R (aux_sym_326 Λ ρ 0) := fun a b => aux_sym_8753 a fun c => b ⟨c.1, (Int.natCast_nonneg k).trans_lt c.2⟩
      have e0 : (fun a => Ring.inverse (d a) * w a) ∈ submoduleDef_96 H R (aux_sym_326 Λ ρ k) := fun a b => mul_eq_zero_of_right _ (aux_sym_8753 a b)
      obtain ⟨t, t1, t2⟩ := γ.aux_sym_4048 e0
      refine ⟨_, mul_mem t1 u1, z + (w - diagonal d *ᵥ fun a => Ring.inverse (d a) * w a), fun a b => by simp [mulVec_diagonal, aux_sym_7014 a b, aux_sym_6643 a b],
        fun a b => by simp [mulVec_diagonal, aux_sym_619 a b, Ring.mul_inverse_cancel_left _ _ b], ?_⟩
      convert add_mem (aux_sym_3569 t2 h0 (by rintro v a _ rfl; rwa [add_zero])) (aux_sym_3569 (add_mem (aux_sym_5843 t2 k.le_succ) (aux_sym_3170 e0)) (add_mem aux_sym_7014 aux_sym_6643) fun v a z b =>
        (⟨add_mem a.1 b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩ : _ ∈ aux_sym_326 Λ ρ (k + 1))) using 1
      rw [← mulVec_mulVec, hw, sub_add_cancel, sub_mulVec _ (ad _ _ _), aux_eq_lem_10312, hd]
      simp only [sub_mulVec, one_mulVec, mulVec_add]; abel
  obtain ⟨k, hk⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ ρ).toNat
  obtain ⟨u, a, z, b, c, e⟩ := this k
  exact ⟨u, a, z, b, c, sub_eq_zero.1 (funext fun b => e b fun c => by have := c.2; have := hk b; omega)⟩
theorem AuxStruct77.aux_eq_lem_16288 {k : Type} [Field k] (γ : AuxStruct77 H k) {t u : aux_sym_5046 n k} (ht : t ∈ T H ⊤) (hu : u ∈ aux_sym_10408 H Λ ⊤ ρ) :
    ∃ v ∈ aux_sym_10408 H Λ ⊤ ρ, ∃ u' ∈ aux_sym_10408 H Λ ⊤ ρ, v * (t * u) = t * u' * v ∧ t * u' = u' * t := by
  obtain ⟨t', t1, t2, aux_sym_9222⟩ := aux_lem_10361 ht
  obtain ⟨z, -, rfl⟩ := aux_sym_10.aux_sym_5469.1 t1
  let Λ' : AuxStruct24 l := Λ ⊓ (AddMonoidHom.mk' (fun v => Additive.ofMul (aux_sym_10.aux_sym_78 z v)) fun a b => congrArg _ (aux_sym_10.aux_eq_lem_11489 z a b)).ker
  have cm : ∀ e ∈ aux_sym_10408 H Λ' ⊤ ρ, t * e = e * t := fun e a => by
    have : aux_sym_10.aux_sym_2003 H z * e = e * aux_sym_10.aux_sym_2003 H z := Matrix.ext fun p q => by
      rw [aux_sym_10.aux_sym_2003, diagonal_mul, mul_diagonal, mul_comm]
      exact (em (H.wt p - H.wt q ∈ Λ')).elim (fun c => by rw [← sub_add_cancel (H.wt p) (H.wt q), aux_sym_10.aux_eq_lem_11489, show aux_sym_10.aux_sym_78 z _ = 1 from c.2, one_mul])
        fun c => by rw [(γ.aux_le_lem_5300 (aux_lem_27901 a)).2 p q c, zero_mul, zero_mul]
    rw [← mul_one (t * e), ← aux_sym_9222, mul_assoc, ← mul_assoc e, ← this, ← mul_assoc, ← mul_assoc, t2, one_mul]
  have le : aux_sym_10408 H Λ' (⊤ : Subring k) ρ ≤ aux_sym_10408 H Λ ⊤ ρ := aux_lem_11908 fun _ _ a => ⟨a.1.1, a.2⟩
  have : ∀ j, ∃ v ∈ aux_sym_10408 H Λ ⊤ ρ, ∃ u₁ ∈ aux_sym_10408 H Λ ⊤ ρ, ∃ u₀ ∈ aux_sym_10408 H Λ' ⊤ ρ, v * (t * u) = t * u₁ * v ∧ u₁ - u₀ ∈ AuxStruct242 H k (aux_sym_326 Λ ρ j) := fun j => by
    induction j with
    | zero => exact ⟨1, one_mem _, u, hu, 1, one_mem _, by simp, (γ.aux_sym_2245.1 hu).2⟩
    | succ j ih =>
      obtain ⟨v, v1, p, p1, q, aux_sym_1323, e, f⟩ := ih
      have L : ∀ {a b y}, b ∈ aux_sym_10408 H Λ ⊤ ρ → y ∈ submoduleDef_96 H k (aux_sym_326 Λ ρ j) → a - 1 - ad H.L k y ∈ AuxStruct242 H k (aux_sym_326 Λ ρ (j + 1)) →
          a * b - b - ad H.L k y ∈ AuxStruct242 H k (aux_sym_326 Λ ρ (j + 1)) ∧ b * a - b - ad H.L k y ∈ AuxStruct242 H k (aux_sym_326 Λ ρ (j + 1)) := fun {a b y} h1 h2 h3 => by
        have h4 := add_mem (aux_sym_5843 h3 j.le_succ) (aux_sym_3170 h2)
        exact ⟨by convert add_mem h3 (aux_sym_5843 (aux_lem_5778 (aux_sym_10.aux_mem_lem_19 Λ) h4 (γ.aux_sym_2245.1 h1).2) (by omega)) using 1; noncomm_ring,
          by convert add_mem h3 (aux_sym_5843 (aux_lem_5778 (aux_sym_10.aux_mem_lem_19 Λ) (γ.aux_sym_2245.1 h1).2 h4) (by omega)) using 1; noncomm_ring⟩
      obtain ⟨q', aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := γ.aux_lem_11867 (le aux_sym_1323)
      obtain ⟨y, aux_sym_2778, y2⟩ := aux_mem_lem_1545 γ (M := q' * p - 1) (by rw [add_sub_cancel]; exact (γ.aux_sym_2245.1 (mul_mem aux_sym_1492 p1)).1) (by
        convert add_mem f (aux_sym_5843 (aux_lem_5778 (aux_sym_10.aux_mem_lem_19 Λ) (γ.aux_sym_2245.1 aux_sym_1492).2 f) (by omega)) using 1
        rw [sub_mul, one_mul, add_sub_cancel, mul_sub, aux_sym_9620])
      replace aux_sym_2778 : y ∈ submoduleDef_96 H k (aux_sym_326 Λ ρ j) := fun _ => γ.aux_decl_429 aux_sym_2778
      obtain ⟨y₀, a1, a2, a3⟩ := aux_mem_lem_1090 (H := H) Λ' y
      obtain ⟨r, r1, r2⟩ := γ.aux_sym_4048 (Λ := Λ') (ν := ρ) (k := j) (y := y₀) fun a b =>
        (em (H.wt a ∈ Λ')).elim (fun c => a3 _ aux_sym_2778 a fun s => b ⟨c, s.2⟩) (a1 a)
      have h_step_17050 : (fun a => ((aux_sym_10.aux_sym_78 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) ∈ submoduleDef_96 H k (aux_sym_326 Λ ρ j) := fun a b =>
        mul_eq_zero_of_right _ (sub_mem (a3 _ aux_sym_2778) aux_sym_2778 a b)
      have h_step_25330 : aux_sym_10.aux_sym_2003 H z *ᵥ (fun a => ((aux_sym_10.aux_sym_78 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) =
          (fun a => ((aux_sym_10.aux_sym_78 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) + (y₀ - y) := funext fun a => by
        rw [aux_sym_10.aux_sym_2003, mulVec_diagonal, Pi.add_apply, ← sub_eq_iff_eq_add', ← sub_one_mul]
        by_cases c : (y₀ - y) a = 0
        · rw [c, mul_zero, mul_zero]
        exact mul_inv_cancel_left₀ (fun s => c (a2 a (not_not.2 ⟨by_contra fun b => c (sub_mem (a3 _ aux_sym_2778) aux_sym_2778 a fun s => b s.1),
          (Units.ext (sub_eq_zero.1 s) : aux_sym_10.aux_sym_78 z _ = 1)⟩))) _
      generalize (fun a => ((aux_sym_10.aux_sym_78 z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) = η at h_step_17050 h_step_25330
      obtain ⟨s, s1, s2⟩ := γ.aux_sym_4048 h_step_17050
      obtain ⟨s', aux_sym_7098, -, aux_sym_9858⟩ := γ.aux_lem_11867 s1
      have aux_sym_3055 := γ.aux_sym_2804 (Λ' := ⊥) (by simp) (aux_lem_7219 t1) (aux_lem_7219 ht) aux_sym_9222 s1
      have n1 := mul_mem (mul_mem aux_sym_3055 p1) aux_sym_7098
      refine ⟨_, mul_mem s1 v1, _, n1, _, mul_mem aux_sym_1323 r1, by
        simp only [mul_assoc, e, ← mul_assoc s', aux_sym_9858, ← mul_assoc t (aux_sym_10.aux_sym_2003 H z), t2, one_mul], ?_⟩
      convert sub_mem (add_mem (sub_mem (L (a := aux_sym_10.aux_sym_2003 H z * s * t) p1 (add_mem h_step_17050 (sub_mem (a3 _ aux_sym_2778) aux_sym_2778)) ?_).1 (L n1 h_step_17050 s2).2) (L (le aux_sym_1323) aux_sym_2778 y2).2)
        (L (le aux_sym_1323) (a3 _ aux_sym_2778) (aux_sym_449 r2 fun _ a => ⟨a.1.1, a.2⟩)).2 using 1
      · rw [mul_assoc _ s', aux_sym_9858, mul_one, ← mul_assoc q, aux_sym_4257, one_mul, aux_sym_5935, aux_sym_6328]; abel
      rw [← h_step_25330, (aux_sym_10.aux_lem_24200 z).aux_eq_lem_13733 aux_sym_9222, ← aux_sym_9222, ← sub_mul, ← sub_mul, ← mul_sub_one, ← mul_sub]
      exact aux_mem_lem_1909 (aux_mem_lem_1909 (aux_sym_5015 ⊥ t1).2 s2 (by rintro _ rfl v a; rwa [zero_add])) (aux_sym_5015 ⊥ ht).2 (by rintro v a _ rfl; rwa [add_zero])
  obtain ⟨j, hj⟩ := Finite.exists_le fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ρ).toNat
  obtain ⟨v, a, p, b, q, c, e, f⟩ := this j
  obtain rfl : p = q := sub_eq_zero.1 (Matrix.ext fun a b => f a b fun c => c.2.not_ge (Int.toNat_le.1 (hj (a, b))))
  exact ⟨v, a, p, b, e, cm p c⟩
theorem AuxStruct77.aux_mem_lem_1633 [Nontrivial R] (γ : AuxStruct77 H R) (h : g ∈ aux_sym_2739 H R Λ) : g ∈ N H Λ ⊤ :=
  let ⟨a, _, b, _⟩ := h; ⟨a, fun j hj => let ⟨i, e, _⟩ := b.ex γ a j; ⟨i, b.aux_sym_139 hj e⟩⟩

end aux_sym_6671.aux_sym_5566
