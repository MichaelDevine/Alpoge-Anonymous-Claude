module
public import Proofs.Derivation.DerivationMvpolyPolyDefs2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656

open MvPolynomial AuxNs60

namespace AuxNs6150

structure MvpolyLinIndepAlgHomStruct {𝒞 : Cone} {g : ℕ} (𝓗 : aux_sym_3661 𝒞 g) {k : Type} [Field k]
    (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (p b : ℕ) (ω : k) (P : 𝓗.AuxNs1227 k) : Prop where
  weight : ∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.aux_sym_257 (p * (𝒞.k₁ + 1) + b) ∧
    ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.aux_sym_257 (p * 𝒞.k₁ + b)
  aux_sym_8186 : ∀ (S : Type) [CommRing S] [Algebra k S] (x : 𝒞.θ ⊕ 𝒞.η → S), 𝓗.aevalDef x →
    aeval x root = algebraMap k S ω → P.AevalSumStruct p x
  rank : ∀ x : 𝒞.θ ⊕ 𝒞.η → k, 𝓗.aevalDef x → aeval x root = ω → ∀ f E₀,
    aeval x (𝒞.W f * 𝓗.D E₀) ≠ 0 → ∀ ξ, LinearIndependent k fun j l => P.aux_sym_42 x ξ l f (E₀ j)

private theorem aux_eq_zero_lem_1718 (p : ℕ) {K : Type} [CommRing K] (a : K) : aux_decl_454 p a 0 = 0 :=
  Finset.sum_eq_zero fun i hi => by
    rw [zero_pow (Nat.sub_pos_of_lt (Finset.mem_Ioo.1 hi).2).ne', mul_zero, zero_mul]

section Part

variable {𝒞 : Cone} {k : Type} [Field k] {J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)}
  {𝒮 : AuxNs1802 k} {𝒜 : AuxStruct20 𝒮} (π : 𝒞.MvpolyIdealRingHomStruct J 𝒜)

private theorem ring_hom_aeval_eq_zero_lem {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
    (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (aux_sym_5952 : ∀ G ∈ J, aeval z G = 0) :
    ∀ G ∈ RingHom.ker π.mvpoly_alg_hom_fld, aeval z G = 0 := fun G hG => by
  rw [π.ring_hom_fld] at hG
  refine (sup_le ?_ ?_ : 𝒞.I.map (map (Int.castRingHom k)) ⊔ J ≤ RingHom.ker (aeval z)) hG
  · rw [Ideal.map_le_iff_le_comap]
    intro G hG
    rw [Ideal.mem_comap, RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hz G hG
  · exact fun G hG => RingHom.mem_ker.mpr (aux_sym_5952 G hG)

private def aux_sym_188 {A : Type} [CommRing A] [Algebra k A] (z : 𝒞.θ ⊕ 𝒞.η → A)
    (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (aux_sym_5952 : ∀ G ∈ J, aeval z G = 0) : 𝒮.Red →ₐ[k] A :=
  (Ideal.Quotient.liftₐ (RingHom.ker π.mvpoly_alg_hom_fld) (aeval z) (ring_hom_aeval_eq_zero_lem π hz aux_sym_5952)).comp
    (Ideal.quotientKerAlgEquivOfSurjective π.fld_1298).symm.toAlgHom

variable {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
  (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (aux_sym_5952 : ∀ G ∈ J, aeval z G = 0)

private theorem aeval_eq_of_mvpoly_lem_175 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k) :
    aux_sym_188 π z hz aux_sym_5952 (π.mvpoly_alg_hom_fld G) = aeval z G := by
  have h : (Ideal.quotientKerAlgEquivOfSurjective π.fld_1298).symm (π.mvpoly_alg_hom_fld G) =
      Ideal.Quotient.mk _ G := (AlgEquiv.symm_apply_eq _).mpr rfl
  show Ideal.Quotient.liftₐ (RingHom.ker π.mvpoly_alg_hom_fld) (aeval z) (ring_hom_aeval_eq_zero_lem π hz aux_sym_5952)
    ((Ideal.quotientKerAlgEquivOfSurjective π.fld_1298).symm (π.mvpoly_alg_hom_fld G)) = _
  rw [h]
  rfl

private theorem aeval_eq_of_mvpoly_lem_194 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aux_sym_188 π z hz aux_sym_5952 (𝒮.red (π.toBase G)) = aeval z G := by
  rw [π.fld_2137, aeval_eq_of_mvpoly_lem_175, ← algebraMap_int_eq, aeval_map_algebraMap]

include hz aux_sym_5952 in
private theorem aeval_eq_zero_lem_36 {φ : 𝒞.Φ} (hφ : φ ∉ Set.range π.index) : aeval z (𝒞.W φ) = 0 := by
  have h := congrArg (aux_sym_188 π z hz aux_sym_5952) (π.fld_1176 φ hφ)
  rwa [aeval_eq_of_mvpoly_lem_175, map_zero, ← algebraMap_int_eq, aeval_map_algebraMap] at h

private def mvpolyDef_275 (w : 𝒮.Base) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ :=
  Function.surjInv π.aux_sym_2146 w

private theorem aux_eq_lem_3663 (w : 𝒮.Base) : π.toBase (mvpolyDef_275 π w) = w :=
  Function.surjInv_eq _ _

private theorem mem_of_mvpoly_lem_58 {G G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}
    (h : π.toBase G = π.toBase G') : G - G' ∈ 𝒞.I := by
  rw [← π.ring_hom_fld_8, RingHom.mem_ker, map_sub, h, sub_self]

include hz in
private theorem eq_of_mvpoly_lem_153 {p : ℕ} {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → A} (hδ : mvpolyIdealAlgHomDef_11 p 𝒞.I z δ)
    {G G' : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (h : π.toBase G = π.toBase G') : δ G = δ G' := by
  have hH := mem_of_mvpoly_lem_58 π h
  have h1 := hδ.1.map_add G' (G - G')
  rw [show G' + (G - G') = G by ring, hδ.2 _ hH] at h1
  have h0 : aeval z (G - G') = 0 := hz _ hH
  rw [h1]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h0, aux_eq_zero_lem_1718, mul_zero, add_zero,
    sub_zero]

private theorem ring_hom_of_mvpoly_lem {p : ℕ} {δ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ → A} (hδ : mvpolyIdealAlgHomDef_11 p 𝒞.I z δ) :
    AuxNs1965 p ((aux_sym_188 π z hz aux_sym_5952 : 𝒮.Red →+* A).comp 𝒮.red) 1 fun w => δ (mvpolyDef_275 π w) := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · obtain ⟨G, rfl⟩ := π.aux_sym_2146 a
    obtain ⟨H, rfl⟩ := π.aux_sym_2146 b
    simp only [RingHom.comp_apply, RingHom.coe_coe, aeval_eq_of_mvpoly_lem_194]
    rw [eq_of_mvpoly_lem_153 π hz hδ (G := mvpolyDef_275 π _) (G' := G + H)
        (by rw [aux_eq_lem_3663, map_add]),
      eq_of_mvpoly_lem_153 π hz hδ (aux_eq_lem_3663 π _), eq_of_mvpoly_lem_153 π hz hδ (aux_eq_lem_3663 π _),
      hδ.1.map_add]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  · obtain ⟨G, rfl⟩ := π.aux_sym_2146 a
    obtain ⟨H, rfl⟩ := π.aux_sym_2146 b
    simp only [RingHom.comp_apply, RingHom.coe_coe, aeval_eq_of_mvpoly_lem_194]
    rw [eq_of_mvpoly_lem_153 π hz hδ (G := mvpolyDef_275 π _) (G' := G * H)
        (by rw [aux_eq_lem_3663, map_mul]),
      eq_of_mvpoly_lem_153 π hz hδ (aux_eq_lem_3663 π _), eq_of_mvpoly_lem_153 π hz hδ (aux_eq_lem_3663 π _),
      hδ.1.map_mul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

private def aux_sym_6637 (z v : 𝒞.θ ⊕ 𝒞.η → A) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : A :=
  ∑ l, v l * aeval z (pderiv l G)

private theorem eq_of_mvpoly_lem_97 (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aux_sym_6637 z v (G - H) = aux_sym_6637 z v G - aux_sym_6637 z v H := by
  simp only [aux_sym_6637, map_sub, mul_sub, Finset.sum_sub_distrib]

private theorem eq_of_mvpoly_lem_253 (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aux_sym_6637 z v (G + H) = aux_sym_6637 z v G + aux_sym_6637 z v H := by
  simp only [aux_sym_6637, map_add, mul_add, Finset.sum_add_distrib]

private theorem aux_eq_lem_16646 (v : 𝒞.θ ⊕ 𝒞.η → A) (G H : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    aux_sym_6637 z v (G * H) = aeval z G * aux_sym_6637 z v H + aeval z H * aux_sym_6637 z v G := by
  simp only [aux_sym_6637, Derivation.leibniz, smul_eq_mul, map_add, map_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun l _ => by ring

private theorem aux_eq_lem_2450 (v : 𝒞.θ ⊕ 𝒞.η → A) (c : 𝒞.θ ⊕ 𝒞.η) : aux_sym_6637 z v (X c) = v c := by
  simp [aux_sym_6637, pderiv_X, Pi.single_apply]

private def aux_decl_207 (v : 𝒞.θ ⊕ 𝒞.η → A) (aux_sym_6589 : aux_sym_3661.AuxNs410 𝒞 z v) : 𝒮.Base →+ A :=
  AddMonoidHom.mk' (fun w => aux_sym_6637 z v (mvpolyDef_275 π w)) fun a b => by
    have key : ∀ {G G'}, π.toBase G = π.toBase G' → aux_sym_6637 z v G = aux_sym_6637 z v G' := fun h =>
      sub_eq_zero.mp (by rw [← eq_of_mvpoly_lem_97]; exact aux_sym_6589 _ (mem_of_mvpoly_lem_58 π h))
    rw [← eq_of_mvpoly_lem_253]
    exact key (by rw [aux_eq_lem_3663, map_add, aux_eq_lem_3663, aux_eq_lem_3663])

private theorem eq_of_mvpoly_lem_148 (v : 𝒞.θ ⊕ 𝒞.η → A) (aux_sym_6589 : aux_sym_3661.AuxNs410 𝒞 z v)
    (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) : aux_decl_207 π v aux_sym_6589 (π.toBase G) = aux_sym_6637 z v G :=
  sub_eq_zero.mp (by
    rw [show aux_decl_207 π v aux_sym_6589 (π.toBase G) = aux_sym_6637 z v (mvpolyDef_275 π (π.toBase G)) from rfl,
      ← eq_of_mvpoly_lem_97]
    exact aux_sym_6589 _ (mem_of_mvpoly_lem_58 π (aux_eq_lem_3663 π _)))

end Part

private theorem aeval_eq_zero_of_alg_hom_lem {𝒞 : Cone} {k : Type} [Field k]
    {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {A : Type} [CommRing A] [Algebra k A]
    {z : 𝒞.θ ⊕ 𝒞.η → A} {ω : k} (h : aeval z root = algebraMap k A ω) :
    ∀ G ∈ 𝒞.mvpolyIdealDef_42 root ω, aeval z G = 0 := by
  refine fun G hG => (Ideal.span_le.mpr ?_ : 𝒞.mvpolyIdealDef_42 root ω ≤ RingHom.ker (aeval z)) hG
  rw [Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker, map_sub, aeval_C,
    ← algebraMap_int_eq, aeval_map_algebraMap, h, sub_self]

section Lift

variable {𝒞 : Cone} {k : Type} [Field k] {J : Ideal (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k)}
  {𝒮 : AuxNs1802 k} {𝒜 : AuxStruct20 𝒮} (π : 𝒞.MvpolyIdealRingHomStruct J 𝒜)

open Classical in
private def auxDef_13009 (d : ℕ) (c : 𝒮.Red) : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k :=
  if hc : c ∈ 𝒮.grade d then (π.aux_sym_3218 d c hc).choose else 0

private theorem aux_lem_25314 (d : ℕ) (c : 𝒮.Red) :
    (auxDef_13009 π d c).IsWeightedHomogeneous 𝒞.aux_sym_257 d := by
  unfold auxDef_13009
  split_ifs with hc
  · exact (π.aux_sym_3218 d c hc).choose_spec.1
  · exact isWeightedHomogeneous_zero _ _ _

private theorem aux_eq_lem_14442 {d : ℕ} {c : 𝒮.Red} (hc : c ∈ 𝒮.grade d) :
    π.mvpoly_alg_hom_fld (auxDef_13009 π d c) = c := by
  unfold auxDef_13009
  rw [dif_pos hc]
  exact (π.aux_sym_3218 d c hc).choose_spec.2

variable {g : ℕ} {𝓗 : aux_sym_3661 𝒞 g} {ℒ : Type} {d₀ d₁ : ℕ} {P₀ : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Red}
  {P : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Coord → 𝒮.Red}

variable (𝓗 d₀ d₁ P₀ P) in
open Classical in
private def finsetSumDef_32 : 𝓗.AuxNs1227 k where
  Label := ℒ
  const l φ e := if hφ : ∃ f, π.index f = φ then auxDef_13009 π d₀ (P₀ l hφ.choose e) else 0
  lin l φ e c := if hφ : ∃ f, π.index f = φ then
    ∑ i ∈ Finset.univ.filter (fun i => π.aux_sym_7810 hφ.choose i = c), auxDef_13009 π d₁ (P l hφ.choose e i)
    else 0

private theorem aux_eq_lem_7747 (l : (finsetSumDef_32 π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E) :
    (finsetSumDef_32 π 𝓗 d₀ d₁ P₀ P).const l (π.index f) e = auxDef_13009 π d₀ (P₀ l f e) := by
  have h : ∃ f', π.index f' = π.index f := ⟨f, rfl⟩
  have hc : h.choose = f := π.index.injective h.choose_spec
  simp only [finsetSumDef_32, dif_pos h, hc]

private theorem finset_sum_eq_lem_130 (l : (finsetSumDef_32 π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E)
    (c : 𝒞.θ) :
    (finsetSumDef_32 π 𝓗 d₀ d₁ P₀ P).lin l (π.index f) e c =
      ∑ i ∈ Finset.univ.filter (fun i => π.aux_sym_7810 f i = c), auxDef_13009 π d₁ (P l f e i) := by
  have h : ∃ f', π.index f' = π.index f := ⟨f, rfl⟩
  have hc : h.choose = f := π.index.injective h.choose_spec
  simp only [finsetSumDef_32, dif_pos h, hc]

private theorem aux_eq_zero_lem_1440 {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ)
    (l : (finsetSumDef_32 π 𝓗 d₀ d₁ P₀ P).Label) (e : 𝓗.E) :
    (finsetSumDef_32 π 𝓗 d₀ d₁ P₀ P).const l φ e = 0 := by
  simp only [finsetSumDef_32, dif_neg hφ]

private theorem aux_eq_zero_lem_535 {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ)
    (l : (finsetSumDef_32 π 𝓗 d₀ d₁ P₀ P).Label) (e : 𝓗.E) (c : 𝒞.θ) :
    (finsetSumDef_32 π 𝓗 d₀ d₁ P₀ P).lin l φ e c = 0 := by
  simp only [finsetSumDef_32, dif_neg hφ]

private theorem aux_eq_zero_lem_1656 {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
    {φ : 𝒞.Φ} (hφ : ¬∃ f, π.index f = φ) (ξ : 𝒞.θ → A) (l : (finsetSumDef_32 π 𝓗 d₀ d₁ P₀ P).Label)
    (e : 𝓗.E) :
    (finsetSumDef_32 π 𝓗 d₀ d₁ P₀ P).aux_sym_42 z ξ l φ e = 0 := by
  simp [aux_sym_3661.AuxNs1227.aux_sym_42, aux_eq_zero_lem_1440 π hφ, aux_eq_zero_lem_535 π hφ]

variable {A : Type} [CommRing A] [Algebra k A] {z : 𝒞.θ ⊕ 𝒞.η → A}
  (hz : ∀ G ∈ 𝒞.I, aeval z G = 0) (aux_sym_5952 : ∀ G ∈ J, aeval z G = 0)
  (hP₀ : ∀ l f e, P₀ l f e ∈ 𝒮.grade d₀) (hP : ∀ l f e i, P l f e i ∈ 𝒮.grade d₁)

include hP in
private theorem sum_lem_224 (l : (finsetSumDef_32 π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame) (e : 𝓗.E)
    (F : 𝒞.θ → A) :
    ∑ c, aeval z ((finsetSumDef_32 π 𝓗 d₀ d₁ P₀ P).lin l (π.index f) e c) * F c =
      ∑ i, aux_sym_188 π z hz aux_sym_5952 (P l f e i) * F (π.aux_sym_7810 f i) := by
  simp only [finset_sum_eq_lem_130, map_sum, Finset.sum_mul]
  rw [← Finset.sum_fiberwise Finset.univ (π.aux_sym_7810 f)
    fun i => aux_sym_188 π z hz aux_sym_5952 (P l f e i) * F (π.aux_sym_7810 f i)]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2, ← aeval_eq_of_mvpoly_lem_175 π hz aux_sym_5952, aux_eq_lem_14442 π (hP l f e i)]

include hP₀ hP in
private theorem sum_lem_219 (ξ : 𝒞.θ → A) (l : (finsetSumDef_32 π 𝓗 d₀ d₁ P₀ P).Label) (f : 𝒮.Frame)
    (e : 𝓗.E) :
    (finsetSumDef_32 π 𝓗 d₀ d₁ P₀ P).aux_sym_42 z ξ l (π.index f) e =
      aux_sym_188 π z hz aux_sym_5952 (P₀ l f e) + ∑ i, aux_sym_188 π z hz aux_sym_5952 (P l f e i) * ξ (π.aux_sym_7810 f i) := by
  simp only [aux_sym_3661.AuxNs1227.aux_sym_42]
  rw [sum_lem_224 π hz aux_sym_5952 hP, aux_eq_lem_7747, ← aeval_eq_of_mvpoly_lem_175 π hz aux_sym_5952,
    aux_eq_lem_14442 π (hP₀ l f e)]

end Lift

theorem exists_of_mvpoly_prime_lem {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] {𝒞 : Cone}
    {𝒮 : AuxNs1802 k} {𝒜 : AuxStruct20 𝒮} {g : ℕ} (𝓗 : aux_sym_3661 𝒞 g) {root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ}
    {ω : k} {b : ℕ} (π : 𝒞.MvpolyIdealRingHomStruct (𝒞.mvpolyIdealDef_42 root ω) 𝒜) (h : g = 𝒮.dim) {ℒ : Type}
    (P₀ : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Red) (P : ℒ → 𝒮.Frame → 𝓗.E → 𝒮.Coord → 𝒮.Red)
    (hΔ : ∀ α, ∃ n : ℕ, ¬p ∣ n ∧ 𝒞.Δ α = n • 𝓗.U α) (hk : 𝒮.fld_1684 = 𝒞.k₁)
    (hcol : auxDef_4448 𝒜 (𝓗.aux_sym_2772 h π.toBase) p b P₀ P) :
    ∃ P' : 𝓗.AuxNs1227 k, MvpolyLinIndepAlgHomStruct 𝓗 root p b ω P' := by
  subst h
  obtain ⟨hW, hC, hX, hF, hR⟩ := hcol
  have hP₀ : ∀ l f e, P₀ l f e ∈ 𝒮.grade (p * (𝒞.k₁ + 1) + b) := fun l f e => by
    rw [← hk]; exact (hW l f e).1
  have hP : ∀ l f e i, P l f e i ∈ 𝒮.grade (p * 𝒞.k₁ + b) := fun l f e i => by
    rw [← hk]; exact (hW l f e).2.1 i
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hn : ∀ α, ∃ n : ℕ, (n : k) ≠ 0 ∧ 𝒞.Δ α = n • 𝓗.U α := fun α => by
    obtain ⟨n, hn, h⟩ := hΔ α
    exact ⟨n, (CharP.cast_eq_zero_iff k p n).not.mpr hn, h⟩
  refine ⟨finsetSumDef_32 π 𝓗 (p * (𝒞.k₁ + 1) + b) (p * 𝒞.k₁ + b) P₀ P, fun l φ e => ?_,
    fun S _ _ x hx aux_sym_5102 => ?_, fun x hx aux_sym_5102 φ E₀ aux_sym_8036 ξ => ?_⟩
  · by_cases hφ : ∃ f, π.index f = φ
    · obtain ⟨f, rfl⟩ := hφ
      refine ⟨?_, fun c => ?_⟩
      · rw [aux_eq_lem_7747]; exact aux_lem_25314 π _ _
      · rw [finset_sum_eq_lem_130]
        exact IsWeightedHomogeneous.sum _ _ _ fun i _ => aux_lem_25314 π _ _
    · refine ⟨?_, fun c => ?_⟩
      · rw [aux_eq_zero_lem_1440 π hφ]; exact isWeightedHomogeneous_zero _ _ _
      · rw [aux_eq_zero_lem_535 π hφ]; exact isWeightedHomogeneous_zero _ _ _
  · have hJx := aeval_eq_zero_of_alg_hom_lem aux_sym_5102
    have h_step_23599 := aeval_eq_of_mvpoly_lem_194 π hx.1 hJx
    have hcov : 𝒜.AuxNs295 (aux_sym_188 π x hx.1 hJx : 𝒮.Red →+* S) := by
      obtain ⟨α, hα⟩ := hx.2
      obtain ⟨n, hn, h_step_31042⟩ := hn α
      refine π.covers S _ α ?_
      show IsUnit (aux_sym_188 π x hx.1 hJx (𝒮.red _))
      rw [h_step_23599, h_step_31042, map_nsmul, nsmul_eq_mul, ← map_natCast (algebraMap k S)]
      exact ((Ne.isUnit hn).map _).mul hα
    have h_step_4656 : ∀ f, aeval x (𝒞.W (π.index f)) = aux_sym_188 π x hx.1 hJx (𝒮.red (𝒮.jacobian f)) :=
      fun f => by rw [π.aux_sym_3578, h_step_23599]
    refine ⟨fun l φ e => ?_, fun δ hδ l φ φ' e => ?_, fun ξ l φ e E₀ => ?_,
      fun v aux_sym_6589 a φ E₀ hu aux_sym_5578 h_step_45611 l => ?_⟩
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        rw [sum_lem_224 π hx.1 hJx hP l f e (fun c => x (.inl c) ^ p)]
        have := congrArg (aux_sym_188 π x hx.1 hJx) (hW l f e).2.2
        simpa only [map_sum, map_mul, map_pow, map_zero, π.frame_eq, h_step_23599, aeval_X] using this
      · simp [aux_eq_zero_lem_535 π hφ]
    · have aux_sym_5513 : ∀ G, δ (mvpolyDef_275 π (π.toBase G)) = δ G := fun G =>
        eq_of_mvpoly_lem_153 π hx.1 hδ (aux_eq_lem_3663 π _)
      by_cases hφ' : ∃ f', π.index f' = φ'
      · obtain ⟨f', rfl⟩ := hφ'
        by_cases hφ : ∃ f, π.index f = φ
        · obtain ⟨f, rfl⟩ := hφ
          have aux_sym_8163 := hX S _ _ hcov (ring_hom_of_mvpoly_lem π hx.1 hJx hδ) l f f' e
          simp only [RingHom.coe_coe, π.frame_eq, aux_sym_5513] at aux_sym_8163
          rw [sum_lem_219 π hx.1 hJx hP₀ hP, sum_lem_219 π hx.1 hJx hP₀ hP, h_step_4656, h_step_4656]
          exact aux_sym_8163
        · rw [aux_eq_zero_lem_1656 π hφ, aeval_eq_zero_lem_36 π hx.1 hJx hφ, zero_pow hp0, zero_mul, mul_zero]
      · rw [aux_eq_zero_lem_1656 π hφ', aeval_eq_zero_lem_36 π hx.1 hJx hφ', zero_pow hp0, zero_mul, mul_zero]
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        have h1 : aeval x (𝓗.D E₀) ^ p * aux_sym_188 π x hx.1 hJx (P₀ l f e) =
            ∑ j, 𝓗.aux_sym_167 x E₀ e j ^ p * aux_sym_188 π x hx.1 hJx (P₀ l f (E₀ j)) := by
          have := congrArg (aux_sym_188 π x hx.1 hJx) (hC l f e E₀).1
          simpa only [map_mul, map_pow, map_sum, aux_sym_3661.aux_sym_2772, Fin.cast_refl, Function.comp_id,
            h_step_23599, aux_sym_3661.aux_sym_167] using this
        have h2 : ∀ i, aeval x (𝓗.D E₀) ^ p * aux_sym_188 π x hx.1 hJx (P l f e i) =
            ∑ j, 𝓗.aux_sym_167 x E₀ e j ^ p * aux_sym_188 π x hx.1 hJx (P l f (E₀ j) i) := fun i => by
          have := congrArg (aux_sym_188 π x hx.1 hJx) ((hC l f e E₀).2 i)
          simpa only [map_mul, map_pow, map_sum, aux_sym_3661.aux_sym_2772, Fin.cast_refl, Function.comp_id,
            h_step_23599, aux_sym_3661.aux_sym_167] using this
        simp only [sum_lem_219 π hx.1 hJx hP₀ hP, mul_add, Finset.sum_add_distrib]
        rw [h1]
        congr 1
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [← mul_assoc]
        rw [← Finset.sum_mul, h2 i]
      · simp [aux_eq_zero_lem_1656 π hφ]
    · by_cases hφ : ∃ f, π.index f = φ
      · obtain ⟨f, rfl⟩ := hφ
        have hmul : ∀ a b, aux_decl_207 π v aux_sym_6589 (a * b) =
            (aux_sym_188 π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red a) * aux_decl_207 π v aux_sym_6589 b +
              (aux_sym_188 π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red b) * aux_decl_207 π v aux_sym_6589 a := by
          intro a b
          obtain ⟨G, rfl⟩ := π.aux_sym_2146 a
          obtain ⟨H, rfl⟩ := π.aux_sym_2146 b
          rw [← map_mul π.toBase G H, eq_of_mvpoly_lem_148, eq_of_mvpoly_lem_148, eq_of_mvpoly_lem_148, aux_eq_lem_16646]
          show _ = aux_sym_188 π x hx.1 hJx _ * _ + aux_sym_188 π x hx.1 hJx _ * _
          rw [h_step_23599, h_step_23599]
        have hunit : IsUnit ((aux_sym_188 π x hx.1 hJx : 𝒮.Red →+* S) (𝒮.red
            ((𝓗.aux_sym_2772 rfl π.toBase).t a * 𝒮.jacobian f * (𝓗.aux_sym_2772 rfl π.toBase).D E₀))) := by
          simpa only [RingHom.coe_coe, map_mul, aux_sym_3661.aux_sym_2772, Fin.cast_refl, Function.comp_id,
            π.aux_sym_3578, h_step_23599, aeval_X, mul_assoc] using hu
        have HF := hF S _ (aux_decl_207 π v aux_sym_6589) hcov hmul a f E₀ hunit aux_sym_5578 (fun e' => by
          simpa only [RingHom.coe_coe, aux_sym_3661.aux_sym_2772, h_step_23599, eq_of_mvpoly_lem_148, aux_eq_lem_2450,
            aux_sym_3661.aux_sym_71] using h_step_45611 e') l
        simp only [π.frame_eq, eq_of_mvpoly_lem_148, aux_eq_lem_2450, mul_assoc, ← Finset.mul_sum,
          RingHom.coe_coe] at HF
        simp only [mul_assoc, ← Finset.mul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) HF
        rw [sum_lem_224 π hx.1 hJx hP l f e (fun c => v (.inl c) ^ p)]
      · simp [aux_eq_zero_lem_535 π hφ]
  · have hJx := aeval_eq_zero_of_alg_hom_lem (aux_sym_5102.trans (Algebra.algebraMap_self_apply ω).symm)
    have h_step_23599 := aeval_eq_of_mvpoly_lem_194 π hx.1 hJx
    by_cases hφ : ∃ f, π.index f = φ
    · obtain ⟨f, rfl⟩ := hφ
      obtain ⟨α, hα⟩ := hx.2
      obtain ⟨n, hn, h_step_31042⟩ := hn α
      have hreg := (π.regular (aux_sym_188 π x hx.1 hJx) α (by
        rw [h_step_23599, h_step_31042, map_nsmul, nsmul_eq_mul]; exact mul_ne_zero hn hα.ne_zero)).1
      have aux_sym_7051 := hR k _ f E₀ (ξ ∘ π.aux_sym_7810 f) hreg (by
        simpa only [RingHom.coe_coe, map_mul, π.aux_sym_3578, h_step_23599, aux_sym_3661.aux_sym_2772, Fin.cast_refl,
          Function.comp_id] using aux_sym_8036)
      simp only [sum_lem_219 π hx.1 hJx hP₀ hP]
      simp only [RingHom.coe_coe, Function.comp_apply] at aux_sym_7051
      exact aux_sym_7051
    · exact (aux_sym_8036 (by rw [map_mul, aeval_eq_zero_lem_36 π hx.1 hJx hφ, zero_mul])).elim

end AuxNs6150

end aux_sym_5167.aux_sym_6953.AuxNs6656
