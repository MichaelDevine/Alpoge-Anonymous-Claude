import Proofs.MvPolynomial.MvpolyRingHomAlgHomDefs2
import Proofs.MvPolynomial.MvpolyRingHomFinset4
import Proofs.Scheme.SchemeMvpolyRingHom
import Proofs.Galois.GaloisAlgHomPrime
import Proofs.Galois.GaloisIntermediateFieldFilterMem

set_option linter.unusedSectionVars false
namespace aux_sym_1701

open MvPolynomial AuxNs1944
variable {α β J κ : Type} [Finite J] [Finite κ] {ι : J → Type} [∀ j, Finite (ι j)]
namespace AuxNs1359

variable {A B Ω σ M : Type}

end AuxNs1359

open AuxNs1359

theorem AuxNs263.congr {A Ω : Type} [CommRing A] [Field Ω] {e : A →+* Ω} {x : α → ∀ j, ι j → Ω}
    {y : α → κ → Ω} (h : AuxNs263 e x y) {x' : β → ∀ j, ι j → Ω} {y' : β → κ → Ω}
    (k : ∀ b, ∃ a, (∀ j, ∃ c : Ω, c ≠ 0 ∧ x' b j = c • x a j) ∧ ∃ c : Ω, y a = c • y' b) :
    AuxNs263 e x' y' := by
  intro b₀
  choose a h1 h2 using k
  choose c c0 hc using h1
  obtain ⟨p, d, p1, p2, aux_sym_838⟩ := h (a b₀)
  refine ⟨p, d, p1, fun e => p2 (funext fun i => ?_), fun b => ?_⟩
  · exact (mul_eq_zero.1 ((aux_sym_226 _ (p1 i) (hc b₀)).symm.trans (congrFun e i))).resolve_left
      (aux_lem_24026 d (c0 b₀))
  · obtain ⟨u, hu⟩ := aux_sym_838 (a b)
    obtain ⟨v, aux_sym_6589⟩ := h2 b
    refine ⟨(d.prod fun j n => c b j ^ n) * (u * v), funext fun i => ?_⟩
    rw [aux_sym_226 _ (p1 i) (hc b), congrFun hu i, aux_sym_6589]
    simp [mul_assoc]

theorem AuxNs263.aux_sym_188 (k : AuxStruct297) {x : α → ∀ j, ι j → aux_sym_4014} {y : α → κ → aux_sym_4014}
    (h : AuxNs263 (RingHom.id aux_sym_4014) x y) (hg : ∀ (g : AuxNs181 k) a, ∃ b,
      (∀ j, ∃ c : aux_sym_4014, c ≠ 0 ∧ (fun i => g.1 (x b j i)) = c • x a j) ∧
        ∃ c : aux_sym_4014, (fun i => g.1 (y b i)) = c • y a) : AuxNs263 (algebraMap k aux_sym_4014) x y := by
  classical
  intro a₀
  obtain ⟨p, d, p1, p2, aux_sym_838⟩ := h a₀
  have := Fintype.ofFinite κ
  obtain ⟨L, _, r, h₁, h₂⟩ := AuxNs4053.aux_lem_8555 (Finset.univ.biUnion fun i => (p i).coeffs)
  have m : ∀ i m, (p i).coeff m ∈ L := fun i m => by
    by_cases e : (p i).coeff m = 0
    · rw [e]; exact zero_mem _
    · exact h₁ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        coeff_mem_coeffs m e⟩)
  let I := (r.comp (AuxNs181 k).subtype).range
  have := Fintype.ofFinite I
  choose s hs using fun q : I => q.2
  have e1 : ∀ q (z : L), (s q).1 z = q.1 z := fun q z => by rw [← hs q]; exact (h₂ _ z).symm
  have tr : ∀ z : L, ∑ q : I, (q.1 z : aux_sym_4014) ∈ k := fun z => AuxNs5389.aux_mem_lem_2754 k fun g => by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft ⟨r g.1, g, rfl⟩) _ _ fun q => (h₂ _ _).symm
  let V : I → α → κ → aux_sym_4014 := fun q a i =>
    eval₂ ((s q).1 : aux_sym_4014 →+* aux_sym_4014) (fun t => x a t.1 t.2) (p i)
  have key : ∀ (t : L) a i, eval₂ (algebraMap k aux_sym_4014) (fun t => x a t.1 t.2)
      (aux_decl_138 (fun z => if h : z ∈ L then (⟨_, tr (t * ⟨z, h⟩)⟩ : k) else 0) (p i)) =
      ∑ q : I, V q a i * q.1 t := fun t a i => by
    rw [eval_of_mvpoly_lem]
    simp only [V, eval₂_eq, dif_pos (m i _), Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    change (∑ q : I, _) * _ = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, IntermediateField.coe_mul, ← e1 q ⟨_, m i n⟩]
    change _ = (s q).1 _ * _ * _
    ring
  obtain ⟨i, hi⟩ := Function.ne_iff.1 p2
  obtain ⟨t, ht⟩ : ∃ t : L, ∑ q : I, V q a₀ i * q.1 t ≠ 0 := by
    by_contra! H
    let χ : I → L →* aux_sym_4014 := fun q => (L.val : L →* aux_sym_4014).comp (q.1 : L →* L)
    have inj : Function.Injective χ := fun q q' e => Subtype.ext (AlgEquiv.ext fun z =>
      Subtype.ext (DFunLike.congr_fun e z))
    refine hi (Eq.trans ?_ (Fintype.linearIndependent_iff.1
      ((linearIndependent_monoidHom L aux_sym_4014).comp χ inj) (fun q => V q a₀ i)
      (funext fun z => by simpa [χ] using H z) 1))
    simp only [V, eval₂_eq]
    exact Finset.sum_congr rfl fun n _ => congrArg (· * _) (e1 1 ⟨_, m i n⟩).symm
  have law : ∀ q a, ∃ c : aux_sym_4014, V q a = c • y a := fun q a => by
    obtain ⟨b, h1, v, aux_sym_6589⟩ := hg (s q) a
    choose c c0 hc using h1
    obtain ⟨u, hu⟩ := aux_sym_838 b
    refine ⟨(d.prod fun j n => c j ^ n)⁻¹ * ((s q).1 u * v), funext fun i => ?_⟩
    have e2 := eval₂_comp_left ((s q).1 : aux_sym_4014 →+* aux_sym_4014) (RingHom.id aux_sym_4014) (fun t => x b t.1 t.2) (p i)
    have aux_sym_7858 := aux_sym_226 ((s q).1 : aux_sym_4014 →+* aux_sym_4014) (p1 i) hc
    rw [congrFun hu i, RingHom.comp_id, Pi.smul_apply, smul_eq_mul, map_mul] at e2
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq₀ (aux_lem_24026 d c0), mul_assoc]
    exact (e2.trans aux_sym_7858).symm.trans (congrArg _ (congrFun aux_sym_6589 i))
  refine ⟨fun i => aux_decl_138 _ (p i), d, fun i => aux_lem_15153 _ (p1 i),
    fun e => ht ((key t a₀ i).symm.trans (congrFun e i)), fun a => ?_⟩
  choose c hc using fun q => law q a
  refine ⟨∑ q : I, c q * q.1 t, funext fun i => ?_⟩
  rw [key, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hc, Pi.smul_apply, smul_eq_mul, mul_right_comm]

end aux_sym_1701
