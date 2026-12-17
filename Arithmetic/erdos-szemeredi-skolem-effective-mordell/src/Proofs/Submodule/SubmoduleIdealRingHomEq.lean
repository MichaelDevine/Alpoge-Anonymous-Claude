module

public import Proofs.WittVector.WittDerivationKaehler

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

variable {p : ℕ} {V K : Type} [CommRing V] [CommRing K] {first : V →+* K} {second : V → K}
  {ε : K}

private theorem aux_eq_lem_4822 (hbij : Function.Bijective fun v => (first v, second v)) (x : K × K) :
    first ((Equiv.ofBijective _ hbij).symm x) = x.1 :=
  congrArg Prod.fst ((Equiv.ofBijective _ hbij).apply_symm_apply x)

private theorem aux_eq_lem_1662 (hbij : Function.Bijective fun v => (first v, second v))
    (x : K × K) : second ((Equiv.ofBijective _ hbij).symm x) = x.2 :=
  congrArg Prod.snd ((Equiv.ofBijective _ hbij).apply_symm_apply x)

private theorem aux_eq_lem_11320 (hbij : Function.Bijective fun v => (first v, second v))
    {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
  hbij.1 (Prod.ext h₁ h₂)

private noncomputable def auxDef_9231 (hV : AuxNs1965 p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : AuxNs1965 p π ε δ) : B →+* V where
  toFun b := (Equiv.ofBijective _ hbij).symm (π b, δ b)
  map_one' := aux_eq_lem_11320 hbij (by simp [aux_eq_lem_4822])
    (by rw [aux_eq_lem_1662 hbij, hV.aux_lem_78, hδ.aux_lem_78])
  map_mul' a b := aux_eq_lem_11320 hbij (by simp [aux_eq_lem_4822])
    (by simp only [aux_eq_lem_1662, hV.map_mul, hδ.map_mul, aux_eq_lem_4822])
  map_zero' := aux_eq_lem_11320 hbij (by simp [aux_eq_lem_4822])
    (by rw [aux_eq_lem_1662 hbij, hV.aux_eq_zero_lem_15, hδ.aux_eq_zero_lem_15])
  map_add' a b := aux_eq_lem_11320 hbij (by simp [aux_eq_lem_4822])
    (by simp only [aux_eq_lem_1662, hV.map_add, hδ.map_add, aux_eq_lem_4822, map_add])

private theorem eq_of_ring_hom_lem_265 (hV : AuxNs1965 p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : AuxNs1965 p π ε δ) (b : B) :
    first (auxDef_9231 hV hbij π δ hδ b) = π b :=
  aux_eq_lem_4822 hbij _

private theorem eq_of_ring_hom_lem_449 (hV : AuxNs1965 p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : AuxNs1965 p π ε δ) (b : B) :
    second (auxDef_9231 hV hbij π δ hδ b) = δ b :=
  aux_eq_lem_1662 hbij _

private theorem ring_hom_of_prime_lem [Fact p.Prime] (hV : AuxNs1965 p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) : IsNilpotent (RingHom.ker first) := by
  refine ⟨2, le_bot_iff.1 ?_⟩
  rw [sq, Ideal.mul_le]
  intro v aux_sym_6589 w hw
  rw [RingHom.mem_ker] at aux_sym_6589 hw
  refine (Submodule.mem_bot _).2 (aux_eq_lem_11320 hbij ?_ ?_)
  · rw [map_mul, aux_sym_6589, zero_mul, map_zero]
  · rw [hV.map_mul, aux_sym_6589, hw, zero_pow (Fact.out : p.Prime).ne_zero, hV.aux_eq_zero_lem_15]
    ring

theorem aux_lem_24276 : auxDef_3358 := by
  intro h_step_35653 p _ B A K _ _ _ _ _ _ π ε δ hδ
  obtain ⟨V, _, first, second, hV, hbij⟩ := h_step_35653 p K ε
  let := (auxDef_9231 hV hbij _ δ hδ).toAlgebra
  let := (π.comp (algebraMap B A)).toAlgebra
  let f : A →ₐ[B] K := { π with commutes' := fun _ => rfl }
  let g : V →ₐ[B] K := { first with commutes' := eq_of_ring_hom_lem_265 hV hbij _ δ hδ }
  have hg : Function.Surjective g := fun k =>
    ⟨(Equiv.ofBijective _ hbij).symm (k, 0), aux_eq_lem_4822 hbij _⟩
  let L := Algebra.FormallySmooth.liftOfSurjective f g hg (ring_hom_of_prime_lem hV hbij)
  have hL : first.comp (L : A →+* V) = π :=
    RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply f g hg _)
  exact ⟨fun a => second (L a), hL ▸ hV.comp (L : A →+* V), fun b =>
    (congrArg second (L.commutes b)).trans (eq_of_ring_hom_lem_449 hV hbij _ δ hδ b)⟩

end aux_sym_5167.aux_sym_6953.AuxNs60
