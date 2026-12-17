module
public import Mathlib

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

def aux_decl_454 (p : ℕ) {K : Type*} [CommRing K] (a b : K) : K :=
  ∑ i ∈ Finset.Ioo 0 p, a ^ i * b ^ (p - i) * ((p.choose i / p : ℕ) : K)

structure AuxNs1965 (p : ℕ) {A K : Type*} [CommRing A] [CommRing K] (π : A →+* K) (ε : K)
    (δ : A → K) : Prop where
  map_add : ∀ a b, δ (a + b) = δ a + δ b - ε * aux_decl_454 p (π a) (π b)
  map_mul : ∀ a b, δ (a * b) = π a ^ p * δ b + π b ^ p * δ a

variable {p : ℕ} {A A' K K' : Type*} [CommRing A] [CommRing A'] [CommRing K] [CommRing K']

theorem aux_eq_lem_5860 (φ : K →+* K') (a b : K) : φ (aux_decl_454 p a b) = aux_decl_454 p (φ a) (φ b) := by
  simp [aux_decl_454]

theorem eq_of_prime_lem_19 (hp : p.Prime) (a b : K) :
    (a + b) ^ p = a ^ p + b ^ p + p * aux_decl_454 p a b :=
  add_pow_prime_eq' hp a b

theorem aux_eq_zero_lem_233 (b : K) : aux_decl_454 p 0 b = 0 :=
  Finset.sum_eq_zero fun i hi => by
    rw [zero_pow (Finset.mem_Ioo.1 hi).1.ne', zero_mul, zero_mul]

namespace AuxNs1965

variable {π : A →+* K} {ε ε' : K} {δ δ' : A → K}

theorem aux_eq_zero_lem_15 (h : AuxNs1965 p π ε δ) : δ 0 = 0 := by
  have := h.map_add 0 0
  rw [add_zero, π.map_zero, aux_eq_zero_lem_233, mul_zero, sub_zero] at this
  exact left_eq_add.1 this

theorem aux_lem_78 (h : AuxNs1965 p π ε δ) : δ 1 = 0 := by
  have := h.map_mul 1 1
  rw [mul_one, π.map_one, one_pow, one_mul] at this
  exact left_eq_add.1 this

theorem add (h : AuxNs1965 p π ε δ) (h' : AuxNs1965 p π ε' δ') :
    AuxNs1965 p π (ε + ε') fun a => δ a + δ' a :=
  ⟨fun a b => by rw [h.map_add, h'.map_add]; ring, fun a b => by rw [h.map_mul, h'.map_mul]; ring⟩

theorem aux_sym_60 (h : AuxNs1965 p π ε δ) (h' : AuxNs1965 p π ε' δ') :
    AuxNs1965 p π (ε - ε') fun a => δ a - δ' a :=
  ⟨fun a b => by rw [h.map_add, h'.map_add]; ring, fun a b => by rw [h.map_mul, h'.map_mul]; ring⟩

theorem aux_lem_188 (h : AuxNs1965 p π ε δ) (t : K) : AuxNs1965 p π (t * ε) fun a => t * δ a :=
  ⟨fun a b => by rw [h.map_add]; ring, fun a b => by rw [h.map_mul]; ring⟩

theorem aux_sym_39 {ι : Type*} (s : Finset ι) (t w : ι → K) (γ : ι → A → K)
    (h : ∀ i ∈ s, AuxNs1965 p π (w i) (γ i)) :
    AuxNs1965 p π (∑ i ∈ s, t i * w i) fun a => ∑ i ∈ s, t i * γ i a := by
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [(h i hi).map_add]; ring
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [(h i hi).map_mul]; ring

theorem comp (h : AuxNs1965 p π ε δ) (ψ : A' →+* A) : AuxNs1965 p (π.comp ψ) ε fun a => δ (ψ a) :=
  ⟨fun a b => by rw [ψ.map_add, h.map_add]; rfl, fun a b => by rw [ψ.map_mul, h.map_mul]; rfl⟩

theorem map (h : AuxNs1965 p π ε δ) (φ : K →+* K') : AuxNs1965 p (φ.comp π) (φ ε) fun a => φ (δ a) :=
  ⟨fun a b => by simp [h.map_add, aux_eq_lem_5860], fun a b => by simp [h.map_mul]⟩

end AuxNs1965

theorem of_derivation_ring_hom_lem_4 [Fact p.Prime] [CharP K p] {B : Type*} [CommRing B] [Algebra B A]
    (π : A →+* K) (D : Derivation B A A) : AuxNs1965 p π 0 fun a => π (D a) ^ p :=
  ⟨fun a b => by simp [add_pow_char], fun a b => by simp [add_pow_char, mul_pow]⟩

theorem of_prime_lem_146 [hp : Fact p.Prime] [CharP K p] :
    AuxNs1965 p (Int.castRingHom K) 1 fun n : ℤ => (((n - n ^ p) / p : ℤ) : K) := by
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hd : ∀ n : ℤ, (p : ℤ) * ((n - n ^ p) / p) = n - n ^ p := fun n =>
    Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by simp))
  refine ⟨fun a b => ?_, fun a b => ?_⟩
  · have : (a + b - (a + b) ^ p) / p = (a - a ^ p) / p + (b - b ^ p) / p - aux_decl_454 p a b := by
      refine mul_left_cancel₀ hp0 ?_
      rw [mul_sub, mul_add, hd, hd, hd, eq_of_prime_lem_19 hp.out]; ring
    rw [this, ← aux_eq_lem_5860]; simp
  · have : (a * b - (a * b) ^ p) / p = a ^ p * ((b - b ^ p) / p) + b ^ p * ((a - a ^ p) / p) +
        p * ((a - a ^ p) / p * ((b - b ^ p) / p)) := by
      refine mul_left_cancel₀ hp0 ?_
      have ha := hd a
      have hb := hd b
      rw [hd]
      linear_combination (-b ^ p - p * ((b - b ^ p) / p)) * ha - a * hb + mul_pow a b p * (-1)
    rw [this]; simp

end aux_sym_5167.aux_sym_6953.AuxNs60
