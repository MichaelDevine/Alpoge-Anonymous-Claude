import Proofs.Matrix.MatrixRingHomComputableIff
import Proofs.Galois.GaloisIntermediateFieldNumberField13

private theorem aux_sym_9182 (t : aux_sym_9224.aux_sym_170) : ∃ s : AuxNs1944.aux_sym_170, s.aux_sym_293 = t.aux_sym_293 ∧
    ∀ (Ω : Type) [Field Ω] (v : ℕ → Ω), s.eval v = t.eval v := by
  induction t with
  | var i => exact ⟨.var i, rfl, fun _ _ _ => rfl⟩
  | nat i => exact ⟨.nat i, rfl, fun _ _ _ => rfl⟩
  | add a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.add a b, by simp only [aux_sym_9224.aux_sym_170.aux_sym_293, AuxNs1944.aux_sym_170.aux_sym_293, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | mul a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.mul a b, by simp only [aux_sym_9224.aux_sym_170.aux_sym_293, AuxNs1944.aux_sym_170.aux_sym_293, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | neg a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.neg a, by simp only [aux_sym_9224.aux_sym_170.aux_sym_293, AuxNs1944.aux_sym_170.aux_sym_293, h], fun _ _ _ => congrArg _ (h' ..)⟩
  | inv a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.inv a, by simp only [aux_sym_9224.aux_sym_170.aux_sym_293, AuxNs1944.aux_sym_170.aux_sym_293, h], fun _ _ _ => congrArg _ (h' ..)⟩

private theorem prime_iff_lem (φ : aux_sym_9224.aux_sym_7387) : ∃ ψ : AuxNs1944.aux_sym_7387, ψ.aux_sym_293 = φ.aux_sym_293 ∧
    ∀ (p : ℕ) [Fact p.Prime] v, ψ.aux_sym_305 p v ↔ φ.aux_sym_305 p v := by
  induction φ with
  | eq a b =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro (aux_sym_9182 a) (aux_sym_9182 b)
    exact ⟨.eq a b, by simp only [aux_sym_9224.aux_sym_7387.aux_sym_293, AuxNs1944.aux_sym_7387.aux_sym_293, h, k],
      fun _ _ _ => by simp only [aux_sym_9224.aux_sym_7387.aux_sym_305, AuxNs1944.aux_sym_7387.aux_sym_305, h', k']⟩
  | base a =>
    obtain ⟨a, h, h'⟩ := aux_sym_9182 a
    exact ⟨.base a, by simp only [aux_sym_9224.aux_sym_7387.aux_sym_293, AuxNs1944.aux_sym_7387.aux_sym_293, h],
      fun _ _ _ => by simp only [aux_sym_9224.aux_sym_7387.aux_sym_305, AuxNs1944.aux_sym_7387.aux_sym_305, h']⟩
  | int a =>
    obtain ⟨a, h, h'⟩ := aux_sym_9182 a
    exact ⟨.int a, by simp only [aux_sym_9224.aux_sym_7387.aux_sym_293, AuxNs1944.aux_sym_7387.aux_sym_293, h],
      fun _ _ _ => by simp only [aux_sym_9224.aux_sym_7387.aux_sym_305, AuxNs1944.aux_sym_7387.aux_sym_305, h']⟩
  | not a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.not a, by simp only [aux_sym_9224.aux_sym_7387.aux_sym_293, AuxNs1944.aux_sym_7387.aux_sym_293, h],
      fun _ _ _ => by simp only [aux_sym_9224.aux_sym_7387.aux_sym_305, AuxNs1944.aux_sym_7387.aux_sym_305, h']⟩
  | and a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.and a b, by simp only [aux_sym_9224.aux_sym_7387.aux_sym_293, AuxNs1944.aux_sym_7387.aux_sym_293, h, k],
      fun _ _ _ => by simp only [aux_sym_9224.aux_sym_7387.aux_sym_305, AuxNs1944.aux_sym_7387.aux_sym_305, h', k']⟩
  | ex a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.ex a, by simp only [aux_sym_9224.aux_sym_7387.aux_sym_293, AuxNs1944.aux_sym_7387.aux_sym_293, h],
      fun _ _ _ => by simp only [aux_sym_9224.aux_sym_7387.aux_sym_305, AuxNs1944.aux_sym_7387.aux_sym_305, h']⟩
  | aux_sym_9758 l a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.aux_sym_9758 l a, by simp only [aux_sym_9224.aux_sym_7387.aux_sym_293, AuxNs1944.aux_sym_7387.aux_sym_293, h],
      fun _ _ _ => by simp only [aux_sym_9224.aux_sym_7387.aux_sym_305, AuxNs1944.aux_sym_7387.aux_sym_305, h']⟩

private theorem aux_sym_9230 (t : AuxNs1944.aux_sym_170) : ∃ s : aux_sym_9224.aux_sym_170, s.aux_sym_293 = t.aux_sym_293 ∧
    ∀ (Ω : Type) [Field Ω] (v : ℕ → Ω), s.eval v = t.eval v := by
  induction t with
  | var i => exact ⟨.var i, rfl, fun _ _ _ => rfl⟩
  | nat i => exact ⟨.nat i, rfl, fun _ _ _ => rfl⟩
  | add a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.add a b, by simp only [AuxNs1944.aux_sym_170.aux_sym_293, aux_sym_9224.aux_sym_170.aux_sym_293, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | mul a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.mul a b, by simp only [AuxNs1944.aux_sym_170.aux_sym_293, aux_sym_9224.aux_sym_170.aux_sym_293, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | neg a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.neg a, by simp only [AuxNs1944.aux_sym_170.aux_sym_293, aux_sym_9224.aux_sym_170.aux_sym_293, h], fun _ _ _ => congrArg _ (h' ..)⟩
  | inv a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.inv a, by simp only [AuxNs1944.aux_sym_170.aux_sym_293, aux_sym_9224.aux_sym_170.aux_sym_293, h], fun _ _ _ => congrArg _ (h' ..)⟩

private theorem prime_iff_lem_7 (φ : AuxNs1944.aux_sym_7387) : ∃ ψ : aux_sym_9224.aux_sym_7387, ψ.aux_sym_293 = φ.aux_sym_293 ∧
    ∀ (p : ℕ) [Fact p.Prime] v, ψ.aux_sym_305 p v ↔ φ.aux_sym_305 p v := by
  induction φ with
  | eq a b =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro (aux_sym_9230 a) (aux_sym_9230 b)
    exact ⟨.eq a b, by simp only [AuxNs1944.aux_sym_7387.aux_sym_293, aux_sym_9224.aux_sym_7387.aux_sym_293, h, k],
      fun _ _ _ => by simp only [AuxNs1944.aux_sym_7387.aux_sym_305, aux_sym_9224.aux_sym_7387.aux_sym_305, h', k']⟩
  | base a =>
    obtain ⟨a, h, h'⟩ := aux_sym_9230 a
    exact ⟨.base a, by simp only [AuxNs1944.aux_sym_7387.aux_sym_293, aux_sym_9224.aux_sym_7387.aux_sym_293, h],
      fun _ _ _ => by simp only [AuxNs1944.aux_sym_7387.aux_sym_305, aux_sym_9224.aux_sym_7387.aux_sym_305, h']⟩
  | int a =>
    obtain ⟨a, h, h'⟩ := aux_sym_9230 a
    exact ⟨.int a, by simp only [AuxNs1944.aux_sym_7387.aux_sym_293, aux_sym_9224.aux_sym_7387.aux_sym_293, h],
      fun _ _ _ => by simp only [AuxNs1944.aux_sym_7387.aux_sym_305, aux_sym_9224.aux_sym_7387.aux_sym_305, h']⟩
  | not a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.not a, by simp only [AuxNs1944.aux_sym_7387.aux_sym_293, aux_sym_9224.aux_sym_7387.aux_sym_293, h],
      fun _ _ _ => by simp only [AuxNs1944.aux_sym_7387.aux_sym_305, aux_sym_9224.aux_sym_7387.aux_sym_305, h']⟩
  | and a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.and a b, by simp only [AuxNs1944.aux_sym_7387.aux_sym_293, aux_sym_9224.aux_sym_7387.aux_sym_293, h, k],
      fun _ _ _ => by simp only [AuxNs1944.aux_sym_7387.aux_sym_305, aux_sym_9224.aux_sym_7387.aux_sym_305, h', k']⟩
  | ex a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.ex a, by simp only [AuxNs1944.aux_sym_7387.aux_sym_293, aux_sym_9224.aux_sym_7387.aux_sym_293, h],
      fun _ _ _ => by simp only [AuxNs1944.aux_sym_7387.aux_sym_305, aux_sym_9224.aux_sym_7387.aux_sym_305, h']⟩
  | aux_sym_9758 l a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.aux_sym_9758 l a, by simp only [AuxNs1944.aux_sym_7387.aux_sym_293, aux_sym_9224.aux_sym_7387.aux_sym_293, h],
      fun _ _ _ => by simp only [AuxNs1944.aux_sym_7387.aux_sym_305, aux_sym_9224.aux_sym_7387.aux_sym_305, h']⟩

theorem aux_sym_9224.aux_sym_7037.aux_lem_19399 [Primcodable AuxNs1944.aux_sym_4014] {e : AuxNs1944.AuxNs2209} (h : aux_sym_9224.aux_sym_7037 e) : AuxNs1944.AuxNs856 e :=
  ⟨h.add, h.mul, h.sat.of_eq fun _ => exists_congr fun _ =>
    ⟨fun ⟨φ, a, b⟩ => (prime_iff_lem φ).imp fun _ k => ⟨k.1.trans a, (k.2 ..).2 b⟩,
      fun ⟨φ, a, b⟩ => (prime_iff_lem_7 φ).imp fun _ k => ⟨k.1.trans a, (k.2 ..).2 b⟩⟩⟩
