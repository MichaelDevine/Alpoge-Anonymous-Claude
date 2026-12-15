import Proofs.LinearRecurrence.LinearRecurrenceNs82LinearRecurrenceIff
import Proofs.ArtinGalois.LinearRecurrenceNs142ConvexMeasureCone

private theorem core_arithmetic_eq_lem_21392 (t : LinearRecurrenceNs142.LinearRecurrenceNs8) : ∃ s : ArtinGaloisNs790.LinearRecurrenceNs8, s.tensorLiouvilleDef_16 = t.tensorLiouvilleDef_16 ∧
    ∀ (Ω : Type) [Field Ω] (v : ℕ → Ω), s.eval v = t.eval v := by
  induction t with
  | var i => exact ⟨.var i, rfl, fun _ _ _ => rfl⟩
  | nat i => exact ⟨.nat i, rfl, fun _ _ _ => rfl⟩
  | add a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.add a b, by simp only [LinearRecurrenceNs142.LinearRecurrenceNs8.tensorLiouvilleDef_16, ArtinGaloisNs790.LinearRecurrenceNs8.tensorLiouvilleDef_16, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | mul a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.mul a b, by simp only [LinearRecurrenceNs142.LinearRecurrenceNs8.tensorLiouvilleDef_16, ArtinGaloisNs790.LinearRecurrenceNs8.tensorLiouvilleDef_16, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | neg a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.neg a, by simp only [LinearRecurrenceNs142.LinearRecurrenceNs8.tensorLiouvilleDef_16, ArtinGaloisNs790.LinearRecurrenceNs8.tensorLiouvilleDef_16, h], fun _ _ _ => congrArg _ (h' ..)⟩
  | inv a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.inv a, by simp only [LinearRecurrenceNs142.LinearRecurrenceNs8.tensorLiouvilleDef_16, ArtinGaloisNs790.LinearRecurrenceNs8.tensorLiouvilleDef_16, h], fun _ _ _ => congrArg _ (h' ..)⟩

private theorem prime_iff_lem_8 (φ : LinearRecurrenceNs142.LinearRecurrenceNs106) : ∃ ψ : ArtinGaloisNs790.LinearRecurrenceNs106, ψ.tensorLiouvilleDef_16 = φ.tensorLiouvilleDef_16 ∧
    ∀ (p : ℕ) [Fact p.Prime] v, ψ.IsSaturated p v ↔ φ.IsSaturated p v := by
  induction φ with
  | eq a b =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro (core_arithmetic_eq_lem_21392 a) (core_arithmetic_eq_lem_21392 b)
    exact ⟨.eq a b, by simp only [LinearRecurrenceNs142.LinearRecurrenceNs106.tensorLiouvilleDef_16, ArtinGaloisNs790.LinearRecurrenceNs106.tensorLiouvilleDef_16, h, k],
      fun _ _ _ => by simp only [LinearRecurrenceNs142.LinearRecurrenceNs106.IsSaturated, ArtinGaloisNs790.LinearRecurrenceNs106.IsSaturated, h', k']⟩
  | base a =>
    obtain ⟨a, h, h'⟩ := core_arithmetic_eq_lem_21392 a
    exact ⟨.base a, by simp only [LinearRecurrenceNs142.LinearRecurrenceNs106.tensorLiouvilleDef_16, ArtinGaloisNs790.LinearRecurrenceNs106.tensorLiouvilleDef_16, h],
      fun _ _ _ => by simp only [LinearRecurrenceNs142.LinearRecurrenceNs106.IsSaturated, ArtinGaloisNs790.LinearRecurrenceNs106.IsSaturated, h']⟩
  | int a =>
    obtain ⟨a, h, h'⟩ := core_arithmetic_eq_lem_21392 a
    exact ⟨.int a, by simp only [LinearRecurrenceNs142.LinearRecurrenceNs106.tensorLiouvilleDef_16, ArtinGaloisNs790.LinearRecurrenceNs106.tensorLiouvilleDef_16, h],
      fun _ _ _ => by simp only [LinearRecurrenceNs142.LinearRecurrenceNs106.IsSaturated, ArtinGaloisNs790.LinearRecurrenceNs106.IsSaturated, h']⟩
  | not a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.not a, by simp only [LinearRecurrenceNs142.LinearRecurrenceNs106.tensorLiouvilleDef_16, ArtinGaloisNs790.LinearRecurrenceNs106.tensorLiouvilleDef_16, h],
      fun _ _ _ => by simp only [LinearRecurrenceNs142.LinearRecurrenceNs106.IsSaturated, ArtinGaloisNs790.LinearRecurrenceNs106.IsSaturated, h']⟩
  | and a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.and a b, by simp only [LinearRecurrenceNs142.LinearRecurrenceNs106.tensorLiouvilleDef_16, ArtinGaloisNs790.LinearRecurrenceNs106.tensorLiouvilleDef_16, h, k],
      fun _ _ _ => by simp only [LinearRecurrenceNs142.LinearRecurrenceNs106.IsSaturated, ArtinGaloisNs790.LinearRecurrenceNs106.IsSaturated, h', k']⟩
  | ex a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.ex a, by simp only [LinearRecurrenceNs142.LinearRecurrenceNs106.tensorLiouvilleDef_16, ArtinGaloisNs790.LinearRecurrenceNs106.tensorLiouvilleDef_16, h],
      fun _ _ _ => by simp only [LinearRecurrenceNs142.LinearRecurrenceNs106.IsSaturated, ArtinGaloisNs790.LinearRecurrenceNs106.IsSaturated, h']⟩
  | core_arithmetic_eq_lem_22754 l a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.core_arithmetic_eq_lem_22754 l a, by simp only [LinearRecurrenceNs142.LinearRecurrenceNs106.tensorLiouvilleDef_16, ArtinGaloisNs790.LinearRecurrenceNs106.tensorLiouvilleDef_16, h],
      fun _ _ _ => by simp only [LinearRecurrenceNs142.LinearRecurrenceNs106.IsSaturated, ArtinGaloisNs790.LinearRecurrenceNs106.IsSaturated, h']⟩

private theorem core_arithmetic_eq_lem_21482 (t : ArtinGaloisNs790.LinearRecurrenceNs8) : ∃ s : LinearRecurrenceNs142.LinearRecurrenceNs8, s.tensorLiouvilleDef_16 = t.tensorLiouvilleDef_16 ∧
    ∀ (Ω : Type) [Field Ω] (v : ℕ → Ω), s.eval v = t.eval v := by
  induction t with
  | var i => exact ⟨.var i, rfl, fun _ _ _ => rfl⟩
  | nat i => exact ⟨.nat i, rfl, fun _ _ _ => rfl⟩
  | add a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.add a b, by simp only [ArtinGaloisNs790.LinearRecurrenceNs8.tensorLiouvilleDef_16, LinearRecurrenceNs142.LinearRecurrenceNs8.tensorLiouvilleDef_16, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | mul a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.mul a b, by simp only [ArtinGaloisNs790.LinearRecurrenceNs8.tensorLiouvilleDef_16, LinearRecurrenceNs142.LinearRecurrenceNs8.tensorLiouvilleDef_16, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | neg a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.neg a, by simp only [ArtinGaloisNs790.LinearRecurrenceNs8.tensorLiouvilleDef_16, LinearRecurrenceNs142.LinearRecurrenceNs8.tensorLiouvilleDef_16, h], fun _ _ _ => congrArg _ (h' ..)⟩
  | inv a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.inv a, by simp only [ArtinGaloisNs790.LinearRecurrenceNs8.tensorLiouvilleDef_16, LinearRecurrenceNs142.LinearRecurrenceNs8.tensorLiouvilleDef_16, h], fun _ _ _ => congrArg _ (h' ..)⟩

private theorem prime_iff_lem_22 (φ : ArtinGaloisNs790.LinearRecurrenceNs106) : ∃ ψ : LinearRecurrenceNs142.LinearRecurrenceNs106, ψ.tensorLiouvilleDef_16 = φ.tensorLiouvilleDef_16 ∧
    ∀ (p : ℕ) [Fact p.Prime] v, ψ.IsSaturated p v ↔ φ.IsSaturated p v := by
  induction φ with
  | eq a b =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro (core_arithmetic_eq_lem_21482 a) (core_arithmetic_eq_lem_21482 b)
    exact ⟨.eq a b, by simp only [ArtinGaloisNs790.LinearRecurrenceNs106.tensorLiouvilleDef_16, LinearRecurrenceNs142.LinearRecurrenceNs106.tensorLiouvilleDef_16, h, k],
      fun _ _ _ => by simp only [ArtinGaloisNs790.LinearRecurrenceNs106.IsSaturated, LinearRecurrenceNs142.LinearRecurrenceNs106.IsSaturated, h', k']⟩
  | base a =>
    obtain ⟨a, h, h'⟩ := core_arithmetic_eq_lem_21482 a
    exact ⟨.base a, by simp only [ArtinGaloisNs790.LinearRecurrenceNs106.tensorLiouvilleDef_16, LinearRecurrenceNs142.LinearRecurrenceNs106.tensorLiouvilleDef_16, h],
      fun _ _ _ => by simp only [ArtinGaloisNs790.LinearRecurrenceNs106.IsSaturated, LinearRecurrenceNs142.LinearRecurrenceNs106.IsSaturated, h']⟩
  | int a =>
    obtain ⟨a, h, h'⟩ := core_arithmetic_eq_lem_21482 a
    exact ⟨.int a, by simp only [ArtinGaloisNs790.LinearRecurrenceNs106.tensorLiouvilleDef_16, LinearRecurrenceNs142.LinearRecurrenceNs106.tensorLiouvilleDef_16, h],
      fun _ _ _ => by simp only [ArtinGaloisNs790.LinearRecurrenceNs106.IsSaturated, LinearRecurrenceNs142.LinearRecurrenceNs106.IsSaturated, h']⟩
  | not a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.not a, by simp only [ArtinGaloisNs790.LinearRecurrenceNs106.tensorLiouvilleDef_16, LinearRecurrenceNs142.LinearRecurrenceNs106.tensorLiouvilleDef_16, h],
      fun _ _ _ => by simp only [ArtinGaloisNs790.LinearRecurrenceNs106.IsSaturated, LinearRecurrenceNs142.LinearRecurrenceNs106.IsSaturated, h']⟩
  | and a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.and a b, by simp only [ArtinGaloisNs790.LinearRecurrenceNs106.tensorLiouvilleDef_16, LinearRecurrenceNs142.LinearRecurrenceNs106.tensorLiouvilleDef_16, h, k],
      fun _ _ _ => by simp only [ArtinGaloisNs790.LinearRecurrenceNs106.IsSaturated, LinearRecurrenceNs142.LinearRecurrenceNs106.IsSaturated, h', k']⟩
  | ex a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.ex a, by simp only [ArtinGaloisNs790.LinearRecurrenceNs106.tensorLiouvilleDef_16, LinearRecurrenceNs142.LinearRecurrenceNs106.tensorLiouvilleDef_16, h],
      fun _ _ _ => by simp only [ArtinGaloisNs790.LinearRecurrenceNs106.IsSaturated, LinearRecurrenceNs142.LinearRecurrenceNs106.IsSaturated, h']⟩
  | core_arithmetic_eq_lem_22754 l a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.core_arithmetic_eq_lem_22754 l a, by simp only [ArtinGaloisNs790.LinearRecurrenceNs106.tensorLiouvilleDef_16, LinearRecurrenceNs142.LinearRecurrenceNs106.tensorLiouvilleDef_16, h],
      fun _ _ _ => by simp only [ArtinGaloisNs790.LinearRecurrenceNs106.IsSaturated, LinearRecurrenceNs142.LinearRecurrenceNs106.IsSaturated, h']⟩

theorem LinearRecurrenceNs142.EffectiveForm.core_arithmetic_eq_lem_15000 [Primcodable ArtinGaloisNs790.AlgebraicNumbers] {e : ArtinGaloisNs790.WittSubspaceNs360} (h : LinearRecurrenceNs142.EffectiveForm e) : ArtinGaloisNs790.LinearRecurrenceNs26 e :=
  ⟨h.add, h.mul, h.sat.of_eq fun _ => exists_congr fun _ =>
    ⟨fun ⟨φ, a, b⟩ => (prime_iff_lem_8 φ).imp fun _ k => ⟨k.1.trans a, (k.2 ..).2 b⟩,
      fun ⟨φ, a, b⟩ => (prime_iff_lem_22 φ).imp fun _ k => ⟨k.1.trans a, (k.2 ..).2 b⟩⟩⟩
