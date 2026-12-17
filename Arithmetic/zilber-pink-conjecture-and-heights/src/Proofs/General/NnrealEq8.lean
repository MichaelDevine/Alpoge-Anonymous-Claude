module

public import Proofs.General.NnrealEq13
public import Proofs.Metric.DistNnrealFinsetEq12

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_10020
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {n n' x y z : X} {𝒦 : Set X}

theorem aux_sym_5591.eq_of_nnreal_lem_207 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (hy : aux_sym_5591 n n' y) (a b : ℝ≥0) :
    (x ⊞₂ a • n) ⊞₂ (y ⊞₂ b • n) = (x ⊞₂ y) ⊞₂ (a + b) • n := by
  rw [aux_sym_5591.aux_eq_lem_10110 (aux_lem_20007 h a) (aux_lem_20007 h b) (hx.aux_lem_238 a) (hy.aux_lem_238 a)
    (hx.aux_lem_238 b) (hy.aux_lem_238 b) (((aux_lem_7677 h).smul a).aux_lem_238 b), aux_sym_2792]

theorem aux_sym_5591.eq_of_nnreal_lem_403 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (hz : aux_sym_5591 n n' z) (a : ℝ≥0) :
    aux_sym_6129 z (x ⊞₂ a • n) = aux_sym_6129 z x + a * aux_sym_6129 z n := by
  rw [aux_sym_5591.aux_lem_27896 (aux_lem_20007 h a) (hx.aux_lem_238 a) (hz.aux_lem_238 a), eq_of_nnreal_lem_359]

theorem AuxNs938.shift (flat : AuxNs938 𝒦) (h : n ⊞₂ n' = 0) (aux_sym_4773 : ∀ x ∈ 𝒦, aux_sym_5591 n n' x) :
    AuxNs938 {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} := by
  have aux_sym_2030 := aux_lem_7677 h
  have key : ∀ t s, aux_sym_5591 n n' t → aux_sym_5591 n n' s → ∀ a : ℝ≥0, aux_sym_6129 t (s ⊞₂ a • n) = aux_sym_6129 t s + a * aux_sym_6129 t n :=
    fun t s ht hs a => aux_sym_5591.eq_of_nnreal_lem_403 h hs ht a
  refine ⟨⟨0, flat.zero, 0, by simp⟩, ?_, ?_, ?_⟩
  · rintro c _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [aux_sym_7451, mul_smul]⟩
  · rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, aux_sym_5591.eq_of_nnreal_lem_207 h (aux_sym_4773 x hx) (aux_sym_4773 y hy) a b⟩
  · rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have aux_sym_3843 := aux_sym_4773 x hx
    have aux_sym_10818 := aux_sym_4773 y hy
    have aux_sym_874 := aux_sym_4773 z hz
    have h_step_6797 := aux_sym_5591.box h aux_sym_3843 aux_sym_10818
    have aux_sym_9569 : aux_sym_5591 n n' (z ⊞₂ c • n) := aux_sym_5591.box h aux_sym_874 (aux_sym_2030.smul c)
    have e1 : aux_sym_6129 (z ⊞₂ c • n) (x ⊞₂ y) = aux_sym_6129 z x + aux_sym_6129 z y + c * (aux_sym_6129 n x + aux_sym_6129 n y) := by
      rw [aux_sym_876, key _ _ h_step_6797 aux_sym_874, aux_sym_876 (x ⊞₂ y) z, flat.add x hx y hy z hz,
        aux_sym_876 (x ⊞₂ y) n, aux_sym_5591.aux_eq_lem_12972 h aux_sym_3843 aux_sym_10818]
    have e2 : ∀ t, aux_sym_5591 n n' t → aux_sym_6129 (z ⊞₂ c • n) t = aux_sym_6129 z t + c * aux_sym_6129 n t := by
      intro t pt
      rw [aux_sym_876, key _ _ pt aux_sym_874, aux_sym_876 t z, aux_sym_876 t n]
    rw [aux_sym_5591.eq_of_nnreal_lem_207 h aux_sym_3843 aux_sym_10818, key _ _ aux_sym_9569 h_step_6797, key _ _ aux_sym_9569 aux_sym_3843, key _ _ aux_sym_9569 aux_sym_10818, e1, e2 x aux_sym_3843, e2 y aux_sym_10818,
      e2 n aux_sym_2030]
    push_cast
    ring

end aux_sym_4249.aux_sym_10020
