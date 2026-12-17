module

public import Proofs.General.NnrealEq4
public import Proofs.Finset.NnrealFinsetListEqZero

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_10020
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {n n' x y z : X} {𝒦 : Set X}

theorem aux_sym_5591.eq_of_nnreal_lem_207 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (hy : aux_sym_5591 n n' y) (a b : ℝ≥0) :
    (x ⊞₂ a • n) ⊞₂ (y ⊞₂ b • n) = (x ⊞₂ y) ⊞₂ (a + b) • n := by
  rw [aux_sym_5591.aux_eq_lem_10110 (aux_lem_20007 h a) (aux_lem_20007 h b) (hx.aux_lem_238 a) (hy.aux_lem_238 a) (hx.aux_lem_238 b)
    (hy.aux_lem_238 b) (((aux_lem_7677 h).smul a).aux_lem_238 b), aux_sym_2792]

theorem aux_sym_5591.eq_of_nnreal_lem_403 (h : n ⊞₂ n' = 0) (hx : aux_sym_5591 n n' x) (hz : aux_sym_5591 n n' z) (a : ℝ≥0) :
    aux_sym_6129 z (x ⊞₂ a • n) = aux_sym_6129 z x + a * aux_sym_6129 z n := by
  rw [aux_sym_5591.aux_lem_27896 (aux_lem_20007 h a) (hx.aux_lem_238 a) (hz.aux_lem_238 a), eq_of_nnreal_lem_359]

theorem AuxNs938.shift (flat : AuxNs938 𝒦) (h : n ⊞₂ n' = 0) (aux_sym_4773 : ∀ x ∈ 𝒦, aux_sym_5591 n n' x) :
    AuxNs938 {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} where
  zero := ⟨0, flat.zero, 0, by simp⟩
  smul c := by
    rintro _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [aux_sym_7451, smul_smul]⟩
  box := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, aux_sym_5591.eq_of_nnreal_lem_207 h (aux_sym_4773 x hx) (aux_sym_4773 y hy) a b⟩
  add := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have hxy := flat.box x hx y hy
    have aux_sym_8706 : aux_sym_5591 n n' (z ⊞₂ c • n) := aux_sym_5591.box h (aux_sym_4773 z hz) ((aux_lem_7677 h).smul c)
    have inner : ∀ u ∈ 𝒦, aux_sym_6129 (z ⊞₂ c • n) u = aux_sym_6129 z u + c * aux_sym_6129 n u := fun u hu => by
      rw [aux_sym_876, aux_sym_5591.eq_of_nnreal_lem_403 h (aux_sym_4773 z hz) (aux_sym_4773 u hu), aux_sym_876 u, aux_sym_876 u]
    rw [aux_sym_5591.eq_of_nnreal_lem_207 h (aux_sym_4773 x hx) (aux_sym_4773 y hy), aux_sym_5591.eq_of_nnreal_lem_403 h (aux_sym_4773 _ hxy) aux_sym_8706, aux_sym_5591.eq_of_nnreal_lem_403 h (aux_sym_4773 x hx) aux_sym_8706,
      aux_sym_5591.eq_of_nnreal_lem_403 h (aux_sym_4773 y hy) aux_sym_8706, inner _ hxy, inner x hx, inner y hy, flat.add x hx y hy z hz,
      aux_sym_5591.aux_eq_lem_12972 h (aux_sym_4773 x hx) (aux_sym_4773 y hy), NNReal.coe_add]
    ring

end aux_sym_4249.aux_sym_10020
