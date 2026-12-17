import Proofs.NumberField.NumberFieldPlaceMatrix6

open scoped ENNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module

variable {A : aux_sym_279} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : AuxNs4244 A F}
namespace AuxNs1473

theorem le_of_matrix_lem_98 (h : AuxNs1473 (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.toAuxStruct26.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.aux_le_lem_1306 (aux_decl_46 ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle

theorem eq_of_matrix_lem_268 (h : AuxNs1473 (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.toAuxStruct26.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) :
    B.op ℓ t ((B.pl ℓ).T.aux_sym_9569 s X) = (B.pl ℓ).T.aux_sym_9569 s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.aux_sym_9569, P.aux_sym_9569, h.e_op, ← AuxNs2181.aux_sym_10593 (t := aux_decl_46 ω t) (hX := (P.mem X).1 hX)]

end AuxNs1473

end aux_sym_5167.aux_sym_10058
