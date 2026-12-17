import Proofs.WittVector.WittNumberFieldMvpoly31

noncomputable section
namespace aux_sym_5167.Flat.One
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs1535

variable {p : ℕ} [Fact p.Prime] {r m : ℕ}

theorem witt_lem_25 (f : aux_sym_371 r) :
    Flat.symbol p (m + 1) f.aux_sym_282 =
      aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inr (f, 2)) *
              (aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inl 1) -
                (aux_sym_196 f.1 : WittVector p (AuxNs1114 p (m + 1) (AuxNs4792 r))) * aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inl 0)) -
        aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inr (f, 0)) ^ f.e * aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inr (f, 1)) := by
  rw [Flat.symbol, ← coe_eval₂Hom]
  simp only [aux_sym_371.aux_sym_282, aux_sym_215, map_sub, map_mul, map_pow, map_intCast, eval₂Hom_X']

theorem aux_eq_lem_14698 (f : aux_sym_371 r) : f.e * f.aux_sym_257 0 + f.aux_sym_257 1 = f.aux_sym_257 2 + 1 := by
  obtain ⟨j, _ | i⟩ := f
  · show r * 1 + 2 = r + 1 + 1
    omega
  · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
    omega

theorem witt_coeff_lem_10 (f : aux_sym_371 r) (w : WittVector p (AuxNs1114 p (m + 1) (AuxNs4792 r)))
    (hw : WittVector.truncate (m + 1) (aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inr (f, 2)) * w) =
      WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inr (f, 2))).coeff 0 ^ (m + 1)))) :
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inr (f, 2))).coeff 0 ^ (m + 1)) *
          aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inl 1)) =
      WittVector.truncate (m + 1)
        (WittVector.map C (aux_sym_196 f.1 : WittVector p (aux_sym_7932 p)) *
            (WittVector.teichmuller p ((aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inr (f, 2))).coeff 0 ^ (m + 1)) *
              aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inl 0)) +
          aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inr (f, 0)) ^ f.e *
            (aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inr (f, 1)) * w) +
          Flat.symbol p (m + 1) f.aux_sym_282 * w) := by
  rw [witt_lem_25, map_intCast]
  simp only [map_add, map_mul, map_sub, map_pow] at hw ⊢
  rw [← hw]
  ring

end AuxNs1535
end aux_sym_5167.Flat.One
