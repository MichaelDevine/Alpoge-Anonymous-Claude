module
public import Proofs.Derivation.DerivationMvpolyAlgHom5
public import Proofs.MvPolynomial.MvpolyIdealRingHom32

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial TrivSqZeroExt AuxNs5208 AuxNs2311

namespace AuxNs3260
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : AuxNs3260 ρ)
  {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {e : Fin (r + 1) → k}
  {c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}


theorem aeval_sum_lem_8 (hρ : AuxNs70 ρ) (h_step_13865 : T.mvpolyAlgHomAevalDef_20 o e c)
    {x y : Fin (r + 1) → L} (hxy : aux_sym_5167.AuxNs3151.AuxNs332 ρ x y) {b b' : Fin (r + 1)} (hb : x b ≠ 0)
    (hb' : x b' ≠ 0) (hc : T.AuxStruct170 b) (hc' : T.AuxStruct170 b') (a : Fin (r + 1)) :
    ∑ l, aeval ((x b)⁻¹ • x) (c a b l) * ((y l * x b - x l * y b) / x b ^ 2) =
      ∑ l, aeval ((x b')⁻¹ • x) (c a b' l) * ((y l * x b' - x l * y b') / x b' ^ 2) := by
  obtain ⟨-, h_step_26503⟩ := hxy
  let Z : Fin (r + 1) → DualNumber L := fun l => inl (x l) + inr (y l)
  have aux_sym_5944 : ∀ i, aeval Z (ρ i) = 0 := fun i => by
    rw [aeval_of_mvpoly_lem_38, (h_step_26503 i).1, (h_step_26503 i).2]
    simp
  let s : Fin (r + 1) → DualNumber L := fun j => inl (x j)⁻¹ + inr (-y j / x j ^ 2)
  have hs : ∀ j, x j ≠ 0 → s j * Z j = 1 := fun j hj => by
    ext
    · simp [s, Z, hj]
    · simp only [s, Z, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul, op_smul_eq_mul,
        snd_one]
      field_simp
      ring
  have h_step_48637 : ∀ j, x j ≠ 0 →
      s j • Z = fun l => inl (((x j)⁻¹ • x) l) + inr ((y l * x j - x l * y j) / x j ^ 2) := fun j hj => by
    funext l
    ext
    · simp [s, Z]
    · simp only [s, Z, Pi.smul_apply, smul_eq_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr,
        op_smul_eq_mul, snd_inl, snd_inr]
      field_simp
      ring
  have h_step_38953 : ∀ j i, aeval (s j • Z) (ρ i) = 0 := fun j i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aeval_eq_of_mvpoly_lem_114 hd, aux_sym_5944, mul_zero]
  obtain ⟨P, hP⟩ := T.aux_sym_4273 (x := s b • Z) (hc) (by simpa using hs b hb) (h_step_38953 b)
  have hw : (s b' * Z b) * (s b • Z) b' = 1 := by
    calc (s b' * Z b) * (s b • Z) b' = (s b * Z b) * (s b' * Z b') := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 1 := by rw [hs b hb, hs b' hb', one_mul]
  have hP' : T.aux_sym_6738 P b' (s b' • Z) := by
    have h := T.smul (hc') hP hw
    have h_step_48818 : (s b' * Z b) • s b • Z = s b' • Z := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (s b' * Z l) * hs b hb
    rwa [h_step_48818] at h
  have hu : ∀ i, aeval ((x b)⁻¹ • x) (ρ i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aeval_eq_of_mvpoly_lem_114 hd, (h_step_26503 i).1, mul_zero]
  obtain ⟨Q, hQ⟩ := T.aux_sym_4273 (x := (x b)⁻¹ • x) (hc) (by simp [hb]) hu
  have hQx : T.AuxNs346 Q x := by simpa [smul_smul, hb] using aux_lem_27231 T (aux_lem_4720 T hQ) hb
  have hQ' := AuxNs5725.aux_lem_9597 T hQx (hc') hb'
  have e1 := h_step_13865 L b ((x b)⁻¹ • x) (fun l => (y l * x b - x l * y b) / x b ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← h_step_48637 b hb]; exact hP) (T.aux_sym_8828 _ hQ)
  have e2 := h_step_13865 L b' ((x b')⁻¹ • x) (fun l => (y l * x b' - x l * y b') / x b' ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← h_step_48637 b' hb']; exact hP') (T.aux_sym_8828 _ hQ')
  simpa using congrArg TrivSqZeroExt.snd (congrFun (aux_eq_lem_8230 T e1 e2) a)


end AuxNs3260
end AuxNs3019.AuxNs3294
