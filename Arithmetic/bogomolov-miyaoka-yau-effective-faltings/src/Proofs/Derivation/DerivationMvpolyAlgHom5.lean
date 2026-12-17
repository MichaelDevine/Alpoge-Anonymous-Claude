module
public import Proofs.Derivation.DerivationMvpolyFinsetEq6
public import Proofs.Derivation.DerivationMvpolySubmodule13

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial TrivSqZeroExt AuxNs5208

namespace AuxNs2311
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : AuxNs3260 ρ)
  {L : Type} [Field L] [Algebra k L] {o : Fin (r + 1)} {e : Fin (r + 1) → k}
  {c : Fin (r + 1) → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}

theorem alg_hom_aeval_of_derivation_lem_3 (h_step_13865 : T.mvpolyAlgHomAevalDef_20 o e c) {P : T.aux_sym_3628 L} {b : Fin (r + 1)} {x : Fin (r + 1) → L}
    (hP : T.aux_sym_6738 P b x) (D : Derivation k L L) :
    T.aux_sym_6738 (T.map (derivationAlgHomDef_34 D) P - T.map (inlAlgHom k L L) P) o
      fun a => inl (algebraMap k L (e a)) + inr (∑ l, aeval x (c a b l) * D (x l)) :=
  h_step_13865 L b x (fun l => D (x l)) _ _ (T.aux_sym_8828 _ hP) (T.aux_sym_8828 _ hP)

theorem aux_lem_11405 (h0 : T.aux_sym_6738 (0 : T.aux_sym_3628 k) o e) (ht : T.algHomDef_210 o e) (h_step_13865 : T.mvpolyAlgHomAevalDef_20 o e c)
    {P Q : T.aux_sym_3628 L} {b₁ b₂ b₃ : Fin (r + 1)} {x y z : Fin (r + 1) → L} (hx : T.aux_sym_6738 P b₁ x) (hy : T.aux_sym_6738 Q b₂ y)
    (hz : T.aux_sym_6738 (P - Q) b₃ z) (a : Fin (r + 1)) (D : Derivation k L L) :
    ∑ l, aeval z (c a b₃ l) * D (z l) =
      ∑ l, aeval x (c a b₁ l) * D (x l) - ∑ l, aeval y (c a b₂ l) * D (y l) := by
  have h1 := alg_hom_lem_219 T h0 ht (alg_hom_aeval_of_derivation_lem_3 T h_step_13865 hx D) (alg_hom_aeval_of_derivation_lem_3 T h_step_13865 hy D)
  have h2 := alg_hom_aeval_of_derivation_lem_3 T h_step_13865 hz D
  have h3 : T.map (derivationAlgHomDef_34 D) (P - Q) - T.map (inlAlgHom k L L) (P - Q) =
      T.map (derivationAlgHomDef_34 D) P - T.map (inlAlgHom k L L) P - (T.map (derivationAlgHomDef_34 D) Q - T.map (inlAlgHom k L L) Q) := by
    rw [map_sub, map_sub]
    abel
  rw [h3] at h2
  simpa using congrArg TrivSqZeroExt.snd (congrFun (aux_eq_lem_8230 T h2 h1) a)

theorem aux_eq_zero_lem_433 (h0 : T.aux_sym_6738 (0 : T.aux_sym_3628 k) o e) (h_step_13865 : T.mvpolyAlgHomAevalDef_20 o e c) {P : T.aux_sym_3628 L}
    {b : Fin (r + 1)} {x : Fin (r + 1) → L} (hP : T.aux_sym_6738 P b x) (D : Derivation k L L)
    (hD : ∀ a, ∑ l, aeval x (c a b l) * D (x l) = 0) (l : Fin (r + 1)) : D (x l) = 0 := by
  have h1 := alg_hom_aeval_of_derivation_lem_3 T h_step_13865 hP D
  have h2 : T.map (derivationAlgHomDef_34 D) P - T.map (inlAlgHom k L L) P = 0 :=
    aux_eq_lem_11290 T h1 (alg_hom_lem_40 T h0 (DualNumber L)) (by funext a; simp [hD, algebraMap_eq_inl'])
  rw [sub_eq_zero] at h2
  have h4 := T.aux_sym_8828 (inlAlgHom k L L) hP
  rw [← h2] at h4
  have h3 := aux_eq_lem_8230 T (T.aux_sym_8828 (derivationAlgHomDef_34 D) hP) h4
  simpa [eq_of_derivation_lem_151] using congrArg TrivSqZeroExt.snd (congrFun h3 l)

theorem aux_sym_229 (hρ : AuxNs70 ρ) (hT : ∀ j, T.AuxStruct170 j) (h_step_13865 : T.mvpolyAlgHomAevalDef_20 o e c)
    {x y : Fin (r + 1) → L} (hxy : aux_sym_5167.AuxNs3151.AuxNs332 ρ x y) {b b' : Fin (r + 1)} (hb : x b ≠ 0)
    (hb' : x b' ≠ 0) (a : Fin (r + 1)) :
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
  obtain ⟨P, hP⟩ := T.aux_sym_4273 (x := s b • Z) (hT b) (by simpa using hs b hb) (h_step_38953 b)
  have hw : (s b' * Z b) * (s b • Z) b' = 1 := by
    calc (s b' * Z b) * (s b • Z) b' = (s b * Z b) * (s b' * Z b') := by simp only [Pi.smul_apply, smul_eq_mul]; ring
      _ = 1 := by rw [hs b hb, hs b' hb', one_mul]
  have hP' : T.aux_sym_6738 P b' (s b' • Z) := by
    have h := T.smul (hT b') hP hw
    have h_step_48818 : (s b' * Z b) • s b • Z = s b' • Z := by
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination (s b' * Z l) * hs b hb
    rwa [h_step_48818] at h
  have hu : ∀ i, aeval ((x b)⁻¹ • x) (ρ i) = 0 := fun i => by
    obtain ⟨d, hd⟩ := hρ i
    rw [aeval_eq_of_mvpoly_lem_114 hd, (h_step_26503 i).1, mul_zero]
  obtain ⟨Q, hQ⟩ := T.aux_sym_4273 (x := (x b)⁻¹ • x) (hT b) (by simp [hb]) hu
  have hQx : T.AuxNs346 Q x := by simpa [smul_smul, hb] using aux_lem_27231 T (aux_lem_4720 T hQ) hb
  have hQ' := AuxNs5725.aux_lem_9597 T hQx (hT b') hb'
  have e1 := h_step_13865 L b ((x b)⁻¹ • x) (fun l => (y l * x b - x l * y b) / x b ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← h_step_48637 b hb]; exact hP) (T.aux_sym_8828 _ hQ)
  have e2 := h_step_13865 L b' ((x b')⁻¹ • x) (fun l => (y l * x b' - x l * y b') / x b' ^ 2) P (T.map (inlAlgHom k L L) Q)
    (by rw [← h_step_48637 b' hb']; exact hP') (T.aux_sym_8828 _ hQ')
  simpa using congrArg TrivSqZeroExt.snd (congrFun (aux_eq_lem_8230 T e1 e2) a)

theorem aeval_sum_eq_of_mvpoly_lem_4 {M : ℕ} {aux_sym_3044 : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hc : ∀ l, (aux_sym_3044 l).IsHomogeneous M) (h_step_3470 : ∑ l, aux_sym_3044 l * X l = 0) {x y : Fin (r + 1) → L} {b : Fin (r + 1)}
    (hb : x b ≠ 0) :
    ∑ l, aeval ((x b)⁻¹ • x) (aux_sym_3044 l) * ((y l * x b - x l * y b) / x b ^ 2) = auxDef_5937 M aux_sym_3044 ∅ b x y := by
  have h1 : ∑ l, aeval x (aux_sym_3044 l) * x l = 0 := by simpa using congrArg (aeval x) h_step_3470
  have h2 : ∀ l, aeval ((x b)⁻¹ • x) (aux_sym_3044 l) * ((y l * x b - x l * y b) / x b ^ 2) =
      aeval x (aux_sym_3044 l) * y l / x b ^ (M + 1) - y b / x b ^ (M + 2) * (aeval x (aux_sym_3044 l) * x l) := fun l => by
    rw [aeval_eq_of_mvpoly_lem_114 (hc l), inv_pow]
    field_simp
    ring
  simp only [h2, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, mul_zero, sub_zero, ← Finset.sum_div, auxDef_5937]
  simp

end AuxNs2311
end AuxNs3019.AuxNs3294
