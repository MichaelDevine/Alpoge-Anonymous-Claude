import Proofs.Matrix.MatrixLinearMapComplexNeZero2

namespace AuxNs4304

open Matrix

theorem det_ne_zero_of_matrix_lem_3 {K α β : Type} [Field K] [Fintype α] [Fintype β]
    [DecidableEq β]
    {A : Matrix α β K} (h : ∀ v, A *ᵥ v = 0 → v = 0) : ∃ I : β → α, (A.submatrix I id).det ≠ 0 := by
  classical
  by_contra! hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2 h)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (hn I)

end AuxNs4304

section

open aux_sym_4781.AuxNs5210
namespace AuxNs4304

open Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def AuxNs1177 (Λ : AddSubgroup (auxDef_5114 ν)) (b : auxDef_5114 ν) : Prop :=
  ∀ l ∈ Λ, ∃ n : ℤ, auxDef_850 b l = n

theorem aux_eq_lem_1553 {x : auxDef_5114 ν} (h : ∀ l, ∃ n : ℤ,
    auxDef_850 (aux_sym_1429 l) x = n) : ∃ l, x = aux_sym_1429 l := by
  choose n hn using h
  refine ⟨(fun i => -n (0, Pi.single i 1), fun i => n (Pi.single i 1, 0)), ?_⟩
  ext i
  · simpa [auxDef_850, aux_sym_1429, dotProduct, Pi.single_apply, neg_eq_iff_eq_neg] using hn
      (0, Pi.single i 1)
  · simpa [auxDef_850, aux_sym_1429, dotProduct, Pi.single_apply] using hn (Pi.single i 1, 0)

theorem aux_mem_lem_141 {Λ : AddSubgroup (auxDef_5114 ν)} (hΛ : ∀ y ∈ Λ, ∃ l,
    y = aux_sym_1429 l) {x : auxDef_5114 ν}
    (h : ∀ b, AuxNs1177 Λ b → ∃ n : ℤ, auxDef_850 b x = n) : x ∈ Λ := by
  obtain ⟨x, rfl⟩ :=
    aux_eq_lem_1553 fun l => h _ fun y hy => (hΛ y hy).elim fun l' e =>
    ⟨_, e ▸ aux_eq_lem_11825 l l'⟩
  let H := Λ.comap (AddMonoidHom.mk' aux_sym_1429 aux_eq_lem_5877)
  by_contra hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x : _ ⧸ H)) (mt (QuotientAddGroup.eq_zero_iff x).1 hx)
  let χ : _ →+ AddCircle (1 : ℚ) := AddMonoidHom.comp c (QuotientAddGroup.mk' H)
  choose q hq using fun l => QuotientAddGroup.mk_surjective (χ l)
  have key (l : (ν → ℤ) × (ν → ℤ)) :
    (∃ n : ℤ, auxDef_850 (fun i => q (0, Pi.single i 1), fun i => -q (Pi.single i 1, 0))
      (aux_sym_1429 l) = n) ↔ χ l = 0 := by
    have e : l = ∑ i, l.2 i • ((0, Pi.single i 1) : (ν → ℤ) × (ν → ℤ)) + ∑ i,
      l.1 i • (Pi.single i 1, 0) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have e' : χ l = (∑ i, l.2 i • q (0, Pi.single i 1) + ∑ i, l.1 i • q (Pi.single i 1,
      0) : ℚ) := by
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, hq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum,
        QuotientAddGroup.mk_zsmul]
    rw [e', AddCircle.coe_eq_zero_iff]
    refine exists_congr fun n => ?_
    rw [eq_comm, ← Rat.cast_inj (α := ℝ)]
    simp [auxDef_850, aux_sym_1429, dotProduct, mul_comm]
  refine hc ((key x).1 (h _ fun y hy => ?_))
  obtain ⟨l, rfl⟩ := hΛ y hy
  exact (key l).2 ((congrArg c ((QuotientAddGroup.eq_zero_iff l).2 hy)).trans c.map_zero)

theorem aux_lem_7457 {Λ : AddSubgroup (auxDef_5114 ν)} (hΛ : ∀ y ∈ Λ, ∃ l,
    y = aux_sym_1429 l) (b : auxDef_246 ν 2) :
    AuxNs1177 Λ ((16 : ℝ) • auxDef_9866 b) := fun y hy => by
  obtain ⟨l, rfl⟩ := hΛ y hy
  rw [aux_eq_lem_14743, smul_smul, aux_eq_lem_8181,
    aux_eq_lem_11825]
  generalize (auxDef_12637 b).1 ⬝ᵥ l.2 - (auxDef_12637 b).2 ⬝ᵥ l.1 = n
  exact ⟨8 * n, by push_cast; ring⟩

omit [DecidableEq ν] in
theorem AuxNs1177.add {Λ : AddSubgroup (auxDef_5114 ν)} {b b' : auxDef_5114 ν} (h : AuxNs1177 Λ b)
    (h' : AuxNs1177 Λ b') : AuxNs1177 Λ (b + b') :=
  fun y hy => (h y hy).elim fun n e => (h' y hy).elim fun n' e' =>
    ⟨n + n', by rw [aux_eq_lem_10640, e, e', Int.cast_add]⟩

theorem mem_of_matrix_complex_lem_18 {Ω : Matrix ν ν ℂ} (h : AuxNs628 Ω) {Λ : AddSubgroup (auxDef_5114 ν)}
    (hΛ : ∀ y ∈ Λ, ∃ l, y = aux_sym_1429 l)
    {a a' : auxDef_5114 ν} {c : ℂ} (k : ∀ t, AuxNs1177 Λ ((16 : ℝ) • t) →
      aux_decl_655 1 t (matrixComplexDef_110 Ω) ((16 : ℝ) • a) = c * aux_decl_655 1 t (matrixComplexDef_110 Ω)
        ((16 : ℝ) • a')) : a - a' ∈ Λ := by
  have e (y : auxDef_5114 ν) : ((2 : ℕ) : ℝ) • (8 : ℝ) • y = (16 : ℝ) • y := by
    rw [smul_smul]
    norm_num
  obtain ⟨l, hl⟩ := h.eq_of_complex_lem_28 (a := (8 : ℝ) • a) (a' :=
    (8 : ℝ) • a') (c := c)
    (funext fun b => by
      simpa only [auxDef_6720, e, Pi.smul_apply,
        smul_eq_mul] using k _ (aux_lem_7457 hΛ b))
  have e' : (16 : ℝ) • a = (16 : ℝ) • a' + aux_sym_1429 ((2 : ℤ) • l) := by
    rw [← e, hl, smul_add, e, aux_eq_lem_14980]
    norm_num
  have key (t) (ht : AuxNs1177 Λ ((16 : ℝ) • t)) : (-1 : ℂ) ^ (((2 : ℤ) • l).1 ⬝ᵥ ((2 : ℤ) • l).2) *
      complexExpDef_7 (-(auxDef_850 (aux_sym_1429 ((2 : ℤ) • l)) ((16 : ℝ) • a') : ℝ)) * complexExpDef_7
        ((2 * auxDef_850 t (aux_sym_1429 ((2 : ℤ) • l)) : ℝ) : ℂ) = c := by
    obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (h.aux_ne_zero_lem_59 even_two two_ne_zero
      ((2 : ℝ)⁻¹ • ((16 : ℝ) • a' + t)))
    have h₁ := k (t + auxDef_9866 b) (smul_add (16 : ℝ) t _ ▸ ht.add
      (aux_lem_7457 hΛ b))
    have h₂ : aux_decl_655 1 (t + auxDef_9866 b) (matrixComplexDef_110 Ω) ((16 : ℝ) • a') ≠ 0 :=
      mul_ne_zero (ne_zero_of_complex_lem_14 _) fun z => hb (by
      simp [auxDef_6720, aux_decl_655, smul_smul, add_assoc, z])
    rw [e', complex_eq_lem_66 h, mul_left_inj' h₂] at h₁
    rw [← h₁, aux_eq_lem_10640, aux_eq_lem_14743,
      aux_eq_lem_8181 _ _ (_⁻¹), aux_eq_lem_14980,
      aux_eq_lem_14144 (aux_sym_1429 _), aux_eq_lem_11825]
    generalize (auxDef_12637 b).1 ⬝ᵥ l.2 - (auxDef_12637 b).2 ⬝ᵥ l.1 = n
    congr 1
    refine (eq_of_complex_lem_233 n ?_).symm
    push_cast
    ring
  refine aux_mem_lem_141 hΛ fun b hb => ?_
  have h₁ := (key ((16 : ℝ)⁻¹ • b) (by simpa [smul_smul] using hb)).trans
    (key 0 fun y _ => ⟨0, by simp [auxDef_850]⟩).symm
  rw [mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (ne_zero_of_complex_lem_14 _))] at h₁
  obtain ⟨n, hn⟩ := eq_of_complex_lem_823 (h₁.trans (by simp [auxDef_850, complexExpDef_7]))
  refine ⟨n, ?_⟩
  rw [← hn, ← sub_eq_iff_eq_add'.2 e', ← smul_sub, aux_eq_lem_8181, aux_eq_lem_14144,
    inv_mul_cancel_left₀ (by norm_num)]

end AuxNs4304

end
